"
I am `LLVMGenericFunction`, a prototype multi-argument generic function (multimethod) dispatcher in `llvm.st` backed by epoch-guarded multi-argument LLVM `switch` compilation via `LLVMOrcEngine` (ABI v3).

Features:
- Arbitrary arity (`1`, `2`, `3`, ...) with CLOS/Dylan-style left-to-right subclass specificity resolution;
- Packed 64-bit `(arg0ClassTag | (arg1ClassTag << 32))` Spur64 class-tag extraction (matching `pharo-vm` Pass 2 `LLVMIRPicSlot.reserved` arg-tag packing);
- Epoch-guarded native LLVM IR `switch i64` dispatcher compiled & hot-installed via `LLVMOrcEngine` (ABI v3) when available, with transparent Smalltalk fallback when ORC is disabled or unavailable;
- Automatic epoch invalidation whenever methods are added, removed, or replaced, or a class change gives another handler to classes dispatched before, plus clean `#dispose` to revert the native ORC primitive override.
"
Class {
	#name : 'LLVMGenericFunction',
	#superclass : 'Object',
	#instVars : [
		'name',
		'arity',
		'entries',
		'defaultBlock',
		'epoch',
		'compiledEpoch',
		'resolvedCache',
		'handlerTable',
		'dispatcherId',
		'dispatcherClass',
		'dispatcherObj',
		'orcOverride',
		'compiledIR',
		'engine'
	],
	#classVars : [
		'LiveFunctions',
		'NextDispatcherId'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'instance creation' }
LLVMGenericFunction class >> named: aSymbol arity: anInteger [

	^ self new
		  initializeNamed: aSymbol arity: anInteger;
		  yourself
]

{ #category : 'system hooks' }
LLVMGenericFunction class >> onHierarchyChanged: anAnnouncement [

	| live |
	live := [ LiveFunctions ifNil: [ #(  ) ] ifNotNil: [ :set | set asArray ] ]
		        valueUnpreemptively.
	live do: [ :each | each ifNotNil: [ each hierarchyChanged ] ]
]

{ #category : 'system hooks' }
LLVMGenericFunction class >> registerLiveFunction: aGenericFunction [
	"Held weakly, to tell it about class changes."

	| isFirst |
	[
	isFirst := LiveFunctions isNil.
	isFirst ifTrue: [ LiveFunctions := WeakSet new ].
	LiveFunctions add: aGenericFunction ] valueUnpreemptively.
	isFirst ifTrue: [
		SystemAnnouncer uniqueInstance unsubscribe: self.
		#( #ClassModifiedClassDefinition #ClassRemoved ) do: [ :sym |
			Smalltalk globals at: sym ifPresent: [ :cls |
				SystemAnnouncer uniqueInstance weak
					when: cls
					send: #onHierarchyChanged:
					to: self ] ] ]
]

{ #category : 'private' }
LLVMGenericFunction class >> nextDispatcherId [

	NextDispatcherId ifNil: [ NextDispatcherId := 0 ].
	NextDispatcherId := NextDispatcherId + 1.
	^ NextDispatcherId
]

{ #category : 'accessing' }
LLVMGenericFunction >> arity [

	^ arity
]

{ #category : 'compiling' }
LLVMGenericFunction >> buildDispatcherIRForSymbol: symName [
	"Emit a real epoch-guarded native LLVM IR multi-arg switch dispatcher using LLVMIRBuilder.
	Reads (epoch, arg0, [arg1, ...]) from the Pharo VM stack, verifies curEpoch == compiledEpoch,
	extracts Spur64 22-bit class tags inline (handling SmallInteger=1, Character=2, SmallFloat64=4,
	and heap header & 0x3FFFFF), packs (tag0 | (tag1 << 32)) for 2-arg dispatch (or cascades
	switches for 1/3+ args), and returns the 1-based SmallInteger handler index (or 0 on miss)."

	| mod fn b entryBlk argcOkBlk argcFailBlk epOkBlk missBlk casesPair handlerPairs argc okArgc epOop epIsSmi epVal epMatch argTags keyVal switchBlk |
	mod := LLVMModule named: 'gf_' , name asString.
	mod
		declareFunction: 'llvmir_prim_arg_count'
		returnType: LLVMType i64
		paramTypes: #(  ).
	mod
		declareFunction: 'llvmir_prim_stack_value'
		returnType: LLVMType i64
		paramTypes: { LLVMType i64 }.
	mod
		declareFunction: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		paramTypes: { LLVMType i64. LLVMType i64 }.
	mod
		declareFunction: 'llvmir_prim_fail_for'
		returnType: LLVMType void
		paramTypes: { LLVMType i64 }.

	fn := mod
		      defineFunction: symName
		      returnType: LLVMType void
		      paramTypes: #(  )
		      paramNames: #(  )
		      attributes: 'nounwind'.
	b := LLVMIRBuilder new.

	entryBlk := fn appendBlock: 'entry'.
	argcOkBlk := fn appendBlock: 'argc_ok'.
	argcFailBlk := fn appendBlock: 'argc_fail'.
	epOkBlk := fn appendBlock: 'epoch_ok'.
	missBlk := fn appendBlock: 'miss'.

	b positionAtEnd: entryBlk.
	"Stack layout (from top=0): arg_{arity-1} .. arg_0, epochSmi, receiver (total args = arity + 1)"
	argc := b
		        call: 'llvmir_prim_arg_count'
		        returnType: LLVMType i64
		        args: #(  )
		        name: 'argc'.
	okArgc := b icmp: #eq lhs: argc rhs: (LLVMValue i64: arity + 1).
	b condBr: okArgc then: argcOkBlk else: argcFailBlk.

	b positionAtEnd: argcFailBlk.
	b
		call: 'llvmir_prim_fail_for'
		returnType: LLVMType void
		args: { LLVMValue i64: 2 }.
	b retVoid.

	b positionAtEnd: argcOkBlk.
	"Check epoch SmallInteger passed as first argument (stackValue(arity))"
	epOop := b
		         call: 'llvmir_prim_stack_value'
		         returnType: LLVMType i64
		         args: { LLVMValue i64: arity }
		         name: 'ep_oop'.
	epIsSmi := b icmp: #eq lhs: (b and: epOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 1).
	epVal := b ashr: epOop by: (LLVMValue i64: 3).
	epMatch := b icmp: #eq lhs: epVal rhs: (LLVMValue i64: epoch).
	b
		condBr: (b and: epIsSmi and: epMatch)
		then: epOkBlk
		else: missBlk.

	"Extract Spur64 22-bit class tag for each argument"
	b positionAtEnd: epOkBlk.
	argTags := (1 to: arity) collect: [ :i |
		           | argOop |
		           argOop := b
			                     call: 'llvmir_prim_stack_value'
			                     returnType: LLVMType i64
			                     args: { LLVMValue i64: arity - i }
			                     name: 'arg' , i asString.
		           self emitSpurClassTagOn: b function: fn oop: argOop index: i ].

	"Build packed 64-bit key for arity = 1 or 2, or folded 64-bit key for arity >= 3"
	keyVal := arity = 1
		          ifTrue: [ argTags first ]
		          ifFalse: [
			          arity = 2
				          ifTrue: [
					          b
						          or: argTags first
						          and: (b shl: argTags second by: (LLVMValue i64: 32)) ]
				          ifFalse: [
					          | acc |
					          acc := argTags first.
					          2 to: arity do: [ :i |
						          | shifted |
						          shifted := b shl: (argTags at: i) by: (LLVMValue i64: ((i - 1) * 21 bitAnd: 63)).
						          acc := b xor: (b mul: acc and: (LLVMValue i64: 1099511628211)) and: shifted ].
					          acc ] ].
	switchBlk := b currentBlock.

	"Collect unique packed keys -> { handlerIndex. expectedTagArray } from exact registered entries + resolved cache"
	handlerPairs := self collectSwitchKeyHandlerEntries.
	casesPair := handlerPairs withIndexCollect: [ :entry :caseIdx |
		             | key hIdx expTags hitBlk smiIdx |
		             key := entry first.
		             hIdx := entry second.
		             expTags := entry third.
		             hitBlk := fn appendBlock: 'hit_' , caseIdx asString.
		             b positionAtEnd: hitBlk.
		             smiIdx := (hIdx bitShift: 3) bitOr: 1.
		             arity >= 3
			             ifTrue: [
				             | okBlk allMatch |
				             okBlk := fn appendBlock: 'hit_ok_' , caseIdx asString.
				             allMatch := b icmp: #eq lhs: (argTags at: 1) rhs: (LLVMValue i64: (expTags at: 1)).
				             2 to: arity do: [ :ti |
					             | cmp |
					             cmp := b icmp: #eq lhs: (argTags at: ti) rhs: (LLVMValue i64: (expTags at: ti)).
					             allMatch := b and: allMatch and: cmp ].
				             b condBr: allMatch then: okBlk else: missBlk.
				             b positionAtEnd: okBlk.
				             b
					             call: 'llvmir_prim_pop_then_push'
					             returnType: LLVMType void
					             args: { LLVMValue i64: arity + 2. LLVMValue i64: smiIdx }.
				             b retVoid ]
			             ifFalse: [
				             b
					             call: 'llvmir_prim_pop_then_push'
					             returnType: LLVMType void
					             args: { LLVMValue i64: arity + 2. LLVMValue i64: smiIdx }.
				             b retVoid ].
		             key -> hitBlk ].

	"Position back at the end of the tag-extraction block and emit LLVM switch i64"
	b positionAtEnd: switchBlk.
	b switch: keyVal default: missBlk cases: casesPair.

	"Miss block returns SmallInteger 0 (tagged 1) so Smalltalk performs full subclass lookup & caches it"
	b positionAtEnd: missBlk.
	b
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: { LLVMValue i64: arity + 2. LLVMValue i64: 1 }.
	b retVoid.

	^ mod printIR
]

{ #category : 'compiling' }
LLVMGenericFunction >> compileDispatcher [
	"Compile and install the epoch-guarded native LLVM IR multi-arg switch dispatcher via LLVMOrcEngine (ABI v3). Answers true if installed natively, false if ORC ABI v3 is unavailable."

	| eng symName primName ir |
	eng := self engine.
	self rebuildHandlerTable.
	symName := 'llvm_gf_dispatch_' , dispatcherId asString , '_e' , epoch asString.
	primName := self dispatcherPrimitiveName.
	ir := self buildDispatcherIRForSymbol: symName.
	compiledIR := ir.
	eng isPrimitiveOverrideSupported ifFalse: [ ^ false ].
	eng isEnabled ifFalse: [ ^ false ].
	self ensureDispatcherMethodInstalled.
	orcOverride := eng
		               installNamedPrimitive: primName
		               module: 'LLVMGenericFunction'
		               ir: ir
		               symbol: symName
		               optLevel: 2.
	compiledEpoch := epoch.
	^ true
]

{ #category : 'accessing' }
LLVMGenericFunction >> compiledEpoch [

	^ compiledEpoch
]

{ #category : 'accessing' }
LLVMGenericFunction >> compiledIR [

	^ compiledIR
]

{ #category : 'configuring' }
LLVMGenericFunction >> default: aBlock [

	defaultBlock := aBlock.
	self bumpEpoch
]

{ #category : 'lifecycle' }
LLVMGenericFunction >> dispose [
	"Revert any installed native ORC primitive override for this generic function."

	orcOverride ifNotNil: [ :ov |
		[ ov revert ] on: Error do: [ :ignore | ].
		orcOverride := nil ].
	compiledEpoch := 0
]

{ #category : 'accessing' }
LLVMGenericFunction >> engine [

	^ engine ifNil: [ engine := LLVMOrcEngine default ]
]

{ #category : 'accessing' }
LLVMGenericFunction >> engine: anLLVMOrcEngine [

	engine := anLLVMOrcEngine
]

{ #category : 'accessing' }
LLVMGenericFunction >> epoch [

	^ epoch
]

{ #category : 'testing' }
LLVMGenericFunction >> isCompiledForCurrentEpoch [

	^ orcOverride notNil and: [ orcOverride isValid and: [ compiledEpoch = epoch ] ]
]

{ #category : 'accessing' }
LLVMGenericFunction >> name [

	^ name
]

{ #category : 'configuring' }
LLVMGenericFunction >> removeSignature: classTupleArray [

	| key |
	key := classTupleArray asArray.
	entries removeKey: key ifAbsent: [ ^ false ].
	self bumpEpoch.
	^ true
]

{ #category : 'evaluating' }
LLVMGenericFunction >> value: a1 [

	arity = 1 ifFalse: [ self error: 'Expected ' , arity asString , ' argument(s), got 1' ].
	^ self dispatchArgs: { a1 }
]

{ #category : 'evaluating' }
LLVMGenericFunction >> value: a1 value: a2 [

	arity = 2 ifFalse: [ self error: 'Expected ' , arity asString , ' argument(s), got 2' ].
	^ self dispatchArgs: { a1. a2 }
]

{ #category : 'evaluating' }
LLVMGenericFunction >> value: a1 value: a2 value: a3 [

	arity = 3 ifFalse: [ self error: 'Expected ' , arity asString , ' argument(s), got 3' ].
	^ self dispatchArgs: { a1. a2. a3 }
]

{ #category : 'evaluating' }
LLVMGenericFunction >> valueWithArguments: anArray [

	anArray size = arity ifFalse: [
		self error: 'Expected ' , arity asString , ' argument(s), got ' , anArray size asString ].
	^ self dispatchArgs: anArray asArray
]

{ #category : 'configuring' }
LLVMGenericFunction >> when: classTupleArray do: aBlock [

	| tuple |
	tuple := classTupleArray asArray.
	tuple size = arity ifFalse: [
		self error: 'Class signature arity mismatch: expected ' , arity asString , ', got ' , tuple size asString ].
	tuple do: [ :cls |
		cls isBehavior ifFalse: [
			self error: 'Signature element must be a Class/Behavior, got ' , cls printString ] ].
	entries at: tuple put: aBlock.
	self bumpEpoch
]

{ #category : 'private' }
LLVMGenericFunction >> bumpEpoch [

	epoch := epoch + 1.
	resolvedCache := Dictionary new.
	handlerTable := nil
]

{ #category : 'private' }
LLVMGenericFunction >> classDistanceFrom: runtimeClass to: targetClass [
	"Answer 0 for exact match, positive hop count for superclass, or nil if runtimeClass does not inherit from targetClass."

	| cur dist |
	cur := runtimeClass.
	dist := 0.
	[ cur notNil ] whileTrue: [
		cur == targetClass ifTrue: [ ^ dist ].
		cur := cur superclass.
		dist := dist + 1 ].
	^ nil
]

{ #category : 'private' }
LLVMGenericFunction >> classTagForClass: aClass [
	"Exact unscaled Spur64 22-bit class tag via basicIdentityHash (primitive 175 enters Behavior into the Spur class table)."

	aClass == SmallInteger ifTrue: [ ^ 1 ].
	aClass == Character ifTrue: [ ^ 2 ].
	aClass == SmallFloat64 ifTrue: [ ^ 4 ].
	^ aClass basicIdentityHash bitAnd: 16r3FFFFF
]

{ #category : 'private' }
LLVMGenericFunction >> collectSwitchKeyHandlerEntries [

	| byKey allTuples |
	byKey := Dictionary new.
	allTuples := OrderedCollection new.
	entries keysDo: [ :tuple | allTuples add: tuple -> (entries at: tuple) ].
	resolvedCache keysAndValuesDo: [ :tuple :blk |
		(entries includesKey: tuple) ifFalse: [ allTuples add: tuple -> blk ] ].

	allTuples do: [ :assoc |
		| tuple blk idx tags key |
		tuple := assoc key.
		blk := assoc value.
		idx := handlerTable identityIndexOf: blk ifAbsent: [ 0 ].
		idx > 0 ifTrue: [
			tags := tuple collect: [ :cls | self classTagForClass: cls ].
			key := self packedKeyForClassTuple: tuple.
			"Guard against hash collisions for arity >= 3 by dropping colliding buckets to slow-path resolution"
			(byKey includesKey: key)
				ifTrue: [ byKey at: key put: nil ]
				ifFalse: [ byKey at: key put: { key. idx. tags } ] ] ].
	^ (byKey values select: [ :e | e notNil ]) sorted: [ :a :b | a first <= b first ]
]

{ #category : 'private' }
LLVMGenericFunction >> dispatchArgs: argArray [

	| idx handler classes |
	handlerTable ifNil: [ self rebuildHandlerTable ].
	(self isCompiledForCurrentEpoch and: [ dispatcherObj notNil ]) ifTrue: [
		idx := self invokeNativeDispatcherWithArgs: argArray.
		(idx > 0 and: [ idx <= handlerTable size ]) ifTrue: [
			^ (handlerTable at: idx) valueWithArguments: argArray ] ].

	classes := argArray collect: [ :a | a class ].
	handler := resolvedCache at: classes ifAbsentPut: [ self resolveHandlerForClasses: classes ].
	handler ifNil: [
		defaultBlock ifNotNil: [ ^ defaultBlock valueWithArguments: argArray ].
		self error: 'No matching generic method in ' , name asString , ' for ' , classes printString ].
	^ handler valueWithArguments: argArray
]

{ #category : 'private' }
LLVMGenericFunction >> dispatcherPrimitiveName [

	^ 'gf_dispatch_' , dispatcherId asString
]

{ #category : 'private' }
LLVMGenericFunction >> emitSpurClassTagOn: b function: fn oop: oopVal index: idxInt [
	"Emit inline Spur64 class-tag extraction: immediate tag (1=Smi, 2=Char, 4=SmallFloat64) or *(i32*)oop & 0x3FFFFF."

	| tag isPtr ptrBlk joinBlk tagRes ptr hdr32 ci64 curBlk |
	curBlk := b currentBlock.
	tag := b and: oopVal and: (LLVMValue i64: 7).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	ptrBlk := fn appendBlock: 'tag_ptr_' , idxInt asString.
	joinBlk := fn appendBlock: 'tag_join_' , idxInt asString.
	b condBr: isPtr then: ptrBlk else: joinBlk.

	b positionAtEnd: ptrBlk.
	ptr := b intToPtr: oopVal type: LLVMType ptr.
	hdr32 := b load: LLVMType i32 from: ptr align: 4.
	ci64 := b zext: (b and: hdr32 and: (LLVMValue i32: 16r3FFFFF)) to: LLVMType i64.
	b br: joinBlk.

	b positionAtEnd: joinBlk.
	tagRes := b
		          phi: LLVMType i64
		          incoming: {
				          tag -> curBlk.
				          ci64 -> ptrBlk }.
	^ tagRes
]

{ #category : 'private' }
LLVMGenericFunction >> ensureDispatcherMethodInstalled [

	| src primName |
	dispatcherClass ifNotNil: [ ^ self ].
	primName := self dispatcherPrimitiveName.
	dispatcherClass := Object newAnonymousSubclass.
	src := arity = 1
		       ifTrue: [
			       'dispatchEpoch: ep a1: a1
	<primitive: ''' , primName , ''' module: ''LLVMGenericFunction''>
	^ 0' ]
		       ifFalse: [
			       arity = 2
				       ifTrue: [
					       'dispatchEpoch: ep a1: a1 a2: a2
	<primitive: ''' , primName , ''' module: ''LLVMGenericFunction''>
	^ 0' ]
				       ifFalse: [
					       String streamContents: [ :s |
						       s nextPutAll: 'dispatchEpoch: ep'.
						       1 to: arity do: [ :i |
							       s nextPutAll: ' a'; print: i; nextPutAll: ': a'; print: i ].
						       s lf; nextPutAll: '	<primitive: '''; nextPutAll: primName; nextPutAll: ''' module: ''LLVMGenericFunction''>'; lf; nextPutAll: '	^ 0' ] ] ].
	dispatcherClass compile: src.
	dispatcherObj := dispatcherClass new
]

{ #category : 'private' }
LLVMGenericFunction >> hierarchyChanged [
	"Forget the cache and the native dispatcher only when a class that was dispatched before has another handler now."

	(resolvedCache associations anySatisfy: [ :each |
		 (self resolveHandlerForClasses: each key) ~~ each value ]) ifTrue: [ self bumpEpoch ]
]

{ #category : 'initialization' }
LLVMGenericFunction >> initializeNamed: aSymbol arity: anInteger [

	(anInteger isInteger and: [ anInteger >= 1 ]) ifFalse: [
		self error: 'LLVMGenericFunction arity must be >= 1' ].
	name := aSymbol asSymbol.
	arity := anInteger.
	entries := Dictionary new.
	resolvedCache := Dictionary new.
	epoch := 1.
	compiledEpoch := 0.
	dispatcherId := self class nextDispatcherId.
	self class registerLiveFunction: self
]

{ #category : 'private' }
LLVMGenericFunction >> invokeNativeDispatcherWithArgs: argArray [

	arity = 1 ifTrue: [ ^ dispatcherObj dispatchEpoch: epoch a1: argArray first ].
	arity = 2 ifTrue: [ ^ dispatcherObj dispatchEpoch: epoch a1: argArray first a2: argArray second ].
	^ dispatcherObj
		  perform: (String streamContents: [ :s |
				   s nextPutAll: 'dispatchEpoch:'.
				   1 to: arity do: [ :i | s nextPut: $a; print: i; nextPut: $: ] ]) asSymbol
		  withArguments: ({ epoch } , argArray)
]

{ #category : 'private' }
LLVMGenericFunction >> packedKeyForClassTuple: classTuple [

	| tags |
	tags := classTuple collect: [ :cls | self classTagForClass: cls ].
	arity = 1 ifTrue: [ ^ tags first ].
	arity = 2 ifTrue: [ ^ tags first bitOr: (tags second bitShift: 32) ].
	^ (2 to: arity) inject: tags first into: [ :acc :i |
		  | shifted mul |
		  shifted := ((tags at: i) bitShift: ((i - 1) * 21 bitAnd: 63)) bitAnd: 16rFFFFFFFFFFFFFFFF.
		  mul := (acc * 1099511628211) bitAnd: 16rFFFFFFFFFFFFFFFF.
		  mul bitXor: shifted ]
]

{ #category : 'private' }
LLVMGenericFunction >> rebuildHandlerTable [

	| unique |
	unique := OrderedCollection new.
	entries valuesDo: [ :blk |
		(unique identityIncludes: blk) ifFalse: [ unique add: blk ] ].
	handlerTable := unique asArray
]

{ #category : 'private' }
LLVMGenericFunction >> resolveHandlerForClasses: runtimeClasses [
	"Find the most specific registered handler matching runtimeClasses using left-to-right lexicographic inheritance distance."

	| bestDist bestHandler |
	bestDist := nil.
	bestHandler := nil.
	entries keysAndValuesDo: [ :sig :blk |
		| dists matches |
		dists := Array new: arity.
		matches := true.
		1 to: arity do: [ :i |
			matches ifTrue: [
				| d |
				d := self classDistanceFrom: (runtimeClasses at: i) to: (sig at: i).
				d
					ifNil: [ matches := false ]
					ifNotNil: [ dists at: i put: d ] ] ].
		matches ifTrue: [
			(bestDist isNil or: [ self isDistanceVector: dists betterThan: bestDist ]) ifTrue: [
				bestDist := dists.
				bestHandler := blk ] ] ].
	^ bestHandler
]

{ #category : 'private' }
LLVMGenericFunction >> isDistanceVector: a betterThan: b [

	1 to: a size do: [ :i |
		(a at: i) < (b at: i) ifTrue: [ ^ true ].
		(a at: i) > (b at: i) ifTrue: [ ^ false ] ].
	^ false
]

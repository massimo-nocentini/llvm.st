"
I emit guarded speculative monomorphic PIC inlining (`MONO_QUICK` quick primitives `256..519`, hardware-intrinsic fast paths for `abs`/`bitCount`/`highBit`/`highBitOfPositiveReceiver`/`lowBit`/`min:`/`max:`, and strictly pure side-effect-free `MONO_PURE` leaf callees) for live `LLVMOrcEngine` compilation inside `LLVMAOTSliceLowering`.

Every speculative site guards on BOTH:
1. `*vm->aotEpochPtr == speculativeEpoch` (TBAA `vm_hot_state`, `!prof 2000:1`), and
2. `ctag == picSite rcvrClassIdx` (`!prof 2000:1`).

Any guard miss, arithmetic overflow, `SmallInteger minVal abs`, negative `bitCount`/`highBit`, non-SmallInteger/non-SmallFloat64 operand, or unexpected condition branches directly to the caller's exact standard `fallbackBlk` (`emitSendWithSelector:...`), preserving zero side effects and 100% exact fallback semantics (including LargeInteger promotion, exceptions, and polymorphic dispatch).
"
Class {
	#name : 'LLVMAOTSpeculativeInliner',
	#superclass : 'LLVMAOTEmitterBase',
	#instVars : [
		'standaloneBuilder',
		'standaloneFunction',
		'standaloneModule',
		'standaloneVmNil',
		'standaloneVmTrue',
		'standaloneVmFalse'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> behaviorForClassIndex: rcvrCi [

	(Smalltalk globals includesKey: #LLVMGenericDispatch) ifTrue: [
		([ (Smalltalk globals at: #LLVMGenericDispatch) behaviorForClassIndex: rcvrCi ]
			 on: Error
			 do: [ nil ]) ifNotNil: [ :b | ^ b ] ].
	ProtoObject withAllSubclassesDo: [ :cls |
		([ cls basicIdentityHash ] on: Error do: [ 0 ]) = rcvrCi ifTrue: [ ^ cls ].
		([ cls classSide basicIdentityHash ] on: Error do: [ 0 ]) = rcvrCi ifTrue: [
			^ cls classSide ] ].
	^ nil
]

{ #category : 'standalone leaf lowering' }
LLVMAOTSpeculativeInliner class >> emitStandaloneLeafBodyFor: calleeMethod onBuilder: aBuilder function: aFunction module: aModule rcvr: rcvrVal args: argValuesArray vmNil: nilVal vmTrue: trueVal vmFalse: falseVal prefix: prefixString doneBlock: doneBlk fallbackBlock: fallbackBlk [
	"Emit the pure SistaV1 leaf body of calleeMethod directly into aFunction (used by LLVMGenericDecisionTreeCompiler for zero-frame ORC return=1 direct execution) and return the entryAlloca return-value slot."

	| emitter |
	emitter := self new
		           initializeStandaloneBuilder: aBuilder
		           function: aFunction
		           module: aModule
		           vmNil: nilVal
		           vmTrue: trueVal
		           vmFalse: falseVal;
		           yourself.
	^ emitter
		  emitStandaloneCallee: calleeMethod
		  rcvr: rcvrVal
		  args: argValuesArray
		  prefix: prefixString
		  doneBlock: doneBlk
		  fallbackBlock: fallbackBlk
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> extractBytecodesFrom: aCompiledMethod [

	| start end bcLen bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bcLen := end - start + 1.
	(bcLen < 1 or: [ bcLen > 1024 ]) ifTrue: [ ^ nil ].
	bytes := ByteArray new: bcLen.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isAllowedInlineLiteral: anObject [
	"Only immediate values (SmallInteger, Character, SmallFloat64) and VM singletons (nil, true, false) are permitted in inlined callees — zero raw GC heap pointers and zero caller/callee %method confusion."

	^ anObject isNil
		  or: [ anObject == true
		  or: [ anObject == false
		  or: [ LLVMAOTRuntimeABI isImmediateObject: anObject ] ] ]
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isEligibleForSpeculativeLeafInline: calleeMethod nargs: expectedNargs rcvrClassIdx: rcvrClassIdx [
	"Strict side-effect-free, acyclic, immediate-literal-only leaf eligibility check for MONO_PURE speculative inlining."

	| bytes dec hasReturn |
	(calleeMethod notNil and: [ calleeMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	((calleeMethod respondsTo: #isCompiledBlock) and: [ calleeMethod isCompiledBlock ])
		ifTrue: [ ^ false ].
	calleeMethod signFlag ifFalse: [ ^ false ].
	calleeMethod primitive = 0 ifFalse: [ ^ false ].
	calleeMethod numArgs = expectedNargs ifFalse: [ ^ false ].
	calleeMethod numTemps <= 8 ifFalse: [ ^ false ].
	(calleeMethod basicSize - calleeMethod endPC) = 5 ifFalse: [ ^ false ].
	(rcvrClassIdx isInteger and: [ rcvrClassIdx > 0 ]) ifFalse: [ ^ false ].

	bytes := self extractBytecodesFrom: calleeMethod.
	(bytes isNil or: [ bytes size > 48 ]) ifTrue: [ ^ false ].

	dec := [ LLVMSistaDecoder decodeBytecodes: bytes ]
		       on: Error
		       do: [ :ignore | ^ false ].
	(dec reachableInstructions isEmpty or: [ dec maxStackDepth > 32 ]) ifTrue: [ ^ false ].

	hasReturn := false.
	dec reachableInstructions do: [ :ins |
		| op |
		op := ins opcode.
		(self isSupportedPureLeafOpcode: op) ifFalse: [ ^ false ].
		(ins hasExtA and: [ (op = 226 or: [ op = 228 or: [ op = 233 ] ]) not ]) ifTrue: [
			^ false ].
		(ins hasExtB and: [
			 (op = 232 or: [ op = 237 or: [ op = 238 or: [ op = 239 ] ] ]) not ]) ifTrue: [
			^ false ].

		"Reject receiver ivar loads on Context (married slots) or immediates."
		((op between: 0 and: 15) or: [ op = 226 ]) ifTrue: [
			(rcvrClassIdx = LLVMAOTFrameModel spurClassContextIndex or: [ rcvrClassIdx <= 7 ])
				ifTrue: [ ^ false ] ].

		"Reject any non-immediate pointer literal in callee."
		((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
			| litIdx lit |
			litIdx := ins literalIndex.
			(litIdx < 0 or: [ litIdx + 1 > calleeMethod numLiterals ]) ifTrue: [ ^ false ].
			lit := calleeMethod literalAt: litIdx + 1.
			(self isAllowedInlineLiteral: lit) ifFalse: [ ^ false ] ].

		"Validate temp indices."
		((op between: 64 and: 75) or: [
			 op = 229 or: [ (op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ] ] ])
			ifTrue: [
				| ti |
				ti := ins tempIndex.
				(ti < 0 or: [ ti >= calleeMethod numTemps ]) ifTrue: [ ^ false ] ].

		"Strictly forward acyclic jumps only."
		ins isJump ifTrue: [
			(ins isBackwardJump or: [
				 ins jumpTarget isNil or: [
					 ins jumpTarget <= ins pc or: [ (dec depthAt includesKey: ins jumpTarget) not ] ] ])
				ifTrue: [ ^ false ] ].

		(op between: 88 and: 92) ifTrue: [ hasReturn := true ] ].

	^ hasReturn
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> canonicalHighBitsTable [
	"Exact 256-byte lookup table from stock Pharo SmallInteger>>#highBitOfPositiveReceiver."

	^ (1 to: 8)
		  inject: #[ 0 ]
		  into: [ :acc :rank | acc , (acc collect: [ :ignored | rank ]) ]
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> canonicalLiteral: actual matches: expected [
	"Strict type-and-bit-exact literal comparison avoiding Smalltalk polymorphic `=` (e.g. `0 = 0.0`, `+0.0 = -0.0`, `#foo = 'foo'`)."

	expected == #posZeroSmallFloat64 ifTrue: [
		^ (LLVMAOTRuntimeABI isSmallFloat64Object: actual)
			  and: [ (LLVMAOTRuntimeABI immediateOopFor: actual) = 4 ] ].
	expected isSymbol ifTrue: [ ^ actual == expected ].
	(expected isKindOf: SmallInteger) ifTrue: [
		^ (actual isKindOf: SmallInteger) and: [ actual = expected ] ].
	expected class == ByteArray ifTrue: [
		^ actual class == ByteArray and: [ actual = expected ] ].
	expected isString ifTrue: [
		^ actual isString and: [ actual isSymbol not and: [ actual = expected ] ] ].
	^ actual class == expected class and: [ actual = expected ]
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> canonicalLowBitsTable [
	"Exact 255-byte lookup table from stock Pharo SmallInteger>>#lowBit."

	^ ((1 to: 8)
		   inject: #[ 1 ]
		   into: [ :acc :ignored |
			   | bumped |
			   bumped := acc copy.
			   bumped at: 1 put: acc first + 1.
			   bumped , acc ]) allButFirst
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> hasCanonicalByteArrayAtPrimitive [

	| m |
	m := ByteArray lookupSelector: #at:.
	^ m notNil and: [ m primitive = 60 ]
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> hasIntrinsicPragma: expectedSymbol on: aCompiledMethod [
	"LLVMAOTPragmaPlugin decides which intrinsic pragmas are valid, so that ORC and the compile-time checker agree."

	(aCompiledMethod notNil and: [ aCompiledMethod respondsTo: #pragmas ]) ifFalse: [ ^ false ].
	^ (LLVMAOTPragmaPlugin intrinsicsForMethod: aCompiledMethod) identityIncludes: expectedSymbol
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalFloatAbs: aCompiledMethod [
	"Verify stock Pharo Float>>#abs (`^ self <= 0.0 ifTrue: [ 0.0 - self ] ifFalse: [ self ]`)."

	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 0
		  numTemps: 0
		  instructions: #(
			  ( #op 76 )
			  ( #pushLit #posZeroSmallFloat64 )
			  ( #op 100 )
			  ( #jumpFalse 9 )
			  ( #pushLit #posZeroSmallFloat64 )
			  ( #op 76 )
			  ( #op 97 )
			  ( #jump 10 )
			  ( #op 76 )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalMagnitudeMax: aCompiledMethod [
	"Verify stock Pharo Magnitude>>#max: (`^ self > aMagnitude ifTrue: [ self ] ifFalse: [ aMagnitude ]`)."

	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 1
		  numTemps: 1
		  instructions: #(
			  ( #op 76 )
			  ( #pushTemp 0 )
			  ( #op 99 )
			  ( #jumpFalse 7 )
			  ( #op 76 )
			  ( #jump 8 )
			  ( #pushTemp 0 )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalMagnitudeMin: aCompiledMethod [
	"Verify stock Pharo Magnitude>>#min: (`^ self < aMagnitude ifTrue: [ self ] ifFalse: [ aMagnitude ]`)."

	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 1
		  numTemps: 1
		  instructions: #(
			  ( #op 76 )
			  ( #pushTemp 0 )
			  ( #op 98 )
			  ( #jumpFalse 7 )
			  ( #op 76 )
			  ( #jump 8 )
			  ( #pushTemp 0 )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalProtoObjectIdentityHash: aCompiledMethod [
	"Verify stock Pharo ProtoObject>>#identityHash (`^ self basicIdentityHash bitShift: 8`) AND canonical primitive 75 on ProtoObject>>#basicIdentityHash."

	| basicMethod |
	basicMethod := ProtoObject lookupSelector: #basicIdentityHash.
	(basicMethod notNil and: [ basicMethod primitive = 75 ]) ifFalse: [ ^ false ].
	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 0
		  numTemps: 0
		  instructions: #(
			  ( #op 76 )
			  ( #send 0 #basicIdentityHash )
			  ( #pushLit 8 )
			  ( #op 108 )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalSmallIntegerHash: aCompiledMethod [
	"Verify stock Pharo SmallInteger>>#hash / #identityHash (`^ self hashMultiply`) AND canonical primitive 159 on SmallInteger>>#hashMultiply."

	| hmMethod |
	hmMethod := SmallInteger lookupSelector: #hashMultiply.
	(hmMethod notNil and: [ hmMethod primitive = 159 ]) ifFalse: [ ^ false ].
	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 0
		  numTemps: 0
		  instructions: #(
			  ( #op 76 )
			  ( #send 0 #hashMultiply )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalStringEquals: aCompiledMethod [
	"Verify stock Pharo String>>#=, stock String>>#compare:with:, AND primitive 158 on ByteString>>#compareWith:."

	| cmpMethod cmp2Method strCmp2 bstrCls |
	bstrCls := Smalltalk globals at: #ByteString ifAbsent: [ ^ false ].
	cmpMethod := bstrCls lookupSelector: #compareWith:.
	(cmpMethod notNil and: [ cmpMethod primitive = 158 ]) ifFalse: [ ^ false ].
	strCmp2 := String compiledMethodAt: #compare:with: ifAbsent: [ nil ].
	cmp2Method := bstrCls lookupSelector: #compare:with:.
	(strCmp2 notNil and: [
		 cmp2Method == strCmp2 and: [ strCmp2 hasLiteral: #compareWith: ] ])
		ifFalse: [ ^ false ].
	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 1
		  numTemps: 1
		  instructions: #(
			  ( #pushTemp 0 )
			  ( #send 0 #isString )
			  ( #jumpFalse 10 )
			  ( #op 76 )
			  ( #op 114 )
			  ( #pushTemp 0 )
			  ( #op 114 )
			  ( #op 102 )
			  ( #jump 11 )
			  ( #op 78 )
			  ( #jumpFalse 14 )
			  ( #op 79 )
			  ( #jump 15 )
			  ( #op 90 )
			  ( #op 216 )
			  ( #op 76 )
			  ( #op 76 )
			  ( #pushTemp 0 )
			  ( #send 2 #compare:with: )
			  ( #op 80 )
			  ( #op 102 )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalSymbolEquals: aCompiledMethod [
	"Verify stock Pharo Symbol>>#= (`self == aSymbol ifTrue: [^ true]. self class == aSymbol class ifTrue: [^ false]. ^ super = aSymbol`)."

	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 1
		  numTemps: 1
		  instructions: #(
			  ( #op 76 )
			  ( #pushTemp 0 )
			  ( #op 118 )
			  ( #jumpFalse 6 )
			  ( #op 89 )
			  ( #op 79 )
			  ( #op 216 )
			  ( #op 76 )
			  ( #send 0 #class )
			  ( #pushTemp 0 )
			  ( #send 0 #class )
			  ( #op 118 )
			  ( #jumpFalse 15 )
			  ( #op 90 )
			  ( #op 79 )
			  ( #op 216 )
			  ( #op 76 )
			  ( #pushTemp 0 )
			  ( #op 235 )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalNumberAbs: aCompiledMethod [
	"Verify stock Pharo Number>>#abs (`^ self < 0 ifTrue: [ self negated ] ifFalse: [ self ]`) AND canonical `SmallInteger lookupSelector: #negated`."

	| negMethod |
	(self
		 method: aCompiledMethod
		 matchesCanonicalNumArgs: 0
		 numTemps: 0
		 instructions: #(
			 ( #op 76 )
			 ( #op 80 )
			 ( #op 98 )
			 ( #jumpFalse 8 )
			 ( #op 76 )
			 ( #send 0 #negated )
			 ( #jump 9 )
			 ( #op 76 )
			 ( #op 92 ) )) ifFalse: [ ^ false ].
	negMethod := SmallInteger lookupSelector: #negated.
	^ self isCanonicalNumberNegated: negMethod
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalNumberNegated: aCompiledMethod [
	"Verify stock Pharo Number>>#negated (`^ 0 - self`)."

	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 0
		  numTemps: 0
		  instructions: #(
			  ( #op 80 )
			  ( #op 76 )
			  ( #op 97 )
			  ( #op 92 ) )
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalSmallIntegerHighBit: aCompiledMethod [
	"Verify stock Pharo SmallInteger>>#highBit AND canonical `SmallInteger lookupSelector: #highBitOfPositiveReceiver`."

	| posMethod |
	(self
		 method: aCompiledMethod
		 matchesCanonicalNumArgs: 0
		 numTemps: 0
		 instructions: #(
			 ( #op 76 )
			 ( #op 80 )
			 ( #op 98 )
			 ( #jumpFalse 9 )
			 ( #op 76 )
			 ( #pushLit 'highBit is not defined for negative integers' )
			 ( #send 1 #error: )
			 ( #op 92 )
			 ( #op 79 )
			 ( #op 216 )
			 ( #op 76 )
			 ( #send 0 #highBitOfPositiveReceiver )
			 ( #op 92 ) )) ifFalse: [ ^ false ].
	posMethod := SmallInteger lookupSelector: #highBitOfPositiveReceiver.
	^ posMethod notNil
		  and: [ posMethod methodClass == SmallInteger
		  and: [ self isCanonicalSmallIntegerHighBitOfPositiveReceiver: posMethod ] ]
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalSmallIntegerHighBitOfPositiveReceiver: aCompiledMethod [
	"Verify stock Pharo SmallInteger>>#highBitOfPositiveReceiver bytecode + literal table semantics."

	| expected |
	self hasCanonicalByteArrayAtPrimitive ifFalse: [ ^ false ].
	expected := {
		            #( #op 76 ).
		            #( #popTemp 0 ).
		            #( #op 80 ).
		            #( #popTemp 1 ).
		            #( #pushTemp 0 ).
		            #( #pushLit 65536 ).
		            #( #op 98 ).
		            #( #jumpTrue 18 ).
		            #( #pushTemp 0 ).
		            #( #pushLit -16 ).
		            #( #op 108 ).
		            #( #popTemp 0 ).
		            #( #pushTemp 1 ).
		            #( #pushLit 16 ).
		            #( #op 96 ).
		            #( #popTemp 1 ).
		            #( #jump 5 ).
		            #( #pushTemp 0 ).
		            #( #pushLit 256 ).
		            #( #op 98 ).
		            #( #jumpFalse 24 ).
		            #( #op 79 ).
		            #( #jump 32 ).
		            #( #pushTemp 0 ).
		            #( #pushLit -8 ).
		            #( #op 108 ).
		            #( #popTemp 0 ).
		            #( #pushTemp 1 ).
		            #( #pushLit 8 ).
		            #( #op 96 ).
		            #( #storeTemp 1 ).
		            #( #op 216 ).
		            #( #pushTemp 1 ).
		            { #pushLit. self canonicalHighBitsTable }.
		            #( #pushTemp 0 ).
		            #( #op 81 ).
		            #( #op 96 ).
		            #( #op 112 ).
		            #( #op 96 ).
		            #( #op 92 ) }.
	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 0
		  numTemps: 2
		  instructions: expected
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isCanonicalSmallIntegerLowBit: aCompiledMethod [
	"Verify stock Pharo SmallInteger>>#lowBit bytecode + literal table semantics."

	| expected |
	self hasCanonicalByteArrayAtPrimitive ifFalse: [ ^ false ].
	expected := {
		            #( #op 76 ).
		            #( #popTemp 0 ).
		            #( #pushTemp 0 ).
		            #( #op 80 ).
		            #( #op 102 ).
		            #( #jumpFalse 9 ).
		            #( #op 80 ).
		            #( #op 92 ).
		            #( #op 79 ).
		            #( #op 216 ).
		            #( #op 80 ).
		            #( #popTemp 1 ).
		            #( #pushTemp 0 ).
		            #( #pushLit 255 ).
		            #( #op 110 ).
		            #( #storeTemp 2 ).
		            #( #op 80 ).
		            #( #op 102 ).
		            #( #jumpFalse 29 ).
		            #( #pushTemp 1 ).
		            #( #pushLit 8 ).
		            #( #op 96 ).
		            #( #popTemp 1 ).
		            #( #pushTemp 0 ).
		            #( #pushLit -8 ).
		            #( #op 108 ).
		            #( #popTemp 0 ).
		            #( #jump 13 ).
		            #( #pushTemp 1 ).
		            { #pushLit. self canonicalLowBitsTable }.
		            #( #pushTemp 2 ).
		            #( #op 112 ).
		            #( #op 96 ).
		            #( #op 92 ) }.
	^ self
		  method: aCompiledMethod
		  matchesCanonicalNumArgs: 0
		  numTemps: 3
		  instructions: expected
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> method: aCompiledMethod matchesCanonicalNumArgs: expectedArgs numTemps: expectedTemps instructions: expectedTokens [

	| actual |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	aCompiledMethod numArgs = expectedArgs ifFalse: [ ^ false ].
	aCompiledMethod numTemps = expectedTemps ifFalse: [ ^ false ].
	actual := self normalizedInstructionsForMethod: aCompiledMethod.
	(actual notNil and: [ actual size = expectedTokens size ]) ifFalse: [ ^ false ].
	1 to: actual size do: [ :i |
		| aTok eTok kind |
		aTok := actual at: i.
		eTok := expectedTokens at: i.
		aTok size = eTok size ifFalse: [ ^ false ].
		kind := eTok first.
		aTok first == kind ifFalse: [ ^ false ].
		kind == #pushLit
			ifTrue: [
				(self canonicalLiteral: aTok second matches: eTok second) ifFalse: [ ^ false ] ]
			ifFalse: [
				kind == #send
					ifTrue: [
						(aTok second = eTok second and: [ aTok third == eTok third ]) ifFalse: [ ^ false ] ]
					ifFalse: [
						aTok second = eTok second ifFalse: [ ^ false ] ] ] ].
	^ true
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> normalizedInstructionsForMethod: aCompiledMethod [
	"Decode `aCompiledMethod` into a canonical sequence of instruction tuples with resolved literal values and 1-based instruction-index jump targets, or answer nil if invalid/primitive/unsupported."

	| bytes dec instrs pcToIdx out |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	((aCompiledMethod respondsTo: #isCompiledBlock) and: [ aCompiledMethod isCompiledBlock ])
		ifTrue: [ ^ nil ].
	aCompiledMethod signFlag ifFalse: [ ^ nil ].
	aCompiledMethod primitive = 0 ifFalse: [ ^ nil ].

	bytes := self extractBytecodesFrom: aCompiledMethod.
	bytes ifNil: [ ^ nil ].
	dec := [ LLVMSistaDecoder decodeBytecodes: bytes ]
		       on: Error
		       do: [ :ignore | ^ nil ].
	instrs := dec instructions.
	instrs isEmpty ifTrue: [ ^ nil ].

	pcToIdx := Dictionary new: instrs size.
	instrs withIndexDo: [ :ins :idx | pcToIdx at: ins pc put: idx ].

	out := Array new: instrs size.
	instrs withIndexDo: [ :ins :idx |
		| op token |
		op := ins opcode.
		token := nil.
		((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
			| li |
			ins hasExtB ifTrue: [ ^ nil ].
			li := ins literalIndex.
			(li < 0 or: [ li + 1 > aCompiledMethod numLiterals ]) ifTrue: [ ^ nil ].
			token := { #pushLit. (aCompiledMethod literalAt: li + 1) } ].
		(token isNil and: [ (op between: 128 and: 175) or: [ op = 234 ] ]) ifTrue: [
			| li |
			li := ins sendLiteralIndex.
			(li < 0 or: [ li + 1 > aCompiledMethod numLiterals ]) ifTrue: [ ^ nil ].
			token := { #send. ins sendNumArgs. (aCompiledMethod literalAt: li + 1) } ].
		(token isNil and: [ (op between: 64 and: 75) or: [ op = 229 ] ]) ifTrue: [
			(ins hasExtA or: [ ins hasExtB ]) ifTrue: [ ^ nil ].
			token := { #pushTemp. ins tempIndex } ].
		(token isNil and: [ (op between: 208 and: 215) or: [ op = 242 ] ]) ifTrue: [
			(ins hasExtA or: [ ins hasExtB ]) ifTrue: [ ^ nil ].
			token := { #popTemp. ins tempIndex } ].
		(token isNil and: [ op = 245 ]) ifTrue: [
			(ins hasExtA or: [ ins hasExtB ]) ifTrue: [ ^ nil ].
			token := { #storeTemp. ins tempIndex } ].
		(token isNil and: [ (op between: 176 and: 183) or: [ op = 237 ] ]) ifTrue: [
			| targetIdx |
			targetIdx := pcToIdx at: ins jumpTarget ifAbsent: [ ^ nil ].
			token := { #jump. targetIdx } ].
		(token isNil and: [ (op between: 184 and: 191) or: [ op = 238 ] ]) ifTrue: [
			| targetIdx |
			targetIdx := pcToIdx at: ins jumpTarget ifAbsent: [ ^ nil ].
			token := { #jumpTrue. targetIdx } ].
		(token isNil and: [ (op between: 192 and: 199) or: [ op = 239 ] ]) ifTrue: [
			| targetIdx |
			targetIdx := pcToIdx at: ins jumpTarget ifAbsent: [ ^ nil ].
			token := { #jumpFalse. targetIdx } ].
		(token isNil and: [ op = 232 ]) ifTrue: [
			| imm |
			ins hasExtA ifTrue: [ ^ nil ].
			imm := ins operand + (ins hasExtB ifTrue: [ ins extB bitShift: 8 ] ifFalse: [ 0 ]).
			token := { #pushLit. imm } ].
		token ifNil: [
			(ins hasExtA or: [ ins hasExtB ]) ifTrue: [ ^ nil ].
			token := { #op. op } ].
		out at: idx put: token ].
	^ out
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> intrinsicKindForSite: picSite nargs: nargs [
	"Identify a verified Pharo hardware-intrinsic fast path for a Stage 1B monomorphic PIC site, or answer nil.
	 Every stock intrinsic verifies BOTH class/lookup identity AND exact canonical SistaV1 bytecode + literal semantics so in-place monkey-patching immediately disables intrinsic replacement.
	 Non-stock SmallInteger>>#bitCount requires explicit `<llvmIntrinsic: #ctpop>` opt-in."

	| callee rcvrCi sel cls sfCls |
	picSite ifNil: [ ^ nil ].
	picSite nargs = nargs ifFalse: [ ^ nil ].
	rcvrCi := picSite rcvrClassIdx.

	"Monomorphic C-primitive intrinsics (prim 75 basicIdentityHash, prim 159 hashMultiply)"
	picSite isMonomorphicPrimitive ifTrue: [
		nargs = 0 ifFalse: [ ^ nil ].
		(rcvrCi = LLVMAOTFrameModel spurSmiTag and: [
			 picSite calleePrimIdx = 159 and: [
				 | hm |
				 hm := SmallInteger lookupSelector: #hashMultiply.
				 hm notNil and: [ hm primitive = 159 ] ] ])
			ifTrue: [ ^ #smiHashMultiply ].
		(rcvrCi isInteger and: [
			 rcvrCi > 8 and: [
				 rcvrCi ~= LLVMAOTFrameModel spurClassContextIndex and: [
					 picSite calleePrimIdx = 75 and: [
						 | bih |
						 bih := ProtoObject lookupSelector: #basicIdentityHash.
						 bih notNil and: [ bih primitive = 75 ] ] ] ] ])
			ifTrue: [ ^ #heapBasicIdentityHash ].
		^ nil ].

	picSite isMonomorphicPure ifFalse: [ ^ nil ].
	callee := picSite resolvedCalleeMethod.
	(callee notNil and: [ callee isCompiledMethod ]) ifFalse: [ ^ nil ].
	((callee respondsTo: #isCompiledBlock) and: [ callee isCompiledBlock ]) ifTrue: [ ^ nil ].
	callee primitive = 0 ifFalse: [ ^ nil ].
	callee numArgs = nargs ifFalse: [ ^ nil ].
	(picSite calleeLitHash isInteger and: [ picSite calleeLitHash ~= 0 ]) ifFalse: [ ^ nil ].
	(LLVMAOTRuntimeABI literalHashForMethod: callee) = picSite calleeLitHash ifFalse: [ ^ nil ].

	sel := callee selector.
	cls := callee methodClass.
	cls ifNil: [ ^ nil ].

	rcvrCi = LLVMAOTFrameModel spurSmiTag ifTrue: [
		nargs = 0 ifTrue: [
			((sel == #hash or: [ sel == #identityHash ]) and: [
				 cls == SmallInteger and: [
					 (SmallInteger lookupSelector: sel) == callee and: [
						 self isCanonicalSmallIntegerHash: callee ] ] ])
				ifTrue: [ ^ #smiHashMultiply ].
			(sel == #abs and: [
				 cls == Number and: [
					 (SmallInteger lookupSelector: #abs) == callee and: [
						 self isCanonicalNumberAbs: callee ] ] ])
				ifTrue: [ ^ #smiAbs ].
			(sel == #bitCount and: [
				 (cls == SmallInteger or: [ cls == Integer ]) and: [
					 (SmallInteger lookupSelector: #bitCount) == callee and: [
						 self hasIntrinsicPragma: #ctpop on: callee ] ] ])
				ifTrue: [ ^ #smiBitCount ].
			(sel == #highBit and: [
				 cls == SmallInteger and: [
					 (SmallInteger lookupSelector: #highBit) == callee and: [
						 self isCanonicalSmallIntegerHighBit: callee ] ] ])
				ifTrue: [ ^ #smiHighBit ].
			(sel == #highBitOfPositiveReceiver and: [
				 cls == SmallInteger and: [
					 (SmallInteger lookupSelector: #highBitOfPositiveReceiver) == callee and: [
						 self isCanonicalSmallIntegerHighBitOfPositiveReceiver: callee ] ] ])
				ifTrue: [ ^ #smiHighBit ].
			(sel == #lowBit and: [
				 cls == SmallInteger and: [
					 (SmallInteger lookupSelector: #lowBit) == callee and: [
						 self isCanonicalSmallIntegerLowBit: callee ] ] ])
				ifTrue: [ ^ #smiLowBit ] ].
		nargs = 1 ifTrue: [
			(sel == #min: and: [
				 cls == Magnitude and: [
					 (SmallInteger lookupSelector: #min:) == callee and: [
						 self isCanonicalMagnitudeMin: callee ] ] ])
				ifTrue: [ ^ #smiMin ].
			(sel == #max: and: [
				 cls == Magnitude and: [
					 (SmallInteger lookupSelector: #max:) == callee and: [
						 self isCanonicalMagnitudeMax: callee ] ] ])
				ifTrue: [ ^ #smiMax ] ].
		^ nil ].

	rcvrCi = LLVMAOTFrameModel spurSmallFloatTag ifTrue: [
		sfCls := Smalltalk globals at: #SmallFloat64 ifAbsent: [ Float ].
		(nargs = 0 and: [
			 sel == #abs and: [
				 cls == Float and: [
					 (sfCls lookupSelector: #abs) == callee and: [
						 self isCanonicalFloatAbs: callee ] ] ] ])
			ifTrue: [ ^ #sfAbs ].
		^ nil ].

	"Heap receiver intrinsics (rcvrCi > 8)"
	(rcvrCi isInteger and: [
		 rcvrCi > 8 and: [
			 rcvrCi ~= LLVMAOTFrameModel spurClassContextIndex ] ]) ifFalse: [ ^ nil ].

	(nargs = 0 and: [
		 sel == #identityHash and: [
			 cls == ProtoObject and: [ self isCanonicalProtoObjectIdentityHash: callee ] ] ])
		ifTrue: [
			| beh |
			beh := self behaviorForClassIndex: rcvrCi.
			(beh notNil and: [
				 (beh lookupSelector: #identityHash) == callee and: [
					 (beh lookupSelector: #basicIdentityHash) == (ProtoObject lookupSelector: #basicIdentityHash) ] ])
				ifTrue: [ ^ #heapIdentityHash ] ].

	(nargs = 1 and: [
		 sel == #= and: [
			 picSite isArg0Monomorphic and: [ picSite arg0ClassIdx = rcvrCi ] ] ])
		ifTrue: [
			| bsymCls bstrCls |
			bsymCls := Smalltalk globals at: #ByteSymbol ifAbsent: [ nil ].
			(bsymCls notNil and: [
				 cls == Symbol and: [
					 rcvrCi = bsymCls basicIdentityHash and: [
						 (bsymCls lookupSelector: #=) == callee and: [
							 self isCanonicalSymbolEquals: callee ] ] ] ])
				ifTrue: [ ^ #byteSymbolEquals ].
			bstrCls := Smalltalk globals at: #ByteString ifAbsent: [ nil ].
			(bstrCls notNil and: [
				 cls == String and: [
					 rcvrCi = bstrCls basicIdentityHash and: [
						 (bstrCls lookupSelector: #=) == callee and: [
							 self isCanonicalStringEquals: callee ] ] ] ])
				ifTrue: [ ^ #byteStringEquals ] ].

	^ nil
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isEligibleForSpeculativeIntrinsicSite: picSite nargs: nargs [

	^ (self intrinsicKindForSite: picSite nargs: nargs) notNil
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isEligibleQuickSite: picSite nargs: nargs [

	(picSite notNil and: [ picSite isMonomorphicQuick ]) ifFalse: [ ^ false ].
	(nargs = 0 and: [ picSite nargs = 0 ]) ifFalse: [ ^ false ].
	(picSite rcvrClassIdx isInteger and: [ picSite rcvrClassIdx > 0 ]) ifFalse: [ ^ false ].
	(picSite calleePrimIdx isInteger and: [ picSite calleePrimIdx between: 256 and: 519 ])
		ifFalse: [ ^ false ].
	(picSite rcvrClassIdx = LLVMAOTFrameModel spurClassContextIndex
		 and: [ picSite calleePrimIdx between: 264 and: 266 ]) ifTrue: [ ^ false ].
	(picSite calleePrimIdx >= 264 and: [ picSite rcvrClassIdx <= 7 ]) ifTrue: [ ^ false ].
	picSite resolvedCalleeMethod ifNotNil: [ :cm |
		(cm isCompiledMethod and: [
			 ((cm respondsTo: #isCompiledBlock) and: [ cm isCompiledBlock ]) not and: [
				 cm numArgs = 0 and: [ cm primitive = picSite calleePrimIdx ] ] ])
			ifFalse: [ ^ false ] ].
	^ true
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> quickCalleeSnapshotForSite: picSite selector: selectorOrNil [

	| beh liveCm |
	picSite ifNil: [ ^ nil ].
	picSite resolvedCalleeMethod ifNotNil: [ :cm |
		^ LLVMAOTSliceLowering snapshotForInlinedCallee: cm ].
	(selectorOrNil isSymbol and: [ picSite isSuperSend not ]) ifFalse: [ ^ nil ].
	beh := self behaviorForClassIndex: picSite rcvrClassIdx.
	beh ifNil: [ ^ nil ].
	liveCm := [ beh lookupSelector: selectorOrNil ] on: Error do: [ nil ].
	(liveCm notNil and: [
		 liveCm isCompiledMethod and: [ liveCm primitive = picSite calleePrimIdx ] ])
		ifFalse: [ ^ nil ].
	^ LLVMAOTSliceLowering snapshotForInlinedCallee: liveCm
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> recordIntrinsicSnapshotsForKind: intrinsicKind site: picSite preSnapshot: preSnapOrNil on: aLowering [

	aLowering ifNil: [ ^ self ].
	aLowering addInlinedCalleeSnapshot: preSnapOrNil.
	(picSite notNil and: [ picSite resolvedCalleeMethod notNil ]) ifTrue: [
		aLowering recordInlinedCallee: picSite resolvedCalleeMethod ].
	intrinsicKind == #smiHashMultiply ifTrue: [
		aLowering recordInlinedCallee: ([ SmallInteger lookupSelector: #hashMultiply ] on: Error do: [ nil ]) ].
	(intrinsicKind == #heapBasicIdentityHash or: [ intrinsicKind == #heapIdentityHash ]) ifTrue: [
		aLowering recordInlinedCallee: ([ ProtoObject lookupSelector: #basicIdentityHash ] on: Error do: [ nil ]) ].
	intrinsicKind == #smiAbs ifTrue: [
		aLowering recordInlinedCallee: ([ SmallInteger lookupSelector: #negated ] on: Error do: [ nil ]) ].
	intrinsicKind == #smiHighBit ifTrue: [
		aLowering recordInlinedCallee: ([ SmallInteger lookupSelector: #highBitOfPositiveReceiver ] on: Error do: [ nil ]).
		aLowering recordInlinedCallee: ([ ByteArray lookupSelector: #at: ] on: Error do: [ nil ]) ].
	intrinsicKind == #smiLowBit ifTrue: [
		aLowering recordInlinedCallee: ([ ByteArray lookupSelector: #at: ] on: Error do: [ nil ]) ].
	intrinsicKind == #byteStringEquals ifTrue: [
		(Smalltalk globals at: #ByteString ifAbsent: [ nil ]) ifNotNil: [ :bstrCls |
			aLowering recordInlinedCallee: ([ bstrCls lookupSelector: #compareWith: ] on: Error do: [ nil ]) ].
		aLowering recordInlinedCallee: ([ String compiledMethodAt: #compare:with: ifAbsent: [ nil ] ] on: Error do: [ nil ]) ]
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isSupportedPureLeafOpcode: op [

	(op between: 0 and: 15) ifTrue: [ ^ true ].
	op = 226 ifTrue: [ ^ true ].
	(op between: 32 and: 63) ifTrue: [ ^ true ].
	op = 228 ifTrue: [ ^ true ].
	(op between: 64 and: 75) ifTrue: [ ^ true ].
	op = 229 ifTrue: [ ^ true ].
	(op between: 76 and: 81) ifTrue: [ ^ true ].
	op = 83 ifTrue: [ ^ true ].
	(op = 232 or: [ op = 233 ]) ifTrue: [ ^ true ].
	(op between: 88 and: 92) ifTrue: [ ^ true ].
	op = 95 ifTrue: [ ^ true ].
	(op between: 96 and: 104) ifTrue: [ ^ true ].
	(#( 106 108 109 110 111 118 120 ) includes: op) ifTrue: [ ^ true ].
	(op between: 176 and: 199) ifTrue: [ ^ true ].
	(op between: 237 and: 239) ifTrue: [ ^ true ].
	(op between: 208 and: 216) ifTrue: [ ^ true ].
	(op = 242 or: [ op = 245 ]) ifTrue: [ ^ true ].
	^ false
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> satisfiesMultiArgGuardsForSite: picSite nargs: nargs [

	^ self
		  satisfiesMultiArgGuardsForSite: picSite
		  nargs: nargs
		  selector: nil
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> satisfiesMultiArgGuardsForSite: picSite nargs: nargs selector: selectorOrNil [
	"Verify multi-argument guard eligibility for a PIC site.
	Generic dispatch sends (`isGenericDispatch`) require `isPredicated not`, `nargs <= 2`, positive `rcvrClassIdx`, monomorphic positive `arg0ClassIdx` (and `arg1ClassIdx` when `nargs = 2`), and live descriptor verification that NO rule in the generic descriptor has a predicate or incompatible methodClass."

	| gdCls |
	picSite ifNil: [ ^ false ].
	picSite isGenericDispatch ifFalse: [ ^ true ].
	picSite isPredicated ifTrue: [ ^ false ].
	((nargs between: 0 and: 2) and: [ picSite nargs = nargs ]) ifFalse: [ ^ false ].
	(picSite rcvrClassIdx isInteger and: [ picSite rcvrClassIdx > 0 ]) ifFalse: [ ^ false ].
	nargs >= 1 ifTrue: [
		(picSite isArg0Monomorphic and: [
			 picSite arg0ClassIdx isInteger and: [ picSite arg0ClassIdx > 0 ] ]) ifFalse: [
			^ false ] ].
	nargs >= 2 ifTrue: [
		(picSite isArg1Monomorphic and: [
			 picSite arg1ClassIdx isInteger and: [ picSite arg1ClassIdx > 0 ] ]) ifFalse: [
			^ false ] ].
	gdCls := Smalltalk globals at: #LLVMGenericDispatch ifAbsent: [ nil ].
	gdCls ifNil: [ ^ false ].
	^ gdCls isSafeForCallerDevirtualizationSite: picSite selector: selectorOrNil
]

{ #category : 'helpers' }
LLVMAOTSpeculativeInliner class >> signedI64ForUnsignedOop: anUnsigned64 [

	| masked |
	masked := anUnsigned64 bitAnd: 16rFFFFFFFFFFFFFFFF.
	^ masked >= 16r8000000000000000
		  ifTrue: [ masked - 16r10000000000000000 ]
		  ifFalse: [ masked ]
]

{ #category : 'accessing' }
LLVMAOTSpeculativeInliner >> builder [

	^ lowering
		  ifNil: [ standaloneBuilder ]
		  ifNotNil: [ lowering builder ]
]

{ #category : 'accessing' }
LLVMAOTSpeculativeInliner >> function [

	^ lowering
		  ifNil: [ standaloneFunction ]
		  ifNotNil: [ lowering function ]
]

{ #category : 'initialization' }
LLVMAOTSpeculativeInliner >> initializeStandaloneBuilder: aBuilder function: aFunction module: aModule vmNil: nilVal vmTrue: trueVal vmFalse: falseVal [

	standaloneBuilder := aBuilder.
	standaloneFunction := aFunction.
	standaloneModule := aModule.
	standaloneVmNil := nilVal.
	standaloneVmTrue := trueVal.
	standaloneVmFalse := falseVal
]

{ #category : 'accessing' }
LLVMAOTSpeculativeInliner >> module [

	^ lowering
		  ifNil: [ standaloneModule ]
		  ifNotNil: [ lowering module ]
]

{ #category : 'accessing' }
LLVMAOTSpeculativeInliner >> vmFalse [

	^ lowering
		  ifNil: [ standaloneVmFalse ]
		  ifNotNil: [ lowering vmFalse ]
]

{ #category : 'accessing' }
LLVMAOTSpeculativeInliner >> vmNil [

	^ lowering
		  ifNil: [ standaloneVmNil ]
		  ifNotNil: [ lowering vmNil ]
]

{ #category : 'accessing' }
LLVMAOTSpeculativeInliner >> vmTrue [

	^ lowering
		  ifNil: [ standaloneVmTrue ]
		  ifNotNil: [ lowering vmTrue ]
]

{ #category : 'public' }
LLVMAOTSpeculativeInliner >> canLowerSpeculativeSendAtPc: aPc nargs: nargs [

	^ self
		  canLowerSpeculativeSendAtPc: aPc
		  selector: nil
		  nargs: nargs
]

{ #category : 'public' }
LLVMAOTSpeculativeInliner >> canLowerSpeculativeSendAtPc: aPc selector: selectorOrNil nargs: nargs [

	| picSite specEpoch callee |
	picSite := self lowering picSiteAtPc: aPc.
	picSite ifNil: [ ^ false ].
	specEpoch := self lowering speculativeEpoch.
	(specEpoch isInteger and: [ specEpoch > 0 ]) ifFalse: [ ^ false ].
	(self class
		 satisfiesMultiArgGuardsForSite: picSite
		 nargs: nargs
		 selector: selectorOrNil) ifFalse: [ ^ false ].
	(self class isEligibleQuickSite: picSite nargs: nargs) ifTrue: [ ^ true ].
	(self class intrinsicKindForSite: picSite nargs: nargs) ifNotNil: [ ^ true ].
	callee := picSite resolvedCalleeMethod.
	^ picSite isMonomorphicPure and: [
		  picSite nargs = nargs and: [
			  (picSite calleeLitHash isInteger and: [ picSite calleeLitHash ~= 0 ]) and: [
				  (self class
					   isEligibleForSpeculativeLeafInline: callee
					   nargs: nargs
					   rcvrClassIdx: picSite rcvrClassIdx) and: [
					  (LLVMAOTRuntimeABI literalHashForMethod: callee) = picSite calleeLitHash ] ] ] ]
]

{ #category : 'public' }
LLVMAOTSpeculativeInliner >> canLowerSpeculativeSendForIns: ins nargs: nargs [

	^ self
		  canLowerSpeculativeSendAtPc: ins pc
		  selector: (self sendSelectorForInstruction: ins)
		  nargs: nargs
]

{ #category : 'private - helpers' }
LLVMAOTSpeculativeInliner >> sendSelectorForInstruction: ins [

	| op callerCm idx |
	ins ifNil: [ ^ nil ].
	op := ins opcode.
	(op between: 96 and: 127) ifTrue: [
		^ [ Smalltalk specialSelectorAt: op - 96 + 1 ]
			  on: Error
			  do: [ nil ] ].
	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		callerCm := self lowering ifNotNil: [ :l | l method ].
		idx := ins sendLiteralIndex + 1.
		(callerCm notNil and: [ idx between: 1 and: callerCm numLiterals ]) ifTrue: [
			^ callerCm literalAt: idx ] ].
	^ nil
]

{ #category : 'public' }
LLVMAOTSpeculativeInliner >> tryLowerSpeculativeSend: ins rcvr: rcvr ctag: ctag nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Attempt to emit an epoch+classIndex (and multi-arg classIndex for generic dispatch sends) guarded MONO_QUICK, hardware intrinsic, or MONO_PURE inline fast path at `ins pc`, branching to `fallbackBlk` on guard miss or overflow/type miss. Answers true if emitted."

	| picSite specEpoch sendSel intrinsicKind callee preCalleeSnap |
	picSite := self lowering picSiteAtPc: ins pc.
	picSite ifNil: [ ^ false ].
	specEpoch := self lowering speculativeEpoch.
	(specEpoch isInteger and: [ specEpoch > 0 ]) ifFalse: [ ^ false ].
	sendSel := self sendSelectorForInstruction: ins.
	(self class
		 satisfiesMultiArgGuardsForSite: picSite
		 nargs: nargs
		 selector: sendSel) ifFalse: [ ^ false ].

	(self class isEligibleQuickSite: picSite nargs: nargs) ifTrue: [
		| quickSnap |
		quickSnap := self class quickCalleeSnapshotForSite: picSite selector: sendSel.
		quickSnap ifNotNil: [
			self
				emitSpeculativeMonoQuick: picSite
				rcvr: rcvr
				ctag: ctag
				inDepth: inDepth
				fastNextBlock: fastNextBlk
				fallbackBlock: fallbackBlk.
			self lowering addInlinedCalleeSnapshot: quickSnap.
			self lowering markUsedSpeculation.
			^ true ] ].

	preCalleeSnap := (picSite isMonomorphicPure and: [ picSite resolvedCalleeMethod notNil ])
		                 ifTrue: [
			                 LLVMAOTSliceLowering snapshotForInlinedCallee: picSite resolvedCalleeMethod ]
		                 ifFalse: [ nil ].

	intrinsicKind := self class intrinsicKindForSite: picSite nargs: nargs.
	intrinsicKind ifNotNil: [
		self
			emitSpeculativeIntrinsic: intrinsicKind
			site: picSite
			rcvr: rcvr
			ctag: ctag
			nargs: nargs
			inDepth: inDepth
			fastNextBlock: fastNextBlk
			fallbackBlock: fallbackBlk.
		self class
			recordIntrinsicSnapshotsForKind: intrinsicKind
			site: picSite
			preSnapshot: preCalleeSnap
			on: self lowering.
		self lowering markUsedSpeculation.
		^ true ].

	callee := picSite resolvedCalleeMethod.
	(picSite isMonomorphicPure and: [
		 picSite nargs = nargs and: [
			 (picSite calleeLitHash isInteger and: [ picSite calleeLitHash ~= 0 ]) and: [
				 (self class
					  isEligibleForSpeculativeLeafInline: callee
					  nargs: nargs
					  rcvrClassIdx: picSite rcvrClassIdx) and: [
					 (LLVMAOTRuntimeABI literalHashForMethod: callee) = picSite calleeLitHash ] ] ] ])
		ifTrue: [
			self
				emitSpeculativeMonoPure: picSite
				rcvr: rcvr
				ctag: ctag
				nargs: nargs
				inDepth: inDepth
				fastNextBlock: fastNextBlk
				fallbackBlock: fallbackBlk.
			self lowering addInlinedCalleeSnapshot: preCalleeSnap.
			self lowering markUsedSpeculation.
			^ true ].

	^ false
]

{ #category : 'private - guards' }
LLVMAOTSpeculativeInliner >> emitArgClassGuardForOop: oopVal expectedClassIdx: expectedCi labelPrefix: pfx fastBlock: fastBlk fallbackBlock: fallbackBlk [
	"Emit an LICM-hoistable Spur64 classIndex guard on `oopVal` (!prof 2000:1, !tbaa !spur_header for heap classes)."

	| b isSmi isImm isPtr ptrBlk ptr hdr32 ci ciOk |
	b := self builder.
	expectedCi = LLVMAOTFrameModel spurSmiTag ifTrue: [
		isSmi := b
			         icmp: #ne
			         lhs: (b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag))
			         rhs: (LLVMValue i64: 0).
		^ b condBrLikely: isSmi trueBlock: fastBlk falseBlock: fallbackBlk ].
	expectedCi <= LLVMAOTFrameModel spurTagMask ifTrue: [
		isImm := b
			         icmp: #eq
			         lhs: (b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
			         rhs: (LLVMValue i64: expectedCi).
		^ b condBrLikely: isImm trueBlock: fastBlk falseBlock: fallbackBlk ].

	isPtr := b
		         icmp: #eq
		         lhs: (b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
		         rhs: (LLVMValue i64: 0).
	ptrBlk := self function appendBlock: pfx , '_ptr'.
	b condBrLikely: isPtr trueBlock: ptrBlk falseBlock: fallbackBlk.

	b positionAtEnd: ptrBlk.
	ptr := b intToPtr: oopVal type: LLVMType ptr.
	b assumeSpurObjectPtr: ptr.
	hdr32 := b load: LLVMType i32 from: ptr align: 8 tbaa: self module tbaaSpurHeaderId.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ciOk := b icmp: #eq lhs: ci rhs: (LLVMValue i32: expectedCi).
	b condBrLikely: ciOk trueBlock: fastBlk falseBlock: fallbackBlk
]

{ #category : 'private - guards' }
LLVMAOTSpeculativeInliner >> emitEpochAndGuardsForSite: picSite ctag: ctag nargs: nargs inDepth: inDepth fastBlock: fastBlk fallbackBlock: fallbackBlk [
	"Emit epoch + receiver classIndex guard, plus multi-argument (arg0, [arg1]) classIndex guards strictly for `picSite isGenericDispatch` sites."

	| needArg0 needArg1 surviving afterRcvrBlk afterArg0Blk arg0Val arg1Val |
	needArg0 := nargs >= 1 and: [ picSite isGenericDispatch ].
	needArg1 := nargs >= 2 and: [ picSite isGenericDispatch ].

	needArg0 ifFalse: [
		^ self
			  emitEpochAndClassGuardForSite: picSite
			  ctag: ctag
			  fastBlock: fastBlk
			  fallbackBlock: fallbackBlk ].

	surviving := inDepth - nargs - 1.
	afterRcvrBlk := self function appendBlock: 'spec_arg0'.
	afterArg0Blk := needArg1
		                ifTrue: [ self function appendBlock: 'spec_arg1' ]
		                ifFalse: [ fastBlk ].

	self
		emitEpochAndClassGuardForSite: picSite
		ctag: ctag
		fastBlock: afterRcvrBlk
		fallbackBlock: fallbackBlk.

	self builder positionAtEnd: afterRcvrBlk.
	arg0Val := self loadStackAt: surviving + 2.
	self
		emitArgClassGuardForOop: arg0Val
		expectedClassIdx: picSite arg0ClassIdx
		labelPrefix: 'spec_a0'
		fastBlock: afterArg0Blk
		fallbackBlock: fallbackBlk.

	needArg1 ifTrue: [
		self builder positionAtEnd: afterArg0Blk.
		arg1Val := self loadStackAt: surviving + 3.
		self
			emitArgClassGuardForOop: arg1Val
			expectedClassIdx: picSite arg1ClassIdx
			labelPrefix: 'spec_a1'
			fastBlock: fastBlk
			fallbackBlock: fallbackBlk ]
]

{ #category : 'private - guards' }
LLVMAOTSpeculativeInliner >> emitEpochAndClassGuardForSite: picSite ctag: ctag fastBlock: fastBlk fallbackBlock: fallbackBlk [
	"Emit *vm->aotEpochPtr == speculativeEpoch && ctag == picSite rcvrClassIdx (!prof 2000:1).
	 `vm->aotEpochPtr` is loaded with `!invariant.load` via `LLVMAOTRuntimeABI >> emitLoadAotEpochPtrOn:vm:layout:`, while dereferencing `*aotEpochPtr` remains a normal non-invariant load.
	 For native live ORC speculative units (`targetLayout isWasm not` and `speculativeEpoch notNil`), emit a combined explicit widenable guard via `LLVMIRBuilder >> widenableGuard:fastBlock:deoptBlock:` so LLVM's guard/predication/widenable-lowering pipeline can process it cleanly while offline Pass 3 AOT and WebAssembly never emit `@llvm.experimental.widenable.condition`."

	| b tbaaVm epPtr curEp epOk ciOk useWidenable bothOk ciChkBlk |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	epPtr := LLVMAOTRuntimeABI
		         emitLoadAotEpochPtrOn: b
		         vm: self vmArg
		         layout: self targetLayout.
	curEp := b load: LLVMType i64 from: epPtr align: 8 tbaa: tbaaVm.
	epOk := b icmp: #eq lhs: curEp rhs: (LLVMValue i64: self lowering speculativeEpoch).
	useWidenable := self targetLayout isWasm not and: [ self lowering speculativeEpoch notNil ].
	useWidenable ifTrue: [
		ciOk := b icmp: #eq lhs: ctag rhs: (LLVMValue i32: picSite rcvrClassIdx).
		bothOk := b newRegisterPrefixed: 'spec_ok' type: LLVMType i1.
		b currentBlock addInstruction:
			bothOk irOperand , ' = select ' , epOk typedOperand , ', '
			, ciOk typedOperand , ', ' , (LLVMValue i1: 0) typedOperand.
		^ b widenableGuard: bothOk fastBlock: fastBlk deoptBlock: fallbackBlk ].

	ciChkBlk := self function appendBlock: 'spec_ci'.
	b condBrLikely: epOk trueBlock: ciChkBlk falseBlock: fallbackBlk.

	b positionAtEnd: ciChkBlk.
	ciOk := b icmp: #eq lhs: ctag rhs: (LLVMValue i32: picSite rcvrClassIdx).
	b condBrLikely: ciOk trueBlock: fastBlk falseBlock: fallbackBlk
]

{ #category : 'private - mono quick' }
LLVMAOTSpeculativeInliner >> emitSpeculativeMonoQuick: picSite rcvr: rcvr ctag: ctag inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [

	| b fastBlk primIdx surviving res |
	b := self builder.
	surviving := inDepth - 1.
	fastBlk := self function appendBlock: 'spec_qk'.
	self
		emitEpochAndGuardsForSite: picSite
		ctag: ctag
		nargs: 0
		inDepth: inDepth
		fastBlock: fastBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: fastBlk.
	primIdx := picSite calleePrimIdx.
	res := self emitQuickPrimResultFor: primIdx rcvr: rcvr.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - mono quick' }
LLVMAOTSpeculativeInliner >> emitQuickPrimResultFor: primIdx rcvr: rcvr [

	| b ivarIdx rPtr ivarPtr |
	primIdx = 256 ifTrue: [ ^ rcvr ].
	primIdx = 257 ifTrue: [ ^ self vmTrue ].
	primIdx = 258 ifTrue: [ ^ self vmFalse ].
	primIdx = 259 ifTrue: [ ^ self vmNil ].
	primIdx = 260 ifTrue: [ ^ LLVMValue i64: -7 ].
	primIdx = 261 ifTrue: [ ^ LLVMValue i64: 1 ].
	primIdx = 262 ifTrue: [ ^ LLVMValue i64: 9 ].
	primIdx = 263 ifTrue: [ ^ LLVMValue i64: 17 ].
	b := self builder.
	ivarIdx := primIdx - 264.
	rPtr := b intToPtr: rcvr type: LLVMType ptr.
	ivarPtr := b gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ivarIdx).
	^ b load: LLVMType i64 from: ivarPtr align: 8 tbaa: self module tbaaSpurPayloadId
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitSpeculativeIntrinsic: intrinsicKind site: picSite rcvr: rcvr ctag: ctag nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [

	| b surviving fastBlk |
	b := self builder.
	surviving := inDepth - nargs - 1.
	fastBlk := self function appendBlock: 'spec_intr'.
	self
		emitEpochAndGuardsForSite: picSite
		ctag: ctag
		nargs: nargs
		inDepth: inDepth
		fastBlock: fastBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: fastBlk.
	intrinsicKind == #smiAbs ifTrue: [
		^ self
			  emitIntrinsicSmiAbs: rcvr
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	intrinsicKind == #sfAbs ifTrue: [
		^ self
			  emitIntrinsicSfAbs: rcvr
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	intrinsicKind == #smiBitCount ifTrue: [
		^ self
			  emitIntrinsicSmiBitCount: rcvr
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	intrinsicKind == #smiHighBit ifTrue: [
		^ self
			  emitIntrinsicSmiHighBit: rcvr
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	intrinsicKind == #smiLowBit ifTrue: [
		^ self
			  emitIntrinsicSmiLowBit: rcvr
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	(intrinsicKind == #smiMin or: [ intrinsicKind == #smiMax ]) ifTrue: [
		^ self
			  emitIntrinsicSmiMinMax: rcvr
			  isMin: intrinsicKind == #smiMin
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	intrinsicKind == #smiHashMultiply ifTrue: [
		^ self
			  emitIntrinsicSmiHashMultiply: rcvr
			  surviving: surviving
			  fastNextBlock: fastNextBlk ].
	(intrinsicKind == #heapIdentityHash or: [ intrinsicKind == #heapBasicIdentityHash ])
		ifTrue: [
			^ self
				  emitIntrinsicHeapIdentityHash: rcvr
				  scaledBy256: intrinsicKind == #heapIdentityHash
				  surviving: surviving
				  fastNextBlock: fastNextBlk
				  fallbackBlock: fallbackBlk ].
	intrinsicKind == #byteSymbolEquals ifTrue: [
		^ self
			  emitIntrinsicByteSymbolEquals: rcvr
			  site: picSite
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	intrinsicKind == #byteStringEquals ifTrue: [
		^ self
			  emitIntrinsicByteStringEquals: rcvr
			  site: picSite
			  surviving: surviving
			  fastNextBlock: fastNextBlk
			  fallbackBlock: fallbackBlk ].
	self error: 'Unsupported speculative intrinsic kind: ' , intrinsicKind printString
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicByteStringEquals: rcvr site: picSite surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit V4 multi-arg guarded ByteString>>#= via pointer identity shortcut + Spur64 byte-length precheck + Stage 3 @llvmir_simd_bytes_equal."

	| b arg0 bodyBlk samePtr idBlk cmpLenBlk rPtr aPtr rHdr aHdr rLen aLen lenEq mismatchBlk simdBlk cmp eq res |
	b := self builder.
	arg0 := self loadStackAt: surviving + 2.
	bodyBlk := self function appendBlock: 'intr_bseq_ok'.
	self
		emitArgClassGuardForOop: arg0
		expectedClassIdx: picSite arg0ClassIdx
		labelPrefix: 'intr_bseq_a0'
		fastBlock: bodyBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: bodyBlk.
	samePtr := b icmp: #eq lhs: (b stripInvariantGroupOop: rcvr) rhs: (b stripInvariantGroupOop: arg0).
	idBlk := self function appendBlock: 'intr_bseq_id'.
	cmpLenBlk := self function appendBlock: 'intr_bseq_len'.
	b condBr: samePtr then: idBlk else: cmpLenBlk.

	b positionAtEnd: idBlk.
	self store: self vmTrue toStackAt: surviving + 1.
	b br: fastNextBlk.

	b positionAtEnd: cmpLenBlk.
	rPtr := b intToPtr: rcvr type: LLVMType ptr.
	aPtr := b intToPtr: arg0 type: LLVMType ptr.
	b assumeSpurObjectPtr: rPtr.
	b assumeSpurObjectPtr: aPtr.
	rHdr := b load: LLVMType i64 from: rPtr align: 8 tbaa: self module tbaaSpurHeaderId.
	aHdr := b load: LLVMType i64 from: aPtr align: 8 tbaa: self module tbaaSpurHeaderId.
	rLen := self emitSpurByteLengthForPtr: rPtr header64: rHdr prefix: 'bs_r'.
	aLen := self emitSpurByteLengthForPtr: aPtr header64: aHdr prefix: 'bs_a'.
	lenEq := b icmp: #eq lhs: rLen rhs: aLen.
	simdBlk := self function appendBlock: 'intr_bseq_simd'.
	mismatchBlk := self function appendBlock: 'intr_bseq_ne'.
	b condBr: lenEq then: simdBlk else: mismatchBlk.

	b positionAtEnd: mismatchBlk.
	self store: self vmFalse toStackAt: surviving + 1.
	b br: fastNextBlk.

	b positionAtEnd: simdBlk.
	self module
		declareFunction: 'llvmir_simd_bytes_equal'
		returnType: LLVMType i32
		paramTypes: { 'ptr captures(none) readonly'. 'ptr captures(none) readonly'. LLVMType i64 }.
	cmp := b
		       call: 'llvmir_simd_bytes_equal'
		       returnType: LLVMType i32
		       args: {
				       (b gepI8InboundsNuw: rPtr offset: 8).
				       (b gepI8InboundsNuw: aPtr offset: 8).
				       rLen }
		       name: 'bseq'.
	eq := b icmp: #ne lhs: cmp rhs: (LLVMValue i32: 0).
	res := b select: eq then: self vmTrue else: self vmFalse.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicByteSymbolEquals: rcvr site: picSite surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit V4 multi-arg guarded ByteSymbol>>#= as O(1) pointer identity (`self == aSymbol`)."

	| b arg0 bodyBlk eq res |
	b := self builder.
	arg0 := self loadStackAt: surviving + 2.
	bodyBlk := self function appendBlock: 'intr_bsym_ok'.
	self
		emitArgClassGuardForOop: arg0
		expectedClassIdx: picSite arg0ClassIdx
		labelPrefix: 'intr_bsym_a0'
		fastBlock: bodyBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: bodyBlk.
	eq := b
		      icmp: #eq
		      lhs: (b stripInvariantGroupOop: rcvr)
		      rhs: (b stripInvariantGroupOop: arg0).
	res := b select: eq then: self vmTrue else: self vmFalse.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicHeapIdentityHash: rcvr scaledBy256: scaledBool surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit Spur64 22-bit object header identityHash (falling back only on first-time unhashed objects where h22 == 0)."

	| b rPtr hiPtr hdr32Hi h22 hasHash okBlk h64 shift res |
	b := self builder.
	rPtr := b intToPtr: rcvr type: LLVMType ptr.
	hiPtr := b gepI8: rPtr offset: 4.
	hdr32Hi := b load: LLVMType i32 from: hiPtr align: 4 tbaa: self module tbaaSpurHeaderId.
	h22 := b and: hdr32Hi and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	hasHash := b icmp: #ne lhs: h22 rhs: (LLVMValue i32: 0).
	okBlk := self function appendBlock: 'intr_idh_ok'.
	b condBrLikely: hasHash trueBlock: okBlk falseBlock: fallbackBlk.

	b positionAtEnd: okBlk.
	h64 := b zext: h22 to: LLVMType i64.
	shift := scaledBool ifTrue: [ 11 ] ifFalse: [ 3 ].
	res := scaledBool
		       ifTrue: [
			       b
				       orDisjoint: (b shlNuwNsw: h64 by: (LLVMValue i64: shift))
				       and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag) ]
		       ifFalse: [ LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: h64 on: b ].
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicSmiHashMultiply: rcvr surviving: surviving fastNextBlock: fastNextBlk [
	"Emit SmallInteger>>#hash / #identityHash / #hashMultiply (prim 159: `(v * 1664525) & 16r0FFFFFFF`)."

	| b v prod masked res |
	b := self builder.
	v := b ashr: rcvr by: (LLVMValue i64: 3).
	prod := b mul: v and: (LLVMValue i64: 1664525).
	masked := b and: prod and: (LLVMValue i64: 16r0FFFFFFF).
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: masked on: b.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitSpurByteLengthForPtr: objPtr header64: hdr64 prefix: pfx [

	| b entryBlk ovBlk mergeBlk ns0 is255 ovWord nsOv ns |
	b := self builder.
	entryBlk := b currentBlock.
	ns0 := b lshr: hdr64 by: (LLVMValue i64: 56).
	is255 := b icmp: #eq lhs: ns0 rhs: (LLVMValue i64: 255).
	ovBlk := self function appendBlock: pfx , '_ov'.
	mergeBlk := self function appendBlock: pfx , '_mg'.
	b condBrUnlikely: is255 trueBlock: ovBlk falseBlock: mergeBlk.

	b positionAtEnd: ovBlk.
	ovWord := b load: LLVMType i64 from: (b gepI8: objPtr offset: -8) align: 8 tbaa: self module tbaaSpurHeaderId.
	nsOv := b and: ovWord and: (LLVMValue i64: 16r00FFFFFFFFFFFFFF).
	b br: mergeBlk.

	b positionAtEnd: mergeBlk.
	ns := b phi: LLVMType i64 incoming: { (ns0 -> entryBlk). (nsOv -> ovBlk) }.
	^ LLVMAOTRuntimeABI
		  emitSpurCollectionLengthForType: 'ByteString'
		  header64: hdr64
		  numSlots: ns
		  on: b
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicSmiAbs: rcvr surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit SmallInteger>>#abs via @llvm.smax.i64(v, -v), falling back on SmallInteger minVal (-2^60) to preserve LargePositiveInteger promotion."

	| b v isMinVal okBlk negV absV res |
	b := self builder.
	v := b ashr: rcvr by: (LLVMValue i64: 3).
	isMinVal := b icmp: #eq lhs: v rhs: (LLVMValue i64: (-1 bitShift: 60)).
	okBlk := self function appendBlock: 'intr_abs_ok'.
	b condBrUnlikely: isMinVal trueBlock: fallbackBlk falseBlock: okBlk.

	b positionAtEnd: okBlk.
	negV := b sub: (LLVMValue i64: 0) and: v.
	absV := b smax: v and: negV.
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: absV on: b.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicSfAbs: rcvr surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit SmallFloat64>>#abs via @llvm.fabs.f64. Preserves (-0.0) abs = +0.0; SmallFloat64 exponent range is symmetric around 0."

	| b dx ax enc |
	b := self builder.
	dx := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: rcvr.
	ax := b fabsF64: dx.
	enc := LLVMAOTRuntimeABI
		       emitEncodeSmallFloat64On: b
		       function: self function
		       value: ax
		       zeroOkBranchHint: true
		       failBlock: fallbackBlk.
	self store: enc toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicSmiBitCount: rcvr surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit SmallInteger>>#bitCount via @llvm.ctpop.i64 for non-negative SmallIntegers, falling back on negative receivers."

	| b v ge0 okBlk cnt res |
	b := self builder.
	v := b ashr: rcvr by: (LLVMValue i64: 3).
	ge0 := b icmp: #sge lhs: v rhs: (LLVMValue i64: 0).
	okBlk := self function appendBlock: 'intr_bc_ok'.
	b condBrLikely: ge0 trueBlock: okBlk falseBlock: fallbackBlk.

	b positionAtEnd: okBlk.
	cnt := b ctpop64: v.
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: cnt on: b.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicSmiHighBit: rcvr surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit SmallInteger>>#highBit / #highBitOfPositiveReceiver via 64 - @llvm.ctlz.i64(v, false) for non-negative SmallIntegers (0 -> 0), falling back on negative receivers."

	| b v ge0 okBlk lz hb res |
	b := self builder.
	v := b ashr: rcvr by: (LLVMValue i64: 3).
	ge0 := b icmp: #sge lhs: v rhs: (LLVMValue i64: 0).
	okBlk := self function appendBlock: 'intr_hb_ok'.
	b condBrLikely: ge0 trueBlock: okBlk falseBlock: fallbackBlk.

	b positionAtEnd: okBlk.
	lz := b ctlz64: v isZeroPoison: false.
	hb := b sub: (LLVMValue i64: 64) and: lz.
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: hb on: b.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicSmiLowBit: rcvr surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit SmallInteger>>#lowBit via @llvm.cttz.i64(v, true) + 1 for non-zero SmallIntegers (positive and negative, including SmallInteger minVal -> 61) and 0 for 0."

	| b v isZero zeroBlk nzBlk tz lb res |
	b := self builder.
	v := b ashr: rcvr by: (LLVMValue i64: 3).
	isZero := b icmp: #eq lhs: v rhs: (LLVMValue i64: 0).
	zeroBlk := self function appendBlock: 'intr_lb_z'.
	nzBlk := self function appendBlock: 'intr_lb_nz'.
	b condBrUnlikely: isZero trueBlock: zeroBlk falseBlock: nzBlk.

	b positionAtEnd: zeroBlk.
	self store: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag) toStackAt: surviving + 1.
	b br: fastNextBlk.

	b positionAtEnd: nzBlk.
	tz := b cttz64: v isZeroPoison: true.
	lb := b add: tz and: (LLVMValue i64: 1).
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: lb on: b.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - intrinsics' }
LLVMAOTSpeculativeInliner >> emitIntrinsicSmiMinMax: rcvr isMin: isMin surviving: surviving fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Emit SmallInteger Magnitude>>#min:/#max: via @llvm.smin.i64 / @llvm.smax.i64 directly on tagged Spur64 SmallIntegers after guarding arg is also a SmallInteger."

	| b arg argSmi okBlk res |
	b := self builder.
	arg := self loadStackAt: surviving + 2.
	argSmi := b
		          icmp: #ne
		          lhs: (b and: arg and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag))
		          rhs: (LLVMValue i64: 0).
	okBlk := self function appendBlock: 'intr_mm_ok'.
	b condBrLikely: argSmi trueBlock: okBlk falseBlock: fallbackBlk.

	b positionAtEnd: okBlk.
	res := isMin
		       ifTrue: [ b smin: rcvr and: arg ]
		       ifFalse: [ b smax: rcvr and: arg ].
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitSpeculativeMonoPure: picSite rcvr: rcvr ctag: ctag nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [

	| b callee surviving inlineEntryBlk inlineDoneBlk argVals inRetSlot retVal |
	b := self builder.
	callee := picSite resolvedCalleeMethod.
	surviving := inDepth - nargs - 1.

	inlineEntryBlk := self function appendBlock: 'spec_inl'.
	inlineDoneBlk := self function appendBlock: 'spec_inl_dn'.
	self
		emitEpochAndGuardsForSite: picSite
		ctag: ctag
		nargs: nargs
		inDepth: inDepth
		fastBlock: inlineEntryBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: inlineEntryBlk.
	argVals := (0 to: nargs - 1) collect: [ :a | self loadStackAt: surviving + 2 + a ].
	inRetSlot := self
		             emitStandaloneCallee: callee
		             rcvr: rcvr
		             args: argVals
		             prefix: 'inl'
		             doneBlock: inlineDoneBlk
		             fallbackBlock: fallbackBlk.

	b positionAtEnd: inlineDoneBlk.
	retVal := b load: LLVMType i64 from: inRetSlot align: 8.
	self store: retVal toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitStandaloneCallee: callee rcvr: rcvr args: argValuesArray prefix: pfx doneBlock: inlineDoneBlk fallbackBlock: fallbackBlk [

	| b bytes dec nargs inTempSlots inStackSlots inRetSlot calleePcBlocks |
	b := self builder.
	bytes := self class extractBytecodesFrom: callee.
	dec := LLVMSistaDecoder decodeBytecodes: bytes.
	nargs := argValuesArray size.

	inTempSlots := (0 to: callee numTemps - 1) collect: [ :ti |
		               b entryAlloca: LLVMType i64 name: pfx , '.tmp.' , ti asString align: 8 ].
	inStackSlots := (0 to: dec maxStackDepth) collect: [ :si |
		                b entryAlloca: LLVMType i64 name: pfx , '.stk.' , si asString align: 8 ].
	inRetSlot := b entryAlloca: LLVMType i64 name: pfx , '.ret' align: 8.

	0 to: nargs - 1 do: [ :a |
		b store: (argValuesArray at: a + 1) to: (inTempSlots at: a + 1) align: 8 ].
	nargs to: callee numTemps - 1 do: [ :t |
		b store: self vmNil to: (inTempSlots at: t + 1) align: 8 ].

	calleePcBlocks := Dictionary new.
	dec reachableInstructions do: [ :cIns |
		calleePcBlocks
			at: cIns pc
			put: (self function appendBlock: pfx , '_pc_' , cIns pc asString) ].
	b br: (calleePcBlocks at: 0).

	dec reachableInstructions do: [ :cIns |
		| cPc cInDepth cNextBlk |
		cPc := cIns pc.
		cInDepth := dec depthAtPc: cPc.
		cNextBlk := calleePcBlocks at: cIns nextPc ifAbsent: [ nil ].
		b positionAtEnd: (calleePcBlocks at: cPc).
		self
			emitInlinedInstruction: cIns
			callee: callee
			rcvr: rcvr
			inDepth: cInDepth
			tempSlots: inTempSlots
			stackSlots: inStackSlots
			retSlot: inRetSlot
			pcBlocks: calleePcBlocks
			nextBlock: cNextBlk
			doneBlock: inlineDoneBlk
			fallbackBlock: fallbackBlk ].
	^ inRetSlot
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedInstruction: cIns callee: callee rcvr: rcvr inDepth: cInDepth tempSlots: inTempSlots stackSlots: inStackSlots retSlot: inRetSlot pcBlocks: calleePcBlocks nextBlock: cNextBlk doneBlock: inlineDoneBlk fallbackBlock: fallbackBlk [

	| b op |
	b := self builder.
	op := cIns opcode.

	"Push receiver ivar (0..15, 226) — rcvr is guaranteed non-forwarded heap pointer of exact rcvrClassIdx != Context."
	((op between: 0 and: 15) or: [ op = 226 ]) ifTrue: [
		| rPtr ivarPtr val |
		rPtr := b intToPtr: rcvr type: LLVMType ptr.
		ivarPtr := b gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: cIns ivarIndex).
		val := b load: LLVMType i64 from: ivarPtr align: 8 tbaa: self module tbaaSpurPayloadId.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Push immediate/singleton literal (32..63, 228)"
	((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
		| lit val |
		lit := callee literalAt: cIns literalIndex + 1.
		val := self llvmValueForInlineLiteral: lit.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Push temp (64..75, 229)"
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inTempSlots at: cIns tempIndex + 1) align: 8.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Push receiver, booleans, nil, 0, 1, dup (76..81, 83), constants (232, 233)"
	op = 76 ifTrue: [ b store: rcvr to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 77 ifTrue: [ b store: self vmTrue to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 78 ifTrue: [ b store: self vmFalse to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 79 ifTrue: [ b store: self vmNil to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 80 ifTrue: [ b store: (LLVMValue i64: 1) to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 81 ifTrue: [ b store: (LLVMValue i64: 9) to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 83 ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].
	op = 232 ifTrue: [
		| imm smi |
		imm := cIns operand + (cIns hasExtB ifTrue: [ cIns extB bitShift: 8 ] ifFalse: [ 0 ]).
		smi := (imm bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag.
		b store: (LLVMValue i64: smi) to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].
	op = 233 ifTrue: [
		| cp chOop |
		cp := cIns operand + (cIns hasExtA ifTrue: [ cIns extA bitShift: 8 ] ifFalse: [ 0 ]).
		chOop := (cp bitShift: 3) bitOr: LLVMAOTFrameModel spurCharTag.
		b store: (LLVMValue i64: chOop) to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Returns (88..92)"
	op = 88 ifTrue: [ b store: rcvr to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 89 ifTrue: [ b store: self vmTrue to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 90 ifTrue: [ b store: self vmFalse to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 91 ifTrue: [ b store: self vmNil to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 92 ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		b store: val to: inRetSlot align: 8.
		^ b br: inlineDoneBlk ].
	op = 95 ifTrue: [ ^ b br: cNextBlk ].

	"Pop/store temps & pop (208..216, 242, 245)"
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		b store: val to: (inTempSlots at: cIns tempIndex + 1) align: 8.
		^ b br: cNextBlk ].
	op = 216 ifTrue: [ ^ b br: cNextBlk ].

	"Forward jumps (176..199, 237..239)"
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
		^ b br: (calleePcBlocks at: cIns jumpTarget) ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		| wantTrue cond matchVal otherVal chkOther isMatch isOther |
		wantTrue := (op between: 184 and: 191) or: [ op = 238 ].
		cond := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		matchVal := wantTrue ifTrue: [ self vmTrue ] ifFalse: [ self vmFalse ].
		otherVal := wantTrue ifTrue: [ self vmFalse ] ifFalse: [ self vmTrue ].
		chkOther := self function appendBlock: 'inl_cj'.
		isMatch := b icmp: #eq lhs: cond rhs: matchVal.
		b condBr: isMatch then: (calleePcBlocks at: cIns jumpTarget) else: chkOther.
		b positionAtEnd: chkOther.
		isOther := b icmp: #eq lhs: cond rhs: otherVal.
		^ b condBrLikely: isOther trueBlock: cNextBlk falseBlock: fallbackBlk ].

	"Pure special sends (96..104, 106, 108..111, 118, 120)"
	self
		emitInlinedSpecialOp: op
		inDepth: cInDepth
		stackSlots: inStackSlots
		nextBlock: cNextBlk
		fallbackBlock: fallbackBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedSpecialOp: op inDepth: cInDepth stackSlots: inStackSlots nextBlock: cNextBlk fallbackBlock: fallbackBlk [

	| b av rv dstSlot |
	b := self builder.
	av := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
	rv := b load: LLVMType i64 from: (inStackSlots at: cInDepth - 1) align: 8.
	dstSlot := inStackSlots at: cInDepth - 1.

	(op = 118 or: [ op = 120 ]) ifTrue: [
		| cmp res |
		self emitCheckNotForwardedInline: rv failBlock: fallbackBlk.
		self emitCheckNotForwardedInline: av failBlock: fallbackBlk.
		cmp := b
			       icmp: (op = 118 ifTrue: [ #eq ] ifFalse: [ #ne ])
			       lhs: (b stripInvariantGroupOop: rv)
			       rhs: (b stripInvariantGroupOop: av).
		res := b select: cmp then: self vmTrue else: self vmFalse.
		b store: res to: dstSlot align: 8.
		^ b br: cNextBlk ].

	(op between: 96 and: 104) ifTrue: [
		^ self
			  emitInlinedArithOrCmp: op
			  lhs: rv
			  rhs: av
			  dstSlot: dstSlot
			  nextBlock: cNextBlk
			  fallbackBlock: fallbackBlk ].

	(op = 110 or: [ op = 111 ]) ifTrue: [
		| smiOk smiBlk res |
		smiOk := b
			         icmp: #ne
			         lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
			         rhs: (LLVMValue i64: 0).
		smiBlk := self function appendBlock: 'inl_bit'.
		b condBrLikely: smiOk trueBlock: smiBlk falseBlock: fallbackBlk.
		b positionAtEnd: smiBlk.
		res := op = 110
			       ifTrue: [ b and: rv and: av ]
			       ifFalse: [ b or: rv and: av ].
		b store: res to: dstSlot align: 8.
		^ b br: cNextBlk ].

	(op = 106 or: [ op = 109 ]) ifTrue: [
		| smiOk smiBlk okPos okBlk n d qOrM res |
		smiOk := b
			         icmp: #ne
			         lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
			         rhs: (LLVMValue i64: 0).
		smiBlk := self function appendBlock: 'inl_md'.
		b condBrLikely: smiOk trueBlock: smiBlk falseBlock: fallbackBlk.
		b positionAtEnd: smiBlk.
		okPos := b
			         and: (b icmp: #sgt lhs: rv rhs: (LLVMValue i64: 0))
			         and: (b icmp: #sgt lhs: av rhs: (LLVMValue i64: 1)).
		okBlk := self function appendBlock: 'inl_mdok'.
		b condBrLikely: okPos trueBlock: okBlk falseBlock: fallbackBlk.
		b positionAtEnd: okBlk.
		n := b ashr: rv by: (LLVMValue i64: 3).
		d := b ashr: av by: (LLVMValue i64: 3).
		qOrM := op = 106
			        ifTrue: [ b srem: n and: d ]
			        ifFalse: [ b sdiv: n and: d ].
		res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: qOrM on: b.
		b store: res to: dstSlot align: 8.
		^ b br: cNextBlk ].

	op = 108 ifTrue: [
		^ self
			  emitInlinedBitShift: rv
			  by: av
			  dstSlot: dstSlot
			  nextBlock: cNextBlk
			  fallbackBlock: fallbackBlk ].

	b br: fallbackBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedArithOrCmp: op lhs: rv rhs: av dstSlot: dstSlot nextBlock: cNextBlk fallbackBlock: fallbackBlk [

	| b bothSmi smiBlk nonSmiBlk sfBlk bothSf dx dy |
	b := self builder.
	bothSmi := b
		           icmp: #ne
		           lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
		           rhs: (LLVMValue i64: 0).
	smiBlk := self function appendBlock: 'inl_smi'.
	nonSmiBlk := self function appendBlock: 'inl_nsmi'.
	b condBrLikely: bothSmi trueBlock: smiBlk falseBlock: nonSmiBlk.

	"SmallInteger fast path with overflow -> fallbackBlk"
	b positionAtEnd: smiBlk.
	(op = 96 or: [ op = 97 ]) ifTrue: [
		| aUntagged ovPair val ovBit okBlk |
		aUntagged := b sub: av and: (LLVMValue i64: 1).
		ovPair := op = 96
			          ifTrue: [ b saddWithOverflow64: rv and: aUntagged ]
			          ifFalse: [ b ssubWithOverflow64: rv and: aUntagged ].
		val := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'inl_aok'.
		b condBrUnlikely: ovBit trueBlock: fallbackBlk falseBlock: okBlk.
		b positionAtEnd: okBlk.
		b store: val to: dstSlot align: 8.
		b br: cNextBlk ].
	op = 104 ifTrue: [
		| rUnboxed aShifted ovPair prod ovBit okBlk res |
		rUnboxed := b ashr: rv by: (LLVMValue i64: 3).
		aShifted := b sub: av and: (LLVMValue i64: 1).
		ovPair := b smulWithOverflow64: rUnboxed and: aShifted.
		prod := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'inl_mok'.
		b condBrUnlikely: ovBit trueBlock: fallbackBlk falseBlock: okBlk.
		b positionAtEnd: okBlk.
		res := b or: prod and: (LLVMValue i64: 1).
		b store: res to: dstSlot align: 8.
		b br: cNextBlk ].
	(op between: 98 and: 103) ifTrue: [
		| pred cmp res |
		pred := #( slt sgt sle sge eq ne ) at: op - 97.
		cmp := b icmp: pred lhs: rv rhs: av.
		res := b select: cmp then: self vmTrue else: self vmFalse.
		b store: res to: dstSlot align: 8.
		b br: cNextBlk ].

	"SmallFloat64 fast path; mixed / BoxedFloat64 / non-numeric -> fallbackBlk"
	b positionAtEnd: nonSmiBlk.
	bothSf := b
		          and: (b
				           icmp: #eq
				           lhs: (b and: rv and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				           rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag))
		          and: (b
				           icmp: #eq
				           lhs: (b and: av and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				           rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag)).
	sfBlk := self function appendBlock: 'inl_sf'.
	b condBrLikely: bothSf trueBlock: sfBlk falseBlock: fallbackBlk.

	b positionAtEnd: sfBlk.
	dx := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: rv.
	dy := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: av.
	(op between: 98 and: 103)
		ifTrue: [
			| fpred fcmp res |
			fpred := #( olt ogt ole oge oeq une ) at: op - 97.
			fcmp := b fcmp: fpred lhs: dx rhs: dy.
			res := b select: fcmp then: self vmTrue else: self vmFalse.
			b store: res to: dstSlot align: 8.
			b br: cNextBlk ]
		ifFalse: [
			| fres enc |
			fres := op = 96
				        ifTrue: [ b fadd: dx and: dy ]
				        ifFalse: [
					        op = 97
						        ifTrue: [ b fsub: dx and: dy ]
						        ifFalse: [ b fmul: dx and: dy ] ].
			enc := LLVMAOTRuntimeABI
				       emitEncodeSmallFloat64On: b
				       function: self function
				       value: fres
				       zeroOkBranchHint: true
				       failBlock: fallbackBlk.
			b store: enc to: dstSlot align: 8.
			b br: cNextBlk ]
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedBitShift: rv by: av dstSlot: dstSlot nextBlock: cNextBlk fallbackBlock: fallbackBlk [

	| b bothSmi smiBlk rraw nraw negBlk posBlk negOkBlk rs rRes posOkBlk posOk2Blk ls same top in61 lRes |
	b := self builder.
	bothSmi := b
		           icmp: #ne
		           lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
		           rhs: (LLVMValue i64: 0).
	smiBlk := self function appendBlock: 'inl_bs'.
	b condBrLikely: bothSmi trueBlock: smiBlk falseBlock: fallbackBlk.

	b positionAtEnd: smiBlk.
	rraw := b ashr: rv by: (LLVMValue i64: 3).
	nraw := b ashr: av by: (LLVMValue i64: 3).
	negBlk := self function appendBlock: 'inl_bsn'.
	posBlk := self function appendBlock: 'inl_bsp'.
	b condBr: (b icmp: #slt lhs: nraw rhs: (LLVMValue i64: 0)) then: negBlk else: posBlk.

	b positionAtEnd: negBlk.
	negOkBlk := self function appendBlock: 'inl_bsnok'.
	b
		condBrLikely: (b icmp: #sge lhs: nraw rhs: (LLVMValue i64: -61))
		trueBlock: negOkBlk
		falseBlock: fallbackBlk.
	b positionAtEnd: negOkBlk.
	rs := b ashr: rraw by: (b sub: (LLVMValue i64: 0) and: nraw).
	rRes := LLVMAOTRuntimeABI emitTaggedSmiFromSignedRawI64: rs on: b.
	b store: rRes to: dstSlot align: 8.
	b br: cNextBlk.

	b positionAtEnd: posBlk.
	posOkBlk := self function appendBlock: 'inl_bspok'.
	posOk2Blk := self function appendBlock: 'inl_bspok2'.
	b
		condBrLikely: (b icmp: #ule lhs: nraw rhs: (LLVMValue i64: 60))
		trueBlock: posOkBlk
		falseBlock: fallbackBlk.
	b positionAtEnd: posOkBlk.
	ls := b shl: rraw by: nraw.
	same := b icmp: #eq lhs: (b ashr: ls by: nraw) rhs: rraw.
	top := b lshr: ls by: (LLVMValue i64: 60).
	in61 := b
		        icmp: #ule
		        lhs: (b and: (b add: top and: (LLVMValue i64: 1)) and: (LLVMValue i64: 15))
		        rhs: (LLVMValue i64: 1).
	b condBrLikely: (b and: same and: in61) trueBlock: posOk2Blk falseBlock: fallbackBlk.
	b positionAtEnd: posOk2Blk.
	lRes := LLVMAOTRuntimeABI emitTaggedSmiFromSignedRawI64: ls on: b.
	b store: lRes to: dstSlot align: 8.
	b br: cNextBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitCheckNotForwardedInline: oopVal failBlock: failBlk [

	| b tag isPtr chkBlk doneBlk ptr hdr32 ci notFwd |
	b := self builder.
	tag := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	chkBlk := self function appendBlock: 'inl_fwd'.
	doneBlk := self function appendBlock: 'inl_fok'.
	b condBr: isPtr then: chkBlk else: doneBlk.

	b positionAtEnd: chkBlk.
	ptr := b intToPtr: oopVal type: LLVMType ptr.
	b assumeSpurObjectPtr: ptr.
	hdr32 := b load: LLVMType i32 from: ptr align: 8 tbaa: self module tbaaSpurHeaderId.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask).
	notFwd := b icmp: #ne lhs: ci rhs: (LLVMValue i32: 0).
	b condBrLikely: notFwd trueBlock: doneBlk falseBlock: failBlk.

	b positionAtEnd: doneBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> llvmValueForInlineLiteral: aLiteral [

	| oop |
	aLiteral isNil ifTrue: [ ^ self vmNil ].
	aLiteral == true ifTrue: [ ^ self vmTrue ].
	aLiteral == false ifTrue: [ ^ self vmFalse ].
	oop := LLVMAOTRuntimeABI immediateOopFor: aLiteral.
	^ LLVMValue i64: (self class signedI64ForUnsignedOop: oop)
]

"
I am an ergonomic Smalltalk builder for emitting valid textual LLVM IR instructions into an `LLVMBasicBlock`.
"
Class {
	#name : 'LLVMIRBuilder',
	#superclass : 'Object',
	#instVars : [
		'currentBlock',
		'address32',
		'emitNoundefOnTbaaLoads',
		'emitInvariantGroupOnSpurHeaders',
		'currentDebugLocationId'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'arithmetic' }
LLVMIRBuilder >> add: lhsValue and: rhsValue [

	^ self binaryOp: 'add' lhs: lhsValue rhs: rhsValue name: 'add'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> add: lhsValue and: rhsValue name: prefixString [

	^ self binaryOp: 'add' lhs: lhsValue rhs: rhsValue name: prefixString
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> addNsw: lhsValue and: rhsValue [

	^ self binaryOp: 'add nsw' lhs: lhsValue rhs: rhsValue name: 'add'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> addNuw: lhsValue and: rhsValue [

	^ self binaryOp: 'add nuw' lhs: lhsValue rhs: rhsValue name: 'add'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> addNuwNsw: lhsValue and: rhsValue [

	^ self binaryOp: 'add nuw nsw' lhs: lhsValue rhs: rhsValue name: 'add'
]

{ #category : 'accessing' }
LLVMIRBuilder >> address32 [

	^ address32 == true
]

{ #category : 'accessing' }
LLVMIRBuilder >> address32: aBoolean [

	address32 := aBoolean == true
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> callElideSafe: aFunctionNameOrValue args: args [
	"Call a coroutine that answers its handle with the attribute coro_elide_safe: a promise that it is destroyed before
	the calling coroutine is, and that the caller does not hand it on. The pass coro-annotation-elide then needs no
	allocation for it. The callee must use coroAlloc: and coroFree:frame:."

	(self currentFunction hasAttribute: 'presplitcoroutine') ifFalse: [
		self error: 'The function ' , self currentFunction name , ' is no coroutine, coro_elide_safe has no effect there' ].
	^ self
		  emitCallTarget: (self calleeOperandStringFor: aFunctionNameOrValue)
		  callingConv: (self callingConvForCallee: aFunctionNameOrValue)
		  signatureType: nil
		  returnType: LLVMType ptr
		  args: args
		  attributes: 'coro_elide_safe'
		  name: 'hdl'
]

{ #category : 'calls' }
LLVMIRBuilder >> callIndirect: fnPtrValue callingConv: aStringOrNil returnType: aReturnType paramTypes: aParamTypesArray args: argsArray name: prefixString [

	| fnType |
	aParamTypesArray size = argsArray size ifFalse: [
		self error:
			'callIndirect: paramTypes count (' , aParamTypesArray size asString
			, ') does not match args count (' , argsArray size asString , ')' ].
	fnType := LLVMType functionReturning: aReturnType params: aParamTypesArray.
	^ self
		  emitCallTarget: fnPtrValue irOperand
		  callingConv: aStringOrNil
		  signatureType: fnType
		  returnType: aReturnType
		  args: argsArray
		  name: prefixString
]

{ #category : 'private' }
LLVMIRBuilder >> callVariadicIntrinsic: aName fixedParamTypes: types returnType: aType args: args name: aPrefix [

	self currentModule declareVariadicFunction: aName returnType: aType paramTypes: types.
	^ self callVariadic: aName fixedParamTypes: types returnType: aType args: args name: aPrefix
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroAlign: anIntegerType [
	"Emit `@llvm.coro.align`: the alignment of the coroutine frame as an i32 or i64, a constant once the coroutine is split."

	^ self coroFrameConstant: 'align' type: anIntegerType
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroAlloc: idToken [
	"Emit `@llvm.coro.alloc`: an i1, whether the frame needs memory. It becomes false where LLVM puts the frame into the
	stack frame of the caller."

	self coroCheckToken: idToken from: #( 'llvm.coro.id' ) for: 'llvm.coro.alloc'.
	^ self
		  callIntrinsic: 'llvm.coro.alloc'
		  returnType: LLVMType i1
		  args: { idToken }
		  name: 'alloc'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroAlloca: allocaToken intrinsic: aName returning: aType [

	self coroCheckToken: allocaToken from: #( 'llvm.coro.alloca.alloc.i32' 'llvm.coro.alloca.alloc.i64' ) for: aName.
	^ self
		  callIntrinsic: aName
		  returnType: aType
		  args: { allocaToken }
		  name: 'address'
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroAllocaAlloc: sizeValue align: alignInteger [
	"Emit `@llvm.coro.alloca.alloc`: memory of a size known only when the coroutine runs. Answer the token for
	coroAllocaGet: and coroAllocaFree:, which must follow on every path. When it lives across a suspend it comes from the
	allocator of the coroutine, and that works in returned-continuation coroutines only: opt crashes in the others."

	| name |
	name := 'llvm.coro.alloca.alloc'.
	self
		coroCheckIn: self coroIdNames for: name;
		coroCheckAlign: alignInteger orZero: false.
	(sizeValue isNotNil and: [ { LLVMType i32. LLVMType i64 } includes: sizeValue type ]) ifFalse: [
		self error: name , ' needs an i32 or i64 size, got ' , (sizeValue ifNil: [ 'nil' ] ifNotNil: [ sizeValue typedOperand ]) ].
	^ self
		  callIntrinsic: name , '.' , sizeValue type intrinsicSuffix
		  returnType: LLVMType token
		  args: {
				  sizeValue.
				  (LLVMValue i32: alignInteger) }
		  name: 'alloca'
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroAllocaFree: allocaToken [
	"Emit `@llvm.coro.alloca.free` for the token of coroAllocaAlloc:align:."

	^ self coroAlloca: allocaToken intrinsic: 'llvm.coro.alloca.free' returning: LLVMType void
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroAllocaGet: allocaToken [
	"Emit `@llvm.coro.alloca.get`: the address of the memory of coroAllocaAlloc:align:."

	^ self coroAlloca: allocaToken intrinsic: 'llvm.coro.alloca.get' returning: LLVMType ptr
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroAllocaOutsideFrame: anLLVMType name: aNameString align: alignInteger [
	"Emit an alloca with the metadata coro.outside.frame, which coroutine splitting never puts into the frame. Its value
	is lost at a suspend."

	| slot |
	slot := self alloca: anLLVMType name: aNameString align: alignInteger.
	currentBlock instructions
		at: currentBlock instructions size
		put: currentBlock instructions last , ', !coro.outside.frame !' , self currentModule ensureEmptyMetadataId asString.
	^ slot
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroAsyncContextAlloc: aGlobal with: pointerValue [
	"Emit `@llvm.coro.async.context.alloc`: an async context for the coroutine of a function pointer struct. Internal: no
	pass of LLVM lowers it and llc refuses it, so it needs a pass of its user. The meaning of pointerValue is up to that pass."

	self
		coroCheckFunctionPointer: aGlobal;
		coroCheckPointer: pointerValue for: 'llvm.coro.async.context.alloc'.
	^ self
		  callIntrinsic: 'llvm.coro.async.context.alloc'
		  returnType: LLVMType ptr
		  args: {
				  aGlobal.
				  pointerValue }
		  name: 'context'
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroAsyncContextDealloc: contextValue [
	"Emit `@llvm.coro.async.context.dealloc` for a context of coroAsyncContextAlloc:with:. Internal like that one."

	^ self coroVoidIntrinsic: 'llvm.coro.async.context.dealloc' pointer: contextValue
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroAsyncResume [
	"Emit `@llvm.coro.async.resume`: the address of the function that continues after the next
	coroSuspendAsync:projection:tailCall:args:resumedWith:contextIndex:. Hand it to the one who shall call it."

	| name |
	name := 'llvm.coro.async.resume'.
	self coroCheckIn: #( 'llvm.coro.id.async' ) for: name.
	^ self callIntrinsic: name returnType: LLVMType ptr args: {  } name: 'resume'
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroAsyncSizeReplace: aGlobal from: anotherGlobal [
	"Emit `@llvm.coro.async.size.replace`: CoroCleanup copies the context size of the second function pointer struct, which
	is final only then, into the first. For a struct that stands for a coroutine through another function."

	self
		coroCheckFunctionPointer: aGlobal;
		coroCheckFunctionPointer: anotherGlobal.
	^ self
		  callIntrinsic: 'llvm.coro.async.size.replace'
		  returnType: LLVMType void
		  args: {
				  aGlobal.
				  anotherGlobal }
		  name: ''
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroAwaitSuspend: aSuffix returning: aType function: aNameOrValue awaiter: awaiterValue handle: handleValue wrapperReturning: wrapperType [

	| name wrapper |
	name := 'llvm.coro.await.suspend.' , aSuffix.
	self
		coroCheckIn: #( 'llvm.coro.id' ) for: name;
		coroCheckPointer: awaiterValue for: name;
		coroCheckPointer: handleValue for: name.
	wrapper := self
		           coroFunction: aNameOrValue
		           type: (LLVMType functionReturning: wrapperType params: { LLVMType ptr. LLVMType ptr })
		           for: name.
	^ self
		  callIntrinsic: name
		  returnType: aType
		  args: {
				  awaiterValue.
				  handleValue.
				  wrapper }
		  name: 'suspend'
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroAwaitSuspendBool: aFunctionNameOrValue awaiter: awaiterValue handle: handleValue [
	"Emit `@llvm.coro.await.suspend.bool`, as coroAwaitSuspendVoid:awaiter:handle: with a function i1 (ptr, ptr). When the
	i1 that it answers is false the coroutine goes on without a suspend."

	^ self
		  coroAwaitSuspend: 'bool'
		  returning: LLVMType i1
		  function: aFunctionNameOrValue
		  awaiter: awaiterValue
		  handle: handleValue
		  wrapperReturning: LLVMType i1
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroAwaitSuspendHandle: aFunctionNameOrValue awaiter: awaiterValue handle: handleValue [
	"Emit `@llvm.coro.await.suspend.handle`, as coroAwaitSuspendVoid:awaiter:handle: with a function ptr (ptr, ptr). It
	answers the handle of the coroutine to go on with: symmetric transfer, a tail call that does not grow the stack."

	^ self
		  coroAwaitSuspend: 'handle'
		  returning: LLVMType void
		  function: aFunctionNameOrValue
		  awaiter: awaiterValue
		  handle: handleValue
		  wrapperReturning: LLVMType ptr
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroAwaitSuspendVoid: aFunctionNameOrValue awaiter: awaiterValue handle: handleValue [
	"Emit `@llvm.coro.await.suspend.void` between a coroSave: and its coroSuspend:final:. The function void (ptr awaiter,
	ptr handle) may hand the coroutine to others, which resume it at once; LLVM keeps its code apart until the coroutine
	is split."

	^ self
		  coroAwaitSuspend: 'void'
		  returning: LLVMType void
		  function: aFunctionNameOrValue
		  awaiter: awaiterValue
		  handle: handleValue
		  wrapperReturning: LLVMType void
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroBegin: idToken memory: pointerOrNil [
	"Emit `@llvm.coro.begin` and answer the handle of the coroutine, which is the address of its frame. The memory must have
	the size coroSize: and the alignment coroAlign:. Returned-continuation and async coroutines ignore it: give nil."

	^ self coroBegin: idToken memory: pointerOrNil intrinsic: 'llvm.coro.begin' extraArgs: {  }
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroBegin: idToken memory: pointerOrNil customAbi: anInteger [
	"Emit `@llvm.coro.begin.custom.abi`, for a CoroSplit pass that an LLVM plugin makes with a list of custom ABIs;
	anInteger is the position in that list, from 0. The opt and the clang of LLVM have no such list and crash on it."

	(anInteger isInteger and: [ anInteger >= 0 ]) ifFalse: [
		self error: 'The number of a custom ABI must be 0 or more, got ' , anInteger printString ].
	^ self
		  coroBegin: idToken
		  memory: pointerOrNil
		  intrinsic: 'llvm.coro.begin.custom.abi'
		  extraArgs: { (LLVMValue i32: anInteger) }
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroBegin: idToken memory: pointerOrNil intrinsic: aName extraArgs: args [

	self
		coroCheckToken: idToken from: self coroIdNames for: aName;
		coroCheckNoOther: 'llvm.coro.begin'.
	pointerOrNil ifNotNil: [ self coroCheckPointer: pointerOrNil for: aName ].
	^ self
		  callIntrinsic: aName
		  returnType: LLVMType ptr
		  args: {
				  idToken.
				  (pointerOrNil ifNil: [ LLVMValue nullPtr ]) } , args
		  name: 'hdl'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCallingConvOf: aGlobal [

	| convention |
	convention := self currentModule functions
		              detect: [ :each | each name = aGlobal name ]
		              ifFound: [ :each | each callingConv ]
		              ifNone: [ self callingConvForCallee: aGlobal ].
	^ convention isEmptyOrNil ifTrue: [ 'ccc' ] ifFalse: [ convention ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckAlign: anInteger orZero: aBoolean [
	"LLVM reads only the lower 32 bits, without an error."

	self coroCheckAlign: anInteger orZero: aBoolean upTo: (1 bitShift: 31)
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckAlign: anInteger orZero: aBoolean upTo: largest [

	((anInteger isInteger and: [ anInteger > 0 and: [ anInteger isPowerOfTwo ] ]) or: [ aBoolean and: [ anInteger = 0 ] ]) ifFalse: [
		self error: 'Coroutine alignment must be ' , (aBoolean ifTrue: [ '0 or ' ] ifFalse: [ '' ]) , 'a power of two, got '
			, anInteger printString ].
	anInteger > largest ifTrue: [
		self error: 'Coroutine alignment must be at most ' , largest printString , ', got ' , anInteger printString ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckBoolean: aValue for: aName [
	"LLVM casts these flags to a constant without a check."

	(aValue == true or: [ aValue == false ]) ifFalse: [
		self error: 'The flag of ' , aName , ' must be true or false, got ' , aValue printString ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckFunctionPointer: aGlobal [
	"LLVM casts it to a constant struct without a check."

	(self currentModule definesAsyncFunctionPointer: aGlobal) ifFalse: [
		self error: 'The function pointer ' , aGlobal typedOperand , ' must come from addAsyncFunctionPointerNamed:for:contextSize:' ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckIn: idNames for: aName [
	"The current function must be a coroutine of the right kind: each has its own suspend and end."

	(idNames anySatisfy: [ :each | self currentFunction hasCall: each , '(' with: '' ]) ifFalse: [
		self error: aName , ' needs a ' , (' or ' join: idNames) , ' in function ' , self currentFunction name ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckNoOther: aNamePrefix [
	"LLVM stops with a fatal error when a coroutine has two of these."

	(self currentFunction hasCall: aNamePrefix with: '') ifTrue: [
		self error: 'Function ' , self currentFunction name , ' already has a ' , aNamePrefix ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckPointer: aValue for: aName [

	(aValue isNotNil and: [ aValue type isPointer ]) ifFalse: [
		self error: aName , ' needs a ptr, got ' , (aValue ifNil: [ 'nil' ] ifNotNil: [ aValue typedOperand ]) ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckRetconAllocator: aGlobal [

	| type |
	type := self coroTypeOfFunction: aGlobal.
	(type isNil or: [ type returnType isPointer and: [ type paramTypes size = 1 and: [ type paramTypes first isInteger ] ] ]) ifFalse: [
		self error: 'The allocator ' , aGlobal irOperand , ' must be a function ptr (integer), and not ' , type irString ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckRetconBuffer: aValue [
	"The caller resumes the coroutine with the buffer, when the allocas of the coroutine are gone. opt aborts after the split,
	or gives a wrong program without an error."

	(self coroIsAlloca: aValue) ifTrue: [
		self error: 'The buffer must not be an alloca of the coroutine, got ' , aValue typedOperand ].
	((self currentFunction baseDefinitionOf: aValue) beginsWith: 'alloca ') ifTrue: [
		self error: 'The buffer must not be in an alloca of the coroutine, got ' , aValue typedOperand ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckRetconPrototype: aGlobal returning: aTypeOrNil [
	"Without a type any result is right: the continuation of retcon.once returns the final results."

	| type |
	type := self coroTypeOfFunction: aGlobal.
	type ifNil: [ ^ self ].
	(aTypeOrNil isNil or: [ type returnType = aTypeOrNil ]) ifFalse: [
		self error: 'The prototype ' , aGlobal irOperand , ' must return ' , aTypeOrNil irString , ', as the coroutine does, and not '
			, type returnType irString ].
	(type paramTypes size >= 2 and: [ type paramTypes first isPointer and: [ type paramTypes second isInteger ] ]) ifFalse: [
		self error: 'The prototype ' , aGlobal irOperand , ' must take a ptr and an integer first' ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckRetconResults [

	| results |
	results := self currentFunction returnType.
	(results isPointer or: [ results isStruct and: [ results fieldTypes isNotEmpty and: [ results fieldTypes first isPointer ] ] ]) ifFalse: [
		self error: 'Function ' , self currentFunction name , ' must return a ptr, or a struct that starts with one, and not ' , results irString ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckTailCall: aGlobal args: args resumedWith: types for: aName [
	"CoroSplit makes a musttail call of it, in the coroutine and in the functions that continue it. Except with the two
	conventions made for this, the parameters must be the same, unless LLVM can inline the callee from this module."

	| type list convention calleeConvention |
	type := self coroTypeOfFunction: aGlobal.
	type ifNil: [ ^ self ].
	list := args collect: [ :each | each type ] as: Array.
	(type returnType isVoid and: [ type paramTypes = list ]) ifFalse: [
		self error: aName , ' cannot call ' , aGlobal irOperand , ', a ' , type irString , ', with ('
			, (', ' join: (list collect: [ :each | each irString ])) , ')' ].
	convention := self currentFunction callingConv.
	convention isEmptyOrNil ifTrue: [ convention := 'ccc' ].
	calleeConvention := self coroCallingConvOf: aGlobal.
	convention = calleeConvention ifFalse: [
		self error: 'The function of ' , aName , ' must have the calling convention ' , convention , ' of ' , self currentFunction name
			, ', and ' , aGlobal irOperand , ' has ' , calleeConvention ].
	((#( 'tailcc' 'swifttailcc' ) includes: convention) or: [
		 (self currentModule functions anySatisfy: [ :each | each name = aGlobal name ]) or: [
			 list = self currentFunction paramTypes and: [ types isNil or: [ list = types ] ] ] ]) ifFalse: [
		self error: aName , ' cannot tail call ' , aGlobal irOperand
			, ': without tailcc or swifttailcc it must take the same parameters as the coroutine and its resume function' ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckToken: aValue from: intrinsicNames for: aName [

	(aValue isNotNil and: [
		 | definition |
		 definition := self currentFunction definitionOf: aValue.
		 intrinsicNames anySatisfy: [ :each |
			 (definition beginsWith: 'call token @' , each , '(') or: [ definition beginsWith: 'call token (...) @' , each , '(' ] ] ]) ifFalse: [
		self error: aName , ' needs the token of ' , (' or ' join: intrinsicNames) , ', got '
			, (aValue ifNil: [ 'nil' ] ifNotNil: [ aValue typedOperand ]) ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroCheckValues: values types: types for: aName [

	| list |
	(values collect: [ :each | each type ] as: Array) = types asArray ifTrue: [ ^ self ].
	list := [ :collection | '(' , (', ' join: (collection collect: [ :each | each irString ])) , ')' ].
	self error: aName , ' must yield ' , (list value: types) , ', got ' , (list value: (values collect: [ :each | each type ]))
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroDead: frameValue [
	"Emit `@llvm.coro.dead`: a hint that the frame is not used from here on. With it LLVM can also elide the allocation of a
	coroutine that runs to its end and is never destroyed explicitly."

	^ self coroVoidIntrinsic: 'llvm.coro.dead' pointer: frameValue
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroDestroy: handleValue [
	"Emit `@llvm.coro.destroy`: run the cleanup of a suspended switched-resume coroutine. The handle is invalid afterwards."

	^ self coroVoidIntrinsic: 'llvm.coro.destroy' pointer: handleValue
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroDone: handleValue [
	"Emit `@llvm.coro.done`: an i1, whether a suspended switched-resume coroutine is at its final suspend."

	self coroCheckPointer: handleValue for: 'llvm.coro.done'.
	^ self
		  callIntrinsic: 'llvm.coro.done'
		  returnType: LLVMType i1
		  args: { handleValue }
		  name: 'done'
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroEnd: handleOrNil results: resultsToken [
	"Emit `@llvm.coro.end` of a coroutine with coroIdRetconOnce:...; the token comes from coroEndResults:. What follows is
	unreachable."

	self coroCheckToken: resultsToken from: #( 'llvm.coro.end.results' ) for: 'llvm.coro.end'.
	^ self coroEnd: handleOrNil unwind: false resultsToken: resultsToken
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroEnd: handleOrNil unwind: aBoolean [
	"Emit `@llvm.coro.end`, where the coroutine returns to the one who resumed it. What follows runs only in the first call
	of a switched-resume coroutine, and is unreachable in the others unless aBoolean is true, which stands for a block that
	unwinds. CoroEarly replaces a missing handle."

	(aBoolean = false and: [ self currentFunction hasCall: 'llvm.coro.id.retcon.once(' with: '' ]) ifTrue: [
		self currentFunction coroutinePrototype ifNotNil: [ :prototype |
			prototype returnType isVoid ifFalse: [
				self error: 'The continuation of ' , self currentFunction name , ' must return ' , prototype returnType irString
					, ': use coroEnd:results:' ] ] ].
	^ self coroEnd: handleOrNil unwind: aBoolean resultsToken: LLVMValue noneToken
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroEnd: handleOrNil unwind: aBoolean resultsToken: aToken [

	self
		coroCheckBoolean: aBoolean for: 'llvm.coro.end';
		coroCheckIn: self coroIdNames for: 'llvm.coro.end'.
	handleOrNil ifNotNil: [ self coroCheckPointer: handleOrNil for: 'llvm.coro.end' ].
	(aBoolean not and: [ self currentFunction hasCall: 'llvm.coro.end(' with: ', i1 false, ' ]) ifTrue: [
		self error: 'Function ' , self currentFunction name , ' already has a llvm.coro.end without unwind' ].
	^ self
		  callIntrinsic: 'llvm.coro.end'
		  returnType: LLVMType void
		  args: {
				  (handleOrNil ifNil: [ LLVMValue nullPtr ]).
				  (LLVMValue i1: aBoolean).
				  aToken }
		  name: ''
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroEndAsync: handleOrNil unwind: aBoolean [
	"Emit `@llvm.coro.end.async`: the end of an async coroutine, which returns here. What follows is unreachable."

	^ self coroEndAsync: handleOrNil unwind: aBoolean extraArgs: {  }
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroEndAsync: handleOrNil unwind: aBoolean extraArgs: args [

	| name |
	name := 'llvm.coro.end.async'.
	self
		coroCheckIn: #( 'llvm.coro.id.async' ) for: name;
		coroCheckBoolean: aBoolean for: name.
	handleOrNil ifNotNil: [ self coroCheckPointer: handleOrNil for: name ].
	^ self
		  callVariadicIntrinsic: name
		  fixedParamTypes: { LLVMType ptr. LLVMType i1 }
		  returnType: LLVMType void
		  args: {
				  (handleOrNil ifNil: [ LLVMValue nullPtr ]).
				  (LLVMValue i1: aBoolean) } , args
		  name: ''
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroEndAsync: handleOrNil unwind: aBoolean tailCall: functionNameOrValue args: args [
	"Emit `@llvm.coro.end.async` which ends the coroutine with a tail call of a void function, usually the one that
	continues the caller. What follows is unreachable."

	| function |
	function := self coroFunction: functionNameOrValue for: 'llvm.coro.end.async'.
	self coroCheckTailCall: function args: args resumedWith: nil for: 'llvm.coro.end.async'.
	^ self coroEndAsync: handleOrNil unwind: aBoolean extraArgs: { function } , args
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroEndResults: valuesArray [
	"Emit `@llvm.coro.end.results` and answer its token for coroEnd:results:. The values are what the prototype returns,
	the fields one by one when that is a struct."

	| name |
	name := 'llvm.coro.end.results'.
	self coroCheckIn: #( 'llvm.coro.id.retcon.once' ) for: name.
	self currentFunction coroutinePrototype ifNotNil: [ :prototype |
		self coroCheckValues: valuesArray types: (self coroFieldsOf: prototype returnType) for: name ].
	^ self callVariadicIntrinsic: name fixedParamTypes: {  } returnType: LLVMType token args: valuesArray name: 'results'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroFieldsOf: aType [
	"The types that a result stands for: none for void, the fields of a struct, otherwise the type itself."

	aType isVoid ifTrue: [ ^ {  } ].
	^ aType isStruct ifTrue: [ aType fieldTypes ] ifFalse: [ { aType } ]
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroFrame [
	"Emit `@llvm.coro.frame`: the handle of the enclosing coroutine, where the value of coroBegin:memory: is not at hand."

	self coroCheckIn: self coroIdNames for: 'llvm.coro.frame'.
	^ self
		  callIntrinsic: 'llvm.coro.frame'
		  returnType: LLVMType ptr
		  args: {  }
		  name: 'frame'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroFrameConstant: aName type: anIntegerType [

	self coroCheckIn: #( 'llvm.coro.id' ) for: 'llvm.coro.' , aName.
	({ LLVMType i32. LLVMType i64 } includes: anIntegerType) ifFalse: [
		self error: 'The type of llvm.coro.' , aName , ' must be i32 or i64, got ' , anIntegerType irString ].
	^ self
		  callIntrinsic: 'llvm.coro.' , aName , '.' , anIntegerType intrinsicSuffix
		  returnType: anIntegerType
		  args: {  }
		  name: aName
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroFree: idToken frame: frameValue [
	"Emit `@llvm.coro.free`: the memory to give back, or null when LLVM elided the allocation."

	self
		coroCheckToken: idToken from: #( 'llvm.coro.id' ) for: 'llvm.coro.free';
		coroCheckPointer: frameValue for: 'llvm.coro.free'.
	^ self
		  callIntrinsic: 'llvm.coro.free'
		  returnType: LLVMType ptr
		  args: {
				  idToken.
				  frameValue }
		  name: 'mem'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroFunction: aNameOrValue for: aName [
	"The global of a function given by its name, its global or its LLVMFunction."

	| function |
	(aNameOrValue isKindOf: LLVMValue) ifFalse: [
		aNameOrValue ifNil: [ self error: aName , ' needs a function, got nil' ].
		function := aNameOrValue isString ifTrue: [ aNameOrValue ] ifFalse: [ aNameOrValue name ].
		^ LLVMValue global: function type: LLVMType ptr ].
	aNameOrValue isGlobal ifFalse: [ self error: aName , ' needs a function, got ' , aNameOrValue typedOperand ].
	^ aNameOrValue
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroFunction: aNameOrValue type: aFunctionType for: aName [

	| function type |
	function := self coroFunction: aNameOrValue for: aName.
	type := self coroTypeOfFunction: function.
	(type isNil or: [ type = aFunctionType ]) ifFalse: [
		self error: aName , ' needs a function ' , aFunctionType irString , ', and ' , function irOperand , ' is ' , type irString ].
	^ function
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroHandleFromPromise: promiseValue align: alignInteger [
	"Emit `@llvm.coro.promise` in the other direction: from the address of the promise to the handle."

	^ self coroPromise: promiseValue align: alignInteger from: true name: 'hdl'
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroIdAlign: alignInteger promise: allocaOrNil [
	"Emit `@llvm.coro.id`, which makes the current function a switched-resume coroutine, and answer its token.
	alignInteger is the alignment of the memory given to coroBegin:memory:, where 0 stands for twice the size of a pointer.
	The promise is an alloca of the coroutine that its users can reach with coroPromise:align:."

	| id |
	id := self
		      coroIdAlign: alignInteger
		      promise: allocaOrNil
		      function: nil
		      info: nil.
	self currentFunction addAttribute: 'presplitcoroutine'.
	^ id
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroIdAlign: alignInteger promise: allocaOrNil function: functionOrNil info: globalOrNil [
	"Emit `@llvm.coro.id` with the two arguments that the passes fill in: CoroEarly the function, CoroSplit the constant
	array of the resume, destroy and cleanup functions. A frontend leaves them nil, see coroIdAlign:promise:."

	self coroCheckAlign: alignInteger orZero: true.
	(allocaOrNil isNil or: [ self coroIsAlloca: allocaOrNil ]) ifFalse: [
		self error: 'The promise must be an alloca of the coroutine, got ' , allocaOrNil typedOperand ].
	self coroCheckNoOther: 'llvm.coro.id'.
	^ self
		  callIntrinsic: 'llvm.coro.id'
		  returnType: LLVMType token
		  args: {
				  (LLVMValue i32: alignInteger).
				  (allocaOrNil ifNil: [ LLVMValue nullPtr ]).
				  (functionOrNil ifNil: [ LLVMValue nullPtr ]).
				  (globalOrNil ifNil: [ LLVMValue nullPtr ]) }
		  name: 'id'
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroIdAsync: contextValue align: alignInteger functionPointer: aGlobal size: bytesInteger [
	"Emit `@llvm.coro.id.async`, which makes the current function, a void one, an async coroutine, and answer its token.
	contextValue is the argument with the async context. Its first bytesInteger bytes belong to the program, and the frame
	comes behind them. aGlobal is from LLVMModule>>addAsyncFunctionPointerNamed:for:contextSize:."

	| name index id |
	name := 'llvm.coro.id.async'.
	self
		coroCheckPointer: contextValue for: name;
		coroCheckAlign: alignInteger orZero: false;
		coroCheckNoOther: 'llvm.coro.id'.
	index := self currentFunction arguments indexOf: contextValue.
	index = 0 ifTrue: [
		self error: 'The async context must be an argument of function ' , self currentFunction name , ', got ' , contextValue typedOperand ].
	(bytesInteger isInteger and: [ bytesInteger >= 0 ]) ifFalse: [
		self error: 'The size of the async context must be 0 or more, got ' , bytesInteger printString ].
	self coroCheckFunctionPointer: aGlobal.
	self currentFunction returnType isVoid ifFalse: [
		self error: 'Function ' , self currentFunction name , ' must return void, and not ' , self currentFunction returnType irString ].
	id := self
		      callIntrinsic: name
		      returnType: LLVMType token
		      args: {
				      (LLVMValue i32: bytesInteger).
				      (LLVMValue i32: alignInteger).
				      (LLVMValue i32: index - 1).
				      aGlobal }
		      name: 'id'.
	self currentFunction addAttribute: 'presplitcoroutine'.
	^ id
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroIdNames [
	"The intrinsics that make a function a coroutine, one for each kind."

	^ #( 'llvm.coro.id' 'llvm.coro.id.retcon' 'llvm.coro.id.retcon.once' 'llvm.coro.id.async' )
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroIdRetcon: bufferValue align: alignInteger prototype: prototypeNameOrValue allocator: allocatorNameOrValue deallocator: deallocatorNameOrValue size: bytesInteger [
	"Emit `@llvm.coro.id.retcon`, which makes the current function a returned-continuation coroutine, and answer its token.
	Every suspend returns the function to call next and the yielded values, so the current function must return a ptr or a
	struct that starts with one. The prototype is a declared function that returns the same and takes the buffer, an integer
	that is not 0 to unwind, and the values that a resume brings in. A frame that is larger than the buffer is allocated.
	The buffer is memory of the caller, which gives it to each continuation. An alloca of the coroutine and
	a getelementptr into one are refused. Nothing checks a pointer that comes from an alloca in another way, such as with a
	select, or a global variable: opt can abort on them, or give a wrong program without an error."

	^ self
		  coroIdRetcon: 'llvm.coro.id.retcon'
		  buffer: bufferValue
		  align: alignInteger
		  prototype: prototypeNameOrValue
		  allocator: allocatorNameOrValue
		  deallocator: deallocatorNameOrValue
		  size: bytesInteger
		  continuationReturning: self currentFunction returnType
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroIdRetcon: aName buffer: bufferValue align: alignInteger prototype: prototypeNameOrValue allocator: allocatorNameOrValue deallocator: deallocatorNameOrValue size: bytesInteger continuationReturning: aTypeOrNil [

	| prototype allocator deallocator id |
	(bytesInteger isInteger and: [ bytesInteger >= 4 ]) ifFalse: [
		self error: 'The buffer must have at least the size of a pointer, got ' , bytesInteger printString ].
	self
		coroCheckAlign: alignInteger orZero: false;
		coroCheckPointer: bufferValue for: aName;
		coroCheckRetconBuffer: bufferValue;
		coroCheckNoOther: 'llvm.coro.id';
		coroCheckRetconResults.
	prototype := self coroFunction: prototypeNameOrValue for: aName.
	self coroCheckRetconPrototype: prototype returning: aTypeOrNil.
	allocator := self coroFunction: allocatorNameOrValue for: aName.
	self coroCheckRetconAllocator: allocator.
	deallocator := self
		               coroFunction: deallocatorNameOrValue
		               type: (LLVMType functionReturning: LLVMType void params: { LLVMType ptr })
		               for: aName.
	id := self
		      callIntrinsic: aName
		      returnType: LLVMType token
		      args: {
				      (LLVMValue i32: bytesInteger).
				      (LLVMValue i32: alignInteger).
				      bufferValue.
				      prototype.
				      allocator.
				      deallocator }
		      name: 'id'.
	self currentFunction
		addAttribute: 'presplitcoroutine';
		coroutinePrototype: (self coroTypeOfFunction: prototype).
	^ id
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroIdRetconOnce: bufferValue align: alignInteger prototype: prototypeNameOrValue allocator: allocatorNameOrValue deallocator: deallocatorNameOrValue size: bytesInteger [
	"Emit `@llvm.coro.id.retcon.once`, as coroIdRetcon:align:prototype:allocator:deallocator:size: for a coroutine that
	suspends exactly once. Its continuation runs to the end, so the prototype returns the final results, or void.
	Nothing here checks that there is a coroSuspendRetcon:, because the blocks can come in any order. Without one the
	module passes the verifier, and then opt aborts with 'Broken module found'."

	^ self
		  coroIdRetcon: 'llvm.coro.id.retcon.once'
		  buffer: bufferValue
		  align: alignInteger
		  prototype: prototypeNameOrValue
		  allocator: allocatorNameOrValue
		  deallocator: deallocatorNameOrValue
		  size: bytesInteger
		  continuationReturning: nil
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroIsAlloca: aValue [
	"Of the current function."

	^ (self currentFunction definitionOf: aValue) beginsWith: 'alloca '
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroIsInRamp [
	"Emit `@llvm.coro.is_in_ramp`: an i1, true in the first call of the coroutine and false once it was resumed or destroyed."

	self coroCheckIn: self coroIdNames for: 'llvm.coro.is_in_ramp'.
	^ self
		  callIntrinsic: 'llvm.coro.is_in_ramp'
		  returnType: LLVMType i1
		  args: {  }
		  name: 'ramp'
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroNoop [
	"Emit `@llvm.coro.noop`: the handle of a coroutine that does nothing when it is resumed or destroyed."

	^ self
		  callIntrinsic: 'llvm.coro.noop'
		  returnType: LLVMType ptr
		  args: {  }
		  name: 'noop'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroPrepare: aFunctionNameOrValue for: aName [

	| function |
	function := self coroFunction: aFunctionNameOrValue for: aName.
	self coroTypeOfFunction: function.
	^ self
		  callIntrinsic: aName
		  returnType: LLVMType ptr
		  args: { function }
		  name: 'prepared'
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroPrepareAsync: aFunctionNameOrValue [
	"Emit `@llvm.coro.prepare.async`: the address of an async coroutine of this module, to call it with. The reason is the
	same as for coroPrepareRetcon:."

	^ self coroPrepare: aFunctionNameOrValue for: 'llvm.coro.prepare.async'
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroPrepareRetcon: aFunctionNameOrValue [
	"Emit `@llvm.coro.prepare.retcon`: the address of a coroutine for callIndirect:returnType:paramTypes:args:, which
	LLVM cannot look into before the coroutine is split. Call every returned-continuation coroutine of the same module so:
	the unsplit one ends in unreachable, and default<O2> deletes what follows a direct call as never reached."

	^ self coroPrepare: aFunctionNameOrValue for: 'llvm.coro.prepare.retcon'
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroPromise: handleValue align: alignInteger [
	"Emit `@llvm.coro.promise`: the address of the promise of a switched-resume coroutine. The alignment must be the one of
	the alloca that the coroutine gave to coroIdAlign:promise:."

	^ self coroPromise: handleValue align: alignInteger from: false name: 'promise'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroPromise: pointerValue align: alignInteger from: aBoolean name: aName [
	"LLVM computes the distance between the two with a sign, so the largest power of two is 2 ** 30."

	self
		coroCheckPointer: pointerValue for: 'llvm.coro.promise';
		coroCheckAlign: alignInteger orZero: false upTo: (1 bitShift: 30).
	^ self
		  callIntrinsic: 'llvm.coro.promise'
		  returnType: LLVMType ptr
		  args: {
				  pointerValue.
				  (LLVMValue i32: alignInteger).
				  (LLVMValue i1: aBoolean) }
		  name: aName
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroResume: handleValue [
	"Emit `@llvm.coro.resume`: continue a switched-resume coroutine, which must be suspended and not at its final suspend."

	^ self coroVoidIntrinsic: 'llvm.coro.resume' pointer: handleValue
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroSave: handleValue [
	"Emit `@llvm.coro.save` and answer its token for coroSuspend:final:. From here on the coroutine may be resumed, even by
	another thread before the suspend is reached."

	self
		coroCheckIn: #( 'llvm.coro.id' ) for: 'llvm.coro.save';
		coroCheckPointer: handleValue for: 'llvm.coro.save'.
	^ self
		  callIntrinsic: 'llvm.coro.save'
		  returnType: LLVMType token
		  args: { handleValue }
		  name: 'save'
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroSize: anIntegerType [
	"Emit `@llvm.coro.size`: the bytes that the coroutine frame needs as an i32 or i64, a constant once the coroutine is split."

	^ self coroFrameConstant: 'size' type: anIntegerType
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> coroSubfunctionAddress: handleValue index: anInteger [
	"Emit `@llvm.coro.subfn.addr`: the address of the resume (0) or destroy (1) function void (ptr) of a suspended coroutine.
	Internal: LLVM makes it from coroResume: and coroDestroy:, and a frontend should use these."

	self coroCheckPointer: handleValue for: 'llvm.coro.subfn.addr'.
	(anInteger = 0 or: [ anInteger = 1 ]) ifFalse: [
		self error: 'The index must be 0 (resume) or 1 (destroy), got ' , anInteger printString ].
	^ self
		  callIntrinsic: 'llvm.coro.subfn.addr'
		  returnType: LLVMType ptr
		  args: {
				  handleValue.
				  (LLVMValue i8: anInteger) }
		  name: 'subfn'
]

{ #category : 'coroutines - switched-resume' }
LLVMIRBuilder >> coroSuspend: saveTokenOrNil final: aBoolean [
	"Emit `@llvm.coro.suspend` of a switched-resume coroutine. The i8 that it answers goes into a switch: 0 resumed,
	1 destroyed, anything else (the default) suspended. Without a save token the state is saved here, and a token is for one suspend.
	At the final suspend, one for each coroutine, coroDone: becomes true and only destroying is allowed."

	self coroCheckIn: #( 'llvm.coro.id' ) for: 'llvm.coro.suspend'.
	saveTokenOrNil ifNotNil: [ self coroCheckToken: saveTokenOrNil from: #( 'llvm.coro.save' ) for: 'llvm.coro.suspend' ].
	self coroCheckBoolean: aBoolean for: 'llvm.coro.suspend'.
	(saveTokenOrNil isNotNil and: [ self currentFunction hasCall: 'llvm.coro.suspend(' with: '(' , saveTokenOrNil typedOperand , ',' ]) ifTrue: [
		self error: 'The ' , saveTokenOrNil typedOperand , ' already has its llvm.coro.suspend' ].
	(aBoolean and: [ self currentFunction hasCall: 'llvm.coro.suspend(' with: ', i1 true)' ]) ifTrue: [
		self error: 'Function ' , self currentFunction name , ' already has a final llvm.coro.suspend' ].
	^ self
		  callIntrinsic: 'llvm.coro.suspend'
		  returnType: LLVMType i8
		  args: {
				  (saveTokenOrNil ifNil: [ LLVMValue noneToken ]).
				  (LLVMValue i1: aBoolean) }
		  name: 'susp'
]

{ #category : 'coroutines - async' }
LLVMIRBuilder >> coroSuspendAsync: resumeValue projection: projectionNameOrValue tailCall: functionNameOrValue args: args resumedWith: typesArray contextIndex: zeroBasedIndex [
	"Emit `@llvm.coro.suspend.async`: leave the coroutine with a tail call of the function with args. resumeValue is from
	coroAsyncResume. Calling it continues the coroutine; typesArray is what it takes, and the struct answered here holds
	these values. The one at zeroBasedIndex is a context, from which the projection, a function ptr (ptr), finds the
	context of this coroutine."

	| name projection function type |
	name := 'llvm.coro.suspend.async'.
	self coroCheckIn: #( 'llvm.coro.id.async' ) for: name.
	((self currentFunction definitionOf: resumeValue) beginsWith: 'call ptr @llvm.coro.async.resume()') ifFalse: [
		self error: name , ' needs the value of llvm.coro.async.resume, got ' , resumeValue typedOperand ].
	projection := self
		              coroFunction: projectionNameOrValue
		              type: (LLVMType functionReturning: LLVMType ptr params: { LLVMType ptr })
		              for: name.
	(zeroBasedIndex isInteger and: [
		 (zeroBasedIndex between: 0 and: typesArray size - 1) and: [ (typesArray at: zeroBasedIndex + 1) isPointer ] ]) ifFalse: [
		self error: 'The context must be a ptr among the values of the resume, got index ' , zeroBasedIndex printString ].
	function := self coroFunction: functionNameOrValue for: name.
	self coroCheckTailCall: function args: args resumedWith: typesArray asArray for: name.
	type := LLVMType struct: typesArray.
	^ self
		  callVariadicIntrinsic: name , '.' , type intrinsicSuffix
		  fixedParamTypes: { LLVMType i32. LLVMType ptr. LLVMType ptr }
		  returnType: type
		  args: {
				  (LLVMValue i32: zeroBasedIndex).
				  resumeValue.
				  projection.
				  function } , args
		  name: 'susp'
]

{ #category : 'coroutines - returned continuation' }
LLVMIRBuilder >> coroSuspendRetcon: valuesArray [
	"Emit `@llvm.coro.suspend.retcon`: return the next continuation and the values to the caller. It answers what the resume
	passes after the buffer: an integer that is not 0 to unwind or, if the prototype takes more, a struct of that and the rest.
	A coroutine with coroIdRetconOnce:... must suspend exactly once on each path, which nothing here checks. LLVM accepts a
	second suspend, but there the first continuation ends in unreachable, and nobody gets the second one. On a path
	without a suspend opt crashes."

	| name resumed type |
	name := 'llvm.coro.suspend.retcon'.
	self
		coroCheckIn: #( 'llvm.coro.id.retcon' 'llvm.coro.id.retcon.once' ) for: name;
		coroCheckValues: valuesArray types: (self coroFieldsOf: self currentFunction returnType) allButFirst for: name.
	resumed := self currentFunction coroutinePrototype
		           ifNil: [ { LLVMType i1 } ]
		           ifNotNil: [ :prototype | prototype paramTypes allButFirst ].
	type := resumed size = 1
		        ifTrue: [ resumed first ]
		        ifFalse: [ LLVMType struct: resumed ].
	^ self callVariadicIntrinsic: name , '.' , type intrinsicSuffix fixedParamTypes: {  } returnType: type args: valuesArray name: 'susp'
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroTypeOfFunction: aGlobal [
	"The type, or nil when the module has the declaration only as text."

	^ self currentModule
		  functionTypeOf: aGlobal name
		  ifAbsent: [ self error: 'Declare or define ' , aGlobal irOperand , ' first' ]
]

{ #category : 'private - coroutines' }
LLVMIRBuilder >> coroVoidIntrinsic: aName pointer: aValue [

	self coroCheckPointer: aValue for: aName.
	^ self
		  callIntrinsic: aName
		  returnType: LLVMType void
		  args: { aValue }
		  name: ''
]

{ #category : 'private' }
LLVMIRBuilder >> emitCallTarget: calleeStr callingConv: ccOrNil signatureType: fnTypeOrNil returnType: aReturnType args: argsArray attributes: attributesOrNil name: prefixString [

	| argStr typeStr ccPrefix line reg |
	argStr := String streamContents: [ :s |
		          argsArray withIndexDo: [ :arg :i |
			          i > 1 ifTrue: [ s nextPutAll: ', ' ].
			          s nextPutAll: arg typedOperand ] ].
	typeStr := fnTypeOrNil
		           ifNil: [ aReturnType irString ]
		           ifNotNil: [ fnTypeOrNil irString ].
	ccPrefix := (ccOrNil notNil and: [ ccOrNil isNotEmpty ])
		            ifTrue: [ ccOrNil , ' ' ]
		            ifFalse: [ '' ].
	line := 'call ' , ccPrefix , typeStr , ' ' , calleeStr , '(' , argStr , ')'.
	attributesOrNil ifNotNil: [ line := line , ' ' , attributesOrNil ].
	aReturnType isVoid ifTrue: [
		currentBlock addInstruction: line.
		^ nil ].
	reg := self newRegisterPrefixed: prefixString type: aReturnType.
	currentBlock addInstruction: reg irOperand , ' = ' , line.
	^ reg
]

{ #category : 'accessing' }
LLVMIRBuilder >> emitInvariantGroupOnSpurHeaders [

	^ emitInvariantGroupOnSpurHeaders == true
]

{ #category : 'accessing' }
LLVMIRBuilder >> emitInvariantGroupOnSpurHeaders: aBoolean [

	emitInvariantGroupOnSpurHeaders := aBoolean == true
]

{ #category : 'accessing' }
LLVMIRBuilder >> emitNoundefOnTbaaLoads [

	^ emitNoundefOnTbaaLoads == true
]

{ #category : 'accessing' }
LLVMIRBuilder >> emitNoundefOnTbaaLoads: aBoolean [

	emitNoundefOnTbaaLoads := aBoolean == true
]

{ #category : 'memory' }
LLVMIRBuilder >> alloca: anLLVMType align: alignInteger [

	^ self alloca: anLLVMType name: 'slot' align: alignInteger
]

{ #category : 'memory' }
LLVMIRBuilder >> alloca: anLLVMType name: aNameString align: alignInteger [

	| reg line |
	reg := self newRegisterNamed: aNameString type: LLVMType ptr.
	line := String streamContents: [ :s |
		        s
			        nextPutAll: reg irOperand;
			        nextPutAll: ' = alloca ';
			        nextPutAll: anLLVMType irString.
		        alignInteger ifNotNil: [
			        s
				        nextPutAll: ', align ';
				        print: alignInteger ] ].
	currentBlock addInstruction: line.
	^ reg
]

{ #category : 'memory' }
LLVMIRBuilder >> entryAlloca: anLLVMType name: aNameString align: alignInteger [
	"Emit a static alloca at the beginning of the current function's entry block so it dominates all uses and promotes under mem2reg."

	| reg line entryBlk |
	reg := self newRegisterNamed: aNameString type: LLVMType ptr.
	line := String streamContents: [ :s |
		        s
			        nextPutAll: reg irOperand;
			        nextPutAll: ' = alloca ';
			        nextPutAll: anLLVMType irString.
		        alignInteger ifNotNil: [
			        s
				        nextPutAll: ', align ';
				        print: alignInteger ] ].
	entryBlk := self currentFunction blocks first.
	entryBlk addEntryAllocaInstruction: line.
	^ reg
]

{ #category : 'bitwise' }
LLVMIRBuilder >> and: lhsValue and: rhsValue [

	^ self binaryOp: 'and' lhs: lhsValue rhs: rhsValue name: 'and'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> and: lhsValue and: rhsValue name: prefixString [

	^ self binaryOp: 'and' lhs: lhsValue rhs: rhsValue name: prefixString
]

{ #category : 'bitwise' }
LLVMIRBuilder >> ashr: lhsValue by: rhsValue [

	^ self binaryOp: 'ashr' lhs: lhsValue rhs: rhsValue name: 'ashr'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> assume: condI1Value [

	(condI1Value notNil and: [ condI1Value type = LLVMType i1 ]) ifFalse: [
		self error:
			'assume: requires an i1 operand, got '
			, (condI1Value ifNil: [ 'nil' ] ifNotNil: [ condI1Value type irString ]) ].
	^ self
		  callIntrinsic: 'llvm.assume'
		  returnType: LLVMType void
		  paramTypes: { LLVMType i1 }
		  args: { condI1Value }
		  name: 'assume'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> assumeAligned: ptrValue align: alignPowerOfTwo [

	| addr masked cond |
	(ptrValue notNil and: [ ptrValue type = LLVMType ptr ]) ifFalse: [
		self error:
			'assumeAligned:align: requires a ptr operand, got '
			, (ptrValue ifNil: [ 'nil' ] ifNotNil: [ ptrValue type irString ]) ].
	(alignPowerOfTwo isInteger and: [
		 alignPowerOfTwo >= 2 and: [ (alignPowerOfTwo bitAnd: alignPowerOfTwo - 1) = 0 ] ])
		ifFalse: [
			self error:
				'assumeAligned:align: requires a power-of-two alignment >= 2, got '
				, alignPowerOfTwo printString ].
	addr := self ptrToInt: ptrValue type: LLVMType i64.
	masked := self and: addr and: (LLVMValue i64: alignPowerOfTwo - 1).
	cond := self icmp: #eq lhs: masked rhs: (LLVMValue i64: 0).
	^ self assume: cond
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> assumeDereferenceable: ptrValue bytes: numBytes align: alignBytes [
	"Emit `@llvm.assume(i1 true) [ ""dereferenceable""(ptr %p, i64 numBytes), ""align""(ptr %p, i64 alignBytes) ]`."

	(ptrValue notNil and: [ ptrValue type = LLVMType ptr ]) ifFalse: [
		self error:
			'assumeDereferenceable:bytes:align: requires a ptr operand, got '
			, (ptrValue ifNil: [ 'nil' ] ifNotNil: [ ptrValue type irString ]) ].
	(numBytes isInteger and: [ numBytes >= 1 ]) ifFalse: [
		self error: 'assumeDereferenceable:bytes:align: requires positive byte count' ].
	(alignBytes isInteger and: [
		 alignBytes >= 1 and: [ (alignBytes bitAnd: alignBytes - 1) = 0 ] ]) ifFalse: [
		self error: 'assumeDereferenceable:bytes:align: requires power-of-two alignment' ].
	self currentModule
		declareFunction: 'llvm.assume'
		returnType: LLVMType void
		paramTypes: { LLVMType i1 }.
	currentBlock addInstruction:
		'call void @llvm.assume(i1 true) [ "dereferenceable"(ptr ' , ptrValue irOperand
		, ', i64 ' , numBytes asString , '), "align"(ptr ' , ptrValue irOperand
		, ', i64 ' , alignBytes asString , ') ]'.
	^ nil
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> assumeNonNull: ptrValue [

	| cond |
	(ptrValue notNil and: [ ptrValue type = LLVMType ptr ]) ifFalse: [
		self error:
			'assumeNonNull: requires a ptr operand, got '
			, (ptrValue ifNil: [ 'nil' ] ifNotNil: [ ptrValue type irString ]) ].
	cond := self icmp: #ne lhs: ptrValue rhs: LLVMValue nullPtr.
	^ self assume: cond
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> assumeSpurObjectPtr: ptrValue [
	"Verified non-immediate Spur64 heap pointers always have an 8-byte aligned, 8-byte base header."

	^ self assumeDereferenceable: ptrValue bytes: 8 align: 8
]

{ #category : 'control flow - structured' }
LLVMIRBuilder >> if: condValue then: aBlock [
	"Emit code that runs only when the i1 is true, and go on behind it. aBlock may emit basic blocks of its own, but must
	not end the last one: no ret: and no unreachable."

	| then next |
	then := self currentFunction appendBlock: 'then'.
	next := self currentFunction appendBlock: 'next'.
	self
		condBr: condValue then: then else: next;
		positionAtEnd: then.
	aBlock value.
	self
		br: next;
		positionAtEnd: next
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> launderInvariantGroupPtr: ptrValue [
	"Emit `@llvm.launder.invariant.group.p0(ptr)` when Spur64 header invariant groups are active; no-op otherwise."

	self emitInvariantGroupOnSpurHeaders ifFalse: [ ^ ptrValue ].
	^ self
		  callIntrinsic: 'llvm.launder.invariant.group.p0'
		  returnType: LLVMType ptr
		  paramTypes: { LLVMType ptr }
		  args: { ptrValue }
		  name: 'lig'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> launderInvariantGroupOop: oopI64Value [
	"Launder a reloaded 64-bit Spur64 Oop across a safepoint (`become:` / `changeClassTo:`) when header `!invariant.group` is active."

	| rawPtr launderedPtr |
	self emitInvariantGroupOnSpurHeaders ifFalse: [ ^ oopI64Value ].
	rawPtr := self intToPtr: oopI64Value type: LLVMType ptr.
	launderedPtr := self launderInvariantGroupPtr: rawPtr.
	^ self ptrToInt: launderedPtr type: LLVMType i64
]

{ #category : 'coroutines - handles' }
LLVMIRBuilder >> load: anLLVMType fromPromiseOf: handleValue align: alignInteger [
	"The value in the promise of a suspended coroutine. Type and alignment have to be those of its
	LLVMCoroutine>>promise:align:, which nobody checks."

	^ self load: anLLVMType from: (self coroPromise: handleValue align: alignInteger) align: alignInteger
]

{ #category : 'calls' }
LLVMIRBuilder >> printLine: aString [
	"Emit a printf of the text, which has no %, and a line end."

	self printLine: aString with: {  }
]

{ #category : 'calls' }
LLVMIRBuilder >> printLine: aFormat with: aCollection [
	"Emit a printf of the format and a line end. The values are i32, or i1 that show as 0 or 1, with a %d for each."

	| letters text values |
	letters := aFormat select: [ :each | each isAlphaNumeric and: [ each asInteger < 128 ] ].
	text := self currentModule globalText: aFormat , String lf named: 'text.' , letters.
	values := aCollection collect: [ :each |
		          each type = LLVMType i1 ifTrue: [ self zext: each to: LLVMType i32 ] ifFalse: [ each ] ].
	self currentModule declareVariadicFunction: 'printf' returnType: LLVMType i32 paramTypes: { LLVMType ptr }.
	self
		callVariadic: 'printf'
		fixedParamTypes: { LLVMType ptr }
		returnType: LLVMType i32
		args: { text } , values
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> stripInvariantGroupPtr: ptrValue [
	"Emit `@llvm.strip.invariant.group.p0(ptr)` for pointer identity comparisons when Spur64 header invariant groups are active."

	self emitInvariantGroupOnSpurHeaders ifFalse: [ ^ ptrValue ].
	^ self
		  callIntrinsic: 'llvm.strip.invariant.group.p0'
		  returnType: LLVMType ptr
		  paramTypes: { LLVMType ptr }
		  args: { ptrValue }
		  name: 'sig'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> stripInvariantGroupOop: oopI64Value [
	"Strip `!invariant.group` provenance before Oop identity comparison (`==` / `~~`) so GVN branch equality never bypasses post-safepoint laundering."

	| rawPtr strippedPtr |
	self emitInvariantGroupOnSpurHeaders ifFalse: [ ^ oopI64Value ].
	rawPtr := self intToPtr: oopI64Value type: LLVMType ptr.
	strippedPtr := self stripInvariantGroupPtr: rawPtr.
	^ self ptrToInt: strippedPtr type: LLVMType i64
]

{ #category : 'private' }
LLVMIRBuilder >> binaryOp: opString lhs: lhsValue rhs: rhsValue name: prefixString [

	| reg |
	reg := self newRegisterPrefixed: prefixString type: lhsValue type.
	currentBlock addInstruction:
		reg irOperand , ' = ' , opString , ' ' , lhsValue type irString , ' '
		, lhsValue irOperand , ', ' , rhsValue irOperand.
	^ reg
]

{ #category : 'casts' }
LLVMIRBuilder >> bitcast: aValue to: targetType [

	^ self castOp: 'bitcast' value: aValue to: targetType name: 'bc'
]

{ #category : 'private' }
LLVMIRBuilder >> blockLabelOf: aBlockOrLabelString [

	| rawName |
	aBlockOrLabelString isString ifFalse: [ ^ aBlockOrLabelString labelOperand ].
	rawName := (aBlockOrLabelString beginsWith: '%')
		           ifTrue: [ aBlockOrLabelString allButFirst ]
		           ifFalse: [ aBlockOrLabelString ].
	^ '%' , (LLVMIRPrinter formatIdentifier: rawName)
]

{ #category : 'terminators' }
LLVMIRBuilder >> br: aTargetBlock [

	currentBlock addTerminator: 'br label ' , (self blockLabelOf: aTargetBlock)
]

{ #category : 'terminators' }
LLVMIRBuilder >> br: aTargetBlock loopMetadata: metadataIdOrNil [

	| line |
	metadataIdOrNil ifNil: [ ^ self br: aTargetBlock ].
	line := 'br label ' , (self blockLabelOf: aTargetBlock) , ', !llvm.loop !'
	        , metadataIdOrNil asString.
	currentBlock addTerminator: line
]

{ #category : 'calls' }
LLVMIRBuilder >> call: fnNameOrValue returnType: aReturnType args: argsArray [

	^ self
		  call: fnNameOrValue
		  returnType: aReturnType
		  args: argsArray
		  name: 'call'
]

{ #category : 'calls' }
LLVMIRBuilder >> call: fnNameOrValue returnType: aReturnType args: argsArray name: prefixString [

	^ self
		  emitCallTarget: (self calleeOperandStringFor: fnNameOrValue)
		  callingConv: (self callingConvForCallee: fnNameOrValue)
		  signatureType: nil
		  returnType: aReturnType
		  args: argsArray
		  name: prefixString
]

{ #category : 'calls' }
LLVMIRBuilder >> callVariadic: fnNameOrValue fixedParamTypes: paramTypesArray returnType: aReturnType args: argsArray [

	^ self
		  callVariadic: fnNameOrValue
		  fixedParamTypes: paramTypesArray
		  returnType: aReturnType
		  args: argsArray
		  name: 'call'
]

{ #category : 'calls' }
LLVMIRBuilder >> callVariadic: fnNameOrValue fixedParamTypes: paramTypesArray returnType: aReturnType args: argsArray name: prefixString [

	| fnType |
	argsArray size >= paramTypesArray size ifFalse: [
		self error:
			'callVariadic: args count (' , argsArray size asString
			, ') must be >= fixedParamTypes count (' , paramTypesArray size asString , ')' ].
	fnType := LLVMType
		          functionReturning: aReturnType
		          params: paramTypesArray
		          isVarArg: true.
	^ self
		  emitCallTarget: (self calleeOperandStringFor: fnNameOrValue)
		  callingConv: (self callingConvForCallee: fnNameOrValue)
		  signatureType: fnType
		  returnType: aReturnType
		  args: argsArray
		  name: prefixString
]

{ #category : 'private' }
LLVMIRBuilder >> calleeOperandStringFor: fnNameOrValue [

	^ fnNameOrValue isString
		  ifTrue: [ '@' , (LLVMIRPrinter formatIdentifier: fnNameOrValue) ]
		  ifFalse: [
			  (fnNameOrValue respondsTo: #irOperand)
				  ifTrue: [ fnNameOrValue irOperand ]
				  ifFalse: [ '@' , (LLVMIRPrinter formatIdentifier: fnNameOrValue name) ] ]
]

{ #category : 'private' }
LLVMIRBuilder >> callingConvForCallee: fnNameOrValue [

	| mod fnName |
	fnNameOrValue ifNil: [ ^ nil ].
	(fnNameOrValue respondsTo: #callingConv) ifTrue: [
		| directCc |
		directCc := fnNameOrValue callingConv.
		(directCc notNil and: [ directCc isNotEmpty ]) ifTrue: [ ^ directCc ] ].
	mod := currentBlock ifNotNil: [ self currentModule ].
	(mod notNil and: [ mod respondsTo: #callingConvForDeclaredFunction: ]) ifFalse: [ ^ nil ].
	fnName := fnNameOrValue isString
		          ifTrue: [ fnNameOrValue ]
		          ifFalse: [
			          ((fnNameOrValue respondsTo: #kind) and: [ fnNameOrValue kind == #global ])
				          ifTrue: [ fnNameOrValue name ]
				          ifFalse: [ nil ] ].
	fnName ifNil: [ ^ nil ].
	^ mod callingConvForDeclaredFunction: fnName
]

{ #category : 'calls' }
LLVMIRBuilder >> callIndirect: fnPtrValue returnType: aReturnType paramTypes: aParamTypesArray args: argsArray [

	^ self
		  callIndirect: fnPtrValue
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  args: argsArray
		  name: 'call'
]

{ #category : 'calls' }
LLVMIRBuilder >> callIndirect: fnPtrValue returnType: aReturnType paramTypes: aParamTypesArray args: argsArray name: prefixString [

	^ self
		  callIndirect: fnPtrValue
		  callingConv: nil
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  args: argsArray
		  name: prefixString
]

{ #category : 'private' }
LLVMIRBuilder >> callIntrinsic: aName returnType: aType args: args name: aPrefix [
	"The parameters of the intrinsic have the types of the arguments."

	^ self
		  callIntrinsic: aName
		  returnType: aType
		  paramTypes: (args collect: [ :each | each type ])
		  args: args
		  name: aPrefix
]

{ #category : 'private' }
LLVMIRBuilder >> callIntrinsic: intrNameString returnType: aReturnType paramTypes: aParamTypesArray args: argsArray name: prefixString [

	self currentModule
		declareFunction: intrNameString
		returnType: aReturnType
		paramTypes: aParamTypesArray.
	^ self
		  call: intrNameString
		  returnType: aReturnType
		  args: argsArray
		  name: prefixString
]

{ #category : 'private' }
LLVMIRBuilder >> castOp: opString value: aValue to: targetType name: prefixString [

	| reg |
	reg := self newRegisterPrefixed: prefixString type: targetType.
	currentBlock addInstruction:
		reg irOperand , ' = ' , opString , ' ' , aValue typedOperand , ' to '
		, targetType irString.
	^ reg
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> coerceMatrixElementType: anLLVMTypeOrSymbol [

	| sym |
	(anLLVMTypeOrSymbol isKindOf: LLVMType) ifTrue: [
		(anLLVMTypeOrSymbol isFloatingPoint or: [ anLLVMTypeOrSymbol isInteger ])
			ifTrue: [ ^ anLLVMTypeOrSymbol ].
		self error:
			'Matrix element type must be a scalar floating-point or integer LLVMType, got '
			, anLLVMTypeOrSymbol irString ].
	(anLLVMTypeOrSymbol isSymbol or: [ anLLVMTypeOrSymbol isString ]) ifTrue: [
		sym := anLLVMTypeOrSymbol asSymbol.
		(sym == #f32 or: [ sym == #float ]) ifTrue: [ ^ LLVMType float ].
		(sym == #f64 or: [ sym == #double ]) ifTrue: [ ^ LLVMType double ].
		sym == #i8 ifTrue: [ ^ LLVMType i8 ].
		sym == #i16 ifTrue: [ ^ LLVMType i16 ].
		sym == #i32 ifTrue: [ ^ LLVMType i32 ].
		sym == #i64 ifTrue: [ ^ LLVMType i64 ] ].
	self error:
		'Unsupported matrix element type: ' , anLLVMTypeOrSymbol printString
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBr: condValue then: thenBlock else: elseBlock [

	self
		condBr: condValue
		then: thenBlock
		else: elseBlock
		suffix: ''
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBr: condValue then: thenBlock else: elseBlock branchWeights: metadataIdOrNil [

	| suffix |
	suffix := metadataIdOrNil
		          ifNil: [ '' ]
		          ifNotNil: [ :id | ', !prof !' , id asString ].
	self
		condBr: condValue
		then: thenBlock
		else: elseBlock
		suffix: suffix
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBr: condValue then: thenBlock else: elseBlock branchWeights: profIdOrNil loopMetadata: loopMetaIdOrNil [

	| suffix |
	suffix := String streamContents: [ :s |
		          profIdOrNil ifNotNil: [ :pid |
			          s
				          nextPutAll: ', !prof !';
				          print: pid ].
		          loopMetaIdOrNil ifNotNil: [ :lid |
			          s
				          nextPutAll: ', !llvm.loop !';
				          print: lid ] ].
	self
		condBr: condValue
		then: thenBlock
		else: elseBlock
		suffix: suffix
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBr: condValue then: thenBlock else: elseBlock loopMetadata: metadataIdOrNil [

	| suffix |
	suffix := metadataIdOrNil
		          ifNil: [ '' ]
		          ifNotNil: [ :id | ', !llvm.loop !' , id asString ].
	self
		condBr: condValue
		then: thenBlock
		else: elseBlock
		suffix: suffix
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBr: condValue trueBlock: tBlk falseBlock: fBlk prof: profIdOrNil [

	self
		condBr: condValue
		then: tBlk
		else: fBlk
		branchWeights: profIdOrNil
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBr: condValue trueBlock: trueBlk falseBlock: falseBlk unpredictable: aBoolean [

	| suffix |
	suffix := aBoolean == true
		          ifTrue: [
			          self currentModule
				          ifNil: [ '' ]
				          ifNotNil: [ :m | ', !unpredictable !' , m ensureUnpredictableId asString ] ]
		          ifFalse: [ '' ].
	self
		condBr: condValue
		then: trueBlk
		else: falseBlk
		suffix: suffix
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBrLikely: condValue trueBlock: tBlk falseBlock: fBlk [

	self
		condBr: condValue
		then: tBlk
		else: fBlk
		branchWeights: (self currentModule ifNotNil: [ :m | m ensureLikelyBranchWeightsId ])
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBrUnlikely: condValue trueBlock: tBlk falseBlock: fBlk [

	self
		condBr: condValue
		then: tBlk
		else: fBlk
		branchWeights: (self currentModule ifNotNil: [ :m | m ensureUnlikelyBranchWeightsId ])
]

{ #category : 'private' }
LLVMIRBuilder >> condBr: condValue then: thenBlock else: elseBlock suffix: suffixString [

	currentBlock addTerminator:
		'br i1 ' , condValue irOperand , ', label ' , (self blockLabelOf: thenBlock)
		, ', label ' , (self blockLabelOf: elseBlock) , suffixString
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> ctlz64: aValue isZeroPoison: aBoolean [

	(aValue notNil and: [ aValue type = LLVMType i64 ]) ifFalse: [
		self error:
			'ctlz64:isZeroPoison: requires an i64 operand, got '
			, (aValue ifNil: [ 'nil' ] ifNotNil: [ aValue type irString ]) ].
	(aBoolean == true or: [ aBoolean == false ]) ifFalse: [
		self error: 'ctlz64:isZeroPoison: requires a Boolean flag, got ' , aBoolean printString ].
	^ self
		  callIntrinsic: 'llvm.ctlz.i64'
		  returnType: LLVMType i64
		  paramTypes: {
				  LLVMType i64.
				  LLVMType i1 }
		  args: {
				  aValue.
				  LLVMValue i1: aBoolean }
		  name: 'ctlz'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> ctpop64: aValue [

	(aValue notNil and: [ aValue type = LLVMType i64 ]) ifFalse: [
		self error:
			'ctpop64: requires an i64 operand, got '
			, (aValue ifNil: [ 'nil' ] ifNotNil: [ aValue type irString ]) ].
	^ self
		  callIntrinsic: 'llvm.ctpop.i64'
		  returnType: LLVMType i64
		  paramTypes: { LLVMType i64 }
		  args: { aValue }
		  name: 'ctpop'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> cttz64: aValue isZeroPoison: aBoolean [

	(aValue notNil and: [ aValue type = LLVMType i64 ]) ifFalse: [
		self error:
			'cttz64:isZeroPoison: requires an i64 operand, got '
			, (aValue ifNil: [ 'nil' ] ifNotNil: [ aValue type irString ]) ].
	(aBoolean == true or: [ aBoolean == false ]) ifFalse: [
		self error: 'cttz64:isZeroPoison: requires a Boolean flag, got ' , aBoolean printString ].
	^ self
		  callIntrinsic: 'llvm.cttz.i64'
		  returnType: LLVMType i64
		  paramTypes: {
				  LLVMType i64.
				  LLVMType i1 }
		  args: {
				  aValue.
				  LLVMValue i1: aBoolean }
		  name: 'cttz'
]

{ #category : 'accessing' }
LLVMIRBuilder >> currentBlock [

	^ currentBlock
]

{ #category : 'debug info' }
LLVMIRBuilder >> clearDebugLocation [

	self currentDebugLocationId: nil
]

{ #category : 'debug info' }
LLVMIRBuilder >> currentDebugLocationId [

	^ currentDebugLocationId
]

{ #category : 'debug info' }
LLVMIRBuilder >> currentDebugLocationId: anIntegerOrNil [

	currentDebugLocationId := anIntegerOrNil.
	currentBlock ifNotNil: [ :blk | blk currentDebugLocationId: anIntegerOrNil ]
]

{ #category : 'debug info' }
LLVMIRBuilder >> dbgDeclareAlloca: ptrValue variableId: varMetaId locationId: locMetaId [
	"Declare `@llvm.dbg.declare` if needed and emit `call void @llvm.dbg.declare(metadata ptr %slot, metadata !varId, metadata !DIExpression()), !dbg !locId`."

	self currentModule
		declareFunction: 'llvm.dbg.declare'
		returnType: LLVMType void
		paramTypes: #( 'metadata' 'metadata' 'metadata' ).
	currentBlock addInstruction:
		'call void @llvm.dbg.declare(metadata ptr ' , ptrValue irOperand
		, ', metadata !' , varMetaId asString
		, ', metadata !DIExpression()), !dbg !' , locMetaId asString.
	^ nil
]

{ #category : 'accessing' }
LLVMIRBuilder >> currentFunction [

	^ currentBlock function
]

{ #category : 'accessing' }
LLVMIRBuilder >> currentModule [

	^ currentBlock function module
]

{ #category : 'private' }
LLVMIRBuilder >> emitCallTarget: calleeStr callingConv: ccOrNil signatureType: fnTypeOrNil returnType: aReturnType args: argsArray name: prefixString [

	^ self
		  emitCallTarget: calleeStr
		  callingConv: ccOrNil
		  signatureType: fnTypeOrNil
		  returnType: aReturnType
		  args: argsArray
		  attributes: nil
		  name: prefixString
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> expectI1: condValue expected: expectedBoolOrIntOrValue [

	| expectedVal |
	expectedVal := (expectedBoolOrIntOrValue == true or: [
		                expectedBoolOrIntOrValue == false or: [
			                expectedBoolOrIntOrValue isInteger ] ])
		               ifTrue: [ LLVMValue i1: expectedBoolOrIntOrValue ]
		               ifFalse: [ expectedBoolOrIntOrValue ].
	^ self
		  callIntrinsic: 'llvm.expect.i1'
		  returnType: LLVMType i1
		  paramTypes: {
				  LLVMType i1.
				  LLVMType i1 }
		  args: {
				  condValue.
				  expectedVal }
		  name: 'exp'
]

{ #category : 'vector' }
LLVMIRBuilder >> extractElement: vecValue index: indexValueOrInteger [

	| idxStr reg |
	vecValue type isVector ifFalse: [
		self error: 'extractElement: expects vector operand, got ' , vecValue type irString ].
	idxStr := indexValueOrInteger isInteger
		          ifTrue: [ 'i32 ' , indexValueOrInteger asString ]
		          ifFalse: [ indexValueOrInteger typedOperand ].
	reg := self newRegisterPrefixed: 'ext' type: vecValue type elementType.
	currentBlock addInstruction:
		reg irOperand , ' = extractelement ' , vecValue typedOperand , ', ' , idxStr.
	^ reg
]

{ #category : 'aggregates' }
LLVMIRBuilder >> extractValue: aggregateValue index: zeroBasedIndex [

	| elemType reg |
	elemType := aggregateValue type fieldTypeAt: zeroBasedIndex.
	reg := self newRegisterPrefixed: 'ev' type: elemType.
	currentBlock addInstruction:
		reg irOperand , ' = extractvalue ' , aggregateValue typedOperand , ', '
		, zeroBasedIndex asString.
	^ reg
]

{ #category : 'aggregates' }
LLVMIRBuilder >> extractValue: aggValue type: aggTypeString index: indexInteger resultType: resType name: prefixString [

	| typeStr reg |
	typeStr := aggTypeString isString
		           ifTrue: [ aggTypeString ]
		           ifFalse: [ aggTypeString irString ].
	reg := self newRegisterPrefixed: prefixString type: resType.
	currentBlock addInstruction:
		reg irOperand , ' = extractvalue ' , typeStr , ' ' , aggValue irOperand
		, ', ' , indexInteger asString.
	^ reg
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> fabsF64: aDoubleValue [

	^ self
		  callIntrinsic: 'llvm.fabs.f64'
		  returnType: LLVMType double
		  paramTypes: { LLVMType double }
		  args: { aDoubleValue }
		  name: 'fabs'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fadd: lhsValue and: rhsValue [

	^ self binaryOp: 'fadd' lhs: lhsValue rhs: rhsValue name: 'fadd'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fadd: lhsValue and: rhsValue fastMath: flagsOrNil [

	^ self
		  fpBinaryOp: 'fadd'
		  lhs: lhsValue
		  rhs: rhsValue
		  fastMath: flagsOrNil
		  name: 'fadd'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fadd: lhsValue and: rhsValue fastMathFlags: flagsOrNil [

	^ self
		  fadd: lhsValue
		  and: rhsValue
		  fastMath: flagsOrNil
]

{ #category : 'comparisons' }
LLVMIRBuilder >> fcmp: predicateSymbol lhs: lhsValue rhs: rhsValue [

	| pred resType reg |
	pred := predicateSymbol asSymbol.
	(#( oeq one olt ole ogt oge ord uno ueq une ult ule ugt uge false true ) includes: pred)
		ifFalse: [ self error: 'Invalid fcmp predicate: ' , predicateSymbol printString ].
	resType := lhsValue type isVector
		           ifTrue: [ LLVMType vector: LLVMType i1 length: lhsValue type vectorLength ]
		           ifFalse: [ LLVMType i1 ].
	reg := self newRegisterPrefixed: 'fcmp' type: resType.
	currentBlock addInstruction:
		reg irOperand , ' = fcmp ' , pred asString , ' ' , lhsValue type irString
		, ' ' , lhsValue irOperand , ', ' , rhsValue irOperand.
	^ reg
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fdiv: lhsValue and: rhsValue [

	^ self binaryOp: 'fdiv' lhs: lhsValue rhs: rhsValue name: 'fdiv'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fdiv: lhsValue and: rhsValue fastMath: flagsOrNil [

	^ self
		  fpBinaryOp: 'fdiv'
		  lhs: lhsValue
		  rhs: rhsValue
		  fastMath: flagsOrNil
		  name: 'fdiv'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fdiv: lhsValue and: rhsValue fastMathFlags: flagsOrNil [

	^ self
		  fdiv: lhsValue
		  and: rhsValue
		  fastMath: flagsOrNil
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> fmaF64: aValue mul: bValue add: cValue [

	^ self
		  callIntrinsic: 'llvm.fma.f64'
		  returnType: LLVMType double
		  paramTypes: {
				  LLVMType double.
				  LLVMType double.
				  LLVMType double }
		  args: {
				  aValue.
				  bValue.
				  cValue }
		  name: 'fma'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fmul: lhsValue and: rhsValue [

	^ self binaryOp: 'fmul' lhs: lhsValue rhs: rhsValue name: 'fmul'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fmul: lhsValue and: rhsValue fastMath: flagsOrNil [

	^ self
		  fpBinaryOp: 'fmul'
		  lhs: lhsValue
		  rhs: rhsValue
		  fastMath: flagsOrNil
		  name: 'fmul'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fmul: lhsValue and: rhsValue fastMathFlags: flagsOrNil [

	^ self
		  fmul: lhsValue
		  and: rhsValue
		  fastMath: flagsOrNil
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fneg: aValue [

	| reg |
	reg := self newRegisterPrefixed: 'fneg' type: aValue type.
	currentBlock addInstruction: reg irOperand , ' = fneg ' , aValue typedOperand.
	^ reg
]

{ #category : 'private' }
LLVMIRBuilder >> fpBinaryOp: opString lhs: lhsValue rhs: rhsValue fastMath: flagsOrNil name: prefixString [

	| normFlags fullOp lhsTy |
	(lhsValue notNil and: [ rhsValue notNil and: [ lhsValue type = rhsValue type ] ])
		ifFalse: [
			self error:
				opString , ' requires matching non-nil operand types, got '
				, (lhsValue ifNil: [ 'nil' ] ifNotNil: [ lhsValue type irString ]) , ' and '
				, (rhsValue ifNil: [ 'nil' ] ifNotNil: [ rhsValue type irString ]) ].
	lhsTy := lhsValue type.
	(lhsTy isFloatingPoint or: [ lhsTy isVector and: [ lhsTy elementType isFloatingPoint ] ])
		ifFalse: [
			self error:
				opString , ' requires floating-point scalar or vector operands, got '
				, lhsTy irString ].
	normFlags := self validateAndNormalizeFastMathFlags: flagsOrNil.
	fullOp := normFlags isEmpty
		          ifTrue: [ opString ]
		          ifFalse: [ opString , ' ' , normFlags ].
	^ self binaryOp: fullOp lhs: lhsValue rhs: rhsValue name: prefixString
]

{ #category : 'casts' }
LLVMIRBuilder >> fpext: aValue to: targetType [

	^ self castOp: 'fpext' value: aValue to: targetType name: 'fpext'
]

{ #category : 'casts' }
LLVMIRBuilder >> fptosi: aValue to: targetType [

	^ self castOp: 'fptosi' value: aValue to: targetType name: 'fptosi'
]

{ #category : 'casts' }
LLVMIRBuilder >> fptoui: aValue to: targetType [

	^ self castOp: 'fptoui' value: aValue to: targetType name: 'fptoui'
]

{ #category : 'casts' }
LLVMIRBuilder >> fptrunc: aValue to: targetType [

	^ self castOp: 'fptrunc' value: aValue to: targetType name: 'fptrunc'
]

{ #category : 'private' }
LLVMIRBuilder >> funnelShift: opName hi: hiValue low: loValue shift: shiftValueOrInt [

	| ty shiftVal |
	ty := hiValue type.
	shiftVal := shiftValueOrInt isInteger
		            ifTrue: [ LLVMValue constantInt: shiftValueOrInt type: ty ]
		            ifFalse: [ shiftValueOrInt ].
	^ self
		  callIntrinsic: 'llvm.' , opName , '.' , ty intrinsicSuffix
		  returnType: ty
		  paramTypes: {
				  ty.
				  ty.
				  ty }
		  args: {
				  hiValue.
				  loValue.
				  shiftVal }
		  name: opName
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> fshl: hiValue low: loValue shift: shiftValue [

	^ self
		  funnelShift: 'fshl'
		  hi: hiValue
		  low: loValue
		  shift: shiftValue
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> fshr: hiValue low: loValue shift: shiftValue [

	^ self
		  funnelShift: 'fshr'
		  hi: hiValue
		  low: loValue
		  shift: shiftValue
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fsub: lhsValue and: rhsValue [

	^ self binaryOp: 'fsub' lhs: lhsValue rhs: rhsValue name: 'fsub'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fsub: lhsValue and: rhsValue fastMath: flagsOrNil [

	^ self
		  fpBinaryOp: 'fsub'
		  lhs: lhsValue
		  rhs: rhsValue
		  fastMath: flagsOrNil
		  name: 'fsub'
]

{ #category : 'floating-point' }
LLVMIRBuilder >> fsub: lhsValue and: rhsValue fastMathFlags: flagsOrNil [

	^ self
		  fsub: lhsValue
		  and: rhsValue
		  fastMath: flagsOrNil
]

{ #category : 'terminators' }
LLVMIRBuilder >> unreachable [

	currentBlock addTerminator: 'unreachable'
]

{ #category : 'private' }
LLVMIRBuilder >> validateMatchingIntegerOperandsLhs: lhsValue rhs: rhsValue op: opLabel [

	| lhsTy |
	(lhsValue notNil and: [
		 rhsValue notNil and: [
			 (lhsValue isKindOf: LLVMValue) and: [
				 (rhsValue isKindOf: LLVMValue) and: [ lhsValue type = rhsValue type ] ] ] ])
		ifFalse: [
			self error:
				opLabel , ' requires matching non-nil LLVMValue operand types, got '
				, (lhsValue ifNil: [ 'nil' ] ifNotNil: [ lhsValue printString ]) , ' and '
				, (rhsValue ifNil: [ 'nil' ] ifNotNil: [ rhsValue printString ]) ].
	lhsTy := lhsValue type.
	(lhsTy isInteger or: [ lhsTy isVector and: [ lhsTy elementType isInteger ] ]) ifFalse: [
		self error:
			opLabel , ' requires scalar or vector integer operands, got ' , lhsTy irString ]
]

{ #category : 'memory' }
LLVMIRBuilder >> gepI8: basePtrValue offset: offsetValueOrInteger [

	^ self
		  gepTyped: LLVMType i8
		  ptr: basePtrValue
		  index: offsetValueOrInteger
]

{ #category : 'memory' }
LLVMIRBuilder >> gepI8InboundsNuw: ptrValue offset: nonNegOffsetIntOrValue [

	^ self
		  gepTypedInboundsNuw: LLVMType i8
		  ptr: ptrValue
		  index: nonNegOffsetIntOrValue
]

{ #category : 'memory' }
LLVMIRBuilder >> gepStruct: structType ptr: basePtrValue indices: indicesArray [

	| idxStr reg |
	idxStr := String streamContents: [ :s |
		          indicesArray withIndexDo: [ :idx :i |
			          i > 1 ifTrue: [ s nextPutAll: ', ' ].
			          idx isInteger
				          ifTrue: [
					          s
						          nextPutAll: 'i32 ';
						          print: idx ]
				          ifFalse: [ s nextPutAll: idx typedOperand ] ] ].
	reg := self newRegisterPrefixed: 'gep' type: LLVMType ptr.
	currentBlock addInstruction:
		reg irOperand , ' = getelementptr inbounds ' , structType irString
		, ', ptr ' , basePtrValue irOperand , ', ' , idxStr.
	^ reg
]

{ #category : 'memory' }
LLVMIRBuilder >> gepTyped: elementType ptr: basePtrValue index: indexValueOrInteger [

	| idxStr reg |
	idxStr := indexValueOrInteger isInteger
		          ifTrue: [ 'i64 ' , indexValueOrInteger asString ]
		          ifFalse: [ indexValueOrInteger typedOperand ].
	reg := self newRegisterPrefixed: 'gep' type: LLVMType ptr.
	currentBlock addInstruction:
		reg irOperand , ' = getelementptr inbounds ' , elementType irString
		, ', ptr ' , basePtrValue irOperand , ', ' , idxStr.
	^ reg
]

{ #category : 'memory' }
LLVMIRBuilder >> gepTypedInboundsNuw: elementType ptr: ptrValue index: nonNegIdxIntOrValue [

	| idxStr reg |
	(elementType isKindOf: LLVMType) ifFalse: [
		self error:
			'gepTypedInboundsNuw:ptr:index: requires an LLVMType elementType, got '
			, elementType printString ].
	(ptrValue notNil and: [ (ptrValue isKindOf: LLVMValue) and: [ ptrValue type = LLVMType ptr ] ])
		ifFalse: [
			self error:
				'gepTypedInboundsNuw:ptr:index: requires a ptr base operand, got '
				, (ptrValue ifNil: [ 'nil' ] ifNotNil: [ ptrValue printString ]) ].
	nonNegIdxIntOrValue isInteger
		ifTrue: [
			nonNegIdxIntOrValue < 0 ifTrue: [
				self error:
					'gepTypedInboundsNuw:ptr:index: requires a non-negative integer index, got '
					, nonNegIdxIntOrValue asString ].
			idxStr := 'i64 ' , nonNegIdxIntOrValue asString ]
		ifFalse: [
			((nonNegIdxIntOrValue isKindOf: LLVMValue) and: [ nonNegIdxIntOrValue type isInteger ])
				ifFalse: [
					self error:
						'gepTypedInboundsNuw:ptr:index: requires an integer index operand, got '
						, nonNegIdxIntOrValue printString ].
			(nonNegIdxIntOrValue isConstant and: [
				 nonNegIdxIntOrValue constantValue isInteger and: [
					 nonNegIdxIntOrValue constantValue < 0 ] ]) ifTrue: [
				self error:
					'gepTypedInboundsNuw:ptr:index: requires a non-negative constant index, got '
					, nonNegIdxIntOrValue constantValue asString ].
			idxStr := nonNegIdxIntOrValue typedOperand ].
	reg := self newRegisterPrefixed: 'gep' type: LLVMType ptr.
	currentBlock addInstruction:
		reg irOperand , ' = getelementptr inbounds nuw ' , elementType irString
		, ', ptr ' , ptrValue irOperand , ', ' , idxStr.
	^ reg
]

{ #category : 'comparisons' }
LLVMIRBuilder >> icmp: predicateSymbol lhs: lhsValue rhs: rhsValue [

	| resType reg |
	resType := lhsValue type isVector
		           ifTrue: [ LLVMType vector: LLVMType i1 length: lhsValue type vectorLength ]
		           ifFalse: [ LLVMType i1 ].
	reg := self newRegisterPrefixed: 'cmp' type: resType.
	currentBlock addInstruction:
		reg irOperand , ' = icmp ' , predicateSymbol asString , ' '
		, lhsValue type irString , ' ' , lhsValue irOperand , ', '
		, rhsValue irOperand.
	^ reg
]

{ #category : 'initialization' }
LLVMIRBuilder >> initialize [

	super initialize.
	address32 := false
]

{ #category : 'vector' }
LLVMIRBuilder >> insertElement: vecValue value: scalarValue index: indexValueOrInteger [

	| idxStr reg |
	vecValue type isVector ifFalse: [
		self error: 'insertElement: expects vector operand, got ' , vecValue type irString ].
	idxStr := indexValueOrInteger isInteger
		          ifTrue: [ 'i32 ' , indexValueOrInteger asString ]
		          ifFalse: [ indexValueOrInteger typedOperand ].
	reg := self newRegisterPrefixed: 'ins' type: vecValue type.
	currentBlock addInstruction:
		reg irOperand , ' = insertelement ' , vecValue typedOperand , ', '
		, scalarValue typedOperand , ', ' , idxStr.
	^ reg
]

{ #category : 'casts' }
LLVMIRBuilder >> intToPtr: intValue type: ptrType [

	(self address32 and: [
		 intValue type = LLVMType i64 and: [ ptrType = LLVMType ptr ] ]) ifTrue: [
		| a32 z64 |
		a32 := self castOp: 'trunc' value: intValue to: LLVMType i32 name: 'a32'.
		z64 := self castOp: 'zext' value: a32 to: LLVMType i64 name: 'z64'.
		^ self castOp: 'inttoptr' value: z64 to: ptrType name: 'i2p' ].
	^ self castOp: 'inttoptr' value: intValue to: ptrType name: 'i2p'
]

{ #category : 'private' }
LLVMIRBuilder >> intMinMaxIntrinsic: opName lhs: lhsValue rhs: rhsValue [

	| ty |
	ty := lhsValue type.
	^ self
		  callIntrinsic: 'llvm.' , opName , '.' , ty intrinsicSuffix
		  returnType: ty
		  paramTypes: {
				  ty.
				  ty }
		  args: {
				  lhsValue.
				  rhsValue }
		  name: opName
]

{ #category : 'private' }
LLVMIRBuilder >> emitLoad: anLLVMType from: ptrValue align: alignInteger volatile: isVolatile register: reg [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: isVolatile
		  tbaa: nil
		  register: reg
]

{ #category : 'private' }
LLVMIRBuilder >> emitLoad: anLLVMType from: ptrValue align: alignInteger volatile: isVolatile tbaa: tbaaIdOrNil register: reg [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: isVolatile
		  tbaa: tbaaIdOrNil
		  range: nil
		  invariant: false
		  register: reg
]

{ #category : 'private' }
LLVMIRBuilder >> emitLoad: anLLVMType from: ptrValue align: alignInteger volatile: isVolatile tbaa: tbaaIdOrNil range: rangeIdOrNil invariant: isInvariant register: reg [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: isVolatile
		  tbaa: tbaaIdOrNil
		  range: rangeIdOrNil
		  invariant: isInvariant
		  noundef: false
		  invariantGroup: false
		  register: reg
]

{ #category : 'private' }
LLVMIRBuilder >> emitLoad: anLLVMType from: ptrValue align: alignInteger volatile: isVolatile tbaa: tbaaIdOrNil range: rangeIdOrNil invariant: isInvariant noundef: isNoundef invariantGroup: isInvGroup register: reg [

	| mod tyStr canHaveNoundef effectiveNoundef effectiveInvGroup line |
	mod := self currentModule.
	tyStr := anLLVMType irString.
	canHaveNoundef := tyStr isNotEmpty and: [
		                  tyStr first ~= ${ and: [ tyStr first ~= $[ ] ].
	effectiveNoundef := mod notNil and: [
		                    isVolatile not and: [
			                    canHaveNoundef and: [
				                    isNoundef == true or: [
					                    self emitNoundefOnTbaaLoads and: [ tbaaIdOrNil notNil ] ] ] ] ].
	effectiveInvGroup := mod notNil and: [
		                     isVolatile not and: [
			                     isInvGroup == true or: [
				                     self emitInvariantGroupOnSpurHeaders and: [
					                     tbaaIdOrNil notNil and: [
						                     mod hasSpur64TbaaTree and: [
							                     tbaaIdOrNil = mod tbaaSpurHeaderId ] ] ] ] ] ].
	line := String streamContents: [ :s |
		        s
			        nextPutAll: reg irOperand;
			        nextPutAll: ' = load '.
		        isVolatile ifTrue: [ s nextPutAll: 'volatile ' ].
		        s
			        nextPutAll: tyStr;
			        nextPutAll: ', ptr ';
			        nextPutAll: ptrValue irOperand.
		        alignInteger ifNotNil: [
			        s
				        nextPutAll: ', align ';
				        print: alignInteger ].
		        tbaaIdOrNil ifNotNil: [ :tid |
			        s
				        nextPutAll: ', !tbaa !';
				        print: tid ].
		        rangeIdOrNil ifNotNil: [ :rid |
			        s
				        nextPutAll: ', !range !';
				        print: rid ].
		        (isInvariant == true and: [ mod notNil ]) ifTrue: [
			        s
				        nextPutAll: ', !invariant.load !';
				        print: mod ensureInvariantLoadId ].
		        effectiveInvGroup ifTrue: [
			        s
				        nextPutAll: ', !invariant.group !';
				        print: mod ensureInvariantGroupId ].
		        effectiveNoundef ifTrue: [
			        s
				        nextPutAll: ', !noundef !';
				        print: mod ensureNoundefId ] ].
	currentBlock addInstruction: line.
	^ reg
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue align: alignInteger [

	^ self
		  load: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: false
		  name: 'ld'
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue align: alignInteger exactName: exactNameString [

	^ self
		  load: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  name: exactNameString
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue align: alignInteger name: exactOrPrefixName [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: false
		  tbaa: nil
		  register: (self newRegisterNamed: exactOrPrefixName type: anLLVMType)
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue align: alignInteger tbaa: tbaaIdOrNil [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: false
		  tbaa: tbaaIdOrNil
		  register: (self newRegisterPrefixed: 'ld' type: anLLVMType)
]

{ #category : 'memory' }
LLVMIRBuilder >> load: aType from: ptrValue align: alignInt tbaa: tbaaIdOrNil range: rangeIdOrNil [

	^ self
		  emitLoad: aType
		  from: ptrValue
		  align: alignInt
		  volatile: false
		  tbaa: tbaaIdOrNil
		  range: rangeIdOrNil
		  invariant: false
		  register: (self newRegisterPrefixed: 'ld' type: aType)
]

{ #category : 'memory' }
LLVMIRBuilder >> loadInvariant: aType from: ptrValue align: alignInt tbaa: tbaaIdOrNil [

	^ self
		  emitLoad: aType
		  from: ptrValue
		  align: alignInt
		  volatile: false
		  tbaa: tbaaIdOrNil
		  range: nil
		  invariant: true
		  register: (self newRegisterPrefixed: 'ld' type: aType)
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue name: prefixString align: alignInteger tbaa: tbaaIdOrNil [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: false
		  tbaa: tbaaIdOrNil
		  register: (self newRegisterNamed: prefixString type: anLLVMType)
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue align: alignInteger volatile: isVolatile name: prefixString [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: isVolatile
		  tbaa: nil
		  register: (self newRegisterPrefixed: prefixString type: anLLVMType)
]

{ #category : 'memory' }
LLVMIRBuilder >> loadVolatile: anLLVMType from: ptrValue align: alignInteger [

	^ self
		  load: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: true
		  name: 'vld'
]

{ #category : 'memory' }
LLVMIRBuilder >> loadVolatile: anLLVMType from: ptrValue align: alignInteger tbaa: tbaaIdOrNil [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: true
		  tbaa: tbaaIdOrNil
		  register: (self newRegisterPrefixed: 'vld' type: anLLVMType)
]

{ #category : 'memory' }
LLVMIRBuilder >> loadVolatile: anLLVMType from: ptrValue align: alignInteger exactName: exactNameString [

	^ self
		  loadVolatile: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  name: exactNameString
]

{ #category : 'memory' }
LLVMIRBuilder >> loadVolatile: anLLVMType from: ptrValue align: alignInteger name: exactOrPrefixName [

	^ self
		  emitLoad: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: true
		  register: (self newRegisterNamed: exactOrPrefixName type: anLLVMType)
]

{ #category : 'bitwise' }
LLVMIRBuilder >> lshr: lhsValue by: rhsValue [

	^ self binaryOp: 'lshr' lhs: lhsValue rhs: rhsValue name: 'lshr'
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorLoad: ptrVal stride: strideVal rows: r cols: c elemType: elemTy [

	^ self
		  matrixColumnMajorLoad: ptrVal
		  stride: strideVal
		  rows: r
		  cols: c
		  elemType: elemTy
		  isVolatile: false
		  align: nil
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorLoad: ptrVal stride: strideVal rows: r cols: c elemType: elemTy align: alignOrNil [

	^ self
		  matrixColumnMajorLoad: ptrVal
		  stride: strideVal
		  rows: r
		  cols: c
		  elemType: elemTy
		  isVolatile: false
		  align: alignOrNil
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorLoad: ptrVal stride: strideVal rows: r cols: c elemType: elemTy isVolatile: volBool [

	^ self
		  matrixColumnMajorLoad: ptrVal
		  stride: strideVal
		  rows: r
		  cols: c
		  elemType: elemTy
		  isVolatile: volBool
		  align: nil
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorLoad: ptrVal stride: strideVal rows: r cols: c elemType: elemTy isVolatile: volBool align: alignOrNil [
	"Emit LLVM 23 `@llvm.matrix.column.major.load.v<RC><t>.<idxTy>(ptr [align N] %ptr, <idxTy> %stride, i1 %vol, i32 R, i32 C)` and auto-declare the intrinsic once on the enclosing module."

	| scalarTy idxTy strideOperand volOperand vecLen vecTy intrName ptrStr reg |
	self validateMatrixDimension: r named: 'rows'.
	self validateMatrixDimension: c named: 'cols'.
	self validateMatrixElementCount: r * c named: 'rows * cols'.
	self validateMatrixPointer: ptrVal.
	self validateMatrixAlign: alignOrNil.
	scalarTy := self coerceMatrixElementType: elemTy.
	idxTy := self matrixIndexType.
	strideOperand := self validateMatrixStride: strideVal forIndexType: idxTy minRows: r.
	volOperand := self validateMatrixVolatile: volBool.
	vecLen := r * c.
	vecTy := LLVMType vector: scalarTy length: vecLen.
	intrName := 'llvm.matrix.column.major.load.' , vecTy intrinsicSuffix , '.' , idxTy irString.
	self currentModule
		declareFunction: intrName
		returnType: vecTy
		paramTypes: {
				LLVMType ptr.
				idxTy.
				'i1 immarg'.
				'i32 immarg'.
				'i32 immarg' }.
	ptrStr := alignOrNil
		          ifNil: [ 'ptr ' , ptrVal irOperand ]
		          ifNotNil: [ 'ptr align ' , alignOrNil asString , ' ' , ptrVal irOperand ].
	reg := self newRegisterPrefixed: 'mload' type: vecTy.
	currentBlock addInstruction:
		reg irOperand , ' = call ' , vecTy irString , ' @' , intrName , '(' , ptrStr
		, ', ' , strideOperand typedOperand
		, ', ' , volOperand typedOperand
		, ', i32 ' , r asString
		, ', i32 ' , c asString , ')'.
	^ reg
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorStore: matVal to: ptrVal stride: strideVal rows: r cols: c elemType: elemTy [

	^ self
		  matrixColumnMajorStore: matVal
		  to: ptrVal
		  stride: strideVal
		  rows: r
		  cols: c
		  elemType: elemTy
		  isVolatile: false
		  align: nil
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorStore: matVal to: ptrVal stride: strideVal rows: r cols: c elemType: elemTy align: alignOrNil [

	^ self
		  matrixColumnMajorStore: matVal
		  to: ptrVal
		  stride: strideVal
		  rows: r
		  cols: c
		  elemType: elemTy
		  isVolatile: false
		  align: alignOrNil
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorStore: matVal to: ptrVal stride: strideVal rows: r cols: c elemType: elemTy isVolatile: volBool [

	^ self
		  matrixColumnMajorStore: matVal
		  to: ptrVal
		  stride: strideVal
		  rows: r
		  cols: c
		  elemType: elemTy
		  isVolatile: volBool
		  align: nil
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixColumnMajorStore: matVal to: ptrVal stride: strideVal rows: r cols: c elemType: elemTy isVolatile: volBool align: alignOrNil [
	"Emit LLVM 23 `@llvm.matrix.column.major.store.v<RC><t>.<idxTy>(<R*C x T> %mat, ptr [align N] %ptr, <idxTy> %stride, i1 %vol, i32 R, i32 C)` and auto-declare the intrinsic once on the enclosing module."

	| scalarTy idxTy strideOperand volOperand vecLen vecTy intrName ptrStr |
	self validateMatrixDimension: r named: 'rows'.
	self validateMatrixDimension: c named: 'cols'.
	self validateMatrixElementCount: r * c named: 'rows * cols'.
	self validateMatrixPointer: ptrVal.
	self validateMatrixAlign: alignOrNil.
	scalarTy := self coerceMatrixElementType: elemTy.
	vecLen := r * c.
	self
		validateMatrixVector: matVal
		expectedLength: vecLen
		elemType: scalarTy
		named: 'matVal'.
	idxTy := self matrixIndexType.
	strideOperand := self validateMatrixStride: strideVal forIndexType: idxTy minRows: r.
	volOperand := self validateMatrixVolatile: volBool.
	vecTy := LLVMType vector: scalarTy length: vecLen.
	intrName := 'llvm.matrix.column.major.store.' , vecTy intrinsicSuffix , '.' , idxTy irString.
	self currentModule
		declareFunction: intrName
		returnType: LLVMType void
		paramTypes: {
				vecTy.
				LLVMType ptr.
				idxTy.
				'i1 immarg'.
				'i32 immarg'.
				'i32 immarg' }.
	ptrStr := alignOrNil
		          ifNil: [ 'ptr ' , ptrVal irOperand ]
		          ifNotNil: [ 'ptr align ' , alignOrNil asString , ' ' , ptrVal irOperand ].
	currentBlock addInstruction:
		'call void @' , intrName , '(' , matVal typedOperand
		, ', ' , ptrStr
		, ', ' , strideOperand typedOperand
		, ', ' , volOperand typedOperand
		, ', i32 ' , r asString
		, ', i32 ' , c asString , ')'.
	^ nil
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> matrixIndexType [

	^ self address32
		  ifTrue: [ LLVMType i32 ]
		  ifFalse: [ LLVMType i64 ]
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixMultiply: lhsVal by: rhsVal rows: r inner: k cols: c elemType: elemTy [

	^ self
		  matrixMultiply: lhsVal
		  by: rhsVal
		  rows: r
		  inner: k
		  cols: c
		  elemType: elemTy
		  fastMathFlags: nil
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixMultiply: lhsVal by: rhsVal rows: r inner: k cols: c elemType: elemTy fastMathFlags: fmfStringOrNil [
	"Emit LLVM 23 `call [fmf] <R*C x T> @llvm.matrix.multiply.v<RC><t>.v<RK><t>.v<KC><t>(<R*K x T> %lhs, <K*C x T> %rhs, i32 R, i32 K, i32 C)`."

	| scalarTy normFlags lhsTy rhsTy resTy intrName fmfPrefix reg |
	self validateMatrixDimension: r named: 'rows'.
	self validateMatrixDimension: k named: 'inner'.
	self validateMatrixDimension: c named: 'cols'.
	self validateMatrixElementCount: r * k named: 'rows * inner'.
	self validateMatrixElementCount: k * c named: 'inner * cols'.
	self validateMatrixElementCount: r * c named: 'rows * cols'.
	scalarTy := self coerceMatrixElementType: elemTy.
	self
		validateMatrixVector: lhsVal
		expectedLength: r * k
		elemType: scalarTy
		named: 'lhsVal'.
	self
		validateMatrixVector: rhsVal
		expectedLength: k * c
		elemType: scalarTy
		named: 'rhsVal'.
	normFlags := self validateAndNormalizeFastMathFlags: fmfStringOrNil.
	(normFlags isNotEmpty and: [ scalarTy isFloatingPoint not ]) ifTrue: [
		self error:
			'matrixMultiply fast-math flags require a floating-point element type, got '
			, scalarTy irString ].
	lhsTy := LLVMType vector: scalarTy length: r * k.
	rhsTy := LLVMType vector: scalarTy length: k * c.
	resTy := LLVMType vector: scalarTy length: r * c.
	intrName := 'llvm.matrix.multiply.' , resTy intrinsicSuffix , '.'
	            , lhsTy intrinsicSuffix , '.' , rhsTy intrinsicSuffix.
	self currentModule
		declareFunction: intrName
		returnType: resTy
		paramTypes: {
				lhsTy.
				rhsTy.
				'i32 immarg'.
				'i32 immarg'.
				'i32 immarg' }.
	fmfPrefix := normFlags isEmpty
		             ifTrue: [ '' ]
		             ifFalse: [ normFlags , ' ' ].
	reg := self newRegisterPrefixed: 'mmul' type: resTy.
	currentBlock addInstruction:
		reg irOperand , ' = call ' , fmfPrefix , resTy irString , ' @' , intrName
		, '(' , lhsVal typedOperand
		, ', ' , rhsVal typedOperand
		, ', i32 ' , r asString
		, ', i32 ' , k asString
		, ', i32 ' , c asString , ')'.
	^ reg
]

{ #category : 'matrix' }
LLVMIRBuilder >> matrixTranspose: matVal rows: r cols: c elemType: elemTy [
	"Emit LLVM 23 `call <C*R x T> @llvm.matrix.transpose.v<RC><t>(<R*C x T> %m, i32 R, i32 C)`."

	| scalarTy vecLen vecTy intrName reg |
	self validateMatrixDimension: r named: 'rows'.
	self validateMatrixDimension: c named: 'cols'.
	self validateMatrixElementCount: r * c named: 'rows * cols'.
	scalarTy := self coerceMatrixElementType: elemTy.
	vecLen := r * c.
	self
		validateMatrixVector: matVal
		expectedLength: vecLen
		elemType: scalarTy
		named: 'matVal'.
	vecTy := LLVMType vector: scalarTy length: vecLen.
	intrName := 'llvm.matrix.transpose.' , vecTy intrinsicSuffix.
	self currentModule
		declareFunction: intrName
		returnType: vecTy
		paramTypes: {
				vecTy.
				'i32 immarg'.
				'i32 immarg' }.
	reg := self newRegisterPrefixed: 'mtrans' type: vecTy.
	currentBlock addInstruction:
		reg irOperand , ' = call ' , vecTy irString , ' @' , intrName
		, '(' , matVal typedOperand
		, ', i32 ' , r asString
		, ', i32 ' , c asString , ')'.
	^ reg
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> maxnumF64: lhsValue and: rhsValue [

	(lhsValue notNil and: [
		 rhsValue notNil and: [
			 lhsValue type = LLVMType double and: [ rhsValue type = LLVMType double ] ] ]) ifFalse: [
		self error:
			'maxnumF64:and: requires both operands to have type double, got '
			, (lhsValue ifNil: [ 'nil' ] ifNotNil: [ lhsValue type irString ]) , ' and '
			, (rhsValue ifNil: [ 'nil' ] ifNotNil: [ rhsValue type irString ]) ].
	^ self
		  callIntrinsic: 'llvm.maxnum.f64'
		  returnType: LLVMType double
		  paramTypes: {
				  LLVMType double.
				  LLVMType double }
		  args: {
				  lhsValue.
				  rhsValue }
		  name: 'maxnum'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> minnumF64: lhsValue and: rhsValue [

	(lhsValue notNil and: [
		 rhsValue notNil and: [
			 lhsValue type = LLVMType double and: [ rhsValue type = LLVMType double ] ] ]) ifFalse: [
		self error:
			'minnumF64:and: requires both operands to have type double, got '
			, (lhsValue ifNil: [ 'nil' ] ifNotNil: [ lhsValue type irString ]) , ' and '
			, (rhsValue ifNil: [ 'nil' ] ifNotNil: [ rhsValue type irString ]) ].
	^ self
		  callIntrinsic: 'llvm.minnum.f64'
		  returnType: LLVMType double
		  paramTypes: {
				  LLVMType double.
				  LLVMType double }
		  args: {
				  lhsValue.
				  rhsValue }
		  name: 'minnum'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> mul: lhsValue and: rhsValue [

	^ self binaryOp: 'mul' lhs: lhsValue rhs: rhsValue name: 'mul'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> neg: aValue [

	| zeroVal |
	zeroVal := aValue type isVector
		           ifTrue: [ LLVMValue zeroInitializer: aValue type ]
		           ifFalse: [ LLVMValue constantInt: 0 type: aValue type ].
	^ self binaryOp: 'sub' lhs: zeroVal rhs: aValue name: 'neg'
]

{ #category : 'private' }
LLVMIRBuilder >> newRegisterNamed: aNameString type: anLLVMType [

	| regName |
	regName := currentBlock
		           ifNil: [ aNameString ]
		           ifNotNil: [ currentBlock function context uniqueName: aNameString ].
	^ LLVMValue register: regName type: anLLVMType
]

{ #category : 'private' }
LLVMIRBuilder >> newRegisterPrefixed: prefixString type: anLLVMType [

	| regName |
	regName := currentBlock function context nextName: prefixString.
	^ LLVMValue register: regName type: anLLVMType
]

{ #category : 'bitwise' }
LLVMIRBuilder >> or: lhsValue and: rhsValue [

	^ self binaryOp: 'or' lhs: lhsValue rhs: rhsValue name: 'or'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> orDisjoint: lhsValue and: rhsValue [

	self validateMatchingIntegerOperandsLhs: lhsValue rhs: rhsValue op: 'orDisjoint:and:'.
	^ self binaryOp: 'or disjoint' lhs: lhsValue rhs: rhsValue name: 'or'
]

{ #category : 'private' }
LLVMIRBuilder >> overflowIntrinsic: opName lhs: lhsValue rhs: rhsValue [

	| intType retType intrName |
	intType := lhsValue type.
	retType := LLVMType struct: {
			           intType.
			           LLVMType i1 }.
	intrName := 'llvm.' , opName , '.with.overflow.' , intType irString.
	^ self
		  callIntrinsic: intrName
		  returnType: retType
		  paramTypes: {
				  intType.
				  intType }
		  args: {
				  lhsValue.
				  rhsValue }
		  name: opName , 'ov'
]

{ #category : 'private' }
LLVMIRBuilder >> overflowIntrinsic64: opName lhs: lhsValue rhs: rhsValue [

	(lhsValue notNil and: [
		 rhsValue notNil and: [
			 lhsValue type = LLVMType i64 and: [ rhsValue type = LLVMType i64 ] ] ]) ifFalse: [
		self error:
			opName , 'WithOverflow64:and: requires both operands to have type i64, got '
			, (lhsValue ifNil: [ 'nil' ] ifNotNil: [ lhsValue type irString ]) , ' and '
			, (rhsValue ifNil: [ 'nil' ] ifNotNil: [ rhsValue type irString ]) ].
	^ self overflowIntrinsic: opName lhs: lhsValue rhs: rhsValue
]

{ #category : 'ssa' }
LLVMIRBuilder >> phi: anLLVMType incoming: pairsArray [
	"Emit a PHI node. Each element in pairsArray is `value -> blockOrLabelName`."

	| reg |
	reg := self newRegisterPrefixed: 'phi' type: anLLVMType.
	currentBlock addInstruction: (self phiLineFor: reg type: anLLVMType incoming: pairsArray).
	^ reg
]

{ #category : 'ssa' }
LLVMIRBuilder >> addIncoming: aPair toPhi: aRegister in: aBlock [
	"Add the edge `value -> block` to a phi node that is already in aBlock, usually the back edge of a loop."

	| prefix instructions index line insertAt |
	prefix := aRegister irOperand , ' = phi '.
	instructions := aBlock instructions.
	index := instructions findFirst: [ :each | each beginsWith: prefix ].
	index = 0 ifTrue: [ self error: aBlock name , ' has no phi ' , aRegister irOperand ].
	line := instructions at: index.
	insertAt := line findLastOccurrenceOfString: ' ]' startingAt: 1.
	instructions at: index put: (line copyFrom: 1 to: insertAt + 1) , ', ' , (self phiEdgeFor: aPair)
		, (line allButFirst: insertAt + 1)
]

{ #category : 'private' }
LLVMIRBuilder >> phiEdgeFor: aPair [

	^ '[ ' , aPair key irOperand , ', ' , (self blockLabelOf: aPair value) , ' ]'
]

{ #category : 'private' }
LLVMIRBuilder >> phiLineFor: reg type: anLLVMType incoming: pairsArray [

	^ String streamContents: [ :s |
		  s
			  nextPutAll: reg irOperand;
			  nextPutAll: ' = phi ';
			  nextPutAll: anLLVMType irString;
			  space.
		  pairsArray withIndexDo: [ :pair :i |
			  i > 1 ifTrue: [ s nextPutAll: ', ' ].
			  s nextPutAll: (self phiEdgeFor: pair) ] ]
]

{ #category : 'positioning' }
LLVMIRBuilder >> positionAtEnd: anLLVMBasicBlock [

	(currentBlock notNil and: [ currentBlock ~~ anLLVMBasicBlock ]) ifTrue: [
		currentBlock currentDebugLocationId: nil ].
	currentBlock := anLLVMBasicBlock.
	currentBlock ifNotNil: [ :blk |
		blk currentDebugLocationId: currentDebugLocationId ]
]

{ #category : 'casts' }
LLVMIRBuilder >> ptrToInt: ptrValue type: intType [

	^ self castOp: 'ptrtoint' value: ptrValue to: intType name: 'p2i'
]

{ #category : 'terminators' }
LLVMIRBuilder >> ret: aValue [

	currentBlock addTerminator: 'ret ' , aValue typedOperand
]

{ #category : 'terminators' }
LLVMIRBuilder >> retVoid [

	currentBlock addTerminator: 'ret void'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> saddWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'sadd' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> saddWithOverflow64: lhsValue and: rhsValue [

	^ self overflowIntrinsic64: 'sadd' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> sdiv: lhsValue and: rhsValue [

	^ self binaryOp: 'sdiv' lhs: lhsValue rhs: rhsValue name: 'sdiv'
]

{ #category : 'ssa' }
LLVMIRBuilder >> select: condValue then: trueValue else: falseValue [

	| reg |
	reg := self newRegisterPrefixed: 'sel' type: trueValue type.
	currentBlock addInstruction:
		reg irOperand , ' = select ' , condValue typedOperand , ', '
		, trueValue typedOperand , ', ' , falseValue typedOperand.
	^ reg
]

{ #category : 'casts' }
LLVMIRBuilder >> sext: aValue to: targetType [

	^ self castOp: 'sext' value: aValue to: targetType name: 'sext'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> shl: lhsValue by: rhsValue [

	^ self binaryOp: 'shl' lhs: lhsValue rhs: rhsValue name: 'shl'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> shlNsw: lhsValue by: rhsValue [

	self validateMatchingIntegerOperandsLhs: lhsValue rhs: rhsValue op: 'shlNsw:by:'.
	^ self binaryOp: 'shl nsw' lhs: lhsValue rhs: rhsValue name: 'shl'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> shlNuw: lhsValue by: rhsValue [

	self validateMatchingIntegerOperandsLhs: lhsValue rhs: rhsValue op: 'shlNuw:by:'.
	^ self binaryOp: 'shl nuw' lhs: lhsValue rhs: rhsValue name: 'shl'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> shlNuwNsw: lhsValue by: rhsValue [

	self validateMatchingIntegerOperandsLhs: lhsValue rhs: rhsValue op: 'shlNuwNsw:by:'.
	^ self binaryOp: 'shl nuw nsw' lhs: lhsValue rhs: rhsValue name: 'shl'
]

{ #category : 'vector' }
LLVMIRBuilder >> intrinsicVectorSuffixFor: aVectorType [

	| elem suffix |
	aVectorType isVector ifFalse: [
		self error: 'Expected vector LLVMType, got ' , aVectorType irString ].
	elem := aVectorType elementType irString.
	suffix := elem = 'float'
		          ifTrue: [ 'f32' ]
		          ifFalse: [
			          elem = 'double'
				          ifTrue: [ 'f64' ]
				          ifFalse: [ elem ] ].
	^ 'v' , aVectorType vectorLength asString , suffix
]

{ #category : 'vector' }
LLVMIRBuilder >> maskedLoad: ptrValue type: vectorType align: alignInteger mask: maskValue passThru: passThruValueOrNil [
	"Emit LLVM 23 `@llvm.masked.load.<vty>.p0(ptr align N %p, <N x i1> %mask, <vty> %passthru)`."

	| maskType passThru suffix intrName reg |
	vectorType isVector ifFalse: [
		self error: 'maskedLoad: expects vector type, got ' , vectorType irString ].
	maskType := LLVMType vector: LLVMType i1 length: vectorType vectorLength.
	passThru := passThruValueOrNil ifNil: [ LLVMValue zeroInitializer: vectorType ].
	suffix := self intrinsicVectorSuffixFor: vectorType.
	intrName := 'llvm.masked.load.' , suffix , '.p0'.
	self currentModule
		declareFunction: intrName
		returnType: vectorType
		paramTypes: { LLVMType ptr. maskType. vectorType }.
	reg := self newRegisterPrefixed: 'mload' type: vectorType.
	currentBlock addInstruction:
		reg irOperand , ' = call ' , vectorType irString , ' @' , intrName
		, '(ptr align ' , (alignInteger ifNil: [ 1 ]) asString , ' ' , ptrValue irOperand
		, ', ' , maskValue typedOperand
		, ', ' , passThru typedOperand , ')'.
	^ reg
]

{ #category : 'vector' }
LLVMIRBuilder >> maskedStore: ptrValue value: vecValue align: alignInteger mask: maskValue [
	"Emit LLVM 23 `@llvm.masked.store.<vty>.p0(<vty> %val, ptr align N %p, <N x i1> %mask)`."

	| vectorType maskType suffix intrName |
	vectorType := vecValue type.
	vectorType isVector ifFalse: [
		self error: 'maskedStore: expects vector value, got ' , vectorType irString ].
	maskType := LLVMType vector: LLVMType i1 length: vectorType vectorLength.
	suffix := self intrinsicVectorSuffixFor: vectorType.
	intrName := 'llvm.masked.store.' , suffix , '.p0'.
	self currentModule
		declareFunction: intrName
		returnType: LLVMType void
		paramTypes: { vectorType. LLVMType ptr. maskType }.
	currentBlock addInstruction:
		'call void @' , intrName
		, '(' , vecValue typedOperand
		, ', ptr align ' , (alignInteger ifNil: [ 1 ]) asString , ' ' , ptrValue irOperand
		, ', ' , maskValue typedOperand , ')'
]

{ #category : 'vector' }
LLVMIRBuilder >> shuffleVector: vec1Value with: vec2Value mask: maskArrayOrValue [

	| v2 elemTy maskTypedStr outLen outType reg |
	vec1Value type isVector ifFalse: [
		self error: 'shuffleVector: expects vector operand, got ' , vec1Value type irString ].
	elemTy := vec1Value type elementType.
	v2 := vec2Value ifNil: [ LLVMValue poison: vec1Value type ].
	maskArrayOrValue isCollection
		ifTrue: [
			outLen := maskArrayOrValue size.
			maskTypedStr := String streamContents: [ :s |
				                s
					                nextPut: $<;
					                print: outLen;
					                nextPutAll: ' x i32> <'.
				                maskArrayOrValue withIndexDo: [ :m :i |
					                i > 1 ifTrue: [ s nextPutAll: ', ' ].
					                s nextPutAll: 'i32 '.
					                (m isNil or: [ m == #poison ])
						                ifTrue: [ s nextPutAll: 'poison' ]
						                ifFalse: [
							                m == #undef
								                ifTrue: [ s nextPutAll: 'undef' ]
								                ifFalse: [ s print: m ] ] ].
				                s nextPut: $> ] ]
		ifFalse: [
			maskArrayOrValue type isVector ifFalse: [
				self error: 'shuffleVector: mask LLVMValue must be an integer vector' ].
			outLen := maskArrayOrValue type vectorLength.
			maskTypedStr := maskArrayOrValue typedOperand ].
	outType := LLVMType vector: elemTy length: outLen.
	reg := self newRegisterPrefixed: 'shuf' type: outType.
	currentBlock addInstruction:
		reg irOperand , ' = shufflevector ' , vec1Value typedOperand , ', '
		, v2 typedOperand , ', ' , maskTypedStr.
	^ reg
]

{ #category : 'casts' }
LLVMIRBuilder >> sitofp: aValue to: targetType [

	^ self castOp: 'sitofp' value: aValue to: targetType name: 'sitofp'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> smax: lhsValue and: rhsValue [

	^ self intMinMaxIntrinsic: 'smax' lhs: lhsValue rhs: rhsValue
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> smin: lhsValue and: rhsValue [

	^ self intMinMaxIntrinsic: 'smin' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> smulWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'smul' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> smulWithOverflow64: lhsValue and: rhsValue [

	^ self overflowIntrinsic64: 'smul' lhs: lhsValue rhs: rhsValue
]

{ #category : 'vector' }
LLVMIRBuilder >> splatScalar: scalarVal toVectorLength: lenInteger [

	^ self
		  splatScalar: scalarVal
		  toVectorLength: lenInteger
		  elemType: (scalarVal ifNotNil: [ scalarVal type ])
]

{ #category : 'vector' }
LLVMIRBuilder >> splatScalar: scalarVal toVectorLength: lenInteger elemType: elemTyOrNil [
	"Broadcast scalarVal across a fixed vector `<lenInteger x elemTy>` via canonical LLVM 23 `insertelement poison, %s, i32 0` + `shufflevector ..., poison, <N x i32> zeroinitializer`."

	| scalarTy vecTy maskTy ins |
	(lenInteger isInteger and: [ lenInteger >= 1 ]) ifFalse: [
		self error:
			'splatScalar:toVectorLength:elemType: requires a positive integer length, got '
			, lenInteger printString ].
	scalarTy := elemTyOrNil
		            ifNil: [
			            scalarVal ifNil: [
				            self error: 'splatScalar:toVectorLength:elemType: requires a non-nil scalar operand' ].
			            scalarVal type ]
		            ifNotNil: [ self coerceMatrixElementType: elemTyOrNil ].
	(scalarVal notNil and: [ scalarVal type = scalarTy ]) ifFalse: [
		self error:
			'splatScalar:toVectorLength:elemType: expected scalar operand of type '
			, scalarTy irString , ', got '
			, (scalarVal ifNil: [ 'nil' ] ifNotNil: [ scalarVal type irString ]) ].
	vecTy := LLVMType vector: scalarTy length: lenInteger.
	maskTy := LLVMType vector: LLVMType i32 length: lenInteger.
	ins := self insertElement: (LLVMValue poison: vecTy) value: scalarVal index: 0.
	^ self
		  shuffleVector: ins
		  with: (LLVMValue poison: vecTy)
		  mask: (LLVMValue zeroInitializer: maskTy)
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> sqrtF64: aDoubleValue [

	^ self
		  callIntrinsic: 'llvm.sqrt.f64'
		  returnType: LLVMType double
		  paramTypes: { LLVMType double }
		  args: { aDoubleValue }
		  name: 'sqrt'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> srem: lhsValue and: rhsValue [

	^ self binaryOp: 'srem' lhs: lhsValue rhs: rhsValue name: 'srem'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> ssubWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'ssub' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> ssubWithOverflow64: lhsValue and: rhsValue [

	^ self overflowIntrinsic64: 'ssub' lhs: lhsValue rhs: rhsValue
]

{ #category : 'memory' }
LLVMIRBuilder >> store: aValue to: ptrValue align: alignInteger [

	self
		store: aValue
		to: ptrValue
		align: alignInteger
		tbaa: nil
]

{ #category : 'memory' }
LLVMIRBuilder >> store: valValue to: ptrValue align: alignInteger tbaa: tbaaIdOrNil [

	self
		store: valValue
		to: ptrValue
		align: alignInteger
		tbaa: tbaaIdOrNil
		invariantGroup: false
]

{ #category : 'memory' }
LLVMIRBuilder >> store: valValue to: ptrValue align: alignInteger tbaa: tbaaIdOrNil invariantGroup: isInvGroup [

	| mod effectiveInvGroup line |
	mod := self currentModule.
	effectiveInvGroup := mod notNil and: [
		                     isInvGroup == true or: [
			                     self emitInvariantGroupOnSpurHeaders and: [
				                     tbaaIdOrNil notNil and: [
					                     mod hasSpur64TbaaTree and: [
						                     tbaaIdOrNil = mod tbaaSpurHeaderId ] ] ] ] ].
	line := String streamContents: [ :s |
		        s
			        nextPutAll: 'store ';
			        nextPutAll: valValue typedOperand;
			        nextPutAll: ', ptr ';
			        nextPutAll: ptrValue irOperand.
		        alignInteger ifNotNil: [
			        s
				        nextPutAll: ', align ';
				        print: alignInteger ].
		        tbaaIdOrNil ifNotNil: [ :tid |
			        s
				        nextPutAll: ', !tbaa !';
				        print: tid ].
		        effectiveInvGroup ifTrue: [
			        s
				        nextPutAll: ', !invariant.group !';
				        print: mod ensureInvariantGroupId ] ].
	currentBlock addInstruction: line
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> sub: lhsValue and: rhsValue [

	^ self binaryOp: 'sub' lhs: lhsValue rhs: rhsValue name: 'sub'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> subNsw: lhsValue and: rhsValue [

	^ self binaryOp: 'sub nsw' lhs: lhsValue rhs: rhsValue name: 'sub'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> subNuwNsw: lhsValue and: rhsValue [

	self validateMatchingIntegerOperandsLhs: lhsValue rhs: rhsValue op: 'subNuwNsw:and:'.
	^ self binaryOp: 'sub nuw nsw' lhs: lhsValue rhs: rhsValue name: 'sub'
]

{ #category : 'terminators' }
LLVMIRBuilder >> switch: aValue default: defaultBlock cases: casePairsArray [
	"Emit a switch terminator. Each element in casePairsArray is `intOrValue -> targetBlock`."

	| line |
	line := String streamContents: [ :s |
		        s
			        nextPutAll: 'switch ';
			        nextPutAll: aValue typedOperand;
			        nextPutAll: ', label ';
			        nextPutAll: (self blockLabelOf: defaultBlock);
			        nextPutAll: ' [';
			        lf.
		        casePairsArray do: [ :pair |
			        | caseOperand |
			        caseOperand := pair key isInteger
				                       ifTrue: [ aValue type irString , ' ' , pair key asString ]
				                       ifFalse: [ pair key typedOperand ].
			        s
				        nextPutAll: '    ';
				        nextPutAll: caseOperand;
				        nextPutAll: ', label ';
				        nextPutAll: (self blockLabelOf: pair value);
				        lf ].
		        s nextPutAll: '  ]' ].
	currentBlock addTerminator: line
]

{ #category : 'casts' }
LLVMIRBuilder >> trunc: aValue to: targetType [

	^ self castOp: 'trunc' value: aValue to: targetType name: 'trunc'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> uaddWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'uadd' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> udiv: lhsValue and: rhsValue [

	^ self binaryOp: 'udiv' lhs: lhsValue rhs: rhsValue name: 'udiv'
]

{ #category : 'casts' }
LLVMIRBuilder >> uitofp: aValue to: targetType [

	^ self castOp: 'uitofp' value: aValue to: targetType name: 'uitofp'
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> umax: lhsValue and: rhsValue [

	^ self intMinMaxIntrinsic: 'umax' lhs: lhsValue rhs: rhsValue
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> umin: lhsValue and: rhsValue [

	^ self intMinMaxIntrinsic: 'umin' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> urem: lhsValue and: rhsValue [

	^ self binaryOp: 'urem' lhs: lhsValue rhs: rhsValue name: 'urem'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> usubWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'usub' lhs: lhsValue rhs: rhsValue
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> usubSat64: lhsValue and: rhsValue [

	(lhsValue notNil and: [
		 rhsValue notNil and: [
			 (lhsValue isKindOf: LLVMValue) and: [
				 (rhsValue isKindOf: LLVMValue) and: [
					 lhsValue type = LLVMType i64 and: [ rhsValue type = LLVMType i64 ] ] ] ] ])
		ifFalse: [
			self error:
				'usubSat64:and: requires both operands to have type i64, got '
				, (lhsValue ifNil: [ 'nil' ] ifNotNil: [ lhsValue printString ]) , ' and '
				, (rhsValue ifNil: [ 'nil' ] ifNotNil: [ rhsValue printString ]) ].
	^ self
		  callIntrinsic: 'llvm.usub.sat.i64'
		  returnType: LLVMType i64
		  paramTypes: {
				  LLVMType i64.
				  LLVMType i64 }
		  args: {
				  lhsValue.
				  rhsValue }
		  name: 'usubsat'
]

{ #category : 'private' }
LLVMIRBuilder >> validateAndNormalizeFastMathFlags: flagsOrNil [

	| allowed tokens unique |
	flagsOrNil ifNil: [ ^ '' ].
	flagsOrNil isString ifFalse: [
		self error: 'Fast-math flags must be a String or nil, got ' , flagsOrNil printString ].
	tokens := flagsOrNil substrings.
	tokens isEmpty ifTrue: [ ^ '' ].
	allowed := #( 'reassoc' 'contract' 'arcp' 'afn' ).
	unique := OrderedCollection new.
	tokens do: [ :tok |
		(allowed includes: tok) ifFalse: [
			self error: 'Invalid or forbidden LLVM fast-math flag: ' , tok printString ].
		(unique includes: tok) ifFalse: [ unique add: tok ] ].
	^ ' ' join: unique
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> validateMatrixAlign: alignOrNil [

	alignOrNil ifNil: [ ^ self ].
	(alignOrNil isInteger and: [
		 alignOrNil >= 1 and: [ (alignOrNil bitAnd: alignOrNil - 1) = 0 ] ]) ifFalse: [
		self error:
			'Matrix alignment must be nil or a power-of-two integer >= 1, got '
			, alignOrNil printString ]
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> validateMatrixDimension: dimValue named: aNameString [

	(dimValue isInteger and: [
		 dimValue >= 1 and: [ dimValue <= 16r7FFFFFFF ] ]) ifFalse: [
		self error:
			'Matrix ' , aNameString , ' dimension must be an integer in 1..2147483647, got '
			, dimValue printString ]
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> validateMatrixElementCount: elemCount named: aLabelString [

	(elemCount isInteger and: [
		 elemCount >= 1 and: [ elemCount <= 16r7FFFFFFF ] ]) ifFalse: [
		self error:
			'Matrix ' , aLabelString , ' element count (' , elemCount printString
			, ') must be in 1..2147483647' ]
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> validateMatrixPointer: ptrVal [

	(ptrVal notNil and: [ (ptrVal isKindOf: LLVMValue) and: [ ptrVal type = LLVMType ptr ] ])
		ifFalse: [
			self error:
				'Matrix pointer operand must be an LLVMValue of type ptr, got '
				, (ptrVal
						 ifNil: [ 'nil' ]
						 ifNotNil: [
							 (ptrVal respondsTo: #type)
								 ifTrue: [ ptrVal type irString ]
								 ifFalse: [ ptrVal printString ] ]) ]
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> validateMatrixStride: strideValOrInt forIndexType: idxTy minRows: rowsInteger [

	strideValOrInt isInteger ifTrue: [
		strideValOrInt >= rowsInteger ifFalse: [
			self error:
				'Matrix column-major stride (' , strideValOrInt asString
				, ') must be >= rows (' , rowsInteger asString , ')' ].
		^ LLVMValue constantInt: strideValOrInt type: idxTy ].
	((strideValOrInt isKindOf: LLVMValue) and: [ strideValOrInt type = idxTy ])
		ifFalse: [
			self error:
				'Matrix stride operand must be an Integer or LLVMValue of type '
				, idxTy irString , ', got ' , strideValOrInt printString ].
	(strideValOrInt isConstant and: [
		 strideValOrInt constantValue isInteger and: [
			 strideValOrInt constantValue < rowsInteger ] ]) ifTrue: [
		self error:
			'Matrix column-major constant stride (' , strideValOrInt constantValue asString
			, ') must be >= rows (' , rowsInteger asString , ')' ].
	^ strideValOrInt
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> validateMatrixVector: vecVal expectedLength: expectedLen elemType: scalarTy named: aNameString [

	| expectedTy |
	expectedTy := LLVMType vector: scalarTy length: expectedLen.
	(vecVal notNil and: [ (vecVal isKindOf: LLVMValue) and: [ vecVal type = expectedTy ] ])
		ifFalse: [
			self error:
				'Matrix operand ' , aNameString , ' must have type ' , expectedTy irString
				, ', got ' , (vecVal
						 ifNil: [ 'nil' ]
						 ifNotNil: [
							 (vecVal respondsTo: #type)
								 ifTrue: [ vecVal type irString ]
								 ifFalse: [ vecVal printString ] ]) ]
]

{ #category : 'private - matrix' }
LLVMIRBuilder >> validateMatrixVolatile: volBoolOrValue [

	(volBoolOrValue == true or: [ volBoolOrValue == false ]) ifTrue: [
		^ LLVMValue i1: volBoolOrValue ].
	((volBoolOrValue isKindOf: LLVMValue) and: [
		 volBoolOrValue isConstant and: [ volBoolOrValue type = LLVMType i1 ] ])
		ifTrue: [ ^ volBoolOrValue ].
	self error:
		'Matrix isVolatile flag must be a Boolean (immarg i1 constant), got '
		, volBoolOrValue printString
]

{ #category : 'vector' }
LLVMIRBuilder >> vectorReduceAdd: vecValue [

	| elemType intrName |
	vecValue type isVector ifFalse: [
		self error: 'vectorReduceAdd: expects vector operand, got ' , vecValue type irString ].
	elemType := vecValue type elementType.
	intrName := 'llvm.vector.reduce.add.' , vecValue type intrinsicSuffix.
	^ self
		  callIntrinsic: intrName
		  returnType: elemType
		  paramTypes: { vecValue type }
		  args: { vecValue }
		  name: 'vradd'
]

{ #category : 'vector' }
LLVMIRBuilder >> vectorReduceFAdd: vecValue start: startScalarValue [

	| elemType startVal intrName |
	vecValue type isVector ifFalse: [
		self error: 'vectorReduceFAdd: expects vector operand, got ' , vecValue type irString ].
	elemType := vecValue type elementType.
	startVal := startScalarValue ifNil: [
		            elemType isFloat
			            ifTrue: [ LLVMValue f32: -0.0 ]
			            ifFalse: [ LLVMValue f64Bits: 16r8000000000000000 ] ].
	intrName := 'llvm.vector.reduce.fadd.' , vecValue type intrinsicSuffix.
	^ self
		  callIntrinsic: intrName
		  returnType: elemType
		  paramTypes: {
				  elemType.
				  vecValue type }
		  args: {
				  startVal.
				  vecValue }
		  name: 'vrfadd'
]

{ #category : 'control flow - structured' }
LLVMIRBuilder >> while: conditionBlock do: bodyBlock [
	"Emit a loop and go on behind it. conditionBlock emits the test before each round and answers its i1. Both blocks may
	emit basic blocks of their own. There are no phis: what changes from round to round is in memory."

	| function loop body done |
	function := self currentFunction.
	loop := function appendBlock: 'loop'.
	body := function appendBlock: 'body'.
	done := function appendBlock: 'done'.
	self
		br: loop;
		positionAtEnd: loop;
		condBr: conditionBlock value then: body else: done;
		positionAtEnd: body.
	bodyBlock value.
	self
		br: loop;
		positionAtEnd: done
]

{ #category : 'intrinsics' }
LLVMIRBuilder >> widenableCondition [
	"Emit `call i1 @llvm.experimental.widenable.condition()`, declaring the intrinsic once on the current module."

	^ self
		  callIntrinsic: 'llvm.experimental.widenable.condition'
		  returnType: LLVMType i1
		  paramTypes: #()
		  args: #()
		  name: 'wc'
]

{ #category : 'terminators' }
LLVMIRBuilder >> widenableGuard: condI1Value fastBlock: fastBlk deoptBlock: deoptBlk [
	"Emit an explicit LLVM widenable guard branch (`%wc = call i1 @llvm.experimental.widenable.condition()`, `%wg = and i1 %cond, %wc`, `br i1 %wg, label %fastBlk, label %deoptBlk, !prof !<likely>`)."

	| wc wg |
	(condI1Value notNil and: [ condI1Value type = LLVMType i1 ]) ifFalse: [
		self error:
			'widenableGuard:fastBlock:deoptBlock: requires an i1 operand, got '
			, (condI1Value ifNil: [ 'nil' ] ifNotNil: [ condI1Value type irString ]) ].
	wc := self widenableCondition.
	wg := self and: condI1Value and: wc name: 'wg'.
	self condBrLikely: wg trueBlock: fastBlk falseBlock: deoptBlk
]

{ #category : 'bitwise' }
LLVMIRBuilder >> xor: lhsValue and: rhsValue [

	^ self binaryOp: 'xor' lhs: lhsValue rhs: rhsValue name: 'xor'
]

{ #category : 'casts' }
LLVMIRBuilder >> zext: aValue to: targetType [

	^ self castOp: 'zext' value: aValue to: targetType name: 'zext'
]

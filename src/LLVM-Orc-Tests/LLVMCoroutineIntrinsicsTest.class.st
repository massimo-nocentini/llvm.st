"
I verify the text that `LLVMIRBuilder` emits for the coroutine intrinsics of LLVM 23.1.7, and the arguments that it refuses.

I need no LLVM tools. `LLVMCoroutineLoweringTest` gives the same intrinsics to LLVM and runs the coroutines.
"
Class {
	#name : 'LLVMCoroutineIntrinsicsTest',
	#superclass : 'TestCase',
	#instVars : [
		'module',
		'function',
		'builder',
		'id',
		'handle'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> assert: aBlock emits: lines [
	"These lines at the end of the present basic block. What goes into new ones is not compared, and of a
	switch only the first line."

	| basicBlock count |
	basicBlock := builder currentBlock.
	count := basicBlock instructions size.
	aBlock value.
	self assert: ((basicBlock instructions allButFirst: count) collect: [ :each | each lines first ]) asArray equals: lines
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> assertAlignmentIn: aBlock isAtMost: largest [
	"The block emits an intrinsic with the alignment that it gets."

	self should: [ aBlock value: largest * 2 ] refuseWith: 'alignment must be at most ' , largest printString , ', got ' , (largest * 2) printString.
	aBlock value: largest.
	self
		assert: (builder currentBlock instructions last includesSubstring: 'i32 ' , largest printString)
		description: builder currentBlock instructions last
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> assertDeclared: aLine [

	self assert: (module declarations includes: aLine) description: [ aLine , ' is not in ' , module declarations printString ]
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> assertLast: aLine [

	self assert: builder currentBlock instructions last equals: aLine
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> beginAsyncCoroutine [
	"With a projection, and with a function to go to at a suspend."

	| pointer |
	module
		declareFunction: 'project' returnType: LLVMType ptr paramTypes: { LLVMType ptr };
		declareFunction: 'go' callingConv: 'swiftcc' returnType: LLVMType void paramTypes: { LLVMType i32. LLVMType ptr } attributes: nil.
	pointer := self beginAsyncFunctionReturning: LLVMType void.
	id := builder coroIdAsync: (function argumentAt: 2) align: 16 functionPointer: pointer size: 16.
	handle := builder coroBegin: id memory: nil
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> beginAsyncFunctionReturning: aType [
	"A new function aType @co(i32 %n, ptr %context) with swiftcc, and its function pointer."

	function := module
		            defineFunction: 'co'
		            returnType: aType
		            paramTypes: { LLVMType i32. LLVMType ptr }
		            paramNames: #( 'n' 'context' ).
	function callingConv: 'swiftcc'.
	builder positionAtEnd: (function appendBlock: 'entry').
	^ module addAsyncFunctionPointerNamed: 'co.pointer' for: function contextSize: 16
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> beginCoroutine [
	"A coroutine with the helper, in the function f."

	^ (LLVMCoroutine on: builder)
		  beginAllocatingWith: 'malloc' sizeType: LLVMType i64;
		  yourself
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> beginRetconFunctionReturning: aType prototype: prototypeType parameters: types [
	"A new function aType @r(ptr %buffer, i32 %n), its continuation prototype, an allocator and a deallocator."

	module
		declareFunction: 'proto' returnType: prototypeType paramTypes: types;
		declareFunction: 'malloc' returnType: LLVMType ptr paramTypes: { LLVMType i64 };
		declareFunction: 'free' returnType: LLVMType void paramTypes: { LLVMType ptr }.
	function := module
		            defineFunction: 'r'
		            returnType: aType
		            paramTypes: { LLVMType ptr. LLVMType i32 }
		            paramNames: #( 'buffer' 'n' ).
	builder positionAtEnd: (function appendBlock: 'entry')
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> beginRetconReturning: aType resumedWith: types [
	"A returned-continuation coroutine whose continuations take the buffer, an i1 and types."

	self beginRetconFunctionReturning: aType prototype: aType parameters: { LLVMType ptr. LLVMType i1 } , types.
	id := self idRetconWith: Dictionary new.
	handle := builder coroBegin: id memory: nil
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> beginSwitchedCoroutine [

	id := builder coroIdAlign: 0 promise: nil.
	handle := builder coroBegin: id memory: nil
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> idRetconOnceWithBuffer: aValue [

	^ builder
		  coroIdRetconOnce: aValue
		  align: 8
		  prototype: 'proto'
		  allocator: 'malloc'
		  deallocator: 'free'
		  size: 32
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> idRetconWith: aDictionary [
	"coro.id.retcon with good arguments but for those in aDictionary."

	| at |
	at := [ :key :default | aDictionary at: key ifAbsent: [ default ] ].
	^ builder
		  coroIdRetcon: (at value: #buffer value: (function argumentAt: 1))
		  align: (at value: #align value: 8)
		  prototype: (at value: #prototype value: 'proto')
		  allocator: (at value: #allocator value: 'malloc')
		  deallocator: (at value: #deallocator value: 'free')
		  size: (at value: #size value: 32)
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> instructionsOf: aFunction [

	^ String streamContents: [ :s |
		  aFunction blocks do: [ :block |
			  s nextPutAll: block name; nextPut: $:; lf.
			  block instructions do: [ :each | s nextPutAll: each; lf ] ] ]
]

{ #category : 'tests - documentation' }
LLVMCoroutineIntrinsicsTest >> intrinsicNames [
	"All of LLVM 23.1.7, from its IntrinsicEnums.inc."

	^ ('align alloc alloca.alloc alloca.free alloca.get async.context.alloc async.context.dealloc
	   async.resume async.size.replace await.suspend.bool await.suspend.handle await.suspend.void begin
	   begin.custom.abi dead destroy done end end.async end.results frame free id id.async id.retcon
	   id.retcon.once is_in_ramp noop prepare.async prepare.retcon promise resume save size subfn.addr
	   suspend suspend.async suspend.retcon' substrings: String cr , String lf , String tab , ' ') collect: [ :each | 'llvm.coro.' , each ]
]

{ #category : 'running' }
LLVMCoroutineIntrinsicsTest >> setUp [
	"A function ptr @f(ptr %a, i32 %n) with the builder at the end of its first block."

	super setUp.
	module := LLVMModule named: 'coro'.
	function := module
		            defineFunction: 'f'
		            returnType: LLVMType ptr
		            paramTypes: { LLVMType ptr. LLVMType i32 }
		            paramNames: #( 'a' 'n' ).
	builder := LLVMIRBuilder new.
	builder positionAtEnd: (function appendBlock: 'entry')
]

{ #category : 'helpers' }
LLVMCoroutineIntrinsicsTest >> should: aBlock refuseWith: aString [
	"The error names the problem, and the module stays as it was: no instruction, no declaration and no attribute."

	| before message |
	before := module printIR.
	message := [ aBlock value. 'no error' ] on: Error do: [ :error | error return: error messageText asString ].
	self assert: (message includesSubstring: aString) description: [ 'Expected an error with "' , aString , '", got: ' , message ].
	self assert: module printIR equals: before
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testAddAttributeKeepsTheOthersAndAddsOnce [

	| fn |
	fn := (LLVMModule named: 'm') defineFunction: 'f' returnType: LLVMType void paramTypes: {  } paramNames: {  }.
	fn addAttribute: 'presplitcoroutine'.
	self assert: fn attributes equals: 'nounwind presplitcoroutine'.
	self assert: (fn hasAttribute: 'presplitcoroutine').
	self deny: (fn hasAttribute: 'presplit').
	fn addAttribute: 'nounwind'.
	self assert: fn attributes equals: 'nounwind presplitcoroutine'.
	fn
		attributes: nil;
		addAttribute: 'noinline'.
	self assert: fn attributes equals: 'noinline'
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testAlignmentOfAPromiseIsAPositiveI32 [
	"LLVM computes the distance between the handle and the promise with a sign. 2 ** 31 would be a negative one."

	| largest |
	largest := 1 bitShift: 30.
	self assertAlignmentIn: [ :align | builder coroPromise: (function argumentAt: 1) align: align ] isAtMost: largest.
	self assertAlignmentIn: [ :align | builder coroHandleFromPromise: (function argumentAt: 1) align: align ] isAtMost: largest
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testAlignmentsFitIntoAnI32 [
	"LLVM reads 2 ** 32 as 0 and says nothing. An alignment has no sign, so 2 ** 31 is right."

	| largest pointer |
	largest := 1 bitShift: 31.
	self assertAlignmentIn: [ :align | builder coroIdAlign: align promise: nil ] isAtMost: largest.
	pointer := self beginAsyncFunctionReturning: LLVMType void.
	self
		assertAlignmentIn: [ :align | builder coroIdAsync: (function argumentAt: 2) align: align functionPointer: pointer size: 16 ]
		isAtMost: largest.
	self beginRetconFunctionReturning: LLVMType ptr prototype: LLVMType ptr parameters: { LLVMType ptr. LLVMType i1 }.
	self assertAlignmentIn: [ :align | self idRetconWith: { #align -> align } asDictionary ] isAtMost: largest.
	self assertAlignmentIn: [ :align | builder coroAllocaAlloc: (LLVMValue i64: 100) align: align ] isAtMost: largest
]

{ #category : 'tests - async' }
LLVMCoroutineIntrinsicsTest >> testAsyncFunctionPointer [

	| pointer |
	pointer := module addAsyncFunctionPointerNamed: 'f.pointer' for: function contextSize: 16.
	self assert: pointer typedOperand equals: 'ptr @f.pointer'.
	self assert: module globals last equals:
		'@f.pointer = global <{ i32, i32 }> <{ i32 trunc (i64 sub (i64 ptrtoint (ptr @f to i64), i64 ptrtoint (ptr @f.pointer to i64)) to i32), i32 16 }>'.
	self assert: (module definesAsyncFunctionPointer: pointer).
	self deny: (module definesAsyncFunctionPointer: (module declareExternalGlobal: 'g' type: LLVMType i64 align: nil)).
	#( -5 'hello' nil ) do: [ :each |
		self
			should: [ module addAsyncFunctionPointerNamed: 'other.pointer' for: function contextSize: each ]
			refuseWith: 'size of the async context must be 0 or more, got ' , each printString ].
	self deny: (module definesAsyncFunctionPointer: (LLVMValue global: 'other.pointer' type: LLVMType ptr))
]

{ #category : 'tests - documentation' }
LLVMCoroutineIntrinsicsTest >> testCommentsNameExistingMessages [
	"Every coro...: message that a comment of the builder or the helper names. Three dots stand for the rest of a selector."

	| unknown count |
	unknown := OrderedCollection new.
	count := 0.
	{ LLVMIRBuilder. LLVMCoroutine. LLVMModule } do: [ :class |
		class methods do: [ :method |
			'coro([A-Za-z]*\:)+([.][.][.])?' asRegex matchesIn: (method comment ifNil: [ '' ]) do: [ :name |
				| start |
				count := count + 1.
				start := (name endsWith: '...') ifTrue: [ name allButLast: 3 ] ifFalse: [ nil ].
				(start
					 ifNil: [ LLVMIRBuilder includesSelector: name asSymbol ]
					 ifNotNil: [ LLVMIRBuilder selectors anySatisfy: [ :each | each beginsWith: start ] ]) ifFalse: [
					unknown add: name , ' in ' , method selector ] ] ] ].
	self assert: count > 20.
	self assert: unknown isEmpty description: [ 'No such message: ' , (', ' join: unknown) ]
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroAllocTakesTheTokenOfCoroId [

	id := builder coroIdAlign: 0 promise: nil.
	self assert: (builder coroAlloc: id) type equals: LLVMType i1.
	self assertLast: '%alloc.1 = call i1 @llvm.coro.alloc(token %id.0)'.
	self assertDeclared: 'declare i1 @llvm.coro.alloc(token)'.
	self should: [ builder coroAlloc: LLVMValue noneToken ] refuseWith: 'needs the token of llvm.coro.id, got token none'.
	self should: [ builder coroAlloc: (function argumentAt: 1) ] refuseWith: 'needs the token of llvm.coro.id, got ptr %a'.
	self should: [ builder coroAlloc: nil ] refuseWith: 'needs the token of llvm.coro.id, got nil'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroAllocaInTheCoroutine [

	| size memory |
	self beginRetconReturning: LLVMType ptr resumedWith: {  }.
	size := LLVMValue i64: 100.
	memory := builder coroAllocaAlloc: size align: 16.
	self assert: memory type equals: LLVMType token.
	self assertLast: '%alloca.2 = call token @llvm.coro.alloca.alloc.i64(i64 100, i32 16)'.
	self assertDeclared: 'declare token @llvm.coro.alloca.alloc.i64(i64, i32)'.
	self assert: (builder coroAllocaGet: memory) type equals: LLVMType ptr.
	self assertLast: '%address.3 = call ptr @llvm.coro.alloca.get(token %alloca.2)'.
	self assertDeclared: 'declare ptr @llvm.coro.alloca.get(token)'.
	builder coroAllocaFree: memory.
	self assertLast: 'call void @llvm.coro.alloca.free(token %alloca.2)'.
	self assertDeclared: 'declare void @llvm.coro.alloca.free(token)'.
	builder coroAllocaAlloc: (function argumentAt: 2) align: 1.
	self assertLast: '%alloca.4 = call token @llvm.coro.alloca.alloc.i32(i32 %n, i32 1)'.
	self should: [ builder coroAllocaAlloc: handle align: 8 ] refuseWith: 'llvm.coro.alloca.alloc needs an i32 or i64 size, got ptr %hdl.1'.
	self should: [ builder coroAllocaAlloc: size align: 3 ] refuseWith: 'alignment must be a power of two, got 3'.
	self should: [ builder coroAllocaGet: id ] refuseWith: 'llvm.coro.alloca.get needs the token of llvm.coro.alloca.alloc'.
	self should: [ builder coroAllocaFree: id ] refuseWith: 'llvm.coro.alloca.free needs the token of llvm.coro.alloca.alloc'
]

{ #category : 'tests - async' }
LLVMCoroutineIntrinsicsTest >> testCoroAsyncContextAndSize [

	| pointer other context |
	pointer := module addAsyncFunctionPointerNamed: 'f.pointer' for: function contextSize: 16.
	other := module addAsyncFunctionPointerNamed: 'g.pointer' for: function contextSize: 32.
	context := builder coroAsyncContextAlloc: pointer with: (function argumentAt: 1).
	self assert: context type equals: LLVMType ptr.
	self assertLast: '%context.0 = call ptr @llvm.coro.async.context.alloc(ptr @f.pointer, ptr %a)'.
	self assertDeclared: 'declare ptr @llvm.coro.async.context.alloc(ptr, ptr)'.
	builder coroAsyncContextDealloc: context.
	self assertLast: 'call void @llvm.coro.async.context.dealloc(ptr %context.0)'.
	self assertDeclared: 'declare void @llvm.coro.async.context.dealloc(ptr)'.
	builder coroAsyncSizeReplace: pointer from: other.
	self assertLast: 'call void @llvm.coro.async.size.replace(ptr @f.pointer, ptr @g.pointer)'.
	self assertDeclared: 'declare void @llvm.coro.async.size.replace(ptr, ptr)'.
	self should: [ builder coroAsyncContextAlloc: context with: context ] refuseWith: 'addAsyncFunctionPointerNamed:for:contextSize:'.
	self should: [ builder coroAsyncContextAlloc: pointer with: nil ] refuseWith: 'needs a ptr, got nil'.
	self should: [ builder coroAsyncContextDealloc: nil ] refuseWith: 'needs a ptr, got nil'.
	self should: [ builder coroAsyncSizeReplace: pointer from: context ] refuseWith: 'addAsyncFunctionPointerNamed:for:contextSize:'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroAwaitSuspend [

	| types awaiter |
	types := { LLVMType ptr. LLVMType ptr }.
	module
		declareFunction: 'v' returnType: LLVMType void paramTypes: types;
		declareFunction: 'b' returnType: LLVMType i1 paramTypes: types;
		declareFunction: 'h' returnType: LLVMType ptr paramTypes: types.
	awaiter := function argumentAt: 1.
	self beginSwitchedCoroutine.
	self assert: (builder coroAwaitSuspendVoid: 'v' awaiter: awaiter handle: handle) isNil.
	self assertLast: 'call void @llvm.coro.await.suspend.void(ptr %a, ptr %hdl.1, ptr @v)'.
	self assertDeclared: 'declare void @llvm.coro.await.suspend.void(ptr, ptr, ptr)'.
	self assert: (builder coroAwaitSuspendBool: 'b' awaiter: awaiter handle: handle) type equals: LLVMType i1.
	self assertLast: '%suspend.2 = call i1 @llvm.coro.await.suspend.bool(ptr %a, ptr %hdl.1, ptr @b)'.
	self assertDeclared: 'declare i1 @llvm.coro.await.suspend.bool(ptr, ptr, ptr)'.
	self assert: (builder coroAwaitSuspendHandle: (LLVMValue global: 'h' type: LLVMType ptr) awaiter: awaiter handle: handle) isNil.
	self assertLast: 'call void @llvm.coro.await.suspend.handle(ptr %a, ptr %hdl.1, ptr @h)'.
	self assertDeclared: 'declare void @llvm.coro.await.suspend.handle(ptr, ptr, ptr)'.
	self
		should: [ builder coroAwaitSuspendHandle: 'b' awaiter: awaiter handle: handle ]
		refuseWith: 'llvm.coro.await.suspend.handle needs a function ptr (ptr, ptr), and @b is i1 (ptr, ptr)'.
	self should: [ builder coroAwaitSuspendVoid: 'gone' awaiter: awaiter handle: handle ] refuseWith: 'Declare or define @gone first'.
	self should: [ builder coroAwaitSuspendVoid: awaiter awaiter: awaiter handle: handle ] refuseWith: 'needs a function, got ptr %a'.
	self should: [ builder coroAwaitSuspendBool: 'b' awaiter: awaiter handle: nil ] refuseWith: 'needs a ptr, got nil'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroBeginIsTheOnlyOne [

	id := builder coroIdAlign: 0 promise: nil.
	self should: [ builder coroBegin: id memory: (function argumentAt: 2) ] refuseWith: 'llvm.coro.begin needs a ptr, got i32 %n'.
	self assert: (builder coroBegin: id memory: (function argumentAt: 1)) type equals: LLVMType ptr.
	self assertLast: '%hdl.1 = call ptr @llvm.coro.begin(token %id.0, ptr %a)'.
	self assertDeclared: 'declare ptr @llvm.coro.begin(token, ptr)'.
	self should: [ builder coroBegin: id memory: nil ] refuseWith: 'already has a llvm.coro.begin'.
	self should: [ builder coroBegin: LLVMValue noneToken memory: nil ] refuseWith: 'needs the token of llvm.coro.id or'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroBeginWithACustomAbi [

	id := builder coroIdAlign: 0 promise: nil.
	self should: [ builder coroBegin: id memory: nil customAbi: -1 ] refuseWith: 'number of a custom ABI must be 0 or more, got -1'.
	self assert: (builder coroBegin: id memory: (function argumentAt: 1) customAbi: 1) type equals: LLVMType ptr.
	self assertLast: '%hdl.1 = call ptr @llvm.coro.begin.custom.abi(token %id.0, ptr %a, i32 1)'.
	self assertDeclared: 'declare ptr @llvm.coro.begin.custom.abi(token, ptr, i32)'.
	self should: [ builder coroBegin: id memory: nil ] refuseWith: 'already has a llvm.coro.begin'
]

{ #category : 'tests - handles' }
LLVMCoroutineIntrinsicsTest >> testCoroDoneAndPromise [

	| argument |
	argument := function argumentAt: 1.
	self assert: (builder coroDone: argument) type equals: LLVMType i1.
	self assertLast: '%done.0 = call i1 @llvm.coro.done(ptr %a)'.
	self assertDeclared: 'declare i1 @llvm.coro.done(ptr)'.
	self assert: (builder coroPromise: argument align: 8) type equals: LLVMType ptr.
	self assertLast: '%promise.1 = call ptr @llvm.coro.promise(ptr %a, i32 8, i1 false)'.
	self assertDeclared: 'declare ptr @llvm.coro.promise(ptr, i32, i1)'.
	builder coroHandleFromPromise: argument align: 4.
	self assertLast: '%hdl.2 = call ptr @llvm.coro.promise(ptr %a, i32 4, i1 true)'.
	self should: [ builder coroDone: nil ] refuseWith: 'llvm.coro.done needs a ptr, got nil'.
	self should: [ builder coroPromise: argument align: 3 ] refuseWith: 'alignment must be a power of two, got 3'.
	self should: [ builder coroPromise: nil align: 4 ] refuseWith: 'llvm.coro.promise needs a ptr, got nil'.
	self should: [ builder coroHandleFromPromise: argument align: 0 ] refuseWith: 'alignment must be a power of two, got 0'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroEnd [

	self should: [ builder coroEnd: nil unwind: 0 ] refuseWith: 'must be true or false, got 0'.
	self should: [ builder coroEnd: nil unwind: false ] refuseWith: 'llvm.coro.end needs a llvm.coro.id or '.
	self beginSwitchedCoroutine.
	self assert: (builder coroEnd: handle unwind: false) isNil.
	self assertLast: 'call void @llvm.coro.end(ptr %hdl.1, i1 false, token none)'.
	self assertDeclared: 'declare void @llvm.coro.end(ptr, i1, token)'.
	builder coroEnd: nil unwind: true.
	self assertLast: 'call void @llvm.coro.end(ptr null, i1 true, token none)'.
	self should: [ builder coroEnd: handle unwind: false ] refuseWith: 'already has a llvm.coro.end without unwind'.
	self should: [ builder coroEnd: id unwind: true ] refuseWith: 'llvm.coro.end needs a ptr, got token %id.0'
]

{ #category : 'tests - async' }
LLVMCoroutineIntrinsicsTest >> testCoroEndAsync [

	self should: [ builder coroEndAsync: nil unwind: false ] refuseWith: 'llvm.coro.end.async needs a llvm.coro.id.async'.
	self beginAsyncCoroutine.
	self assert: (builder coroEndAsync: handle unwind: false tailCall: 'go' args: function arguments) isNil.
	self assertLast: 'call void (ptr, i1, ...) @llvm.coro.end.async(ptr %hdl.1, i1 false, ptr @go, i32 %n, ptr %context)'.
	self assertDeclared: 'declare void @llvm.coro.end.async(ptr, i1, ...)'.
	builder coroEndAsync: nil unwind: false.
	self assertLast: 'call void (ptr, i1, ...) @llvm.coro.end.async(ptr null, i1 false)'.
	self should: [ builder coroEndAsync: handle unwind: nil ] refuseWith: 'must be true or false, got nil'.
	self should: [ builder coroEndAsync: id unwind: false ] refuseWith: 'llvm.coro.end.async needs a ptr, got token %id.0'.
	self
		should: [ builder coroEndAsync: handle unwind: false tailCall: 'go' args: {  } ]
		refuseWith: 'llvm.coro.end.async cannot call @go, a void (i32, ptr), with ()'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroEndResults [

	| results |
	self should: [ builder coroEndResults: {  } ] refuseWith: 'llvm.coro.end.results needs a llvm.coro.id.retcon.once'.
	self beginRetconFunctionReturning: LLVMType ptr prototype: LLVMType i32 parameters: { LLVMType ptr. LLVMType i1 }.
	id := builder coroIdRetconOnce: (function argumentAt: 1) align: 8 prototype: 'proto' allocator: 'malloc' deallocator: 'free' size: 8.
	handle := builder coroBegin: id memory: nil.
	self should: [ builder coroEndResults: {  } ] refuseWith: 'llvm.coro.end.results must yield (i32), got ()'.
	self should: [ builder coroEnd: handle unwind: false ] refuseWith: 'must return i32: use coroEnd:results:'.
	self should: [ builder coroEnd: handle results: id ] refuseWith: 'llvm.coro.end needs the token of llvm.coro.end.results'.
	results := builder coroEndResults: { function argumentAt: 2 }.
	self assert: results type equals: LLVMType token.
	self assertLast: '%results.2 = call token (...) @llvm.coro.end.results(i32 %n)'.
	self assertDeclared: 'declare token @llvm.coro.end.results(...)'.
	builder coroEnd: handle results: results.
	self assertLast: 'call void @llvm.coro.end(ptr %hdl.1, i1 false, token %results.2)'.
	builder coroEnd: handle unwind: true
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroFrameNoopAndIsInRamp [

	self should: [ builder coroFrame ] refuseWith: 'llvm.coro.frame needs a llvm.coro.id or '.
	self should: [ builder coroIsInRamp ] refuseWith: 'llvm.coro.is_in_ramp needs a llvm.coro.id or '.
	self assert: builder coroNoop type equals: LLVMType ptr.
	self assertLast: '%noop.0 = call ptr @llvm.coro.noop()'.
	self assertDeclared: 'declare ptr @llvm.coro.noop()'.
	self beginSwitchedCoroutine.
	self assert: builder coroFrame type equals: LLVMType ptr.
	self assertLast: '%frame.3 = call ptr @llvm.coro.frame()'.
	self assertDeclared: 'declare ptr @llvm.coro.frame()'.
	self assert: builder coroIsInRamp type equals: LLVMType i1.
	self assertLast: '%ramp.4 = call i1 @llvm.coro.is_in_ramp()'.
	self assertDeclared: 'declare i1 @llvm.coro.is_in_ramp()'.
	self beginRetconReturning: LLVMType ptr resumedWith: {  }.
	builder
		coroFrame;
		coroIsInRamp.
	self assertLast: '%ramp.3 = call i1 @llvm.coro.is_in_ramp()'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroFreeAndDead [

	id := builder coroIdAlign: 0 promise: nil.
	handle := builder coroBegin: id memory: nil.
	self assert: (builder coroFree: id frame: handle) type equals: LLVMType ptr.
	self assertLast: '%mem.2 = call ptr @llvm.coro.free(token %id.0, ptr %hdl.1)'.
	self assertDeclared: 'declare ptr @llvm.coro.free(token, ptr)'.
	self assert: (builder coroDead: handle) isNil.
	self assertLast: 'call void @llvm.coro.dead(ptr %hdl.1)'.
	self assertDeclared: 'declare void @llvm.coro.dead(ptr)'.
	self should: [ builder coroFree: handle frame: handle ] refuseWith: 'llvm.coro.free needs the token of llvm.coro.id'.
	self should: [ builder coroFree: id frame: id ] refuseWith: 'llvm.coro.free needs a ptr'.
	self should: [ builder coroDead: nil ] refuseWith: 'llvm.coro.dead needs a ptr, got nil'
]

{ #category : 'tests - async' }
LLVMCoroutineIntrinsicsTest >> testCoroIdAsync [

	| pointer context |
	pointer := self beginAsyncFunctionReturning: LLVMType void.
	context := function argumentAt: 2.
	self
		should: [ builder coroIdAsync: (function argumentAt: 1) align: 16 functionPointer: pointer size: 16 ]
		refuseWith: 'llvm.coro.id.async needs a ptr, got i32 %n';
		should: [ builder coroIdAsync: LLVMValue nullPtr align: 16 functionPointer: pointer size: 16 ]
		refuseWith: 'context must be an argument of function co, got ptr null';
		should: [ builder coroIdAsync: context align: 3 functionPointer: pointer size: 16 ] refuseWith: 'alignment must be a power of two, got 3';
		should: [ builder coroIdAsync: context align: 16 functionPointer: (LLVMValue global: 'co' type: LLVMType ptr) size: 16 ]
		refuseWith: 'addAsyncFunctionPointerNamed:for:contextSize:';
		should: [ builder coroIdAsync: context align: 16 functionPointer: pointer size: -1 ] refuseWith: 'size of the async context must be 0 or more, got -1'.
	self assert: (builder coroIdAsync: context align: 16 functionPointer: pointer size: 16) type equals: LLVMType token.
	self assertLast: '%id.0 = call token @llvm.coro.id.async(i32 16, i32 16, i32 1, ptr @co.pointer)'.
	self assertDeclared: 'declare token @llvm.coro.id.async(i32, i32, i32, ptr)'.
	self assert: (function hasAttribute: 'presplitcoroutine').
	self should: [ builder coroIdAsync: context align: 16 functionPointer: pointer size: 16 ] refuseWith: 'already has a llvm.coro.id'.
	pointer := self beginAsyncFunctionReturning: LLVMType i32.
	self
		should: [ builder coroIdAsync: (function argumentAt: 2) align: 16 functionPointer: pointer size: 16 ]
		refuseWith: 'Function co must return void, and not i32'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroIdMarksTheFunctionPresplit [

	| promise |
	promise := builder alloca: LLVMType i32 name: 'promise' align: 4.
	id := builder coroIdAlign: 16 promise: promise.
	self assert: id type equals: LLVMType token.
	self assertLast: '%id.0 = call token @llvm.coro.id(i32 16, ptr %promise, ptr null, ptr null)'.
	self assertDeclared: 'declare token @llvm.coro.id(i32, ptr, ptr, ptr)'.
	self assert: function attributes equals: 'nounwind presplitcoroutine'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRefusesWrongArguments [

	self should: [ builder coroIdAlign: 3 promise: nil ] refuseWith: 'alignment must be 0 or a power of two, got 3'.
	self should: [ builder coroIdAlign: 16 promise: (function argumentAt: 1) ] refuseWith: 'promise must be an alloca'.
	builder coroIdAlign: 0 promise: nil.
	self should: [ builder coroIdAlign: 0 promise: nil ] refuseWith: 'already has a llvm.coro.id'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRetcon [

	| pair |
	pair := LLVMType struct: { LLVMType ptr. LLVMType i32 }.
	module
		declareFunction: 'aligned_alloc' returnType: LLVMType ptr paramTypes: { LLVMType i64. LLVMType i64 };
		declareFunction: 'returnsInt' returnType: LLVMType i32 paramTypes: { LLVMType ptr. LLVMType i1 };
		declareFunction: 'takesDouble' returnType: pair paramTypes: { LLVMType ptr. LLVMType double };
		declareFunction: 'takesInt' returnType: pair paramTypes: { LLVMType i32. LLVMType i1 }.
	self beginRetconFunctionReturning: pair prototype: pair parameters: { LLVMType ptr. LLVMType i1 }.
	self
		should: [ self idRetconWith: { #size -> 0 } asDictionary ] refuseWith: 'buffer must have at least the size of a pointer, got 0';
		should: [ self idRetconWith: { #align -> 3 } asDictionary ] refuseWith: 'alignment must be a power of two, got 3';
		should: [ self idRetconWith: { #buffer -> (function argumentAt: 2) } asDictionary ] refuseWith: 'llvm.coro.id.retcon needs a ptr, got i32 %n';
		should: [ self idRetconWith: { #prototype -> 'returnsInt' } asDictionary ]
		refuseWith: '@returnsInt must return { ptr, i32 }, as the coroutine does, and not i32';
		should: [ self idRetconWith: { #prototype -> 'takesDouble' } asDictionary ] refuseWith: '@takesDouble must take a ptr and an integer first';
		should: [ self idRetconWith: { #prototype -> 'takesInt' } asDictionary ] refuseWith: '@takesInt must take a ptr and an integer first';
		should: [ self idRetconWith: { #allocator -> 'free' } asDictionary ] refuseWith: 'allocator @free must be a function ptr (integer), and not void (ptr)';
		should: [ self idRetconWith: { #allocator -> 'aligned_alloc' } asDictionary ]
		refuseWith: 'allocator @aligned_alloc must be a function ptr (integer), and not ptr (i64, i64)';
		should: [ self idRetconWith: { #deallocator -> 'malloc' } asDictionary ] refuseWith: 'llvm.coro.id.retcon needs a function void (ptr), and @malloc is ptr (i64)'.
	self deny: (function hasAttribute: 'presplitcoroutine').
	self assert: (self idRetconWith: Dictionary new) type equals: LLVMType token.
	self assertLast: '%id.0 = call token @llvm.coro.id.retcon(i32 32, i32 8, ptr %buffer, ptr @proto, ptr @malloc, ptr @free)'.
	self assertDeclared: 'declare token @llvm.coro.id.retcon(i32, i32, ptr, ptr, ptr, ptr)'.
	self assert: (function hasAttribute: 'presplitcoroutine')
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRetconNeedsAPointerResult [

	{
		LLVMType i32.
		LLVMType void.
		(LLVMType struct: {  }).
		(LLVMType struct: { LLVMType i32. LLVMType ptr }) } do: [ :type |
		module := LLVMModule named: 'coro'.
		self beginRetconFunctionReturning: type prototype: type parameters: { LLVMType ptr. LLVMType i1 }.
		self
			should: [ self idRetconWith: Dictionary new ]
			refuseWith: 'Function r must return a ptr, or a struct that starts with one, and not ' , type irString ]
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRetconOnce [
	"Here the prototype returns what the continuation returns at its end, not what the coroutine returns."

	self beginRetconFunctionReturning: LLVMType ptr prototype: LLVMType i32 parameters: { LLVMType ptr. LLVMType i1 }.
	self idRetconOnceWithBuffer: (function argumentAt: 1).
	self assertLast: '%id.0 = call token @llvm.coro.id.retcon.once(i32 32, i32 8, ptr %buffer, ptr @proto, ptr @malloc, ptr @free)'.
	self assertDeclared: 'declare token @llvm.coro.id.retcon.once(i32, i32, ptr, ptr, ptr, ptr)'.
	self assert: (function hasAttribute: 'presplitcoroutine')
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRetconOnceRefusesAnAllocaAsBuffer [

	| slot |
	self beginRetconFunctionReturning: LLVMType ptr prototype: LLVMType i32 parameters: { LLVMType ptr. LLVMType i1 }.
	slot := builder alloca: LLVMType i64 name: 'slot' align: 8.
	self
		should: [ self idRetconOnceWithBuffer: slot ]
		refuseWith: 'The buffer must not be an alloca of the coroutine, got ptr %slot'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRetconRefusesAPointerIntoAnAllocaAsBuffer [
	"At any depth. The type of the struct has a ptr in it, which is not the base."

	| type slot field |
	type := LLVMType struct: { LLVMType i64. LLVMType ptr. (LLVMType array: LLVMType i8 length: 64) }.
	self beginRetconFunctionReturning: LLVMType ptr prototype: LLVMType ptr parameters: { LLVMType ptr. LLVMType i1 }.
	slot := builder alloca: type name: 'slot' align: 8.
	field := builder gepStruct: type ptr: slot indices: #( 0 2 ).
	{ field. (builder gepI8: field offset: 8) } do: [ :each |
		self
			should: [ self idRetconWith: { #buffer -> each } asDictionary ]
			refuseWith: 'The buffer must not be in an alloca of the coroutine, got ' , each typedOperand ]
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRetconRefusesAnAllocaAsBuffer [
	"opt aborts on it with 'Broken module found'."

	| slot |
	self beginRetconFunctionReturning: LLVMType ptr prototype: LLVMType ptr parameters: { LLVMType ptr. LLVMType i1 }.
	slot := builder alloca: LLVMType i64 name: 'slot' align: 8.
	self
		should: [ self idRetconWith: { #buffer -> slot } asDictionary ]
		refuseWith: 'The buffer must not be an alloca of the coroutine, got ptr %slot'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroIdRetconTakesAnyOtherPointerAsBuffer [
	"Besides an argument, as in the other tests."

	{
		[ builder load: LLVMType ptr from: (function argumentAt: 1) align: 8 ].
		[ builder gepI8: (function argumentAt: 1) offset: 16 ] } do: [ :pointer |
		| buffer |
		module := LLVMModule named: 'coro'.
		self beginRetconFunctionReturning: LLVMType ptr prototype: LLVMType ptr parameters: { LLVMType ptr. LLVMType i1 }.
		buffer := pointer value.
		self idRetconWith: { #buffer -> buffer } asDictionary.
		self assertLast: '%id.1 = call token @llvm.coro.id.retcon(i32 32, i32 8, ' , buffer typedOperand , ', ptr @proto, ptr @malloc, ptr @free)' ]
]

{ #category : 'tests - async' }
LLVMCoroutineIntrinsicsTest >> testCoroPrepareAsync [

	self assert: (builder coroPrepareAsync: 'f') type equals: LLVMType ptr.
	self assertLast: '%prepared.0 = call ptr @llvm.coro.prepare.async(ptr @f)'.
	self assertDeclared: 'declare ptr @llvm.coro.prepare.async(ptr)'.
	self should: [ builder coroPrepareAsync: nil ] refuseWith: 'llvm.coro.prepare.async needs a function, got nil'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroPrepareRetcon [

	self assert: (builder coroPrepareRetcon: function) type equals: LLVMType ptr.
	self assertLast: '%prepared.0 = call ptr @llvm.coro.prepare.retcon(ptr @f)'.
	self assertDeclared: 'declare ptr @llvm.coro.prepare.retcon(ptr)'.
	self should: [ builder coroPrepareRetcon: (function argumentAt: 1) ] refuseWith: 'llvm.coro.prepare.retcon needs a function, got ptr %a'.
	self should: [ builder coroPrepareRetcon: 'gone' ] refuseWith: 'Declare or define @gone first'
]

{ #category : 'tests - handles' }
LLVMCoroutineIntrinsicsTest >> testCoroResumeAndDestroy [

	self assert: (builder coroResume: (function argumentAt: 1)) isNil.
	self assertLast: 'call void @llvm.coro.resume(ptr %a)'.
	self assertDeclared: 'declare void @llvm.coro.resume(ptr)'.
	builder coroDestroy: (function argumentAt: 1).
	self assertLast: 'call void @llvm.coro.destroy(ptr %a)'.
	self assertDeclared: 'declare void @llvm.coro.destroy(ptr)'.
	self should: [ builder coroResume: (function argumentAt: 2) ] refuseWith: 'llvm.coro.resume needs a ptr, got i32 %n'.
	self should: [ builder coroDestroy: nil ] refuseWith: 'llvm.coro.destroy needs a ptr, got nil'.
	self assert: function attributes equals: 'nounwind'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroSaveAndSuspend [

	| save |
	self should: [ builder coroSuspend: nil final: false ] refuseWith: 'llvm.coro.suspend needs a llvm.coro.id in function f'.
	self should: [ builder coroSave: (function argumentAt: 1) ] refuseWith: 'llvm.coro.save needs a llvm.coro.id in function f'.
	self beginSwitchedCoroutine.
	self assert: (builder coroSuspend: nil final: false) type equals: LLVMType i8.
	self assertLast: '%susp.2 = call i8 @llvm.coro.suspend(token none, i1 false)'.
	self assertDeclared: 'declare i8 @llvm.coro.suspend(token, i1)'.
	save := builder coroSave: handle.
	self assert: save type equals: LLVMType token.
	self assertLast: '%save.3 = call token @llvm.coro.save(ptr %hdl.1)'.
	self assertDeclared: 'declare token @llvm.coro.save(ptr)'.
	builder coroSuspend: save final: true.
	self assertLast: '%susp.4 = call i8 @llvm.coro.suspend(token %save.3, i1 true)'.
	self should: [ builder coroSuspend: nil final: true ] refuseWith: 'already has a final llvm.coro.suspend'.
	self should: [ builder coroSuspend: save final: false ] refuseWith: 'token %save.3 already has its llvm.coro.suspend'.
	self should: [ builder coroSuspend: id final: false ] refuseWith: 'needs the token of llvm.coro.save, got token %id.0'.
	self should: [ builder coroSuspend: nil final: 1 ] refuseWith: 'must be true or false, got 1'.
	self should: [ builder coroSave: nil ] refuseWith: 'llvm.coro.save needs a ptr, got nil'
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testCoroSizeAndAlignAreOverloadedOnTheResult [

	self should: [ builder coroSize: LLVMType i64 ] refuseWith: 'llvm.coro.size needs a llvm.coro.id in function f'.
	self should: [ builder coroAlign: LLVMType i64 ] refuseWith: 'llvm.coro.align needs a llvm.coro.id in function f'.
	self beginSwitchedCoroutine.
	self assert: (builder coroSize: LLVMType i64) type equals: LLVMType i64.
	self assertLast: '%size.2 = call i64 @llvm.coro.size.i64()'.
	self assertDeclared: 'declare i64 @llvm.coro.size.i64()'.
	builder coroSize: LLVMType i32.
	self assertLast: '%size.3 = call i32 @llvm.coro.size.i32()'.
	builder coroAlign: LLVMType i32.
	self assertLast: '%align.4 = call i32 @llvm.coro.align.i32()'.
	self should: [ builder coroSize: LLVMType ptr ] refuseWith: 'must be i32 or i64, got ptr'.
	self should: [ builder coroAlign: LLVMType i8 ] refuseWith: 'must be i32 or i64, got i8'.
	self beginRetconReturning: LLVMType ptr resumedWith: {  }.
	self should: [ builder coroSize: LLVMType i64 ] refuseWith: 'llvm.coro.size needs a llvm.coro.id in function r'
]

{ #category : 'tests - handles' }
LLVMCoroutineIntrinsicsTest >> testCoroSubfunctionAddress [

	| argument |
	argument := function argumentAt: 1.
	self assert: (builder coroSubfunctionAddress: argument index: 1) type equals: LLVMType ptr.
	self assertLast: '%subfn.0 = call ptr @llvm.coro.subfn.addr(ptr %a, i8 1)'.
	self assertDeclared: 'declare ptr @llvm.coro.subfn.addr(ptr, i8)'.
	self should: [ builder coroSubfunctionAddress: argument index: 2 ] refuseWith: 'index must be 0 (resume) or 1 (destroy), got 2'.
	self should: [ builder coroSubfunctionAddress: nil index: 0 ] refuseWith: 'llvm.coro.subfn.addr needs a ptr, got nil'
]

{ #category : 'tests - async' }
LLVMCoroutineIntrinsicsTest >> testCoroSuspendAsync [

	| resume good suspend |
	self should: [ builder coroAsyncResume ] refuseWith: 'llvm.coro.async.resume needs a llvm.coro.id.async'.
	self beginAsyncCoroutine.
	resume := builder coroAsyncResume.
	self assert: resume type equals: LLVMType ptr.
	self assertLast: '%resume.2 = call ptr @llvm.coro.async.resume()'.
	self assertDeclared: 'declare ptr @llvm.coro.async.resume()'.
	good := {
		        (#resume -> resume).
		        (#projection -> 'project').
		        (#function -> 'go').
		        (#args -> function arguments).
		        (#types -> { LLVMType i32. LLVMType ptr }).
		        (#index -> 1) } asDictionary.
	suspend := [ :changes |
	           | with |
	           with := good copy.
	           changes do: [ :each | with add: each ].
	           builder
		           coroSuspendAsync: (with at: #resume)
		           projection: (with at: #projection)
		           tailCall: (with at: #function)
		           args: (with at: #args)
		           resumedWith: (with at: #types)
		           contextIndex: (with at: #index) ].
	module
		declareFunction: 'plain' returnType: LLVMType void paramTypes: { LLVMType i32. LLVMType ptr };
		declareFunction: 'other' callingConv: 'swiftcc' returnType: LLVMType void paramTypes: { LLVMType ptr } attributes: nil;
		declareFunction: 'number' callingConv: 'swiftcc' returnType: LLVMType i32 paramTypes: { LLVMType i32. LLVMType ptr } attributes: nil.
	self
		should: [ suspend value: { #resume -> handle } ] refuseWith: 'needs the value of llvm.coro.async.resume, got ptr %hdl.1';
		should: [ suspend value: { #projection -> 'plain' } ] refuseWith: 'needs a function ptr (ptr), and @plain is void (i32, ptr)';
		should: [ suspend value: { #args -> { handle } } ] refuseWith: 'cannot call @go, a void (i32, ptr), with (ptr)';
		should: [ suspend value: { #function -> 'number' } ] refuseWith: 'cannot call @number, a i32 (i32, ptr), with (i32, ptr)';
		should: [ suspend value: { #function -> 'plain' } ] refuseWith: 'must have the calling convention swiftcc of co, and @plain has ccc';
		should: [ suspend value: { (#function -> 'other'). (#args -> { handle }) } ] refuseWith: 'cannot tail call @other';
		should: [ suspend value: { #index -> 2 } ] refuseWith: 'context must be a ptr among the values of the resume';
		should: [ suspend value: { #index -> 0 } ] refuseWith: 'context must be a ptr among the values of the resume'.
	self assert: (suspend value: {  }) type irString equals: '{ i32, ptr }'.
	self assertLast: '%susp.3 = call { i32, ptr } (i32, ptr, ptr, ...) @llvm.coro.suspend.async.sl_i32p0s(i32 1, ptr %resume.2, ptr @project, ptr @go, i32 %n, ptr %context)'.
	self assertDeclared: 'declare { i32, ptr } @llvm.coro.suspend.async.sl_i32p0s(i32, ptr, ptr, ...)'
]

{ #category : 'tests - async' }
LLVMCoroutineIntrinsicsTest >> testCoroSuspendAsyncWithADebugLocation [
	"The location is part of the line that defines the value of coroAsyncResume."

	self beginAsyncCoroutine.
	builder currentDebugLocationId: 7.
	builder
		coroSuspendAsync: builder coroAsyncResume
		projection: 'project'
		tailCall: 'go'
		args: function arguments
		resumedWith: { LLVMType i32. LLVMType ptr }
		contextIndex: 1.
	self assertLast: '%susp.3 = call { i32, ptr } (i32, ptr, ptr, ...) @llvm.coro.suspend.async.sl_i32p0s(i32 1, ptr %resume.2, ptr @project, ptr @go, i32 %n, ptr %context), !dbg !7'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroSuspendRetcon [

	| n |
	self should: [ builder coroSuspendRetcon: {  } ] refuseWith: 'llvm.coro.suspend.retcon needs a llvm.coro.id.retcon'.
	self beginRetconReturning: (LLVMType struct: { LLVMType ptr. LLVMType i32 }) resumedWith: {  }.
	n := function argumentAt: 2.
	self assert: (builder coroSuspendRetcon: { n }) type equals: LLVMType i1.
	self assertLast: '%susp.2 = call i1 (...) @llvm.coro.suspend.retcon.i1(i32 %n)'.
	self assertDeclared: 'declare i1 @llvm.coro.suspend.retcon.i1(...)'.
	self should: [ builder coroSuspendRetcon: {  } ] refuseWith: 'must yield (i32), got ()'.
	self should: [ builder coroSuspendRetcon: { LLVMValue i64: 1 } ] refuseWith: 'must yield (i32), got (i64)'.
	self should: [ builder coroSuspend: nil final: false ] refuseWith: 'llvm.coro.suspend needs a llvm.coro.id in'
]

{ #category : 'tests - returned continuation' }
LLVMCoroutineIntrinsicsTest >> testCoroSuspendRetconAnswersTheResumeValues [

	| resumed |
	self beginRetconReturning: LLVMType ptr resumedWith: { LLVMType i32. LLVMType ptr }.
	resumed := builder coroSuspendRetcon: {  }.
	self assertLast: '%susp.2 = call { i1, i32, ptr } (...) @llvm.coro.suspend.retcon.sl_i1i32p0s()'.
	self assert: (builder extractValue: resumed index: 1) type equals: LLVMType i32
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperRefusesAPromiseAfterTheBegin [

	| coroutine |
	coroutine := LLVMCoroutine on: builder.
	coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
	self should: [ coroutine promise: LLVMType i32 align: 4 ] refuseWith: 'The promise must come before the message that begins the coroutine'
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperRefusesAPromiseThatMallocCannotAlign [

	| coroutine |
	coroutine := LLVMCoroutine on: builder.
	coroutine promise: LLVMType i64 align: 16.
	self
		should: [ coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64 ]
		refuseWith: 'promise needs an alignment of 16: use beginAllocatingAlignedWith:sizeType:'.
	coroutine beginAllocatingAlignedWith: 'aligned_alloc' sizeType: LLVMType i32.
	self assertDeclared: 'declare ptr @aligned_alloc(i32, i32)'.
	self assert: ((self instructionsOf: function) includesSubstring: 'call token @llvm.coro.id(i32 16, ptr %promise, ptr null, ptr null)').
	self assert: ((self instructionsOf: function) includesSubstring: 'call ptr @aligned_alloc(i32 %align.3, i32 %size.2)')
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperRefusesASecondPromise [

	| coroutine |
	coroutine := LLVMCoroutine on: builder.
	coroutine promise: LLVMType i32 align: 4.
	self should: [ coroutine promise: LLVMType i32 align: 4 ] refuseWith: 'The coroutine already has a promise'
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperRefusesAYieldWithoutPromise [

	| coroutine |
	coroutine := self beginCoroutine.
	self
		should: [ coroutine yield: (function argumentAt: 2) ]
		refuseWith: 'A coroutine without a promise cannot yield: send promise:align: before it begins'
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperRefusesOtherResults [

	function := module defineFunction: 'g' returnType: LLVMType i32 paramTypes: {  } paramNames: {  }.
	builder positionAtEnd: (function appendBlock: 'entry').
	self
		should: [ (LLVMCoroutine on: builder) beginAllocatingWith: 'malloc' sizeType: LLVMType i64 ]
		refuseWith: 'Function g must return a ptr, its handle, or void, and not i32'
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperSuspendsAfterTheSaveAndTheCode [

	| coroutine |
	coroutine := self beginCoroutine.
	self
		assert: [
			coroutine suspendAfterSave: [
				builder call: 'enqueue' returnType: LLVMType void args: { coroutine handle } ] ]
		emits: #( '%save.6 = call token @llvm.coro.save(ptr %hdl.5)'
			   'call void @enqueue(ptr %hdl.5)'
			   '%susp.7 = call i8 @llvm.coro.suspend(token %save.6, i1 false)'
			   'switch i8 %susp.7, label %coro.suspend [' )
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperSuspendsForTheLastTimeAfterASave [

	| coroutine |
	coroutine := self beginCoroutine.
	self
		assert: [
			coroutine finalSuspendAfterSave: [
				builder call: 'enqueue' returnType: LLVMType void args: { coroutine handle } ] ]
		emits: #( '%save.6 = call token @llvm.coro.save(ptr %hdl.5)'
			   'call void @enqueue(ptr %hdl.5)'
			   '%susp.7 = call i8 @llvm.coro.suspend(token %save.6, i1 true)'
			   'switch i8 %susp.7, label %coro.suspend [' ).
	self assert: builder currentBlock name equals: 'coro.trap'
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testHelperYields [

	| coroutine |
	coroutine := LLVMCoroutine on: builder.
	coroutine
		promise: LLVMType i32 align: 4;
		beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
	self
		assert: [ coroutine yield: (function argumentAt: 2) ]
		emits: #( 'store i32 %n, ptr %promise, align 4'
			   '%susp.6 = call i8 @llvm.coro.suspend(token none, i1 false)'
			   'switch i8 %susp.6, label %coro.suspend [' ).
	self assert: builder currentBlock name equals: 'coro.resume'
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testIntrinsicSuffixOfPointersAndAggregates [

	self assert: LLVMType ptr intrinsicSuffix equals: 'p0'.
	self assert: LLVMType void intrinsicSuffix equals: 'isVoid'.
	self assert: (LLVMType struct: { LLVMType i1. LLVMType ptr. LLVMType double }) intrinsicSuffix equals: 'sl_i1p0f64s'.
	self assert: (LLVMType struct: {  }) intrinsicSuffix equals: 'sl_s'.
	self assert: (LLVMType array: 4 of: LLVMType i32) intrinsicSuffix equals: 'a4i32'.
	self should: [ LLVMType token intrinsicSuffix ] raise: Error
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineIntrinsicsTest >> testLoadFromPromise [

	| value |
	self
		assert: [ value := builder load: LLVMType i64 fromPromiseOf: (function argumentAt: 1) align: 8 ]
		emits: #( '%promise.0 = call ptr @llvm.coro.promise(ptr %a, i32 8, i1 false)' '%ld.1 = load i64, ptr %promise.0, align 8' ).
	self assert: value typedOperand equals: 'i64 %ld.1'
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testModuleKnowsFunctionTypes [

	module
		declareFunction: 'g' returnType: LLVMType void paramTypes: { LLVMType ptr. 'i1 zeroext' };
		declareVariadicFunction: 'printf' returnType: LLVMType i32 paramTypes: { LLVMType ptr };
		declareFunction: 'odd' returnType: LLVMType void paramTypes: { '<2 x i8> noundef' };
		addRawDeclarationLine: 'declare void @raw()' named: 'raw' callingConv: nil.
	self assert: (module functionTypeOf: 'f' ifAbsent: [ self fail ]) irString equals: 'ptr (ptr, i32)'.
	self assert: (module functionTypeOf: 'g' ifAbsent: [ self fail ]) irString equals: 'void (ptr, i1)'.
	self assert: (module functionTypeOf: 'printf' ifAbsent: [ self fail ]) irString equals: 'i32 (ptr, ...)'.
	self assert: (module functionTypeOf: 'odd' ifAbsent: [ self fail ]) isNil.
	self assert: (module functionTypeOf: 'raw' ifAbsent: [ self fail ]) isNil.
	self assert: (module functionTypeOf: 'h' ifAbsent: [ #none ]) equals: #none
]

{ #category : 'tests - helper' }
LLVMCoroutineIntrinsicsTest >> testSwitchedResumeHelperWritesTheDocumentedPattern [

	| coroutine promise |
	coroutine := LLVMCoroutine on: builder.
	promise := coroutine promise: LLVMType i32 align: 4.
	coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
	builder store: (function argumentAt: 2) to: promise align: 4.
	coroutine suspend.
	builder store: (LLVMValue i32: 7) to: promise align: 4.
	coroutine finalSuspend.
	coroutine endFreeingWith: 'free'.
	self assertDeclared: 'declare ptr @malloc(i64)'.
	self assertDeclared: 'declare void @free(ptr)'.
	self assertDeclared: 'declare void @llvm.trap()'.
	self assert: (self instructionsOf: function) equals: 'entry:
%promise = alloca i32, align 4
%id.0 = call token @llvm.coro.id(i32 0, ptr %promise, ptr null, ptr null)
%alloc.1 = call i1 @llvm.coro.alloc(token %id.0)
br i1 %alloc.1, label %coro.alloc, label %coro.begin
coro.alloc:
%size.2 = call i64 @llvm.coro.size.i64()
%frame.3 = call ptr @malloc(i64 %size.2)
br label %coro.begin
coro.begin:
%phi.4 = phi ptr [ null, %entry ], [ %frame.3, %coro.alloc ]
%hdl.5 = call ptr @llvm.coro.begin(token %id.0, ptr %phi.4)
store i32 %n, ptr %promise, align 4
%susp.6 = call i8 @llvm.coro.suspend(token none, i1 false)
switch i8 %susp.6, label %coro.suspend [
    i8 0, label %coro.resume
    i8 1, label %coro.cleanup
  ]
coro.cleanup:
%mem.8 = call ptr @llvm.coro.free(token %id.0, ptr %hdl.5)
%cmp.9 = icmp ne ptr %mem.8, null
br i1 %cmp.9, label %coro.free, label %coro.dead
coro.suspend:
call void @llvm.coro.end(ptr %hdl.5, i1 false, token none)
ret ptr %hdl.5
coro.resume:
store i32 7, ptr %promise, align 4
%susp.7 = call i8 @llvm.coro.suspend(token none, i1 true)
switch i8 %susp.7, label %coro.suspend [
    i8 0, label %coro.trap
    i8 1, label %coro.cleanup
  ]
coro.trap:
call void @llvm.trap()
unreachable
coro.free:
call void @free(ptr %mem.8)
br label %coro.dead
coro.dead:
call void @llvm.coro.dead(ptr %hdl.5)
br label %coro.suspend
' withUnixLineEndings
]

{ #category : 'tests - documentation' }
LLVMCoroutineIntrinsicsTest >> testTableOfTheClassCommentIsComplete [
	"The comment of each message has to name the intrinsic that it emits."

	| rows |
	rows := LLVMCoroutine comment lines select: [ :each | each beginsWith: '| `llvm.coro.' ] thenCollect: [ :each | each splitOn: '|' ].
	self assert: self intrinsicNames size equals: 38.
	self
		assert: (rows collect: [ :each | each second trimBoth copyWithout: $` ]) asArray sort
		equals: self intrinsicNames asArray sort.
	rows do: [ :each |
		| name selectors |
		name := each second trimBoth copyWithout: $`.
		selectors := (each third splitOn: ',') collect: [ :text | (text trimBoth copyWithout: $`) asSymbol ].
		self deny: selectors isEmpty.
		selectors do: [ :selector |
			self assert: (LLVMIRBuilder includesSelector: selector) description: selector.
			self
				assert: (((LLVMIRBuilder >> selector) sourceCode splitOn: '`') includes: '@' , name)
				description: selector , ' does not name ' , name ] ]
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testTokenTypeAndNoneToken [

	self assert: LLVMType token irString equals: 'token'.
	self assert: LLVMType token isToken.
	self deny: LLVMType ptr isToken.
	self assert: LLVMValue noneToken typedOperand equals: 'token none'.
	self assert: LLVMValue noneToken isConstant
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testUnreachableEndsABlock [

	builder unreachable.
	self assertLast: 'unreachable'.
	self assert: builder currentBlock isTerminated
]

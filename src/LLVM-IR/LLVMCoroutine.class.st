"
I write the parts of a switched-resume coroutine that are the same in each: the start, which allocates the frame unless LLVM elides that, the switch after every suspend, the cleanup and the end. Everything else is emitted with the `LLVMIRBuilder` that I share.

This module is a program that prints hi. Its coroutine hands out two letters through its promise:

```smalltalk
| module letters b coroutine promise main handle show |
module := LLVMModule named: 'hi'.
letters := module defineFunction: 'letters' returnType: LLVMType ptr paramTypes: { LLVMType i32 } paramNames: #( 'first' ).
b := LLVMIRBuilder new.
b positionAtEnd: (letters appendBlock: 'entry').
coroutine := LLVMCoroutine on: b.
promise := coroutine promise: LLVMType i32 align: 4.
coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
coroutine yield: (letters argumentAt: 1).
b store: (b add: (letters argumentAt: 1) and: (LLVMValue i32: 1)) to: promise align: 4.
coroutine finalSuspend.
coroutine endFreeingWith: 'free'.

main := module defineFunction: 'main' returnType: LLVMType i32 paramTypes: {  } paramNames: {  }.
module declareFunction: 'putchar' returnType: LLVMType i32 paramTypes: { LLVMType i32 }.
b := LLVMIRBuilder new.
b positionAtEnd: (main appendBlock: 'entry').
handle := b call: letters returnType: LLVMType ptr args: { LLVMValue i32: $h asInteger }.
show := [
        b call: 'putchar' returnType: LLVMType i32 args: {
			        b load: LLVMType i32 fromPromiseOf: handle align: 4 } ].
show value.
b coroResume: handle.
show value.
b coroDestroy: handle.
b ret: (LLVMValue i32: 0).
module
```

`LLVMCoroutinePatterns` shows what coroutines are good for, with a program for each use.

The frame has the alignment that its variables need, and the values that live across a suspend. `beginAllocatingWith:sizeType:` is for functions like malloc, which give a fixed alignment. Where the frame needs more, as for the wide vectors of AVX, use `beginAllocatingAlignedWith:sizeType:` with a function like aligned_alloc.

`opt -O2` lowers coroutines like everything else. Alone their passes are `-passes=""coro-early,cgscc(coro-split),coro-cleanup""`, with coro-elide and coro-annotation-elide to avoid allocations. `LLVMCoroutineLoweringTest` has programs for all ABIs, `LLVMCoroutineWasmTest` runs them as WebAssembly.

These are all intrinsics for coroutines of LLVM 23.1.7. The builder checks the arguments where LLVM only crashes or stops. The attributes presplitcoroutine, coro_only_destroy_when_complete and coro_elide_safe come from the coroId... messages, `destroyOnlyWhenComplete` and `LLVMIRBuilder>>callElideSafe:args:`, the metadata coro.outside.frame from `LLVMIRBuilder>>coroAllocaOutsideFrame:name:align:`.

| Intrinsic | Messages to `LLVMIRBuilder` | Remarks |
| --- | --- | --- |
| `llvm.coro.id` | `coroIdAlign:promise:`, `coroIdAlign:promise:function:info:` | The function and the info of the second message are internal: the passes fill them in. |
| `llvm.coro.alloc` | `coroAlloc:` | False when the allocation was elided. |
| `llvm.coro.size` | `coroSize:` | |
| `llvm.coro.align` | `coroAlign:` | |
| `llvm.coro.begin` | `coroBegin:memory:` | |
| `llvm.coro.begin.custom.abi` | `coroBegin:memory:customAbi:` | Needs an LLVM plugin with the ABI: a plain `opt` crashes in CoroSplit. |
| `llvm.coro.free` | `coroFree:frame:` | Null when there is nothing to free. |
| `llvm.coro.dead` | `coroDead:` | The frame is not used any more; lets LLVM elide it without a destroy. |
| `llvm.coro.save` | `coroSave:` | |
| `llvm.coro.suspend` | `coroSuspend:final:` | Answers -1 (suspended), 0 (resumed) or 1 (destroyed). |
| `llvm.coro.end` | `coroEnd:unwind:`, `coroEnd:results:` | With `coroEndResults:` in coroutines of the kind retcon.once. |
| `llvm.coro.is_in_ramp` | `coroIsInRamp` | False in the functions that continue the coroutine. |
| `llvm.coro.await.suspend.void` | `coroAwaitSuspendVoid:awaiter:handle:` | |
| `llvm.coro.await.suspend.bool` | `coroAwaitSuspendBool:awaiter:handle:` | False: go on without suspending. |
| `llvm.coro.await.suspend.handle` | `coroAwaitSuspendHandle:awaiter:handle:` | Goes on with another coroutine, as a tail call. |
| `llvm.coro.resume` | `coroResume:` | |
| `llvm.coro.destroy` | `coroDestroy:` | |
| `llvm.coro.done` | `coroDone:` | Only at a final suspend. |
| `llvm.coro.promise` | `coroPromise:align:`, `coroHandleFromPromise:align:` | From the handle to the promise, and back. |
| `llvm.coro.frame` | `coroFrame` | |
| `llvm.coro.noop` | `coroNoop` | A coroutine that does nothing. |
| `llvm.coro.subfn.addr` | `coroSubfunctionAddress:index:` | Internal: made by CoroEarly. |
| `llvm.coro.id.retcon` | `coroIdRetcon:align:prototype:allocator:deallocator:size:` | |
| `llvm.coro.id.retcon.once` | `coroIdRetconOnce:align:prototype:allocator:deallocator:size:` | |
| `llvm.coro.suspend.retcon` | `coroSuspendRetcon:` | |
| `llvm.coro.end.results` | `coroEndResults:` | |
| `llvm.coro.prepare.retcon` | `coroPrepareRetcon:` | Every call from the same module has to go through it. |
| `llvm.coro.alloca.alloc` | `coroAllocaAlloc:align:` | Across a suspend only in retcon coroutines. |
| `llvm.coro.alloca.get` | `coroAllocaGet:` | |
| `llvm.coro.alloca.free` | `coroAllocaFree:` | |
| `llvm.coro.id.async` | `coroIdAsync:align:functionPointer:size:` | The struct comes from `LLVMModule>>addAsyncFunctionPointerNamed:for:contextSize:`. |
| `llvm.coro.async.resume` | `coroAsyncResume` | |
| `llvm.coro.suspend.async` | `coroSuspendAsync:projection:tailCall:args:resumedWith:contextIndex:` | |
| `llvm.coro.end.async` | `coroEndAsync:unwind:`, `coroEndAsync:unwind:tailCall:args:` | |
| `llvm.coro.prepare.async` | `coroPrepareAsync:` | As coro.prepare.retcon. |
| `llvm.coro.async.context.alloc` | `coroAsyncContextAlloc:with:` | Internal: no pass of LLVM lowers it. |
| `llvm.coro.async.context.dealloc` | `coroAsyncContextDealloc:` | Internal: no pass of LLVM lowers it. |
| `llvm.coro.async.size.replace` | `coroAsyncSizeReplace:from:` | Internal to the Swift compiler: run by CoroCleanup. |
"
Class {
	#name : 'LLVMCoroutine',
	#superclass : 'Object',
	#instVars : [
		'builder',
		'promise',
		'promiseAlign',
		'id',
		'handle',
		'cleanupBlock',
		'suspendBlock'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMCoroutine class >> on: anLLVMIRBuilder [
	"The builder stands at the end of the first block of the function that becomes the coroutine."

	^ self new
		  setBuilder: anLLVMIRBuilder;
		  yourself
]

{ #category : 'private' }
LLVMCoroutine >> allocateWith: allocatorName args: args [

	builder currentModule
		declareFunction: allocatorName
		returnType: LLVMType ptr
		paramTypes: (args collect: [ :each | each type ]).
	^ builder call: allocatorName returnType: LLVMType ptr args: args name: 'frame'
]

{ #category : 'private' }
LLVMCoroutine >> append: aLabel [

	^ builder currentFunction appendBlock: aLabel
]

{ #category : 'building' }
LLVMCoroutine >> beginAllocatingAlignedWith: allocatorName sizeType: anIntegerType [
	"As beginAllocatingWith:sizeType:, for an allocator ptr (alignment, size) like aligned_alloc, with both as i32 or i64. It
	gets the alignment that the frame needs, whatever lives there. The function given to endFreeingWith: has to accept its
	memory, as free does for aligned_alloc."

	"The promise is all that is known about the alignment here."
	^ self beginWithAlign: (promiseAlign ifNil: [ 1 ]) sizeType: anIntegerType allocating: [ :size |
		  self allocateWith: allocatorName args: { builder coroAlign: anIntegerType. size } ]
]

{ #category : 'building' }
LLVMCoroutine >> beginAllocatingWith: allocatorName sizeType: anIntegerType [
	"Emit the start and answer the handle. The allocator is a function ptr (size), the size an i32 or i64 as its parameter.
	Its memory must have the alignment that the frame needs, which is the largest of all variables and values that live
	there. For the promise I refuse more than 8, which is twice the size of a pointer on 32-bit targets; the others are not
	checked. See beginAllocatingAlignedWith:sizeType:."

	(promiseAlign isNotNil and: [ promiseAlign > 8 ]) ifTrue: [
		self error: 'The promise needs an alignment of ' , promiseAlign printString , ': use beginAllocatingAlignedWith:sizeType:' ].
	^ self beginWithAlign: 0 sizeType: anIntegerType allocating: [ :size | self allocateWith: allocatorName args: { size } ]
]

{ #category : 'private' }
LLVMCoroutine >> beginWithAlign: alignInteger sizeType: anIntegerType allocating: aBlock [
	"alignInteger is what coro.id promises about the memory that aBlock answers for a size."

	| result needed entry allocBlock beginBlock memory frame |
	result := builder currentFunction returnType.
	(result isPointer or: [ result isVoid ]) ifFalse: [
		self error: 'Function ' , builder currentFunction name , ' must return a ptr, its handle, or void, and not ' , result irString ].
	id := builder coroIdAlign: alignInteger promise: promise.
	needed := builder coroAlloc: id.
	entry := builder currentBlock.
	allocBlock := self append: 'coro.alloc'.
	beginBlock := self append: 'coro.begin'.
	builder
		condBr: needed then: allocBlock else: beginBlock;
		positionAtEnd: allocBlock.
	memory := aBlock value: (builder coroSize: anIntegerType).
	builder
		br: beginBlock;
		positionAtEnd: beginBlock.
	frame := builder phi: LLVMType ptr incoming: {
			         (LLVMValue nullPtr -> entry).
			         (memory -> allocBlock) }.
	handle := builder coroBegin: id memory: frame.
	cleanupBlock := self append: 'coro.cleanup'.
	suspendBlock := self append: 'coro.suspend'.
	^ handle
]

{ #category : 'accessing' }
LLVMCoroutine >> cleanupBlock [
	"Runs when the coroutine is destroyed, before the frame is freed. A coroutine that ends without a final suspend goes
	here by itself. Code of the user is given to endFreeingWith:after:."

	^ cleanupBlock
]

{ #category : 'building' }
LLVMCoroutine >> destroyOnlyWhenComplete [
	"Promise that the coroutine is destroyed at its final suspend and nowhere else. LLVM makes the destroy function
	smaller then."

	builder currentFunction addAttribute: 'coro_only_destroy_when_complete'
]

{ #category : 'building' }
LLVMCoroutine >> endFreeingWith: deallocatorName [
	"Emit the cleanup, which frees the frame unless its allocation was elided, and the end, which answers the handle to the
	first caller. The deallocator is a function void (ptr). Nothing can be emitted after this."

	self endFreeingWith: deallocatorName after: [  ]
]

{ #category : 'building' }
LLVMCoroutine >> endFreeingWith: deallocatorName after: aBlock [
	"As endFreeingWith:, with the code of aBlock at the start of the cleanup, where the frame can still be used. That code
	runs whenever the coroutine is destroyed, and may have blocks of its own."

	| memory needed freeBlock deadBlock |
	builder positionAtEnd: cleanupBlock.
	aBlock value.
	memory := builder coroFree: id frame: handle.
	needed := builder icmp: #ne lhs: memory rhs: LLVMValue nullPtr.
	freeBlock := self append: 'coro.free'.
	deadBlock := self append: 'coro.dead'.
	builder
		condBr: needed then: freeBlock else: deadBlock;
		positionAtEnd: freeBlock.
	builder currentModule declareFunction: deallocatorName returnType: LLVMType void paramTypes: { LLVMType ptr }.
	builder
		call: deallocatorName returnType: LLVMType void args: { memory };
		br: deadBlock;
		positionAtEnd: deadBlock;
		coroDead: handle;
		br: suspendBlock;
		positionAtEnd: suspendBlock;
		coroEnd: handle unwind: false.
	builder currentFunction returnType isVoid
		ifTrue: [ builder retVoid ]
		ifFalse: [ builder ret: handle ]
]

{ #category : 'building' }
LLVMCoroutine >> finalSuspend [
	"Emit the final suspend: coroDone: is true from here on, and the coroutine can only be destroyed."

	self finalSuspendWith: nil
]

{ #category : 'building' }
LLVMCoroutine >> finalSuspendAfterSave: aBlock [
	"As suspendAfterSave:, for the final suspend: with coroAwaitSuspendHandle:awaiter:handle: in the block the coroutine
	ends and goes on with another one."

	self finalSuspendWith: (self saveBefore: aBlock)
]

{ #category : 'private' }
LLVMCoroutine >> finalSuspendWith: saveTokenOrNil [

	| trapBlock |
	trapBlock := self append: 'coro.trap'.
	self switch: (builder coroSuspend: saveTokenOrNil final: true) resume: trapBlock.
	builder
		callIntrinsic: 'llvm.trap' returnType: LLVMType void paramTypes: {  } args: {  } name: '';
		unreachable
]

{ #category : 'accessing' }
LLVMCoroutine >> handle [

	^ handle
]

{ #category : 'accessing' }
LLVMCoroutine >> id [

	^ id
]

{ #category : 'building' }
LLVMCoroutine >> promise: anLLVMType align: alignInteger [
	"Emit the alloca of the promise and answer its address. It comes before the message that begins the coroutine."

	id ifNotNil: [ self error: 'The promise must come before the message that begins the coroutine' ].
	promise ifNotNil: [ self error: 'The coroutine already has a promise' ].
	promiseAlign := alignInteger.
	^ promise := builder alloca: anLLVMType name: 'promise' align: alignInteger
]

{ #category : 'private' }
LLVMCoroutine >> saveBefore: aBlock [
	"Emit a save and then the code of aBlock. Answer the token of the save, for the suspend."

	| save |
	save := builder coroSave: handle.
	aBlock value.
	^ save
]

{ #category : 'initialization' }
LLVMCoroutine >> setBuilder: anLLVMIRBuilder [

	builder := anLLVMIRBuilder
]

{ #category : 'building' }
LLVMCoroutine >> suspend [
	"Emit a suspend. The builder goes on in the block that runs when the coroutine is resumed."

	self suspendWith: nil
]

{ #category : 'building' }
LLVMCoroutine >> suspendAfterSave: aBlock [
	"Emit a save, the code of aBlock and the suspend. That code can already hand the coroutine to someone who resumes it,
	with one of the coroAwaitSuspend...:awaiter:handle: of the builder."

	self suspendWith: (self saveBefore: aBlock)
]

{ #category : 'accessing' }
LLVMCoroutine >> suspendBlock [
	"Where the coroutine returns to its caller: the default of the switch after each coroSuspend:final:."

	^ suspendBlock
]

{ #category : 'private' }
LLVMCoroutine >> suspendWith: saveTokenOrNil [

	self switch: (builder coroSuspend: saveTokenOrNil final: false) resume: (self append: 'coro.resume')
]

{ #category : 'private' }
LLVMCoroutine >> switch: stateValue resume: aBlock [

	builder
		switch: stateValue default: suspendBlock cases: {
				(0 -> aBlock).
				(1 -> cleanupBlock) };
		positionAtEnd: aBlock
]

{ #category : 'building' }
LLVMCoroutine >> yield: aValue [
	"Store the value into the promise, where the caller finds it with load:fromPromiseOf:align:, and suspend."

	promise ifNil: [ self error: 'A coroutine without a promise cannot yield: send promise:align: before it begins' ].
	builder store: aValue to: promise align: promiseAlign.
	self suspend
]

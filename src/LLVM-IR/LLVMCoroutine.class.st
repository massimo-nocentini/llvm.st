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
b store: (letters argumentAt: 1) to: promise align: 4.
coroutine suspend.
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
			        b load: LLVMType i32 from: (b coroPromise: handle align: 4) align: 4 } ].
show value.
b coroResume: handle.
show value.
b coroDestroy: handle.
b ret: (LLVMValue i32: 0).
module
```

`opt -O2` lowers coroutines like everything else. Alone their passes are `-passes=""coro-early,cgscc(coro-split),coro-cleanup""`, with coro-elide and coro-annotation-elide to avoid allocations. `LLVMCoroutineLoweringTest` has programs for all ABIs, `LLVMCoroutineWasmTest` runs them as WebAssembly.
"
Class {
	#name : 'LLVMCoroutine',
	#superclass : 'Object',
	#instVars : [
		'builder',
		'promise',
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
LLVMCoroutine >> append: aLabel [

	^ builder currentFunction appendBlock: aLabel
]

{ #category : 'building' }
LLVMCoroutine >> beginAllocatingWith: allocatorName sizeType: anIntegerType [
	"Emit the start and answer the handle. The allocator is a function ptr (size), the size an i32 or i64 as its parameter."

	| needed entry allocBlock beginBlock size memory frame |
	id := builder coroIdAlign: 0 promise: promise.
	needed := builder coroAlloc: id.
	entry := builder currentBlock.
	allocBlock := self append: 'coro.alloc'.
	beginBlock := self append: 'coro.begin'.
	builder
		condBr: needed then: allocBlock else: beginBlock;
		positionAtEnd: allocBlock.
	size := builder coroSize: anIntegerType.
	builder currentModule declareFunction: allocatorName returnType: LLVMType ptr paramTypes: { anIntegerType }.
	memory := builder call: allocatorName returnType: LLVMType ptr args: { size } name: 'frame'.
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
	"Runs when the coroutine is destroyed, before the frame is freed. Code of the user goes here before endFreeingWith:."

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

	| memory needed freeBlock deadBlock |
	builder positionAtEnd: cleanupBlock.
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

	| trapBlock |
	trapBlock := self append: 'coro.trap'.
	self switch: (builder coroSuspend: nil final: true) resume: trapBlock.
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
	"Emit the alloca of the promise and answer its address. It comes before beginAllocatingWith:sizeType:."

	^ promise := builder alloca: anLLVMType name: 'promise' align: alignInteger
]

{ #category : 'initialization' }
LLVMCoroutine >> setBuilder: anLLVMIRBuilder [

	builder := anLLVMIRBuilder
]

{ #category : 'building' }
LLVMCoroutine >> suspend [
	"Emit a suspend. The builder goes on in the block that runs when the coroutine is resumed."

	self switch: (builder coroSuspend: nil final: false) resume: (self append: 'coro.resume')
]

{ #category : 'building' }
LLVMCoroutine >> suspendAfterSave: aBlock [
	"Emit a save, the code of aBlock and the suspend. That code can already hand the coroutine to someone who resumes it,
	with one of the coroAwaitSuspend...:awaiter:handle: of the builder."

	| save |
	save := builder coroSave: handle.
	aBlock value.
	self switch: (builder coroSuspend: save final: false) resume: (self append: 'coro.resume')
]

{ #category : 'accessing' }
LLVMCoroutine >> suspendBlock [
	"Where the coroutine returns to its caller: the default of the switch after each coroSuspend:final:."

	^ suspendBlock
]

{ #category : 'private' }
LLVMCoroutine >> switch: stateValue resume: aBlock [

	builder
		switch: stateValue default: suspendBlock cases: {
				(0 -> aBlock).
				(1 -> cleanupBlock) };
		positionAtEnd: aBlock
]

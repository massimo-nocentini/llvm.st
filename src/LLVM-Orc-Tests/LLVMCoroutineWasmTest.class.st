"
I run the coroutines of my superclass as WebAssembly: `opt` and `llc` for wasm32, `wasm-ld`, and `node` with the few functions of the C library that they use. My own tests show what needs the feature tail-call.

I need `wasm-ld`, `node` and an `llc` for WebAssembly, and skip without them.
"
Class {
	#name : 'LLVMCoroutineWasmTest',
	#superclass : 'LLVMCoroutineLoweringTest',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'testing' }
LLVMCoroutineWasmTest class >> shouldInheritSelectors [

	^ true
]

{ #category : 'helpers - tools' }
LLVMCoroutineWasmTest >> newToolchain [

	^ LLVMWasmToolchain new
]

{ #category : 'tests - tail calls' }
LLVMCoroutineWasmTest >> testAsyncSuspendIsATailCall [

	| pointer |
	self defineAsyncParts.
	module declareFunction: 'send' callingConv: 'swifttailcc' returnType: LLVMType void paramTypes: { LLVMType ptr. LLVMType ptr } attributes: nil.
	pointer := module addAsyncFunctionPointerNamed: 'worker.pointer' for: 'worker' contextSize: 16.
	(self defineFunction: 'worker' returning: LLVMType void parameters: { LLVMType ptr } do: [ :b :function |
		 | handle resume |
		 function callingConv: 'swifttailcc'.
		 handle := b
			           coroBegin: (b coroIdAsync: (function argumentAt: 1) align: 16 functionPointer: pointer size: 16)
			           memory: nil.
		 resume := b coroAsyncResume.
		 b
			 coroSuspendAsync: resume
			 projection: 'identity'
			 tailCall: 'send'
			 args: { resume. function argumentAt: 1 }
			 resumedWith: { LLVMType ptr }
			 contextIndex: 0;
			 coroEndAsync: handle unwind: false;
			 unreachable ]).
	#( '+tail-call' '-tail-call' ) with: #( true false ) do: [ :each :isTailCall |
		| calls |
		toolchain features: each.
		calls := (toolchain assemblyOf: module passes: toolchain coroutinePasses) lines collect: [ :line | line substrings ] thenSelect: [ :words |
			         words size = 2 and: [ words last = 'send' and: [ words first endsWith: 'call' ] ] ].
		self assert: calls asArray equals: { { (isTailCall ifTrue: [ 'return_call' ] ifFalse: [ 'call' ]). 'send' } } ]
]

{ #category : 'tests - switched-resume' }
LLVMCoroutineWasmTest >> testGeneratorRuns [

	super testGeneratorRuns.
	self assert: (toolchain directory / 'program.wasm') exists description: 'program.wasm is missing'
]

{ #category : 'tests - tail calls' }
LLVMCoroutineWasmTest >> testSymmetricTransferNeedsTailCalls [

	toolchain features: '-tail-call'.
	self
		should: [ self testSymmetricTransferDoesNotGrowTheStack ]
		raise: Error
		whoseDescriptionIncludes: 'Maximum call stack size exceeded'
		description: 'no error without tail calls'
]

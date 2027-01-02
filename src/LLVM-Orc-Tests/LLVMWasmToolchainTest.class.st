"
I run the tests of my superclass with WebAssembly.
"
Class {
	#name : 'LLVMWasmToolchainTest',
	#superclass : 'LLVMToolchainTest',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'testing' }
LLVMWasmToolchainTest class >> shouldInheritSelectors [

	^ true
]

{ #category : 'helpers' }
LLVMWasmToolchainTest >> callMallocOn: b [
	"Four bytes, and declare free for them. Who uses the block with a volatile load keeps opt from removing it."

	b currentModule
		declareFunction: 'malloc' returnType: LLVMType ptr paramTypes: { LLVMType i64 };
		declareFunction: 'free' returnType: LLVMType void paramTypes: { LLVMType ptr }.
	^ b call: 'malloc' returnType: LLVMType ptr args: { LLVMValue i64: 4 }
]

{ #category : 'helpers' }
LLVMWasmToolchainTest >> freeBlock: block on: b [

	b call: 'free' returnType: LLVMType void args: { block }
]

{ #category : 'helpers' }
LLVMWasmToolchainTest >> newToolchain [

	^ LLVMWasmToolchain new
]

{ #category : 'tests - lowering' }
LLVMWasmToolchainTest >> testLowersForWebAssembly [

	| lowered |
	self skipWithout: toolchain missingTools.
	lowered := toolchain lower: (LLVMModule named: 'm') passes: 'instcombine'.
	self assert: (lowered includesSubstring: 'target triple = "wasm32-unknown-unknown"') description: 'no target triple in ' , lowered
]

{ #category : 'tests - running' }
LLVMWasmToolchainTest >> testMemoryOfMallocIsNotZero [
	"As on any machine after a while. So a program that reads what it did not write shows it here."

	| module |
	self skipWithout: toolchain missingToolsToRun.
	module := self programDoing: [ :b |
		          | block |
		          block := self callMallocOn: b.
		          b printLine: '%d' with: { b loadVolatile: LLVMType i32 from: block align: 4 }.
		          self freeBlock: block on: b ].
	self deny: (toolchain outputOf: module passes: toolchain coroutinePasses) equals: '0' , String lf
]

{ #category : 'tests - running' }
LLVMWasmToolchainTest >> testMemoryThatIsFreedTwiceIsAnError [
	"Such as the frame of a coroutine that is destroyed twice."

	self
		shouldRun: (self programDoing: [ :b |
				 | block |
				 block := self callMallocOn: b.
				 b loadVolatile: LLVMType i32 from: block align: 4.
				 2 timesRepeat: [ self freeBlock: block on: b ] ])
		failWith: 'failed with exit code 1: free of a block that is not in use'
]

{ #category : 'tests - running' }
LLVMWasmToolchainTest >> testMemoryThatIsNotFreedIsAnError [
	"Such as the frame of a coroutine that nobody destroys."

	self
		shouldRun: (self programDoing: [ :b |
				 2 timesRepeat: [ b loadVolatile: LLVMType i32 from: (self callMallocOn: b) align: 4 ] ])
		failWith: 'failed with exit code 1: blocks of malloc that were not freed: 2'
]

{ #category : 'tests - finding' }
LLVMWasmToolchainTest >> testMissingLinkerIsReportedForAProgram [
	"No C compiler is needed."

	self skipWithout: toolchain missingTools.
	self assert: toolchain missingToolsToRun isNil.
	self withEnvironment: { 'LLVMIR_WASM-LD' -> nil. 'PATH' -> '/nowhere' } do: [
		self assert: toolchain missingToolsToRun equals: 'WebAssembly tools not available: no wasm-ld' ]
]

{ #category : 'tests - finding' }
LLVMWasmToolchainTest >> testMissingToolIsReported [

	#( #( ) 'no wasm-ld' #( 'wasm-ld' ) 'no node' ) pairsDo: [ :present :missing |
		self withTools: present do: [
			self assert: toolchain missingTools equals: 'WebAssembly tools not available: ' , missing ] ].
	self withTools: #( 'wasm-ld' 'node' ) do: [
		self assert: toolchain missingTools equals: 'opt/llc not available on PATH: no opt' ].
	self withTools: #( 'wasm-ld' 'node' 'opt' ) do: [
		OSEnvironment current at: 'LLVMIR_LLC' put: '/bin/echo'.
		self assert: toolchain missingTools equals: 'WebAssembly tools not available: llc has no target wasm32' ]
]

{ #category : 'tests - running' }
LLVMWasmToolchainTest >> testNullPointerCanBeFreed [
	"As llvm.coro.free answers when the frame was not allocated."

	self skipWithout: toolchain missingToolsToRun.
	self
		assert: (toolchain
				 outputOf: (self programDoing: [ :b |
						  self freeBlock: (self callMallocOn: b) on: b.
						  self freeBlock: LLVMValue nullPtr on: b.
						  b printLine: 'done' ])
				 passes: toolchain coroutinePasses)
		equals: 'done' , String lf
]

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
		          b currentModule declareFunction: 'malloc' returnType: LLVMType ptr paramTypes: { LLVMType i64 }.
		          b printLine: '%d' with: {
				          (b loadVolatile: LLVMType i32 from: (b call: 'malloc' returnType: LLVMType ptr args: { LLVMValue i64: 4 }) align: 4) } ].
	self deny: (toolchain outputOf: module passes: toolchain coroutinePasses) equals: '0' , String lf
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

"
I am signaled when a `CompiledMethod` falls outside the bytecode, header, or stack-shape subset supported by `LLVMAOTSliceLowering`.
"
Class {
	#name : 'LLVMOrcUnsupportedMethod',
	#superclass : 'LLVMOrcError',
	#instVars : [
		'method'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'signaling' }
LLVMOrcUnsupportedMethod class >> signalFor: aCompiledMethod reason: aReasonString [

	^ self new
		  method: aCompiledMethod;
		  signal: aReasonString
]

{ #category : 'accessing' }
LLVMOrcUnsupportedMethod >> method [

	^ method
]

{ #category : 'accessing' }
LLVMOrcUnsupportedMethod >> method: aCompiledMethod [

	method := aCompiledMethod
]

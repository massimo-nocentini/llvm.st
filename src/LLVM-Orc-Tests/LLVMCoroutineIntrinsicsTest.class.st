"
I verify the text that `LLVMIRBuilder` emits for the coroutine intrinsics of LLVM 23.1.7, and the arguments that it refuses.

I need no LLVM tools. `LLVMCoroutineLoweringTest` gives the same intrinsics to LLVM and runs the coroutines.
"
Class {
	#name : 'LLVMCoroutineIntrinsicsTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testTokenTypeAndNoneToken [

	self assert: LLVMType token irString equals: 'token'.
	self assert: LLVMType token isToken.
	self deny: LLVMType ptr isToken.
	self assert: LLVMValue noneToken typedOperand equals: 'token none'.
	self assert: LLVMValue noneToken isConstant
]

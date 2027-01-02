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
LLVMCoroutineIntrinsicsTest >> testIntrinsicSuffixOfPointersAndAggregates [

	self assert: LLVMType ptr intrinsicSuffix equals: 'p0'.
	self assert: LLVMType void intrinsicSuffix equals: 'isVoid'.
	self assert: (LLVMType struct: { LLVMType i1. LLVMType ptr. LLVMType double }) intrinsicSuffix equals: 'sl_i1p0f64s'.
	self assert: (LLVMType struct: {  }) intrinsicSuffix equals: 'sl_s'.
	self assert: (LLVMType array: 4 of: LLVMType i32) intrinsicSuffix equals: 'a4i32'.
	self should: [ LLVMType token intrinsicSuffix ] raise: Error
]

{ #category : 'tests - types' }
LLVMCoroutineIntrinsicsTest >> testTokenTypeAndNoneToken [

	self assert: LLVMType token irString equals: 'token'.
	self assert: LLVMType token isToken.
	self deny: LLVMType ptr isToken.
	self assert: LLVMValue noneToken typedOperand equals: 'token none'.
	self assert: LLVMValue noneToken isConstant
]

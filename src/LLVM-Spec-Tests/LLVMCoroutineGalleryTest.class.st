"
I verify what `LLVMCoroutineGallery` writes, and that the gallery in the repository is not out of date.
"
Class {
	#name : 'LLVMCoroutineGalleryTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'tests - methods' }
LLVMCoroutineGalleryTest >> testMethodsOfAPattern [
	"The pattern first, then each method with a coroutine or a function of it, once and in the order of the code."

	| selectorsOf |
	selectorsOf := [ :pattern | ((LLVMCoroutineGallery new methodsOf: pattern) collect: [ :each | each selector ]) asArray ].
	self assert: (selectorsOf value: #generator) equals: #( #generator ).
	self assert: (selectorsOf value: #sameFringe) equals: #( #sameFringe #defineWalk:in: ).
	self
		assert: (selectorsOf value: #asyncAwait)
		equals: #( #asyncAwait #defineAwaitIn: #defineFetchIn: #defineAsync:in:parameters:do: #definePageIn: #await:in:on: )
]

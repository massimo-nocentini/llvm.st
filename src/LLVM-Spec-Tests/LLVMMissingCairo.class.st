"
I stand for the library cairo on a machine that does not have it: I cannot say the name of its file. Callouts still get the real library, because the image can finalize a surface at any moment.
"
Class {
	#name : 'LLVMMissingCairo',
	#superclass : 'Object',
	#instVars : [
		'library'
	],
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'instance creation' }
LLVMMissingCairo class >> insteadOf: aLibrary [

	^ self new setLibrary: aLibrary
]

{ #category : 'converting' }
LLVMMissingCairo >> asFFILibrary [

	^ library
]

{ #category : 'accessing' }
LLVMMissingCairo >> libraryName [

	self error: 'There is no cairo on this machine'
]

{ #category : 'initialization' }
LLVMMissingCairo >> setLibrary: aLibrary [

	library := aLibrary
]

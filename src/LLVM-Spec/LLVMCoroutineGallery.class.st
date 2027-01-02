"
I write the part of `docs/gallery.md` with the `LLVMCoroutinePatterns`.
"
Class {
	#name : 'LLVMCoroutineGallery',
	#superclass : 'Object',
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'private' }
LLVMCoroutineGallery >> addMethod: aMethod to: methods [
	"With those of the protocol coroutines that it uses, and that they use."

	(methods includes: aMethod) ifTrue: [ ^ self ].
	methods add: aMethod.
	aMethod ast sendNodes do: [ :each |
		LLVMCoroutinePatterns class
			compiledMethodAt: each selector
			ifPresent: [ :used | used protocolName = #coroutines ifTrue: [ self addMethod: used to: methods ] ]
			ifAbsent: [  ] ]
]

{ #category : 'accessing' }
LLVMCoroutineGallery >> methodsOf: aPattern [
	"The method with the program, and all that emit its coroutines, in the order of the code."

	| methods |
	methods := OrderedCollection new.
	self addMethod: LLVMCoroutinePatterns class >> aPattern to: methods.
	^ methods
]

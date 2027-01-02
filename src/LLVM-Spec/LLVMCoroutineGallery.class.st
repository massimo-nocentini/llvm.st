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

{ #category : 'private' }
LLVMCoroutineGallery >> code: aString [
	"As a block of Markdown."

	^ String lf join: #( '```smalltalk' ) , aString trimRight lines , #( '```' )
]

{ #category : 'accessing' }
LLVMCoroutineGallery >> methodsOf: aPattern [
	"The method with the program, and all that emit its coroutines, in the order of the code."

	| methods |
	methods := OrderedCollection new.
	self addMethod: LLVMCoroutinePatterns class >> aPattern to: methods.
	^ methods
]

{ #category : 'accessing' }
LLVMCoroutineGallery >> summaryOf: aPattern [
	"Of the list in the comment of LLVMCoroutinePatterns, with lines such as '- `generator`: a function that ...'."

	| start |
	start := '- `' , aPattern , '`: '.
	^ ((LLVMCoroutinePatterns comment lines detect: [ :each | each beginsWith: start ]) allButFirst: start size) capitalized
]

{ #category : 'writing' }
LLVMCoroutineGallery >> textOf: aPattern [
	"The line to evaluate, the picture that it shows, and the code."

	^ (String lf , String lf) join: {
			  ('### `' , aPattern , '`').
			  (self summaryOf: aPattern).
			  (self code: 'LLVMCoroutinePatterns ' , aPattern , ' inspect.').
			  ('![What the coroutines of ' , aPattern , ' do, from top to bottom](images/coroutine-' , aPattern , '.png)') }
		  , ((self methodsOf: aPattern) collect: [ :each | self code: each sourceCode ])
]

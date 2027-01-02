"
I write the part of `docs/gallery.md` with the `LLVMCoroutinePatterns`: for each the line to evaluate, its picture, and the code of its program and its coroutines. That part is between two marks; I leave the rest of the file as it is. After a change of a pattern write it again, with the path of `docs` in your clone:

```smalltalk
LLVMCoroutineGallery new updateIn: 'docs' asFileReference
```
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

{ #category : 'writing' }
LLVMCoroutineGallery >> helpersText [

	^ self paragraphs: #( '### Helpers' 'Small methods that the patterns share.' )
		  , ((LLVMCoroutinePatterns class selectorsInProtocol: #private) asArray sort collect: [ :each |
				   self code: (LLVMCoroutinePatterns class >> each) sourceCode ])
]

{ #category : 'accessing' }
LLVMCoroutineGallery >> methodsOf: aPattern [
	"The method with the program, and all that emit its coroutines, in the order of the code."

	| methods |
	methods := OrderedCollection new.
	self addMethod: LLVMCoroutinePatterns class >> aPattern to: methods.
	^ methods
]

{ #category : 'private' }
LLVMCoroutineGallery >> paragraphs: someTexts [
	"With an empty line between two of them."

	^ (String lf , String lf) join: someTexts
]

{ #category : 'accessing' }
LLVMCoroutineGallery >> patterns [
	"In the order of the list in the comment of LLVMCoroutinePatterns."

	^ (LLVMCoroutinePatterns comment lines select: [ :each | each beginsWith: '- `' ]) collect: [ :each | (each splitOn: $`) second asSymbol ]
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

	^ self paragraphs: {
			  ('### `' , aPattern , '`').
			  (self summaryOf: aPattern).
			  (self code: 'LLVMCoroutinePatterns ' , aPattern , ' inspect.').
			  ('![What the coroutines of ' , aPattern , ' do, from top to bottom](images/coroutine-' , aPattern , '.png)') }
		  , ((self methodsOf: aPattern) collect: [ :each | self code: each sourceCode ])
]

{ #category : 'writing' }
LLVMCoroutineGallery >> updateIn: aDirectory [
	"Write gallery.md again, and the pictures into the directory images. The pictures need the library cairo and the tools of
	LLVMToolchain."

	| file text |
	file := aDirectory / 'gallery.md'.
	text := self updated: file contents.
	file ensureDelete.
	file writeStreamDo: [ :stream | stream nextPutAll: text ].
	LLVMCoroutinePicture exportAllTo: (aDirectory / 'images') ensureCreateDirectory
]

{ #category : 'writing' }
LLVMCoroutineGallery >> updated: aString [
	"The text of docs/gallery.md with all patterns and their helpers between the two marks."

	| begin end parts |
	begin := '<!-- patterns -->'.
	end := '<!-- end of patterns -->'.
	parts := aString splitOn: begin.
	^ parts first , (self paragraphs: { begin } , (self patterns collect: [ :each | self textOf: each ]) , {
				   self helpersText.
				   end }) , (parts second splitOn: end) second
]

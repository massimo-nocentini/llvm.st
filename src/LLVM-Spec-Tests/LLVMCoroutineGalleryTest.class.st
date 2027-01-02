"
I verify what `LLVMCoroutineGallery` writes, and that the gallery in the repository is not out of date.
"
Class {
	#name : 'LLVMCoroutineGalleryTest',
	#superclass : 'LLVMCoroutineDrawingTest',
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'helpers' }
LLVMCoroutineGalleryTest >> docsDirectory [
	"Of the folder from which llvm.st was loaded, or nil, for example when it came from GitHub."

	| registration |
	registration := MetacelloProjectRegistration registrationForClassNamed: 'BaselineOfLLVM' ifAbsent: [ ^ nil ].
	registration repositoryDescriptions do: [ :each |
		(each beginsWith: 'tonel://') ifTrue: [
			| docs |
			docs := (each allButFirst: 'tonel://' size) asFileReference parent / 'docs'.
			(docs / 'gallery.md') exists ifTrue: [ ^ docs ] ] ].
	^ nil
]

{ #category : 'tests - files' }
LLVMCoroutineGalleryTest >> testGalleryIsUpToDate [

	| docs text |
	docs := self docsDirectory ifNil: [ ^ self skip: 'llvm.st was not loaded from a folder with its documentation' ].
	text := (docs / 'gallery.md') contents withUnixLineEndings.
	self
		assert: text = (LLVMCoroutineGallery new updated: text)
		description: 'docs/gallery.md is out of date. Evaluate: LLVMCoroutineGallery new updateIn: (the directory docs)'
]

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

{ #category : 'tests - text' }
LLVMCoroutineGalleryTest >> testTextOfAPattern [
	"A heading, the line of the class comment, the line to evaluate, the picture, and the code of all methods."

	| text parts |
	text := LLVMCoroutineGallery new textOf: #sameFringe.
	parts := text splitOn: '```'.
	self assert: parts size equals: 7.
	self assert: parts first equals: (String lf join: #( '### `sameFringe`' '' 'Compare two such walks, one value of each at a time.' '' '' )).
	self assert: parts second equals: (String lf join: #( 'smalltalk' 'LLVMCoroutinePatterns sameFringe inspect.' '' )).
	self assert: parts third trimBoth equals: '![What the coroutines of sameFringe do, from top to bottom](images/coroutine-sameFringe.png)'.
	#( 4 #sameFringe 6 #defineWalk:in: ) pairsDo: [ :i :selector |
		self
			assert: (parts at: i) lines asArray
			equals: #( 'smalltalk' ) , (LLVMCoroutinePatterns class >> selector) sourceCode trimRight lines ]
]

{ #category : 'tests - files' }
LLVMCoroutineGalleryTest >> testUpdateInADirectory [
	"The file is UTF-8, and nothing of a longer one stays. The pictures of all patterns need about ten seconds, because Pharo
	compresses a PNG file slowly."

	self
		timeLimit: 60 seconds;
		skipWithoutTools;
		skipWithoutCairo.
	self directoryDo: [ :directory |
		| file text |
		file := directory / 'gallery.md'.
		text := String lf join: {
				        ('Caf' , 233 asCharacter asString).
				        '<!-- patterns -->'.
				        (String new: 200000 withAll: $x).
				        '<!-- end of patterns -->'.
				        'end' }.
		file writeStreamDo: [ :stream | stream nextPutAll: text ].
		LLVMCoroutineGallery new updateIn: directory.
		self assert: file contents equals: (LLVMCoroutineGallery new updated: text).
		self
			assert: ((directory / 'images') files collect: [ :each | each basename ]) asArray sort
			equals: (LLVMCoroutineGallery new patterns collect: [ :each | 'coroutine-' , each , '.png' ]) asArray sort ]
]

{ #category : 'tests - text' }
LLVMCoroutineGalleryTest >> testUpdateReplacesThePartBetweenTheMarks [
	"All patterns in the order of the class comment, then the small methods that they share. The rest stays."

	| gallery text lines |
	gallery := LLVMCoroutineGallery new.
	text := gallery updated: (String lf join: #( '# Title' '<!-- patterns -->' 'old' '<!-- end of patterns -->' 'end' )).
	lines := text lines.
	self assert: (lines first: 3) asArray equals: #( '# Title' '<!-- patterns -->' '' ).
	self assert: (lines last: 3) asArray equals: #( '' '<!-- end of patterns -->' 'end' ).
	self deny: (lines includes: 'old').
	self
		assert: (lines select: [ :each | each beginsWith: '### ' ]) asArray
		equals: #( '### `generator`' '### `earlyCancel`' '### `lazyPipeline`' '### `treeWalk`' '### `sameFringe`' '### `producerAndConsumer`' '### `cooperativeScheduler`' '### `asyncAwait`' '### Helpers' ).
	self assert: (text includesSubstring: (gallery textOf: #treeWalk)).
	(LLVMCoroutinePatterns class selectorsInProtocol: #private) do: [ :each |
		self assert: (text includesSubstring: (gallery code: (LLVMCoroutinePatterns class >> each) sourceCode)) description: each , ' is missing' ].
	self assert: (gallery updated: text) equals: text
]

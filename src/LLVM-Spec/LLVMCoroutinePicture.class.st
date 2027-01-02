"
I show what the coroutines of a program do and when. My text is the output of the program, where each line says `who: what`.
"
Class {
	#name : 'LLVMCoroutinePicture',
	#superclass : 'Object',
	#instVars : [
		'title',
		'events'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'instance creation' }
LLVMCoroutinePicture class >> of: aText title: aString [

	^ self new setText: aText title: aString
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> canvas [

	| canvas |
	canvas := RSCanvas new.
	events withIndexDo: [ :each :i |
		canvas addShape: ((self text: each value model: each) translateTo: (self lanes indexOf: each key) * 120 @ (self rowOf: i)) ].
	^ canvas
]

{ #category : 'private' }
LLVMCoroutinePicture >> eventOf: aLine [
	"A line that does not say who is of main."

	^ (aLine includes: $:)
		  ifTrue: [ (aLine copyUpTo: $:) -> (aLine copyAfter: $:) trimBoth ]
		  ifFalse: [ 'main' -> aLine ]
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> events [
	"Associations of who and what, in the order in which they happened."

	^ events
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> lanes [
	"Everyone who does something, in the order of their first event."

	^ (events collect: [ :each | each key ]) asOrderedCollection removeDuplicates asArray
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> moves [
	"The numbers of the events after which control is in another lane."

	^ (1 to: events size - 1) select: [ :i | (events at: i) key ~= (events at: i + 1) key ]
]

{ #category : 'private' }
LLVMCoroutinePicture >> rowOf: anInteger [
	"The y of the middle of an event."

	^ anInteger * 36
]

{ #category : 'initialization' }
LLVMCoroutinePicture >> setText: aText title: aString [

	title := aString.
	events := aText lines reject: [ :each | each isEmpty ] thenCollect: [ :each | self eventOf: each ]
]

{ #category : 'private' }
LLVMCoroutinePicture >> text: aString model: anObject [

	^ RSLabel new
		  text: aString;
		  fontSize: 13;
		  color: (Color fromHexString: '191919');
		  model: anObject;
		  yourself
]

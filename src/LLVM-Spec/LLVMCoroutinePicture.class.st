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

{ #category : 'colors' }
LLVMCoroutinePicture class >> laneColors [
	"In this order neighbours are easy to tell apart, also for readers who do not see all colours."

	^ #( '257DE0' 'F47230' '00B894' 'F2A600' 'EE7FAC' '008A17' '6A4CE2' 'EC4647' ) collect: [ :each | Color fromHexString: each ]
]

{ #category : 'instance creation' }
LLVMCoroutinePicture class >> of: aText title: aString [

	^ self new setText: aText title: aString
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> arrowFrom: aBox to: another [
	"Along the row of the first box, where nothing else stands, and down to the other one."

	| start end ink |
	start := aBox encompassingRectangle.
	end := another encompassingRectangle topCenter.
	start := end x > start right
		         ifTrue: [ start rightCenter ]
		         ifFalse: [ start leftCenter ].
	ink := Color fromHexString: '444444'.
	^ RSPolyline new
		  controlPoints: {
				  start.
				  (end x @ start y).
				  end };
		  noPaint;
		  color: ink;
		  markerEnd: ((RSShapeFactory arrow
				    size: 10;
				    color: ink;
				    yourself) asMarker
				   offset: 6;
				   yourself);
		  yourself
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> boxAround: aLabel in: aColumn [
	"The boxes of a lane have the same width."

	| color |
	color := self colorOf: aLabel model key.
	^ RSBox new
		  extent: aColumn width @ 24;
		  cornerRadius: 5;
		  color: (color alphaMixed: 0.12 with: Color white);
		  borderColor: color;
		  model: aLabel model;
		  position: aLabel position;
		  yourself
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> canvas [

	| canvas names labels columns boxes |
	names := self lanes collect: [ :each | (self text: each model: each) bold ].
	labels := events collect: [ :each | self text: each value model: each ].
	columns := self columnsFor: names and: labels.
	canvas := RSCanvas new.
	canvas addAll: self titles.
	names do: [ :each | canvas addShape: (each translateTo: (columns at: each model) center x @ (self rowOf: 0)) ].
	columns keysAndValuesDo: [ :lane :column | canvas addShape: (self lineIn: column of: lane) ].
	labels withIndexDo: [ :each :i | each translateTo: (columns at: each model key) center x @ (self rowOf: i) ].
	boxes := labels collect: [ :each | self boxAround: each in: (columns at: each model key) ].
	self moves do: [ :i | canvas addShape: (self arrowFrom: (boxes at: i) to: (boxes at: i + 1)) ].
	canvas
		addAll: boxes;
		addAll: labels.
	^ self fit: canvas
]

{ #category : 'colors' }
LLVMCoroutinePicture >> colorOf: aLane [
	"main is grey. With more lanes than colours the names still tell them apart."

	aLane = 'main' ifTrue: [ ^ Color fromHexString: '666666' ].
	^ self class laneColors atWrap: ((self lanes copyWithout: 'main') indexOf: aLane)
]

{ #category : 'private' }
LLVMCoroutinePicture >> columnsFor: names and: labels [
	"The rectangle of each lane, as wide as its name and its longest text need."

	| columns left |
	columns := OrderedDictionary new.
	left := 0.
	names do: [ :name |
		| width |
		width := (labels select: [ :each | each model key = name text ] thenCollect: [ :each | each width ]) max.
		width := (width max: name width) + 24.
		columns at: name text put: (left @ (self rowOf: 0) corner: left + width @ (self rowOf: events size + 1)).
		left := left + width + 24 ].
	^ columns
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

{ #category : 'private' }
LLVMCoroutinePicture >> fit: aCanvas [
	"Without a zoom everything is visible, with a margin."

	| margin |
	margin := 20 @ 20.
	aCanvas shapes translateTopLeftTo: margin.
	aCanvas
		originTopLeft;
		extent: (aCanvas encompassingRectangle corner + margin) ceiling.
	^ aCanvas
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> lanes [
	"Everyone who does something, in the order of their first event."

	^ (events collect: [ :each | each key ]) asOrderedCollection removeDuplicates asArray
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> lineIn: aColumn of: aLane [

	^ RSLine new
		  startPoint: aColumn center x @ (aColumn top + 14);
		  endPoint: aColumn bottomCenter;
		  color: ((self colorOf: aLane) alphaMixed: 0.4 with: Color white);
		  yourself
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

{ #category : 'saving' }
LLVMCoroutinePicture >> savePngTo: aFileReference [

	PNGReadWriter putForm: self canvas asForm onFileNamed: aFileReference fullName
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

{ #category : 'drawing' }
LLVMCoroutinePicture >> titles [
	"The title and how to read the picture."

	| titleLabel explanation |
	titleLabel := (self text: title model: nil)
		              fontSize: 18;
		              bold;
		              yourself.
	explanation := self text: 'Time goes down. An arrow shows where control moves to another lane.' model: nil.
	explanation color: (Color fromHexString: '666666').
	titleLabel translateTopLeftTo: 0 @ (self rowOf: -2).
	explanation translateTopLeftTo: 0 @ (titleLabel encompassingRectangle bottom + 2).
	^ {
		  titleLabel.
		  explanation }
]

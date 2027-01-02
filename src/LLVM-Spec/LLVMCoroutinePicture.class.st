"
I show what the coroutines of a program do and when. My text is the output of the program, where each line says `who: what`; a line without a colon is of main. Everyone who does something has a lane, time goes down, and an arrow leads to the next line when another lane prints it. Who prints nothing is not seen: control may pass through a coroutine between two lines.

`LLVMModule>>coroutinePicture` runs a module and answers me, and the inspector shows me in its tab Coroutines. I can also draw any text:

```smalltalk
(LLVMCoroutinePicture
	 of: (String lf join: #( 'main: asks for a value' 'numbers: yields 1' 'main: got 1' ))
	 title: 'numbers') savePngTo: 'numbers.png' asFileReference
```

`LLVMCoroutinePicture class>>exportAllTo:` makes the pictures of all `LLVMCoroutinePatterns`. `LLVMCoroutineGallery` uses it for `docs/images`.

`canvas` has the size of the whole picture, for a file. `canvasToScroll` is for a window.
"
Class {
	#name : 'LLVMCoroutinePicture',
	#superclass : 'Object',
	#instVars : [
		'title',
		'events'
	],
	#classInstVars : [
		'fonts'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'fonts' }
LLVMCoroutinePicture class >> boldFontOfSize: aNumber [

	^ self fontOfSize: aNumber emphasis: TextEmphasis bold emphasisCode
]

{ #category : 'saving' }
LLVMCoroutinePicture class >> export: patterns to: aDirectory [
	"Run these LLVMCoroutinePatterns and save their pictures, as coroutine-generator.png and so on."

	patterns do: [ :each |
		(LLVMCoroutinePatterns perform: each) coroutinePicture savePngTo: aDirectory / ('coroutine-' , each , '.png') ]
]

{ #category : 'saving' }
LLVMCoroutinePicture class >> exportAllTo: aDirectory [

	self export: (LLVMCoroutinePatterns class selectorsInProtocol: #patterns) to: aDirectory
]

{ #category : 'fonts' }
LLVMCoroutinePicture class >> fontOfSize: aNumber [

	^ self fontOfSize: aNumber emphasis: TextEmphasis normal emphasisCode
]

{ #category : 'fonts' }
LLVMCoroutinePicture class >> fontOfSize: aNumber emphasis: aCode [
	"The font of Roassal, kept forever: cairo finds the glyphs of a font by the address of its face. If a font is collected, a
	new one can get the same address, and then cairo draws some of its letters with the old font."

	| family |
	family := RSLabel new fontName.
	^ (fonts ifNil: [ fonts := Dictionary new ])
		  at: { family. aNumber. aCode }
		  ifAbsentPut: [ (LogicalFont familyName: family pointSize: aNumber) emphasized: aCode ]
]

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

	| start end |
	start := aBox encompassingRectangle.
	end := another encompassingRectangle topCenter.
	start := end x > start right
		         ifTrue: [ start rightCenter ]
		         ifFalse: [ start leftCenter ].
	^ RSPolyline new
		  controlPoints: {
				  start.
				  (end x @ start y).
				  end };
		  noPaint;
		  color: self ink;
		  markerEnd: ((RSShapeFactory arrow
				    size: 10;
				    color: self ink;
				    yourself) asMarker
				   offset: 6;
				   yourself);
		  yourself
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> arrowsBetween: boxes [

	^ self moves collect: [ :i | self arrowFrom: (boxes at: i) to: (boxes at: i + 1) ]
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
	"The canvas has the size of the picture and shows it from its top left corner."

	| names labels columns boxes canvas |
	names := self lanes collect: [ :each | self text: each model: each font: (self class boldFontOfSize: 13) ].
	labels := events collect: [ :each | self text: each value model: each font: (self class fontOfSize: 13) ].
	columns := self columnsFor: names and: labels.
	self place: names and: labels in: columns.
	boxes := labels collect: [ :each | self boxAround: each in: (columns at: each model key) ].
	canvas := RSCanvas new.
	canvas
		addAll: self titles;
		addAll: (self linesIn: columns);
		addAll: (self arrowsBetween: boxes);
		addAll: boxes;
		addAll: names;
		addAll: labels.
	^ self fit: canvas
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> canvasToScroll [
	"For a window. It starts with the top left corner in the normal size; the space bar zooms until everything fits."

	| canvas controller |
	canvas := self canvas.
	controller := RSCanvasController new.
	controller zoomToFitInteraction noZoomToFitOnStart.
	canvas
		addInteraction: controller;
		originTopLeft.
	^ canvas
]

{ #category : 'colors' }
LLVMCoroutinePicture >> colorOf: aLane [
	"main is grey. With more lanes than colours the names still tell them apart."

	aLane = 'main' ifTrue: [ ^ self quietInk ].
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

{ #category : 'accessing' }
LLVMCoroutinePicture >> explanation [
	"The line under the title."

	^ events
		  ifEmpty: [ 'The program printed nothing.' ]
		  ifNotEmpty: [ 'Time goes down. An arrow leads to the next line when another lane prints it.' ]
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

{ #category : 'colors' }
LLVMCoroutinePicture >> ink [

	^ Color fromHexString: '191919'
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> lanes [
	"Everyone who does something, in the order of their first event."

	^ (events collect: [ :each | each key ]) asOrderedCollection removeDuplicates asArray
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> linesIn: columns [
	"From the name of a lane to its end."

	^ columns associations collect: [ :each |
		  RSLine new
			  startPoint: each value center x @ (each value top + 14);
			  endPoint: each value bottomCenter;
			  color: ((self colorOf: each key) alphaMixed: 0.4 with: Color white);
			  yourself ]
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> missingLibraryText [
	"Nil, or what to show when this machine does not have the library that draws me."

	[ CairoLibrary uniqueInstance libraryName ] on: Error do: [
		^ String lf join: { 'The picture needs the library cairo, which is not on this machine. The program printed:'. '' } , self printedLines ].
	^ nil
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> moves [
	"The numbers of the events that another lane follows."

	^ (1 to: events size - 1) select: [ :i | (events at: i) key ~= (events at: i + 1) key ]
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> place: names and: labels in: columns [

	names do: [ :each | each translateTo: (columns at: each model) center x @ (self rowOf: 0) ].
	labels withIndexDo: [ :each :i | each translateTo: (columns at: each model key) center x @ (self rowOf: i) ]
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> printedLines [

	^ events asArray collect: [ :each | each key , ': ' , each value ]
]

{ #category : 'colors' }
LLVMCoroutinePicture >> quietInk [
	"For main and for the explanation."

	^ Color fromHexString: '666666'
]

{ #category : 'private' }
LLVMCoroutinePicture >> rowOf: anInteger [
	"The y of the middle of an event."

	^ anInteger * 36
]

{ #category : 'saving' }
LLVMCoroutinePicture >> savePngTo: aFileReference [

	aFileReference ensureDelete.
	PNGReadWriter putForm: self canvas asForm onFileNamed: aFileReference fullName
]

{ #category : 'initialization' }
LLVMCoroutinePicture >> setText: aText title: aString [

	title := aString.
	events := aText lines reject: [ :each | each isEmpty ] thenCollect: [ :each | self eventOf: each ]
]

{ #category : 'private' }
LLVMCoroutinePicture >> text: aString model: anObject font: aFont [

	^ RSLabel new
		  font: aFont;
		  text: aString;
		  color: self ink;
		  model: anObject;
		  yourself
]

{ #category : 'accessing' }
LLVMCoroutinePicture >> title [

	^ title
]

{ #category : 'drawing' }
LLVMCoroutinePicture >> titles [
	"The title and how to read the picture."

	| titleLabel note |
	titleLabel := self text: title model: nil font: (self class boldFontOfSize: 18).
	note := (self text: self explanation model: nil font: (self class fontOfSize: 13))
		        color: self quietInk;
		        yourself.
	titleLabel translateTopLeftTo: 0 @ ((self rowOf: -2) - 16).
	note translateTopLeftTo: 0 @ (titleLabel encompassingRectangle bottom + 2).
	^ {
		  titleLabel.
		  note }
]

Class {
	#name : 'LLVMCoroutinePictureTest',
	#superclass : 'LLVMCoroutineDrawingTest',
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> boxesIn: aCanvas [
	"Of the events, in the order of time."

	^ aCanvas shapes asArray select: [ :each | each class = RSBox ]
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> canvasOf: lines [

	self skipWithoutCairo.
	^ (self pictureOf: lines) canvas
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> collectFonts [
	"A font is an ephemeron key of a cache, so it takes a second round after its finalization."

	3 timesRepeat: [
		Smalltalk garbageCollect.
		50 milliSeconds wait ]
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> exportedFilesDo: aBlock [

	self
		skipWithoutTools;
		skipWithoutCairo.
	self directoryDo: [ :directory |
		LLVMCoroutinePicture export: self shortPatterns to: directory.
		aBlock value: (directory files asArray sort: [ :a :b | a basename <= b basename ]) ]
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> isBlank: aForm [

	^ (0 to: aForm width - 1) allSatisfy: [ :x | (0 to: aForm height - 1) allSatisfy: [ :y | (aForm colorAt: x @ y) = Color white ] ]
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> labelOf: aString in: aCanvas [
	"The name of a lane or the title."

	^ aCanvas shapes detect: [ :each | each class = RSLabel and: [ each text = aString and: [ (each model isKindOf: Association) not ] ] ]
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> labelsOfEventsIn: aCanvas [
	"The texts of the events, in the order of time."

	^ aCanvas shapes asArray select: [ :each | each class = RSLabel and: [ each model isKindOf: Association ] ]
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> numbersProgram [
	"The coroutine numbers yields 0 and 1, and main asks twice."

	| module |
	module := LLVMModule named: 'numbers'.
	module defineFunction: 'numbers' returnType: LLVMType ptr paramTypes: {  } do: [ :b |
		| coroutine |
		coroutine := LLVMCoroutine on: b.
		coroutine
			promise: LLVMType i32 align: 4;
			beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		#( 0 1 ) do: [ :each |
			b printLine: 'numbers: yields %d' with: { LLVMValue i32: each }.
			coroutine yield: (LLVMValue i32: each) ].
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ].
	module defineFunction: 'main' returnType: LLVMType i32 paramTypes: {  } do: [ :b |
		| handle |
		handle := b call: 'numbers' returnType: LLVMType ptr args: {  }.
		b printLine: 'main: got %d' with: { b load: LLVMType i32 fromPromiseOf: handle align: 4 }.
		b coroResume: handle.
		b printLine: 'main: got %d' with: { b load: LLVMType i32 fromPromiseOf: handle align: 4 }.
		b
			coroDestroy: handle;
			ret: (LLVMValue i32: 0) ].
	^ module
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> pictureOf: lines [

	^ LLVMCoroutinePicture of: (String lf join: lines) title: 'test'
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> shortPatterns [
	"Pharo needs a second or more to compress each picture of the others. testPicturesOfThePatternsDiffer draws all
	patterns, and LLVMCoroutineGalleryTest>>testUpdateInADirectory exports all."

	^ #( #earlyCancel #producerAndConsumer )
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testArrowHeadsAreNotHidden [
	"The middle of a head would be on the edge of the box, and the box hides its half."

	| arrow marker |
	arrow := (self canvasOf: #( 'main: a' 'squares: b' )) shapes asArray detect: [ :each | each class = RSPolyline ].
	marker := arrow markerEnd.
	self
		assert: marker offset >= (marker shape height / 2)
		description: 'a head of ' , marker offset asString , ' above the box'
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testArrowsBetweenLanes [
	"From the side of a box down to the top of the next one, to the right and to the left."

	| canvas boxes arrows |
	canvas := self canvasOf: #( 'main: a' 'squares: b' 'squares: c' 'main: d' ).
	boxes := (self boxesIn: canvas) collect: [ :each | each encompassingRectangle ].
	arrows := (canvas shapes asArray select: [ :each | each class = RSPolyline ]) collect: [ :each | each controlPoints asArray ].
	self assert: arrows size = 2 description: arrows size asString , ' arrows'.
	self assert: (arrows first first closeTo: boxes first rightCenter precision: 2).
	self assert: (arrows first last closeTo: boxes second topCenter precision: 2).
	self assert: (arrows second first closeTo: boxes third leftCenter precision: 2).
	self assert: (arrows second last closeTo: boxes fourth topCenter precision: 2)
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testBoxesOfALaneFitItsLongestText [
	"All have the same width."

	| canvas boxes |
	canvas := self canvasOf: #( 'main: x' 'main: a text that is much longer than the others' 'main: y' ).
	boxes := self boxesIn: canvas.
	boxes with: (self labelsOfEventsIn: canvas) do: [ :box :label |
		self assert: (box encompassingRectangle containsRect: label encompassingRectangle).
		self assert: box width equals: boxes first width ]
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testCanvasIsAsLargeAsThePicture [
	"Seen from its top left corner, without a zoom."

	| canvas shapes |
	canvas := self canvasOf: #( 'main: a' 'squares: b' ).
	shapes := canvas encompassingRectangle.
	self assert: canvas camera scale equals: 1.
	self assert: ((canvas visibleRectangle insetBy: 15) containsRect: shapes).
	self assert: ((canvas visibleRectangle insetBy: 25) containsRect: shapes) not.
	self assert: canvas visibleRectangle topLeft equals: 0 @ 0
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testCoroutinesAreTheFirstTab [
	"The inspector opens with the first one, so the icon of a pattern shows its picture."

	| tabs |
	tabs := (LLVMModule methods flatCollect: [ :each | each pragmas ]) select: [ :each | each selector = #inspectorPresentationOrder:title: ].
	self
		assert: ((tabs sorted: [ :a :b | a arguments first < b arguments first ]) collect: [ :each | each arguments second ]) asArray
		equals: #( 'Coroutines' 'LLVM IR' )
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testEmptyLineIsNoEvent [

	self assert: (self pictureOf: #( 'main: a' '' 'main: b' )) events size equals: 2
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testEventsAreWhoAndWhat [

	self
		assert: (self pictureOf: #( 'main: resume' 'task 1: got: 7' '' )) events asArray
		equals: { ('main' -> 'resume'). ('task 1' -> 'got: 7') }
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testEventsHaveTheColourOfTheirLane [
	"main is grey."

	| canvas boxes colors |
	canvas := self canvasOf: #( 'main: a' 'squares: bbbbbbbb' 'numbers: c' 'squares: d' ).
	boxes := self boxesIn: canvas.
	self assert: boxes size = 4 description: boxes size asString , ' boxes'.
	boxes with: (self labelsOfEventsIn: canvas) do: [ :box :label |
		self assert: (box encompassingRectangle containsRect: label encompassingRectangle) ].
	colors := boxes collect: [ :each | each borderColor ].
	self assert: colors first saturation equals: 0.
	self assert: colors second saturation > 0.5.
	self assert: colors third saturation > 0.5.
	self deny: colors second equals: colors third.
	self assert: colors fourth equals: colors second
]

{ #category : 'tests - modules' }
LLVMCoroutinePictureTest >> testExportMakesAPictureOfEachPattern [

	self exportedFilesDo: [ :files |
		self
			assert: (files collect: [ :each | each basename ])
			equals: (self shortPatterns collect: [ :each | 'coroutine-' , each , '.png' ]).
		files do: [ :each |
			self deny: (self isBlank: (PNGReadWriter formFromFileNamed: each fullName)) description: each basename , ' is blank' ] ]
]

{ #category : 'tests - modules' }
LLVMCoroutinePictureTest >> testExportedPicturesAreOfTheirPattern [

	self exportedFilesDo: [ :files |
		| pictures |
		pictures := files collect: [ :each | each binaryReadStreamDo: [ :stream | stream upToEnd ] ].
		self assert: pictures asSet size = pictures size description: 'Two patterns have the same picture' ]
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testFontsSurviveThePicture [
	"cairo knows a font by the address of its face. When a font is collected and the next picture makes a new one at the same
	address, cairo draws single letters with the old font."

	| before fonts |
	self collectFonts.
	before := CairoScaledFont allInstances.
	self canvasOf: #( 'main: a' ).
	fonts := WeakArray withAll: (CairoScaledFont allInstances copyWithoutAll: before).
	self collectFonts.
	self
		assert: (fonts noneSatisfy: [ :each | each isNil ])
		description: (fonts count: [ :each | each isNil ]) asString , ' fonts were collected'
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testIRHasItsCoroutineLinesMarked [
	"Exactly the lines with a coroutine intrinsic have a background, from their first to their last character."

	| text marked start isMarkedAt |
	text := (self numbersProgram inspectionLLVMIR: SpPresenter new) text.
	isMarkedAt := [ :i | (text attributesAt: i) anySatisfy: [ :each | each isKindOf: TextBackgroundColor ] ].
	marked := 0.
	start := 1.
	text asString lines do: [ :line |
		| end isMarked |
		end := start + line size - 1.
		isMarked := line includesSubstring: '@llvm.coro.'.
		isMarked ifTrue: [ marked := marked + 1 ].
		start to: end do: [ :i |
			self assert: (isMarkedAt value: i) = isMarked description: (isMarked
					 ifTrue: [ 'no marked lines: ' ]
					 ifFalse: [ 'marked: ' ]) , line ].
		end < text size ifTrue: [ self deny: (isMarkedAt value: end + 1) description: 'the mark goes on after ' , line ].
		start := end + 2 ].
	self assert: marked > 5
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testInspectorPrintsTheLinesWithoutCairo [

	| presenter |
	self skipWithoutTools.
	presenter := self withoutCairoDo: [ self numbersProgram inspectionCoroutines: SpPresenter new ].
	self assert: presenter class equals: SpTextPresenter.
	self deny: presenter isEditable.
	self
		assert: presenter text asString lines asArray
		equals: #( 'The picture needs the library cairo, which is not on this machine. The program printed:' '' 'numbers: yields 0' 'main: got 0' 'numbers: yields 1' 'main: got 1' )
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testInspectorSaysWhichToolIsMissing [

	| presenter |
	presenter := self withoutToolsDo: [ self numbersProgram inspectionCoroutines: SpPresenter new ].
	self assert: presenter text asString equals: 'There is no opt on this machine'
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testInspectorShowsTheCoroutines [

	| presenter |
	self
		skipWithoutTools;
		skipWithoutCairo.
	presenter := self numbersProgram inspectionCoroutines: SpPresenter new.
	self assert: ((self labelsOfEventsIn: presenter canvas) collect: [ :each | each text ]) equals: #( 'yields 0' 'got 0' 'yields 1' 'got 1' ).
	self assert: presenter canvas controllerInteraction notNil
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testInspectorShowsTheIR [

	| module presenter |
	module := self numbersProgram.
	presenter := module inspectionLLVMIR: SpPresenter new.
	self assert: presenter text asString equals: module printIR.
	self assert: (presenter text attributesAt: 1) equals: ((LLVMIRTextStyler style: module printIR) attributesAt: 1).
	self deny: presenter isEditable
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testInspectorShowsTheTextInItsNormalSize [
	"A window smaller than the picture shows its start, also after the animations of the first moment."

	| canvas |
	self
		skipWithoutTools;
		skipWithoutCairo.
	canvas := (self numbersProgram inspectionCoroutines: SpPresenter new) canvas.
	canvas extent: 300 @ 150.
	2 timesRepeat: [
		canvas asForm.
		100 milliSeconds wait ].
	canvas asForm.
	self assert: canvas camera scale equals: 1.
	self assert: canvas visibleRectangle equals: (0 @ 0 extent: 300 @ 150)
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testLanesAreVisible [
	"A line under the name of each lane, from there to the last event, in a colour of its own."

	| canvas lines names boxes |
	canvas := self canvasOf: #( 'main: a' 'squares: b' 'main: c' ).
	lines := canvas shapes asArray select: [ :each | each class = RSLine ].
	self assert: lines size = 2 description: lines size asString , ' lines'.
	names := #( 'main' 'squares' ) collect: [ :each | self labelOf: each in: canvas ].
	boxes := self boxesIn: canvas.
	lines with: names do: [ :line :name |
		self assert: line startPoint x rounded equals: name position x rounded.
		self assert: (line startPoint y between: name encompassingRectangle bottom and: boxes first encompassingRectangle top).
		self assert: line endPoint y >= boxes last encompassingRectangle bottom ].
	self deny: lines first color equals: lines second color
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testLanesHaveTheirName [
	"Over the first event, and the lane is wide enough for the name too."

	| canvas names |
	canvas := self canvasOf: #( 'main: a' 'a coroutine with a long name: b' 'numbers: c' ).
	names := #( 'main' 'a coroutine with a long name' 'numbers' ) collect: [ :each | self labelOf: each in: canvas ].
	names with: (self labelsOfEventsIn: canvas) do: [ :name :event |
		self assert: name position x rounded equals: event position x rounded ].
	self assert: (names collect: [ :each | each encompassingRectangle bottom ]) max < (self labelsOfEventsIn: canvas) first encompassingRectangle top.
	names overlappingPairsDo: [ :left :right |
		self assert: left encompassingRectangle right + 20 < right encompassingRectangle left ]
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testLineWithoutWhoIsOfMain [

	self assert: (self pictureOf: #( 'the end' )) events asArray equals: { ('main' -> 'the end') }
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testLongTextsDoNotOverlap [
	"Each lane is as wide as its own longest text needs."

	| labels widths |
	labels := self labelsOfEventsIn: (self canvasOf:
			           #( 'a: a text that is much longer than all the others in this picture' 'b: short' 'c: another text that is quite long' 'd: x' )).
	labels overlappingPairsDo: [ :left :right |
		self assert: left encompassingRectangle right + 20 < right encompassingRectangle left ].
	widths := labels overlappingPairsCollect: [ :left :right | right position x - left position x ].
	self assert: widths last < widths first
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testMoreLanesThanColours [

	| canvas |
	canvas := self canvasOf: ((1 to: 10) collect: [ :i | 'task ' , i asString , ': runs' ]).
	self assert: (self boxesIn: canvas) size equals: 10
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testMovesBetweenLanes [
	"Another lane follows the events 1 and 3. The event 2 goes on in its own lane."

	self assert: (self pictureOf: #( 'main: a' 'squares: b' 'squares: c' 'main: d' )) moves equals: #( 1 3 ).
	self assert: (self pictureOf: #(  )) moves isEmpty
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testOldPicturesAreFreedWithoutCairo [
	"While a test does without cairo, the image can finalize a surface of an earlier test, with a callout."

	| library |
	library := CairoLibrary uniqueInstance.
	self withoutCairoDo: [ self assert: AthensCairoSurface ffiLibrary asFFILibrary identicalTo: library ]
]

{ #category : 'tests - modules' }
LLVMCoroutinePictureTest >> testPictureLeavesNoFiles [
	"Looks at the toolchains of this image, because others may work in the same directory for temporary files."

	| before |
	self skipWithoutTools.
	before := LLVMToolchain allInstances.
	self numbersProgram coroutinePicture.
	self deny: ((LLVMToolchain allInstances copyWithoutAll: before) anySatisfy: [ :each | each directory exists ])
]

{ #category : 'tests - modules' }
LLVMCoroutinePictureTest >> testPictureOfAProgram [

	| picture |
	self skipWithoutTools.
	picture := self numbersProgram coroutinePicture.
	self assert: picture title equals: 'numbers'.
	self
		assert: picture events asArray
		equals: { ('numbers' -> 'yields 0'). ('main' -> 'got 0'). ('numbers' -> 'yields 1'). ('main' -> 'got 1') }
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testPictureOfNothing [

	| canvas |
	canvas := self canvasOf: #(  ).
	self assert: (self labelOf: 'The program printed nothing.' in: canvas) notNil.
	self assert: (self boxesIn: canvas) isEmpty
]

{ #category : 'tests - modules' }
LLVMCoroutinePictureTest >> testPicturesOfThePatternsDiffer [
	"Without files, because Pharo needs a second to compress each. So this can look at all patterns."

	| forms |
	self
		skipWithoutTools;
		skipWithoutCairo.
	forms := (LLVMCoroutinePatterns class selectorsInProtocol: #patterns) collect: [ :each |
		         | form |
		         form := (LLVMCoroutinePatterns perform: each) coroutinePicture canvas asForm.
		         self deny: (self isBlank: form) description: 'The picture of ' , each , ' is blank'.
		         { form extent. form bits } ].
	self assert: forms asSet size = forms size description: 'Two patterns have the same picture'
]

{ #category : 'tests - modules' }
LLVMCoroutinePictureTest >> testProgramForAPictureHasLittleTime [
	"The image waits for the program. Its end is a core dump, and Linux can need a second for each: when other images run
	the tests of the toolchains, this one waits for theirs."

	| module text |
	self
		timeLimit: 60 seconds;
		skipWithoutTools.
	module := LLVMModule named: 'endless'.
	module defineFunction: 'main' returnType: LLVMType i32 paramTypes: {  } do: [ :b |
		b while: [ LLVMValue i1: true ] do: [  ].
		b ret: (LLVMValue i32: 0) ].
	text := [
	        module coroutinePicture.
	        'no error' ] on: Error do: [ :error | error messageText ].
	self assert: text equals: 'The program was stopped after 2 s of processor time'
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testSavePng [
	"The file has the size of the canvas, a white background and something on it."

	| picture |
	self skipWithoutCairo.
	picture := self pictureOf: #( 'main: a' 'squares: b' ).
	self directoryDo: [ :directory |
		| file form |
		file := directory / 'picture.png'.
		picture savePngTo: file.
		form := PNGReadWriter formFromFileNamed: file fullName.
		self assert: form extent equals: picture canvas extent.
		self assert: (form colorAt: 2 @ 2) equals: Color white.
		self deny: (self isBlank: form) ]
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testSavedPngReplacesALongerFile [
	"Nothing of the old file stays at the end."

	self skipWithoutCairo.
	self directoryDo: [ :directory |
		| file |
		file := directory / 'picture.png'.
		file writeStreamDo: [ :stream | stream nextPutAll: (String new: 200000 withAll: $x) ].
		(self pictureOf: #( 'main: a' )) savePngTo: file.
		self deny: (file binaryReadStreamDo: [ :stream | stream upToEnd last ]) = $x asInteger description: 'The file has the end of the old one' ]
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testTabOfTheCoroutinesHasTheWholeHeight [
	"No evaluator under it."

	| context |
	context := StInspectionContext new.
	self numbersProgram inspectionCoroutinesContext: context.
	self deny: context hasEvaluator
]

{ #category : 'tests - inspector' }
LLVMCoroutinePictureTest >> testTabOnlyForAProgramWithCoroutines [
	"It needs a main function and a coroutine."

	| program hasTab |
	hasTab := [ :module |
	          | context |
	          context := StInspectionContext new.
	          module inspectionCoroutinesContext: context.
	          context isActive ].
	program := self numbersProgram.
	self assert: (hasTab value: program).
	program := LLVMModule named: 'plain'.
	program defineFunction: 'main' returnType: LLVMType i32 paramTypes: {  } do: [ :b | b ret: (LLVMValue i32: 0) ].
	self deny: (hasTab value: program).
	program := LLVMModule named: 'library'.
	program defineFunction: 'numbers' returnType: LLVMType ptr paramTypes: {  } do: [ :b |
		(LLVMCoroutine on: b)
			beginAllocatingWith: 'malloc' sizeType: LLVMType i64;
			finalSuspend;
			endFreeingWith: 'free' ].
	self deny: (hasTab value: program)
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testTimeGoesDown [

	| labels x |
	labels := self labelsOfEventsIn: (self canvasOf: #( 'main: a' 'squares: bbb' 'squares: c' 'main: ddddd' )).
	self assert: (labels collect: [ :each | each text ]) equals: #( 'a' 'bbb' 'c' 'ddddd' ).
	labels overlappingPairsDo: [ :above :below | self assert: above encompassingRectangle bottom < below encompassingRectangle top ].
	x := labels collect: [ :each | each position x rounded ].
	self assert: x first equals: x fourth.
	self assert: x second equals: x third.
	self assert: x first < x second
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testTimelineHasALaneForEachWho [
	"In the order of their first event."

	self assert: (self pictureOf: #( 'main: a' 'squares: b' 'main: c' 'numbers: d' 'squares: e' )) lanes equals: #( 'main' 'squares' 'numbers' )
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testTitleAndNamesStandOut [
	"The title is large and bold, the names of the lanes are bold, and the texts are neither."

	| canvas fonts |
	canvas := self canvasOf: #( 'main: a' ).
	fonts := #( 'test' 'main' 'a' ) collect: [ :text | (canvas shapes detect: [ :each | each class = RSLabel and: [ each text = text ] ]) font ].
	self assert: (fonts collect: [ :each | each pointSize ]) equals: #( 18 13 13 ).
	self assert: (fonts collect: [ :each | each realFont isBold ]) equals: #( true true false )
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testTitleIsOnTop [
	"Over the names of the lanes, with a line that says how to read the picture."

	| canvas title explanation name |
	canvas := self canvasOf: #( 'main: a' ).
	title := self labelOf: 'test' in: canvas.
	explanation := self labelOf: 'Time goes down. An arrow leads to the next line when another lane prints it.' in: canvas.
	name := self labelOf: 'main' in: canvas.
	self assert: title encompassingRectangle bottom <= explanation encompassingRectangle top.
	self assert: explanation encompassingRectangle bottom < name encompassingRectangle top.
	self assert: title encompassingRectangle left rounded equals: explanation encompassingRectangle left rounded
]

{ #category : 'tests - picture' }
LLVMCoroutinePictureTest >> testTitleStandsApartFromTheLanes [

	| canvas explanation gap |
	canvas := self canvasOf: #( 'main: a' ).
	explanation := canvas shapes asArray detect: [ :each | each class = RSLabel and: [ each text beginsWith: 'Time goes down' ] ].
	gap := (self labelOf: 'main' in: canvas) encompassingRectangle top - explanation encompassingRectangle bottom.
	self assert: gap >= 14 description: 'only ' , gap rounded asString , ' pixels'
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> withoutCairoDo: aBlock [
	"The library object that the drawing asks for the name of the file does not find one."

	| library |
	library := CairoLibrary uniqueInstance.
	CairoLibrary instVarNamed: #uniqueInstance put: (LLVMMissingCairo insteadOf: library).
	^ aBlock ensure: [ CairoLibrary instVarNamed: #uniqueInstance put: library ]
]

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> withoutToolsDo: aBlock [

	| environment old |
	environment := OSEnvironment current.
	old := #( 'PATH' 'HOME' 'LLVMIR_OPT' 'LLVMIR_LLC' ) collect: [ :each | each -> (environment at: each ifAbsent: [ nil ]) ].
	old do: [ :each | environment at: each key put: '/nowhere' ].
	^ aBlock ensure: [
		  old do: [ :each |
			  each value
				  ifNil: [ environment removeKey: each key ]
				  ifNotNil: [ environment at: each key put: each value ] ] ]
]

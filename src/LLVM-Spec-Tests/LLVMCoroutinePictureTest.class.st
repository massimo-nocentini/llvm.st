Class {
	#name : 'LLVMCoroutinePictureTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'helpers' }
LLVMCoroutinePictureTest >> pictureOf: lines [

	^ LLVMCoroutinePicture of: (String lf join: lines) title: 'test'
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testControlMovesBetweenLanes [
	"Control is somewhere else after the events 1 and 3. The event 2 goes on in its own lane."

	self assert: (self pictureOf: #( 'main: a' 'squares: b' 'squares: c' 'main: d' )) moves equals: #( 1 3 ).
	self assert: (self pictureOf: #(  )) moves isEmpty
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testEventsAreWhoAndWhat [

	self
		assert: (self pictureOf: #( 'main: resume' 'task 1: got: 7' '' )) events asArray
		equals: { ('main' -> 'resume'). ('task 1' -> 'got: 7') }
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testLineWithoutWhoIsOfMain [

	self assert: (self pictureOf: #( 'the end' )) events asArray equals: { ('main' -> 'the end') }
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testTimelineHasALaneForEachWho [
	"In the order of their first event."

	self assert: (self pictureOf: #( 'main: a' 'squares: b' 'main: c' 'numbers: d' 'squares: e' )) lanes equals: #( 'main' 'squares' 'numbers' )
]

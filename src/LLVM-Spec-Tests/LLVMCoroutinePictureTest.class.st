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
LLVMCoroutinePictureTest >> testEventsAreWhoAndWhat [

	self
		assert: (self pictureOf: #( 'main: resume' 'task 1: got: 7' '' )) events asArray
		equals: { ('main' -> 'resume'). ('task 1' -> 'got: 7') }
]

{ #category : 'tests - events' }
LLVMCoroutinePictureTest >> testLineWithoutWhoIsOfMain [

	self assert: (self pictureOf: #( 'the end' )) events asArray equals: { ('main' -> 'the end') }
]

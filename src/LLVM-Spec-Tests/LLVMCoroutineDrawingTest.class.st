"
I have what the tests of pictures and of the gallery share: a directory for their files, and skips without the tools or the library cairo.
"
Class {
	#name : 'LLVMCoroutineDrawingTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'testing' }
LLVMCoroutineDrawingTest class >> isAbstract [

	^ self == LLVMCoroutineDrawingTest
]

{ #category : 'running' }
LLVMCoroutineDrawingTest >> defaultTimeLimit [
	"The pictures of all patterns need about ten seconds, because Pharo compresses a PNG file slowly."

	^ 60 seconds
]

{ #category : 'helpers' }
LLVMCoroutineDrawingTest >> directoryDo: aBlock [

	| directory |
	directory := FileLocator temp asFileReference / ('llvm_pictures_' , UUID new asString36).
	directory createDirectory.
	[ aBlock value: directory ] ensure: [ directory ensureDeleteAll ]
]

{ #category : 'helpers' }
LLVMCoroutineDrawingTest >> skipWithoutCairo [

	(LLVMCoroutinePicture of: '' title: '') missingLibraryText ifNotNil: [ self skip: 'Cairo is not available' ]
]

{ #category : 'helpers' }
LLVMCoroutineDrawingTest >> skipWithoutTools [

	| toolchain |
	toolchain := LLVMToolchain new.
	[ toolchain missingToolsToRun ifNotNil: [ :text | self skip: text ] ] ensure: [ toolchain release ]
]

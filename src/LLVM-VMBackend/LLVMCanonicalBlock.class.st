"
A basic block inside a canonical LLVM IR bytecode handler (`canonical.ll`).
"
Class {
	#name : 'LLVMCanonicalBlock',
	#superclass : 'Object',
	#instVars : [
		'label',
		'lines'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'instance creation' }
LLVMCanonicalBlock class >> label: aString [

	^ self new
		  label: aString;
		  yourself
]

{ #category : 'adding' }
LLVMCanonicalBlock >> addLine: aString [

	lines add: aString
]

{ #category : 'initialization' }
LLVMCanonicalBlock >> initialize [

	super initialize.
	label := '0'.
	lines := OrderedCollection new
]

{ #category : 'accessing' }
LLVMCanonicalBlock >> label [

	^ label
]

{ #category : 'accessing' }
LLVMCanonicalBlock >> label: aString [

	label := aString
]

{ #category : 'accessing' }
LLVMCanonicalBlock >> lines [

	^ lines
]

{ #category : 'accessing' }
LLVMCanonicalBlock >> lines: aCollection [

	lines := aCollection asOrderedCollection
]

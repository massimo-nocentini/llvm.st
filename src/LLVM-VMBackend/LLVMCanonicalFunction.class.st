"
A parsed canonical LLVM IR function (`bc_*`) from `canonical.ll`.
"
Class {
	#name : 'LLVMCanonicalFunction',
	#superclass : 'Object',
	#instVars : [
		'name',
		'blocks'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'instance creation' }
LLVMCanonicalFunction class >> name: aString blocks: aBlockCollection [

	^ self new
		  name: aString;
		  blocks: aBlockCollection;
		  yourself
]

{ #category : 'accessing' }
LLVMCanonicalFunction >> blockMap [

	| d |
	d := Dictionary new: blocks size.
	blocks do: [ :b | d at: b label put: b ].
	^ d
]

{ #category : 'accessing' }
LLVMCanonicalFunction >> blocks [

	^ blocks
]

{ #category : 'accessing' }
LLVMCanonicalFunction >> blocks: aCollection [

	blocks := aCollection asArray
]

{ #category : 'accessing' }
LLVMCanonicalFunction >> name [

	^ name
]

{ #category : 'accessing' }
LLVMCanonicalFunction >> name: aString [

	name := aString
]

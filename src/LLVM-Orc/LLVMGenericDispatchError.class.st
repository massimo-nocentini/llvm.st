"
I am the base exception class for VM-native multiple dispatch errors (`LLVMGenericDispatch` and `GenericDispatchVM`).

Subclasses represent specific runtime dispatch failures:
- `LLVMNoApplicableMethodError` (`ec = 101`)
- `LLVMAmbiguousMethodError` (`ec = 102`)
- `LLVMNoNextMethodError` (`ec = 104`)
While `LLVMGenericDispatchError` itself is also signaled for invalid descriptors, arity mismatches (`ec = 103`), or malformed dispatch predicates.
"
Class {
	#name : 'LLVMGenericDispatchError',
	#superclass : 'Error',
	#instVars : [
		'selector',
		'ownerClass',
		'arguments',
		'errorCode'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'signaling' }
LLVMGenericDispatchError class >> formatArgumentClasses: anArrayOrNil [

	anArrayOrNil isCollection ifFalse: [ ^ '()' ].
	^ '(' , (', ' join: (anArrayOrNil collect: [ :each |
			   | cls |
			   cls := thisContext objectClass: each.
			   (cls name ifNil: [ cls printString ]) asString ])) , ')'
]

{ #category : 'signaling' }
LLVMGenericDispatchError class >> formatOwner: aBehaviorOrNil selector: aSelectorOrNil [

	| ownerName selName |
	ownerName := aBehaviorOrNil
		             ifNil: [ '<unknown>' ]
		             ifNotNil: [ (aBehaviorOrNil name ifNil: [ aBehaviorOrNil printString ]) asString ].
	selName := aSelectorOrNil
		           ifNil: [ '<unknown>' ]
		           ifNotNil: [ '#' , aSelectorOrNil asString ].
	^ ownerName , '>>' , selName
]

{ #category : 'signaling' }
LLVMGenericDispatchError class >> signalForSelector: aSelector ownerClass: aBehavior arguments: anArray errorCode: anInteger message: aMessageString [

	^ self new
		  selector: aSelector;
		  ownerClass: aBehavior;
		  arguments: anArray;
		  errorCode: anInteger;
		  signal: aMessageString
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> arguments [

	^ arguments
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> arguments: anArrayOrNil [

	arguments := anArrayOrNil
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> errorCode [

	^ errorCode
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> errorCode: anIntegerOrNil [

	errorCode := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> ownerClass [

	^ ownerClass
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> ownerClass: aBehaviorOrNil [

	ownerClass := aBehaviorOrNil
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> selector [

	^ selector
]

{ #category : 'accessing' }
LLVMGenericDispatchError >> selector: aSymbolOrNil [

	selector := aSymbolOrNil
]

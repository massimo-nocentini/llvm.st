"
I am signaled (`ec = 102`) when two or more maximal applicable generic method rules match the runtime receiver and arguments and neither dominates the other under the active specificity policy (`#symmetric` or tied `#clos`).
"
Class {
	#name : 'LLVMAmbiguousMethodError',
	#superclass : 'LLVMGenericDispatchError',
	#instVars : [
		'candidates'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'signaling' }
LLVMAmbiguousMethodError class >> signalForSelector: aSelector ownerClass: aBehavior arguments: anArray [

	^ self
		  signalForSelector: aSelector
		  ownerClass: aBehavior
		  arguments: anArray
		  candidates: nil
]

{ #category : 'signaling' }
LLVMAmbiguousMethodError class >> signalForSelector: aSelector ownerClass: aBehavior arguments: anArray candidates: aCandidatesArrayOrNil [

	| msg |
	msg := 'Ambiguous generic method dispatch for '
	       , (self formatOwner: aBehavior selector: aSelector)
	       , ' with arguments '
	       , (self formatArgumentClasses: anArray).
	^ self new
		  selector: aSelector;
		  ownerClass: aBehavior;
		  arguments: anArray;
		  errorCode: 102;
		  candidates: aCandidatesArrayOrNil;
		  signal: msg
]

{ #category : 'accessing' }
LLVMAmbiguousMethodError >> candidates [

	^ candidates
]

{ #category : 'accessing' }
LLVMAmbiguousMethodError >> candidates: anArrayOrNil [

	candidates := anArrayOrNil
]

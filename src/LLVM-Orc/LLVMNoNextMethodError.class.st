"
I am signaled (`ec = 104`) when `LLVMGenericDispatch callNextMethod` (`primitiveCallNextMethod`) is invoked and there is no less-specific applicable method remaining in the generic call chain (or when invoked outside an active generic method execution).
"
Class {
	#name : 'LLVMNoNextMethodError',
	#superclass : 'LLVMGenericDispatchError',
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'signaling' }
LLVMNoNextMethodError class >> signalForSelector: aSelector ownerClass: aBehavior arguments: anArray [

	| msg |
	msg := 'No next generic method available for '
	       , (self formatOwner: aBehavior selector: aSelector)
	       , ' with arguments '
	       , (self formatArgumentClasses: anArray).
	^ self
		  signalForSelector: aSelector
		  ownerClass: aBehavior
		  arguments: anArray
		  errorCode: 104
		  message: msg
]

{ #category : 'signaling' }
LLVMNoNextMethodError class >> signalNoNextMethod [

	^ self
		  signalForSelector: nil
		  ownerClass: nil
		  arguments: nil
		  errorCode: 104
		  message: 'No next generic method available in active generic dispatch chain'
]

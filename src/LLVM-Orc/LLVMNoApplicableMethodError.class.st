"
I am signaled (`ec = 101`) when a VM-native generic method send has no applicable rule matching the runtime receiver and arguments and no `fallbackMethod` is configured on the descriptor.
"
Class {
	#name : 'LLVMNoApplicableMethodError',
	#superclass : 'LLVMGenericDispatchError',
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'signaling' }
LLVMNoApplicableMethodError class >> signalForSelector: aSelector ownerClass: aBehavior arguments: anArray [

	| msg |
	msg := 'No applicable generic method for '
	       , (self formatOwner: aBehavior selector: aSelector)
	       , ' with arguments '
	       , (self formatArgumentClasses: anArray).
	^ self
		  signalForSelector: aSelector
		  ownerClass: aBehavior
		  arguments: anArray
		  errorCode: 101
		  message: msg
]

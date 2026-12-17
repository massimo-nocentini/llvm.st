"
I am signaled when an `LLVMOrcEngine` / `LLVMOrcPlugin` operation fails (invalid IR, verifier error, forbidden symbol/ctor, mismatched AOT metadata, ABI mismatch, stale/invalid handle, unsupported method, or plugin unavailability).
"
Class {
	#name : 'LLVMOrcError',
	#superclass : 'Error',
	#instVars : [
		'primitiveName',
		'errorCode',
		'pluginMessage'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'signaling' }
LLVMOrcError class >> signalPrimitive: aPrimitiveName errorCode: anErrorCode pluginMessage: aPluginMessage [

	| msg |
	msg := String streamContents: [ :s |
		       s nextPutAll: aPrimitiveName.
		       (aPluginMessage notNil and: [ aPluginMessage isNotEmpty ])
			       ifTrue: [
				       s
					       nextPutAll: ': ';
					       nextPutAll: aPluginMessage ]
			       ifFalse: [
				       anErrorCode ifNotNil: [
					       s
						       nextPutAll: ' failed (';
						       print: anErrorCode;
						       nextPut: $) ] ] ].
	^ self new
		  primitiveName: aPrimitiveName;
		  errorCode: anErrorCode;
		  pluginMessage: aPluginMessage;
		  signal: msg
]

{ #category : 'accessing' }
LLVMOrcError >> errorCode [

	^ errorCode
]

{ #category : 'accessing' }
LLVMOrcError >> errorCode: anObject [

	errorCode := anObject
]

{ #category : 'accessing' }
LLVMOrcError >> pluginMessage [

	^ pluginMessage
]

{ #category : 'accessing' }
LLVMOrcError >> pluginMessage: aStringOrNil [

	pluginMessage := aStringOrNil
]

{ #category : 'accessing' }
LLVMOrcError >> primitiveName [

	^ primitiveName
]

{ #category : 'accessing' }
LLVMOrcError >> primitiveName: aStringOrNil [

	primitiveName := aStringOrNil
]

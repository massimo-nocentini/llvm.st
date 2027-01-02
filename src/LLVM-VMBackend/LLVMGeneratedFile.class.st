"
Writes the output files of the VM build in UTF-8. A file that would not change is left alone, for the sake of its
modification time, and a file that changes is written under another name first, so that an interrupted build
leaves no half of it.
"
Class {
	#name : 'LLVMGeneratedFile',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'writing' }
LLVMGeneratedFile class >> write: aString to: aPathOrFileReference [
	"Answer the FileReference."

	| outRef outBytes existingBytes tmpRef |
	outRef := aPathOrFileReference asFileReference.
	outBytes := aString utf8Encoded.
	existingBytes := outRef exists
		                 ifTrue: [
			                 [ outRef binaryReadStreamDo: [ :s | s contents ] ]
				                 on: Error
				                 do: [ :ex | nil ] ]
		                 ifFalse: [ nil ].
	existingBytes = outBytes ifTrue: [ ^ outRef ].
	outRef parent ensureCreateDirectory.
	tmpRef := outRef parent / (outRef basename , '.tmp.' , UUID new asString36).
	[
		tmpRef ensureDelete.
		tmpRef binaryWriteStreamDo: [ :s | s nextPutAll: outBytes ].
		outRef ensureDelete.
		tmpRef moveTo: outRef ]
		ifCurtailed: [ tmpRef ensureDelete ].
	^ outRef
]

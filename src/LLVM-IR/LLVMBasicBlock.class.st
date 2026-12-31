"
I represent a single basic block inside an `LLVMFunction`, holding its label name, ordered IR instruction strings, and termination state.
"
Class {
	#name : 'LLVMBasicBlock',
	#superclass : 'Object',
	#instVars : [
		'function',
		'name',
		'instructions',
		'isTerminated',
		'currentDebugLocationId'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMBasicBlock class >> named: aLabelString in: anLLVMFunction [

	^ self new
		  initializeNamed: aLabelString in: anLLVMFunction;
		  yourself
]

{ #category : 'building' }
LLVMBasicBlock >> addEntryAllocaInstruction: anIRLineString [
	"Insert a static alloca at the beginning of this entry block so it dominates the entire function and promotes cleanly under mem2reg."

	instructions addFirst: anIRLineString
]

{ #category : 'building' }
LLVMBasicBlock >> addInstruction: anIRLineString [

	isTerminated ifTrue: [
		self error: 'Cannot append instruction to already-terminated block %' , name ].
	instructions add: (self formatInstructionWithDebugLocation: anIRLineString)
]

{ #category : 'building' }
LLVMBasicBlock >> addTerminator: anIRLineString [

	isTerminated ifTrue: [
		self error: 'Cannot append terminator to already-terminated block %' , name ].
	instructions add: (self formatInstructionWithDebugLocation: anIRLineString).
	isTerminated := true
]

{ #category : 'accessing' }
LLVMBasicBlock >> currentDebugLocationId [

	^ currentDebugLocationId
]

{ #category : 'accessing' }
LLVMBasicBlock >> currentDebugLocationId: anIntegerOrNil [

	currentDebugLocationId := anIntegerOrNil
]

{ #category : 'private' }
LLVMBasicBlock >> formatInstructionWithDebugLocation: anIRLineString [

	(currentDebugLocationId isNil or: [ anIRLineString includesSubstring: '!dbg !' ])
		ifTrue: [ ^ anIRLineString ].
	^ anIRLineString , ', !dbg !' , currentDebugLocationId asString
]

{ #category : 'accessing' }
LLVMBasicBlock >> function [

	^ function
]

{ #category : 'initialization' }
LLVMBasicBlock >> initializeNamed: aLabelString in: anLLVMFunction [

	name := aLabelString.
	function := anLLVMFunction.
	instructions := OrderedCollection new.
	isTerminated := false
]

{ #category : 'accessing' }
LLVMBasicBlock >> instructions [

	^ instructions
]

{ #category : 'testing' }
LLVMBasicBlock >> isEmpty [

	^ instructions isEmpty
]

{ #category : 'testing' }
LLVMBasicBlock >> isTerminated [

	^ isTerminated
]

{ #category : 'accessing' }
LLVMBasicBlock >> labelOperand [

	^ '%' , (LLVMIRPrinter formatIdentifier: name)
]

{ #category : 'accessing' }
LLVMBasicBlock >> name [

	^ name
]

{ #category : 'printing' }
LLVMBasicBlock >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: name;
		nextPut: $)
]

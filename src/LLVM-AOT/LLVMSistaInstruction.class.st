"
I represent a single decoded SistaV1 bytecode instruction (including any `extA` 224 / `extB` 225 extension prefixes) produced by `LLVMSistaDecoder`.
"
Class {
	#name : 'LLVMSistaInstruction',
	#superclass : 'Object',
	#instVars : [
		'pc',
		'nextPc',
		'byteLength',
		'opcode',
		'operand',
		'rawBytes',
		'extA',
		'extB',
		'hasExtA',
		'hasExtB',
		'isJump',
		'isConditionalJump',
		'jumpTarget',
		'stackEffect'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'accessing' }
LLVMSistaInstruction >> byteLength [

	^ byteLength
]

{ #category : 'accessing' }
LLVMSistaInstruction >> byteLength: anInteger [

	byteLength := anInteger
]

{ #category : 'accessing' }
LLVMSistaInstruction >> extA [

	^ extA
]

{ #category : 'accessing' }
LLVMSistaInstruction >> extA: anInteger [

	extA := anInteger
]

{ #category : 'accessing' }
LLVMSistaInstruction >> extB [

	^ extB
]

{ #category : 'accessing' }
LLVMSistaInstruction >> extB: anInteger [

	extB := anInteger
]

{ #category : 'testing' }
LLVMSistaInstruction >> hasExtA [

	^ hasExtA == true
]

{ #category : 'accessing' }
LLVMSistaInstruction >> hasExtA: aBoolean [

	hasExtA := aBoolean
]

{ #category : 'testing' }
LLVMSistaInstruction >> hasExtB [

	^ hasExtB == true
]

{ #category : 'accessing' }
LLVMSistaInstruction >> hasExtB: aBoolean [

	hasExtB := aBoolean
]

{ #category : 'testing' }
LLVMSistaInstruction >> isBackwardJump [

	^ self isJump and: [ jumpTarget notNil and: [ jumpTarget < nextPc ] ]
]

{ #category : 'testing' }
LLVMSistaInstruction >> isConditionalJump [

	^ isConditionalJump == true
]

{ #category : 'accessing' }
LLVMSistaInstruction >> isConditionalJump: aBoolean [

	isConditionalJump := aBoolean
]

{ #category : 'testing' }
LLVMSistaInstruction >> isJump [

	^ isJump == true
]

{ #category : 'accessing' }
LLVMSistaInstruction >> isJump: aBoolean [

	isJump := aBoolean
]

{ #category : 'testing' }
LLVMSistaInstruction >> isReturn [

	^ opcode between: 88 and: 94
]

{ #category : 'accessing' }
LLVMSistaInstruction >> jumpTarget [

	^ jumpTarget
]

{ #category : 'accessing' }
LLVMSistaInstruction >> jumpTarget: anIntegerOrNil [

	jumpTarget := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMSistaInstruction >> nextPc [

	^ nextPc
]

{ #category : 'accessing' }
LLVMSistaInstruction >> nextPc: anInteger [

	nextPc := anInteger
]

{ #category : 'accessing' }
LLVMSistaInstruction >> opcode [

	^ opcode
]

{ #category : 'accessing' }
LLVMSistaInstruction >> opcode: anInteger [

	opcode := anInteger
]

{ #category : 'accessing' }
LLVMSistaInstruction >> operand [

	^ operand
]

{ #category : 'accessing' }
LLVMSistaInstruction >> operand: anIntegerOrNil [

	operand := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMSistaInstruction >> pc [

	^ pc
]

{ #category : 'accessing' }
LLVMSistaInstruction >> pc: anInteger [

	pc := anInteger
]

{ #category : 'printing' }
LLVMSistaInstruction >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: 'pc=';
		print: pc;
		nextPutAll: ' op=';
		print: opcode.
	operand ifNotNil: [
		aStream
			nextPutAll: ' arg=';
			print: operand ].
	jumpTarget ifNotNil: [
		aStream
			nextPutAll: ' ->';
			print: jumpTarget ].
	aStream nextPut: $)
]

{ #category : 'accessing' }
LLVMSistaInstruction >> rawBytes [

	^ rawBytes
]

{ #category : 'accessing' }
LLVMSistaInstruction >> rawBytes: aByteArray [

	rawBytes := aByteArray
]

{ #category : 'decoding' }
LLVMSistaInstruction >> sendLiteralIndex [

	(opcode between: 128 and: 143) ifTrue: [ ^ opcode - 128 ].
	(opcode between: 144 and: 159) ifTrue: [ ^ opcode - 144 ].
	(opcode between: 160 and: 175) ifTrue: [ ^ opcode - 160 ].
	opcode = 234 ifTrue: [
		| base |
		base := operand bitShift: -3.
		^ self hasExtA
			  ifTrue: [ base + (extA bitShift: 5) ]
			  ifFalse: [ base ] ].
	self error: 'Opcode ' , opcode asString , ' is not a literal send'
]

{ #category : 'decoding' }
LLVMSistaInstruction >> sendNumArgs [

	(opcode between: 128 and: 143) ifTrue: [ ^ 0 ].
	(opcode between: 144 and: 159) ifTrue: [ ^ 1 ].
	(opcode between: 160 and: 175) ifTrue: [ ^ 2 ].
	opcode = 234 ifTrue: [
		| base |
		base := operand bitAnd: 7.
		^ self hasExtB
			  ifTrue: [ base + (extB bitShift: 3) ]
			  ifFalse: [ base ] ].
	self error: 'Opcode ' , opcode asString , ' is not a literal send'
]

{ #category : 'accessing' }
LLVMSistaInstruction >> stackEffect [

	^ stackEffect
]

{ #category : 'accessing' }
LLVMSistaInstruction >> stackEffect: anInteger [

	stackEffect := anInteger
]

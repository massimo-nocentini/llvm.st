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

{ #category : 'testing' }
LLVMSistaInstruction >> isJumpIfFalse [

	^ (opcode between: 192 and: 199) or: [ opcode = 239 ]
]

{ #category : 'testing' }
LLVMSistaInstruction >> isJumpIfTrue [

	^ (opcode between: 184 and: 191) or: [ opcode = 238 ]
]

{ #category : 'accessing' }
LLVMSistaInstruction >> isJump: aBoolean [

	isJump := aBoolean
]

{ #category : 'testing' }
LLVMSistaInstruction >> isReturn [

	^ opcode between: 88 and: 94
]

{ #category : 'testing' }
LLVMSistaInstruction >> isStore [
	"Whether I store the top of the stack into an instance variable, a temp, a remote temp or a literal variable, with or without popping it."

	^ (opcode between: 200 and: 215) or: [ #( 240 241 242 243 244 245 252 253 ) includes: opcode ]
]

{ #category : 'testing' }
LLVMSistaInstruction >> isUnconditionalJump [

	^ self isJump and: [ self isConditionalJump not ]
]

{ #category : 'testing' }
LLVMSistaInstruction >> isTempStore [

	^ (opcode between: 208 and: 215) or: [ opcode = 242 or: [ opcode = 245 ] ]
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
LLVMSistaInstruction >> charCode [
	"The code of the Character pushed by bytecode 233. It is extended by Extend B, not by Extend A."

	opcode = 233 ifFalse: [ self error: 'Opcode ' , opcode asString , ' is not a push Character instruction' ].
	^ operand + (self hasExtB ifTrue: [ extB bitShift: 8 ] ifFalse: [ 0 ])
]

{ #category : 'decoding' }
LLVMSistaInstruction >> closureCopyCount [

	opcode = 249 ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not pushFullClosure (249)' ].
	^ rawBytes last bitAnd: 63
]

{ #category : 'decoding' }
LLVMSistaInstruction >> closureIgnoreContext [

	opcode = 249 ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not pushFullClosure (249)' ].
	^ (rawBytes last bitAnd: 64) ~= 0
]

{ #category : 'decoding' }
LLVMSistaInstruction >> closureNumArgs [
	"Number of stack arguments popped by pushFullClosure (249): copied values + optional receiver. Note: CompiledBlock arity is stored on the CompiledBlock header (see #closureNumArgsIn:)."

	^ self closurePopCount
]

{ #category : 'decoding' }
LLVMSistaInstruction >> closureNumArgsIn: aCompiledMethod [
	"Arity of the CompiledBlock literal referenced by pushFullClosure (249)."

	opcode = 249 ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not pushFullClosure (249)' ].
	^ (aCompiledMethod literalAt: self literalIndex + 1) numArgs
]

{ #category : 'decoding' }
LLVMSistaInstruction >> closurePopCount [

	^ self closureCopyCount + (self closurePopReceiver
		   ifTrue: [ 1 ]
		   ifFalse: [ 0 ])
]

{ #category : 'decoding' }
LLVMSistaInstruction >> closurePopReceiver [

	opcode = 249 ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not pushFullClosure (249)' ].
	^ (rawBytes last bitAnd: 128) ~= 0
]

{ #category : 'decoding' }
LLVMSistaInstruction >> ivarIndex [

	(opcode between: 0 and: 15) ifTrue: [ ^ opcode ].
	(opcode between: 200 and: 207) ifTrue: [ ^ opcode - 200 ].
	(opcode = 226 or: [ opcode = 240 or: [ opcode = 243 ] ]) ifTrue: [
		^ operand + (self hasExtA
			   ifTrue: [ extA bitShift: 8 ]
			   ifFalse: [ 0 ]) ].
	self error: 'Opcode ' , opcode asString , ' is not an instance variable instruction'
]

{ #category : 'decoding' }
LLVMSistaInstruction >> literalIndex [

	(opcode between: 16 and: 31) ifTrue: [ ^ opcode - 16 ].
	(opcode between: 32 and: 63) ifTrue: [ ^ opcode - 32 ].
	(opcode between: 128 and: 143) ifTrue: [ ^ opcode - 128 ].
	(opcode between: 144 and: 159) ifTrue: [ ^ opcode - 144 ].
	(opcode between: 160 and: 175) ifTrue: [ ^ opcode - 160 ].
	(opcode = 227 or: [
		 opcode = 228 or: [
			 opcode = 241 or: [ opcode = 244 or: [ opcode = 249 ] ] ] ]) ifTrue: [
		^ operand + (self hasExtA
			   ifTrue: [ extA bitShift: 8 ]
			   ifFalse: [ 0 ]) ].
	(opcode = 234 or: [ opcode = 235 ]) ifTrue: [
		| base |
		base := operand bitShift: -3.
		^ self hasExtA
			  ifTrue: [ base + (extA bitShift: 5) ]
			  ifFalse: [ base ] ].
	self error: 'Opcode ' , opcode asString , ' is not a literal instruction'
]

{ #category : 'decoding' }
LLVMSistaInstruction >> pushIntegerValue [
	"The SmallInteger pushed by bytecode 232"

	opcode = 232 ifFalse: [ self error: 'Opcode ' , opcode asString , ' is not a push Integer instruction' ].
	^ operand + (self hasExtB ifTrue: [ extB bitShift: 8 ] ifFalse: [ 0 ])
]

{ #category : 'decoding' }
LLVMSistaInstruction >> pushNewArrayCount [

	opcode = 231 ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not pushNewArray (231)' ].
	^ operand bitAnd: 127
]

{ #category : 'decoding' }
LLVMSistaInstruction >> pushNewArrayPopValues [

	opcode = 231 ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not pushNewArray (231)' ].
	^ (operand bitAnd: 128) ~= 0
]

{ #category : 'decoding' }
LLVMSistaInstruction >> remoteTempSlotIndex [

	(opcode between: 251 and: 253) ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not a remote temp instruction' ].
	^ operand
]

{ #category : 'decoding' }
LLVMSistaInstruction >> remoteTempVectorIndex [

	(opcode between: 251 and: 253) ifFalse: [
		self error: 'Opcode ' , opcode asString , ' is not a remote temp instruction' ].
	^ rawBytes last
]

{ #category : 'decoding' }
LLVMSistaInstruction >> sendLiteralIndex [

	(opcode between: 128 and: 143) ifTrue: [ ^ opcode - 128 ].
	(opcode between: 144 and: 159) ifTrue: [ ^ opcode - 144 ].
	(opcode between: 160 and: 175) ifTrue: [ ^ opcode - 160 ].
	(opcode = 234 or: [ opcode = 235 ]) ifTrue: [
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
	(opcode = 234 or: [ opcode = 235 ]) ifTrue: [
		| base |
		base := operand bitAnd: 7.
		^ self hasExtB
			  ifTrue: [ base + (extB bitShift: 3) ]
			  ifFalse: [ base ] ].
	(opcode between: 96 and: 127) ifTrue: [
		^ LLVMSistaDecoder specialSelectorArgCounts at: opcode - 95 ].
	self error: 'Opcode ' , opcode asString , ' is not a send'
]

{ #category : 'decoding' }
LLVMSistaInstruction >> tempIndex [

	(opcode between: 64 and: 75) ifTrue: [ ^ opcode - 64 ].
	(opcode between: 208 and: 215) ifTrue: [ ^ opcode - 208 ].
	(opcode = 229 or: [ opcode = 242 or: [ opcode = 245 ] ]) ifTrue: [ ^ operand ].
	(opcode between: 251 and: 253) ifTrue: [ ^ rawBytes last ].
	self error: 'Opcode ' , opcode asString , ' is not a temp instruction'
]

{ #category : 'accessing' }
LLVMSistaInstruction >> stackEffect [

	^ stackEffect
]

{ #category : 'accessing' }
LLVMSistaInstruction >> stackEffect: anInteger [

	stackEffect := anInteger
]

{ #category : 'decoding' }
LLVMSistaInstruction >> replacedOperandCount [
	"How many stack entries I replace by the one that I push, or nil when I do not push."

	(opcode between: 0 and: 82) ifTrue: [ ^ 0 ].
	((opcode between: 96 and: 175) or: [ opcode = 234 or: [ opcode = 235 ] ]) ifTrue: [
		^ self sendNumArgs + 1 ].
	(#( 226 227 228 229 232 233 251 ) includes: opcode) ifTrue: [ ^ 0 ].
	opcode = 231 ifTrue: [
		^ self pushNewArrayPopValues
			  ifTrue: [ self pushNewArrayCount ]
			  ifFalse: [ 0 ] ].
	opcode = 249 ifTrue: [ ^ self closurePopCount ].
	^ nil
]

{ #category : 'decoding' }
LLVMSistaInstruction >> successorPcs [
	"The pcs that can run after me: first the next instruction, then the jump target."

	self isReturn ifTrue: [ ^ #(  ) ].
	self isJump ifFalse: [ ^ { nextPc } ].
	^ self isConditionalJump
		  ifTrue: [ { nextPc. jumpTarget } ]
		  ifFalse: [ { jumpTarget } ]
]

{ #category : 'decoding' }
LLVMSistaInstruction >> transferLivenessAtDepth: depth temps: liveTemps stack: liveSlots [
	"Turn what is live after me into what is live before me. `liveTemps` holds 0-based temp indices and `liveSlots` 1-based stack positions; I run at stack depth `depth`."

	self replacedOperandCount ifNotNil: [ :count |
		liveSlots remove: depth - count + 1 ifAbsent: [ ].
		depth - count + 1 to: depth do: [ :slot | liveSlots add: slot ] ].
	opcode = 83 ifTrue: [
		liveSlots remove: depth + 1 ifAbsent: [ ].
		liveSlots add: depth ].
	opcode = 216 ifTrue: [ liveSlots remove: depth ifAbsent: [ ] ].
	(opcode = 92 or: [ self isConditionalJump or: [ self isStore ] ]) ifTrue: [
		liveSlots add: depth ].

	self isTempStore ifTrue: [ liveTemps remove: self tempIndex ifAbsent: [ ] ].
	((opcode between: 64 and: 75) or: [ opcode = 229 or: [ opcode between: 251 and: 253 ] ])
		ifTrue: [ liveTemps add: self tempIndex ]
]

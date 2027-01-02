"
I verify the facts about single bytecodes and their control flow that `LLVMSistaInstruction` and `LLVMSistaDecoder` give to all Pass 3 analyses.
"
Class {
	#name : 'LLVMAOTDecoderTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'tests' }
LLVMAOTDecoderTest >> testSuccessorPcs [
	"An instruction falls through, jumps, does both, or leaves the method."

	| dec |
	"0 pushTemp 0; 1 jumpFalse -> 4; 2 pushOne; 3 jump -> 5; 4 pushZero; 5 pop; 6 pushTrue; 7 long jumpTrue -> 10; 9 returnReceiver; 10 returnNil"
	dec := LLVMSistaDecoder decodeBytecodes: #[ 64 193 81 176 80 216 77 238 1 88 91 ].
	self assert: (dec byPc at: 0) successorPcs equals: #( 1 ).
	self assert: (dec byPc at: 1) successorPcs equals: #( 2 4 ).
	self assert: (dec byPc at: 3) successorPcs equals: #( 5 ).
	self assert: (dec byPc at: 7) successorPcs equals: #( 9 10 ).
	self assert: (dec byPc at: 9) successorPcs equals: #(  ).
	self assert: (dec byPc at: 10) successorPcs equals: #(  )
]

{ #category : 'tests' }
LLVMAOTDecoderTest >> testKindsOfJumps [
	"Each jump is of exactly one kind, short (176 to 199) or long (237 to 239)."

	| dec kinds |
	dec := LLVMSistaDecoder new.
	dec decodeInstructionsOnlyFromBytecodes:
		#[ 176 183 237 0 76 184 191 238 0 76 192 199 239 0 88 ].
	kinds := dec instructions collect: [ :ins |
		         { ins isUnconditionalJump. ins isJumpIfTrue. ins isJumpIfFalse } ].
	self
		assert: (kinds collect: [ :each | each indexOf: true ]) asArray
		equals: #( 1 1 1 0 2 2 2 0 3 3 3 0 ).
	self assert: (kinds allSatisfy: [ :each | (each occurrencesOf: true) <= 1 ])
]

{ #category : 'tests' }
LLVMAOTDecoderTest >> testBytecodesOfAMethod [
	"No header, no literals and no trailer, but the primitive call (248) belongs to them."

	self assert: (LLVMSistaDecoder bytecodesOf: Object >> #yourself) equals: #[ 248 0 1 88 ].
	self
		assert: (LLVMSistaDecoder bytecodesOf: Magnitude >> #min:)
		equals: #[ 76 64 98 193 76 176 64 92 ]
]

{ #category : 'tests' }
LLVMAOTDecoderTest >> testNumArgsOfEverySend [
	"Literal sends, special selector sends and super sends all tell their argument count."

	| dec |
	"0 self; 1 push 0; 2 push 1; 3 at:put:; 4 size; 5 send0; 6 push 0; 7 send1; 8 push 0; 9 push 0; 10 super send2; 12 returnTop"
	dec := LLVMSistaDecoder decodeBytecodes: #[ 76 80 81 113 114 128 80 144 80 80 235 2 92 ].
	#( 3 2 4 0 5 0 7 1 10 2 ) pairsDo: [ :pc :numArgs |
		self assert: (dec byPc at: pc) sendNumArgs equals: numArgs ].
	self should: [ (dec byPc at: 0) sendNumArgs ] raise: Error
]

{ #category : 'tests' }
LLVMAOTDecoderTest >> testRemoteTempAccessUsesTheTempVector [
	"Opcodes 251 to 253 read the temp that holds the vector, so that temp is live before them."

	| dec |
	"0 push remote 1 of temp 3; 3 store into remote 0 of temp 4; 6 pop into remote 2 of temp 5; 9 returnReceiver"
	dec := LLVMSistaDecoder decodeBytecodes: #[ 251 1 3 252 0 4 253 2 5 88 ].
	#( 0 #( 3 ) #( ) 3 #( 4 ) #( 1 ) 6 #( 5 ) #( 1 ) ) groupsOf: 3 atATimeDo: [ :pc :usedTemps :usedSlots |
		| liveTemps liveSlots |
		liveTemps := Set new.
		liveSlots := Set new.
		(dec byPc at: pc)
			transferLivenessAtDepth: (dec depthAtPc: pc)
			temps: liveTemps
			stack: liveSlots.
		self assert: liveTemps asSortedCollection asArray equals: usedTemps.
		self assert: liveSlots asSortedCollection asArray equals: usedSlots ]
]

{ #category : 'tests' }
LLVMAOTDecoderTest >> testLiveSlotsOfInstructionsThatRearrangeTheStack [
	"dup, pop, a new array and a full closure: each row has the pc, the slots live after it and the slots live before it."

	| dec |
	"0 push 0; 1 push 1; 2 dup; 3 pop; 4 array of the 2 popped values; 6 empty array of 2; 8 pop; 9 push 1; 10 closure that copies 2 values; 13 closure without copied values; 16 returnTop"
	dec := LLVMSistaDecoder decodeBytecodes: #[ 80 81 83 216 231 130 231 2 216 81 249 0 2 249 0 0 92 ].
	#( 2 #( 3 ) #( 2 )
	   2 #( 1 2 ) #( 1 2 )
	   3 #( 1 2 3 ) #( 1 2 )
	   4 #( ) #( 1 2 )
	   6 #( 1 2 ) #( 1 )
	   10 #( 1 ) #( 1 2 )
	   10 #( ) #( 1 2 )
	   13 #( 1 2 ) #( 1 ) ) groupsOf: 3 atATimeDo: [ :pc :slotsAfter :slotsBefore |
		| liveSlots |
		liveSlots := slotsAfter asSet.
		(dec byPc at: pc)
			transferLivenessAtDepth: (dec depthAtPc: pc)
			temps: Set new
			stack: liveSlots.
		self assert: liveSlots asSortedCollection asArray equals: slotsBefore ]
]

{ #category : 'tests' }
LLVMAOTDecoderTest >> testLivenessFlowsBackwardsThroughALoop [
	"s (temp 1) is read after the loop only, so it is live in the whole loop. i (temp 2) is dead where it is assigned."

	| dec |
	"0 push 0; 1 pop s; 2 push 0; 3 pop i; 4 push i; 5 push arg; 6 <; 7 jumpFalse -> 16; 8 push i; 9 push 1; 10 +; 11 pop i; 12 long jump -> 4; 16 push s; 17 return"
	dec := LLVMSistaDecoder decodeBytecodes: #[ 80 209 80 210 66 64 98 199 66 81 96 210 225 255 237 244 65 92 ].
	#( 0 #( 0 ) 2 #( 0 1 ) 4 #( 0 1 2 ) 11 #( 0 1 ) 12 #( 0 1 2 ) 16 #( 1 ) 17 #( ) ) pairsDo: [ :pc :live |
		self assert: (dec liveTempsAtPc: pc) asSortedCollection asArray equals: live ].
	#( 0 #( ) 6 #( 1 2 ) 7 #( 1 ) 11 #( 1 ) 12 #( ) 17 #( 1 ) ) pairsDo: [ :pc :live |
		self assert: (dec liveStackAtPc: pc) asSortedCollection asArray equals: live ]
]

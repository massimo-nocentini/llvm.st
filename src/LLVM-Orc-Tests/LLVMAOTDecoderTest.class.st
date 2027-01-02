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

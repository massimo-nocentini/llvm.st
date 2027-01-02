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

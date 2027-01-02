"
I verify phi nodes whose back edge is not known yet when the phi is emitted.
"
Class {
	#name : 'LLVMIRPhiTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'tests' }
LLVMIRPhiTest >> testPatchedPhiReadsLikeAPhiBuiltAtOnce [
	"The label 'my loop' needs quotes."

	| function builder entry loop early pairs |
	function := (LLVMModule named: 'm')
		            defineFunction: 'f'
		            returnType: LLVMType void
		            paramTypes: #(  )
		            paramNames: #(  ).
	entry := function appendBlock: 'entry'.
	loop := function appendBlock: 'my loop'.
	builder := LLVMIRBuilder new.
	builder positionAtEnd: loop.
	early := builder phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> entry }.
	pairs := { (LLVMValue i64: 0) -> entry. (LLVMValue i64: 7) -> loop }.
	builder phi: LLVMType i64 incoming: pairs.
	builder addIncoming: pairs last toPhi: early in: loop.
	self
		assert: ((loop instructions at: 1) copyAfter: $=)
		equals: ((loop instructions at: 2) copyAfter: $=)
]

{ #category : 'tests' }
LLVMIRPhiTest >> testAddIncomingToAnEarlierPhi [
	"An edge can be added later. The phi is found by its register and keeps its debug location."

	| function builder entry loop first second |
	function := (LLVMModule named: 'm')
		            defineFunction: 'f'
		            returnType: LLVMType void
		            paramTypes: #(  )
		            paramNames: #(  ).
	entry := function appendBlock: 'entry'.
	loop := function appendBlock: 'my loop'.
	builder := LLVMIRBuilder new.
	builder positionAtEnd: loop.
	loop currentDebugLocationId: 5.
	first := builder phi: LLVMType i64 incoming: { (LLVMValue i64: 1) -> entry }.
	second := builder phi: LLVMType i64 incoming: { (LLVMValue i64: 2) -> entry }.
	builder addIncoming: first -> loop toPhi: second in: loop.
	self assert: loop instructions first equals: first irOperand , ' = phi i64 [ 1, %entry ], !dbg !5'.
	self
		assert: loop instructions second
		equals: second irOperand , ' = phi i64 [ 2, %entry ], [ ' , first irOperand , ', %"my loop" ], !dbg !5'.
	self should: [ builder addIncoming: first -> loop toPhi: first in: entry ] raise: Error
]

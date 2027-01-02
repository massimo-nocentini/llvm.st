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
	builder patchPhiLineAt: 1 inBlock: loop reg: early type: LLVMType i64 incoming: pairs.
	self
		assert: ((loop instructions at: 1) copyAfter: $=)
		equals: ((loop instructions at: 2) copyAfter: $=)
]

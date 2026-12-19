Extension { #name : 'LLVMOrcPrimitiveOverride' }

{ #category : '*LLVM-Spec' }
LLVMOrcPrimitiveOverride >> inspectionLLVMIR: aBuilder [

	<inspectorPresentationOrder: 30 title: 'LLVM IR'>
	| code ir |
	ir := self irString ifNil: [ '; No LLVM IR recorded.' ].
	code := LLVMIRTextStyler newIRCodePresenterOn: aBuilder.
	code text: (LLVMIRTextStyler style: ir).
	^ code
]

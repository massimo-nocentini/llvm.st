Extension { #name : 'LLVMGenericFunction' }

{ #category : '*LLVM-Spec' }
LLVMGenericFunction >> inspectionLLVMIR: aBuilder [

	<inspectorPresentationOrder: 30 title: 'LLVM IR'>
	| code ir |
	ir := self compiledIR ifNil: [ '; Not compiled yet — send #compileDispatcher to emit LLVM IR.' ].
	code := LLVMIRTextStyler newIRCodePresenterOn: aBuilder.
	code text: (LLVMIRTextStyler style: ir).
	^ code
]

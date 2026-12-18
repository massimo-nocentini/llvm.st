Extension { #name : 'CompiledMethod' }

{ #category : '*LLVM-Spec' }
CompiledMethod >> inspectionLLVMOrcDiagnostics: aBuilder [

	<inspectorPresentationOrder: 45 title: 'LLVM / ORC & PICs'>
	^ (aBuilder instantiate: LLVMCompiledMethodDiagnosticsPresenter)
		  method: self;
		  yourself
]

{ #category : '*LLVM-Spec' }
CompiledMethod >> inspectionLLVMSistaIR: aBuilder [

	<inspectorPresentationOrder: 40 title: 'SistaV1 <-> LLVM IR'>
	^ (aBuilder instantiate: LLVMCompiledMethodIRPresenter)
		  method: self;
		  yourself
]

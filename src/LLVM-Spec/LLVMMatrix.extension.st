Extension { #name : 'LLVMMatrix' }

{ #category : '*LLVM-Spec' }
LLVMMatrix >> inspectionMatrixGrid: aBuilder [

	<inspectorPresentationOrder: 10 title: 'Matrix Grid'>
	^ (aBuilder instantiate: LLVMMatrixPresenter)
		  mode: #grid;
		  matrix: self;
		  yourself
]

{ #category : '*LLVM-Spec' }
LLVMMatrix >> inspectionMatrixIR: aBuilder [

	<inspectorPresentationOrder: 20 title: 'LLVM Matrix IR'>
	^ (aBuilder instantiate: LLVMMatrixPresenter)
		  mode: #ir;
		  matrix: self;
		  yourself
]

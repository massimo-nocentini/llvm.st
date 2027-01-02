Extension { #name : 'LLVMModule' }

{ #category : '*LLVM-Spec' }
LLVMModule >> coroutinePicture [
	"Run my main function and draw the lines 'who: what' that it prints."

	| toolchain |
	toolchain := LLVMToolchain new
		             secondsToRun: 2;
		             yourself.
	^ [ LLVMCoroutinePicture of: (toolchain outputOf: self passes: toolchain coroutinePasses) title: name ] ensure: [ toolchain release ]
]

{ #category : '*LLVM-Spec' }
LLVMModule >> inspectionCoroutines: aBuilder [

	<inspectorPresentationOrder: 10 title: 'Coroutines'>
	^ (aBuilder instantiate: SpRoassalInspectorPresenter)
		  canvas: (self coroutinePicture canvas
				   @ RSCanvasController;
				   yourself);
		  yourself
]

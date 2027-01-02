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
	"The picture, or why there is none."

	<inspectorPresentationOrder: 10 title: 'Coroutines'>
	| picture |
	picture := [ self coroutinePicture ] on: Error do: [ :error |
		           ^ aBuilder newText
			             text: error messageText;
			             beNotEditable;
			             yourself ].
	^ (aBuilder instantiate: SpRoassalInspectorPresenter)
		  canvas: (picture canvas
				   @ RSCanvasController;
				   yourself);
		  yourself
]

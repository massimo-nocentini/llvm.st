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
	"The picture, or a text that says why there is none."

	<inspectorPresentationOrder: 10 title: 'Coroutines'>
	| picture problem |
	[
	picture := self coroutinePicture.
	problem := picture missingLibraryText ] on: Error do: [ :error | problem := error messageText ].
	problem ifNotNil: [
		^ aBuilder newText
			  text: problem;
			  beNotEditable;
			  yourself ].
	^ (aBuilder instantiate: SpRoassalInspectorPresenter)
		  canvas: picture canvasToScroll;
		  yourself
]

{ #category : '*LLVM-Spec' }
LLVMModule >> inspectionCoroutinesContext: aContext [
	"Only a program with coroutines can be drawn."

	aContext
		withoutEvaluator;
		active: ((self functions anySatisfy: [ :each | each name = 'main' ]) and: [
				 self functions anySatisfy: [ :each | each hasAttribute: 'presplitcoroutine' ] ])
]

{ #category : '*LLVM-Spec' }
LLVMModule >> inspectionLLVMIR: aBuilder [
	"The lines that the coroutine passes will lower are marked."

	<inspectorPresentationOrder: 20 title: 'LLVM IR'>
	^ (LLVMIRTextStyler newIRCodePresenterOn: aBuilder)
		  text: (LLVMIRTextStyler markLinesWith: '@llvm.coro.' in: (LLVMIRTextStyler style: self printIR));
		  yourself
]

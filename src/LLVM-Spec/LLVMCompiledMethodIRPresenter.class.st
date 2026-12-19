"
I am a Spec2 split-view presenter displaying decoded Spur64 SistaV1 bytecodes on the left and the lowered LLVM IR (`LLVMAOTSliceLowering`) on the right.
Selecting a SistaV1 instruction highlights its matching `pc_<pc>_entry:` LLVM IR basic block (or filters the IR pane to that PC's blocks when 'Filter to PC' is checked).
I am embedded as the `SistaV1 <-> LLVM IR` Inspector tab on `CompiledMethod` and also reusable inside `LLVMWorkbenchPresenter`.
"
Class {
	#name : 'LLVMCompiledMethodIRPresenter',
	#superclass : 'SpPresenter',
	#instVars : [
		'model',
		'bytecodeTable',
		'irText',
		'statusLabel',
		'livePicsCheck',
		'filterPcCheck',
		'copyButton',
		'refreshButton',
		'selectedPc'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'instance creation' }
LLVMCompiledMethodIRPresenter class >> onMethod: aCompiledMethod [

	^ self new
		  method: aCompiledMethod;
		  yourself
]

{ #category : 'actions' }
LLVMCompiledMethodIRPresenter >> copyIRToClipboard [

	Clipboard clipboardText: (irText text ifNil: [ '' ]) asString
]

{ #category : 'layout' }
LLVMCompiledMethodIRPresenter >> defaultLayout [

	| toolbar split |
	toolbar := SpBoxLayout newLeftToRight
		           spacing: 8;
		           vAlignCenter;
		           add: statusLabel expand: true;
		           add: livePicsCheck expand: false;
		           add: filterPcCheck expand: false;
		           add: copyButton expand: false;
		           add: refreshButton expand: false;
		           yourself.
	split := SpPanedLayout newLeftToRight
		         positionOfSlider: 42 percent;
		         add: bytecodeTable;
		         add: irText;
		         yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: toolbar expand: false;
		  add: split;
		  yourself
]

{ #category : 'initialization' }
LLVMCompiledMethodIRPresenter >> initializePresenters [

	statusLabel := self newLabel label: 'No method selected'.
	livePicsCheck := self newCheckBox
		                 label: 'Live PICs';
		                 state: true;
		                 whenChangedDo: [ :state | self onLivePicsToggled: state ];
		                 yourself.
	filterPcCheck := self newCheckBox
		                 label: 'Filter to PC';
		                 state: false;
		                 whenChangedDo: [ :state | self updateIRPane ];
		                 yourself.
	copyButton := self newButton
		              label: 'Copy IR';
		              action: [ self copyIRToClipboard ];
		              yourself.
	refreshButton := self newButton
		                 label: 'Refresh';
		                 action: [ self refresh ];
		                 yourself.

	bytecodeTable := self newTable
		                 addColumn: ((SpStringTableColumn
				                   title: 'PC'
				                   evaluated: [ :row | (row at: #pc) printString ])
				                  width: 44);
		                 addColumn: ((SpStringTableColumn
				                   title: 'D'
				                   evaluated: [ :row | row at: #depth ])
				                  width: 30);
		                 addColumn: (SpStringTableColumn
				                  title: 'SistaV1 Instruction'
				                  evaluated: [ :row | row at: #mnemonic ]);
		                 addColumn: ((SpStringTableColumn
				                   title: 'Flags'
				                   evaluated: [ :row | row at: #flags ])
				                  width: 96);
		                 whenSelectionChangedDo: [ :selection |
			                 self onBytecodeSelectionChanged: selection selectedItem ];
		                 yourself.

	irText := LLVMIRTextStyler newIRCodePresenterOn: self
]

{ #category : 'accessing' }
LLVMCompiledMethodIRPresenter >> irText [

	^ irText
]

{ #category : 'accessing' }
LLVMCompiledMethodIRPresenter >> method: aCompiledMethod [

	self model: (LLVMXRayModel forMethod: aCompiledMethod)
]

{ #category : 'accessing' }
LLVMCompiledMethodIRPresenter >> model [

	^ model
]

{ #category : 'accessing' }
LLVMCompiledMethodIRPresenter >> model: anLLVMXRayModel [

	model := anLLVMXRayModel.
	selectedPc := nil.
	livePicsCheck state: model useLivePicFeedback.
	self syncFromModel
]

{ #category : 'private' }
LLVMCompiledMethodIRPresenter >> onBytecodeSelectionChanged: aRowOrNil [

	selectedPc := aRowOrNil ifNotNil: [ :row | row at: #pc ifAbsent: [ nil ] ].
	self updateIRPane
]

{ #category : 'private' }
LLVMCompiledMethodIRPresenter >> onLivePicsToggled: aBoolean [

	model ifNil: [ ^ self ].
	model useLivePicFeedback: aBoolean.
	self refresh
]

{ #category : 'refreshing' }
LLVMCompiledMethodIRPresenter >> refresh [

	model ifNil: [ ^ self ].
	model refresh.
	self syncFromModel
]

{ #category : 'private' }
LLVMCompiledMethodIRPresenter >> syncFromModel [

	| preservedPc rows matchIdx |
	model ifNil: [ ^ self ].
	preservedPc := selectedPc.
	statusLabel label: model summaryStatusText.
	rows := model bytecodeRows.
	bytecodeTable items: rows.
	preservedPc ifNotNil: [
		matchIdx := rows findFirst: [ :r | (r at: #pc) = preservedPc ].
		matchIdx > 0
			ifTrue: [
				selectedPc := preservedPc.
				[ bytecodeTable selectIndex: matchIdx ] on: Error do: [ ] ]
			ifFalse: [ selectedPc := nil ] ].
	self updateIRPane
]

{ #category : 'private' }
LLVMCompiledMethodIRPresenter >> updateIRPane [

	model ifNil: [
		irText text: '' asText.
		^ self ].
	(filterPcCheck state and: [ selectedPc notNil ])
		ifTrue: [ irText text: (LLVMIRTextStyler style: (model irSliceForPC: selectedPc)) ]
		ifFalse: [
			irText text: (LLVMIRTextStyler style: model irString).
			selectedPc ifNotNil: [ :pc |
				(model irSelectionIntervalForPC: pc) ifNotNil: [ :interval |
					[ irText selectionInterval: interval ] on: Error do: [ ] ] ] ]
]

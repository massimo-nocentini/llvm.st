"
I am a Spec2 diagnostics presenter for a `CompiledMethod`, showing:
- Pass 3 / ORC eligibility verdict, `<llvm*>` pragmas, AOT/JIT hints, FNV-1a and GC-invariant `lit_hash` identity, and live ORC slot/hits;
- Live Pass 2 PIC sites (`bcOff`, `nargs`, `state`, `rcvrClassIdx`, resolved monomorphic callee) with double-click callee inspection;
- One-click **Promote to ORC (-O3)**, **Retire from ORC**, **Refresh**, and **Open in Workbench** actions.
"
Class {
	#name : 'LLVMCompiledMethodDiagnosticsPresenter',
	#superclass : 'SpPresenter',
	#instVars : [
		'model',
		'verdictLabel',
		'promoteButton',
		'retireButton',
		'refreshButton',
		'workbenchButton',
		'diagnosticsTable',
		'picTable',
		'actionStatusLabel'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'instance creation' }
LLVMCompiledMethodDiagnosticsPresenter class >> onMethod: aCompiledMethod [

	^ self new
		  method: aCompiledMethod;
		  yourself
]

{ #category : 'layout' }
LLVMCompiledMethodDiagnosticsPresenter >> defaultLayout [

	| toolbar tables |
	toolbar := SpBoxLayout newLeftToRight
		           spacing: 6;
		           vAlignCenter;
		           add: verdictLabel expand: true;
		           add: promoteButton expand: false;
		           add: retireButton expand: false;
		           add: refreshButton expand: false;
		           add: workbenchButton expand: false;
		           yourself.
	tables := SpPanedLayout newLeftToRight
		          positionOfSlider: 52 percent;
		          add: diagnosticsTable;
		          add: picTable;
		          yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: toolbar expand: false;
		  add: tables;
		  add: actionStatusLabel expand: false;
		  yourself
]

{ #category : 'accessing' }
LLVMCompiledMethodDiagnosticsPresenter >> diagnosticsTable [

	^ diagnosticsTable
]

{ #category : 'initialization' }
LLVMCompiledMethodDiagnosticsPresenter >> initializePresenters [

	verdictLabel := self newLabel label: 'No method selected'.
	actionStatusLabel := self newLabel label: ''.

	promoteButton := self newButton
		                 label: 'Promote (-O3)';
		                 action: [ self promoteMethod ];
		                 yourself.
	retireButton := self newButton
		                label: 'Retire';
		                action: [ self retireMethod ];
		                yourself.
	refreshButton := self newButton
		                 label: 'Refresh';
		                 action: [ self refresh ];
		                 yourself.
	workbenchButton := self newButton
		                   label: 'Workbench';
		                   action: [ self openInWorkbench ];
		                   yourself.

	diagnosticsTable := self newTable
		                    addColumn: ((SpStringTableColumn
				                      title: 'Section'
				                      evaluated: [ :row | row first ]) width: 92);
		                    addColumn: ((SpStringTableColumn
				                      title: 'Property'
				                      evaluated: [ :row | row second ]) width: 155);
		                    addColumn: (SpStringTableColumn
				                     title: 'Value'
				                     evaluated: [ :row | row third ]);
		                    yourself.

	picTable := self newTable
		            addColumn: ((SpStringTableColumn
				              title: 'PC'
				              evaluated: [ :row | (row at: #bcOff) printString ]) width: 40);
		            addColumn: ((SpStringTableColumn
				              title: 'Args'
				              evaluated: [ :row | (row at: #nargs) printString ]) width: 38);
		            addColumn: ((SpStringTableColumn
				              title: 'PIC State'
				              evaluated: [ :row |
					              row at: #stateDisplay ifAbsent: [ row at: #stateName ] ])
				             width: 112);
		            addColumn: ((SpStringTableColumn
				              title: 'ClsIdx'
				              evaluated: [ :row | (row at: #rcvrClassIdx) printString ])
				             width: 54);
		            addColumn: ((SpStringTableColumn
				              title: 'Arg Types'
				              evaluated: [ :row | row at: #argClassesDisplay ifAbsent: [ '-' ] ])
				             width: 120);
		            addColumn: (SpStringTableColumn
				             title: 'Resolved Callee / Prim'
				             evaluated: [ :row | row at: #calleeDisplay ]);
		            whenActivatedDo: [ :selection |
			            | row callee |
			            row := selection selectedItem.
			            callee := row ifNotNil: [ row at: #calleeMethod ifAbsent: [ nil ] ].
			            callee ifNotNil: [ callee inspect ] ];
		            yourself
]

{ #category : 'accessing' }
LLVMCompiledMethodDiagnosticsPresenter >> method: aCompiledMethod [

	self model: (LLVMXRayModel forMethod: aCompiledMethod)
]

{ #category : 'accessing' }
LLVMCompiledMethodDiagnosticsPresenter >> model [

	^ model
]

{ #category : 'accessing' }
LLVMCompiledMethodDiagnosticsPresenter >> model: anLLVMXRayModel [

	model := anLLVMXRayModel.
	self syncFromModel
]

{ #category : 'actions' }
LLVMCompiledMethodDiagnosticsPresenter >> openInWorkbench [

	(model notNil and: [ model method notNil ])
		ifTrue: [ LLVMWorkbenchPresenter openOn: model method ]
		ifFalse: [ LLVMWorkbenchPresenter open ]
]

{ #category : 'accessing' }
LLVMCompiledMethodDiagnosticsPresenter >> picTable [

	^ picTable
]

{ #category : 'actions' }
LLVMCompiledMethodDiagnosticsPresenter >> promoteMethod [

	model ifNil: [ ^ self ].
	promoteButton enabled: false.
	retireButton enabled: false.
	actionStatusLabel label: 'Compiling ' , model methodDisplayName , ' with LLVM ORC (-O3)...'.
	[
	| outcome |
	outcome := [
	           | installed |
	           installed := model promote.
	           'Promoted ' , model methodDisplayName , ' -> slot #'
	           , installed slotHandle printString ]
		           on: Error
		           do: [ :ex | 'Promote failed: ' , ex messageText ].
	UIManager default defer: [
		actionStatusLabel label: outcome.
		self syncFromModel ] ] forkAt: Processor userBackgroundPriority
]

{ #category : 'actions' }
LLVMCompiledMethodDiagnosticsPresenter >> promoteMethodSync [

	model ifNil: [ ^ self ].
	[
	| installed |
	installed := model promote.
	actionStatusLabel label:
		'Promoted ' , model methodDisplayName , ' -> slot #'
		, installed slotHandle printString ]
		on: Error
		do: [ :ex | actionStatusLabel label: 'Promote failed: ' , ex messageText ].
	self syncFromModel
]

{ #category : 'refreshing' }
LLVMCompiledMethodDiagnosticsPresenter >> refresh [

	model ifNil: [ ^ self ].
	model refresh.
	actionStatusLabel label: 'Refreshed ' , model methodDisplayName.
	self syncFromModel
]

{ #category : 'actions' }
LLVMCompiledMethodDiagnosticsPresenter >> retireMethod [

	model ifNil: [ ^ self ].
	[
	| retired |
	retired := model retire.
	actionStatusLabel label: (retired
			 ifTrue: [ 'Retired ' , model methodDisplayName , ' from live ORC.' ]
			 ifFalse: [ model methodDisplayName , ' has no live ORC slot to retire.' ]) ]
		on: Error
		do: [ :ex | actionStatusLabel label: 'Retire failed: ' , ex messageText ].
	self syncFromModel
]

{ #category : 'private' }
LLVMCompiledMethodDiagnosticsPresenter >> syncFromModel [

	model ifNil: [ ^ self ].
	verdictLabel label:
		model methodDisplayName , '  |  ' , model orcStatusLabel.
	promoteButton enabled: model canPromote.
	retireButton enabled: (model engine isAvailable and: [ model installedMethod notNil ]).
	diagnosticsTable items: model diagnosticsRows.
	picTable items: model picSiteRows
]

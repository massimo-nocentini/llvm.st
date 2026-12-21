"
I am a Spec2 Inspector presenter for a VM-native generic stub `CompiledMethod` (`LLVMGenericDispatch isGenericStub: method`), showing:
- Descriptor summary: owner `Behavior>>#selector`, specificity policy (`#symmetric` / `#clos`), arity, monotonic epoch, dispatcher ID, fallback method, and ORC compilation state;
- Registered multi-dispatch rules table (`#`, `Types`, `Match Kinds`, `Preorder / Tags`, `Predicate`, `Target Method` with double-click target inspection);
- Live VM `GenericDispatchVM` / ORC ABI v4 statistics (`cacheHits`, `cacheMisses`, `resolves`, `orcDirectHits`, `orcIndexHits`, `ambiguousCount`, `notFoundCount`, `activeCacheEntries`, `cacheFlushes`);
- The compiled native LLVM 23 IR decision tree (`@llvm_gd_<id>_e<epoch>`) syntax-highlighted with `LLVMIRTextStyler`, plus one-click **Compile Native ORC**, **Flush Cache**, **Copy IR**, and **Refresh** actions.
"
Class {
	#name : 'LLVMGenericDispatchPresenter',
	#superclass : 'SpPresenter',
	#instVars : [
		'method',
		'headerLabel',
		'compileOrcButton',
		'flushButton',
		'copyIRButton',
		'refreshButton',
		'rulesTable',
		'statsTable',
		'irText',
		'statusLabel'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'instance creation' }
LLVMGenericDispatchPresenter class >> onMethod: aCompiledMethod [

	^ self new
		  method: aCompiledMethod;
		  yourself
]

{ #category : 'actions' }
LLVMGenericDispatchPresenter >> compileNativeDispatcher [

	| desc owner sel compiled |
	desc := self descriptor.
	desc ifNil: [ ^ self ].
	sel := desc at: 8.
	owner := desc at: 9.
	[
	compiled := LLVMGenericDispatch compileNativeDispatcherFor: sel on: owner.
	statusLabel label: (compiled
			 ifTrue: [
				 'Compiled and installed native ORC decision tree for '
				 , (LLVMGenericDispatchError formatOwner: owner selector: sel) ]
			 ifFalse: [
				 'Generated LLVM IR decision tree preview (ORC ABI v4 unavailable on this VM).' ]) ]
		on: Error
		do: [ :ex | statusLabel label: 'Compile failed: ' , ex messageText ].
	self syncFromDescriptor
]

{ #category : 'actions' }
LLVMGenericDispatchPresenter >> copyIRToClipboard [

	Clipboard clipboardText: (irText text ifNil: [ '' ]) asString
]

{ #category : 'layout' }
LLVMGenericDispatchPresenter >> defaultLayout [

	| toolbar leftSplit mainSplit |
	toolbar := SpBoxLayout newLeftToRight
		           spacing: 6;
		           vAlignCenter;
		           add: headerLabel expand: true;
		           add: compileOrcButton expand: false;
		           add: flushButton expand: false;
		           add: copyIRButton expand: false;
		           add: refreshButton expand: false;
		           yourself.
	leftSplit := SpPanedLayout newTopToBottom
		             positionOfSlider: 56 percent;
		             add: rulesTable;
		             add: statsTable;
		             yourself.
	mainSplit := SpPanedLayout newLeftToRight
		             positionOfSlider: 56 percent;
		             add: leftSplit;
		             add: irText;
		             yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: toolbar expand: false;
		  add: mainSplit;
		  add: statusLabel expand: false;
		  yourself
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> descriptor [

	^ LLVMGenericDispatch descriptorForStub: method
]

{ #category : 'actions' }
LLVMGenericDispatchPresenter >> flushGenericCache [

	LLVMGenericDispatch flushCache.
	statusLabel label: 'Flushed GenericDispatchVM cache.'.
	self syncFromDescriptor
]

{ #category : 'private - formatting' }
LLVMGenericDispatchPresenter >> formatMatchKinds: kindsByteArray [

	^ '(' , (', ' join: ((1 to: kindsByteArray size) collect: [ :i |
			   | k |
			   k := kindsByteArray at: i.
			   k = 0
				   ifTrue: [ '*' ]
				   ifFalse: [
					   k = 1
						   ifTrue: [ 'exact' ]
						   ifFalse: [ k = 2 ifTrue: [ 'subclass' ] ifFalse: [ 'trait' ] ] ] ])) , ')'
]

{ #category : 'private - formatting' }
LLVMGenericDispatchPresenter >> formatPredicateForRule: ruleArray [

	| spec weight |
	spec := ruleArray at: 5.
	weight := ruleArray at: 7.
	spec ifNil: [ ^ '-' ].
	^ String streamContents: [ :s |
		  LLVMDispatchPredicate formatSpec: spec on: s.
		  s
			  nextPutAll: ' [w=';
			  print: weight;
			  nextPut: $] ]
]

{ #category : 'private - formatting' }
LLVMGenericDispatchPresenter >> formatTagsForRule: ruleArray [

	| kinds starts spans |
	kinds := ruleArray at: 2.
	starts := ruleArray at: 3.
	spans := ruleArray at: 4.
	^ '(' , (', ' join: ((1 to: kinds size) collect: [ :i |
			   | k st sp |
			   k := kinds at: i.
			   st := starts at: i.
			   sp := spans at: i.
			   k = 0
				   ifTrue: [ '*' ]
				   ifFalse: [
					   k = 1
						   ifTrue: [ 'ci=' , st printString ]
						   ifFalse: [
							   k = 2
								   ifTrue: [ '[' , st printString , '..' , (st + sp) printString , ']' ]
								   ifFalse: [ 'trait#' , st printString ] ] ] ])) , ')'
]

{ #category : 'private - formatting' }
LLVMGenericDispatchPresenter >> formatTypesForRule: ruleArray [

	| types |
	types := ruleArray at: 1.
	^ '(' , (', ' join: (types collect: [ :t |
			   t ifNil: [ '*' ] ifNotNil: [ (t name ifNil: [ t printString ]) asString ] ])) , ')'
]

{ #category : 'initialization' }
LLVMGenericDispatchPresenter >> initializePresenters [

	headerLabel := self newLabel label: 'No generic stub selected'.
	statusLabel := self newLabel label: ''.

	compileOrcButton := self newButton
		                    label: 'Compile ORC';
		                    action: [ self compileNativeDispatcher ];
		                    yourself.
	flushButton := self newButton
		               label: 'Flush Cache';
		               action: [ self flushGenericCache ];
		               yourself.
	copyIRButton := self newButton
		                label: 'Copy IR';
		                action: [ self copyIRToClipboard ];
		                yourself.
	refreshButton := self newButton
		                 label: 'Refresh';
		                 action: [ self refresh ];
		                 yourself.

	rulesTable := self newTable
		              addColumn: ((SpStringTableColumn
				                title: '#'
				                evaluated: [ :row | (row at: #index) printString ]) width: 28);
		              addColumn: ((SpStringTableColumn
				                title: 'Types'
				                evaluated: [ :row | row at: #types ]) width: 165);
		              addColumn: ((SpStringTableColumn
				                title: 'Kinds'
				                evaluated: [ :row | row at: #kinds ]) width: 115);
		              addColumn: ((SpStringTableColumn
				                title: 'Preorder / Tags'
				                evaluated: [ :row | row at: #tags ]) width: 150);
		              addColumn: ((SpStringTableColumn
				                title: 'Predicate'
				                evaluated: [ :row | row at: #predicate ]) width: 170);
		              addColumn: (SpStringTableColumn
				               title: 'Target Method'
				               evaluated: [ :row | row at: #targetDisplay ]);
		              whenActivatedDo: [ :selection |
			              | row cm |
			              row := selection selectedItem.
			              cm := row ifNotNil: [ row at: #targetMethod ifAbsent: [ nil ] ].
			              cm ifNotNil: [ cm inspect ] ];
		              yourself.

	statsTable := self newTable
		              addColumn: ((SpStringTableColumn
				                title: 'Section'
				                evaluated: [ :row | row first ]) width: 110);
		              addColumn: ((SpStringTableColumn
				                title: 'Property'
				                evaluated: [ :row | row second ]) width: 155);
		              addColumn: (SpStringTableColumn
				               title: 'Value'
				               evaluated: [ :row | row third ]);
		              yourself.

	irText := LLVMIRTextStyler newIRCodePresenterOn: self
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> irText [

	^ irText
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> method [

	^ method
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> method: aCompiledMethod [

	method := aCompiledMethod.
	self syncFromDescriptor
]

{ #category : 'refreshing' }
LLVMGenericDispatchPresenter >> refresh [

	self syncFromDescriptor
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> ruleRowsForDescriptor: descArray [

	| rules |
	rules := descArray at: 5.
	^ (1 to: rules size) collect: [ :idx |
		  | r cm |
		  r := rules at: idx.
		  cm := r at: 6.
		  Dictionary new
			  at: #index put: idx;
			  at: #types put: (self formatTypesForRule: r);
			  at: #kinds put: (self formatMatchKinds: (r at: 2));
			  at: #tags put: (self formatTagsForRule: r);
			  at: #predicate put: (self formatPredicateForRule: r);
			  at: #targetMethod put: cm;
			  at: #targetDisplay put: (cm
					   ifNil: [ '-' ]
					   ifNotNil: [ LLVMOrcEngine default methodDisplayNameFor: cm ]);
			  yourself ]
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> rulesTable [

	^ rulesTable
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> statsRowsForDescriptor: descArray entry: entryOrNil [

	| policyStr fb stats rows |
	policyStr := (((descArray at: 3) bitAnd: 1) ~= 0)
		             ifTrue: [ '#clos (left-to-right)' ]
		             ifFalse: [ '#symmetric (Julia dominance)' ].
	fb := descArray at: 10.
	stats := [ LLVMGenericDispatch stats ]
		         on: Error
		         do: [ Dictionary new ].
	rows := OrderedCollection new.
	rows
		add: { 'Descriptor'. 'Selector'. '#' , (descArray at: 8) asString };
		add: { 'Descriptor'. 'Owner Class'. (descArray at: 9) printString };
		add: { 'Descriptor'. 'Arity (rcvr + args)'. (descArray at: 2) printString };
		add: { 'Descriptor'. 'Policy'. policyStr };
		add: { 'Descriptor'. 'Policy Flags'. '0x' , ((descArray at: 3) printStringBase: 16) };
		add: { 'Descriptor'. 'Epoch'. (descArray at: 4) printString };
		add: { 'Descriptor'. 'Dispatcher ID'. (descArray at: 11) printString };
		add: { 'Descriptor'. 'Fallback Method'. (fb
				 ifNil: [ '(none)' ]
				 ifNotNil: [ LLVMOrcEngine default methodDisplayNameFor: fb ]) };
		add: { 'Descriptor'. 'ORC Decision Tree'. ((entryOrNil notNil and: [ entryOrNil isCompiledForCurrentEpoch ])
				 ifTrue: [ 'INSTALLED (epoch ' , entryOrNil compiledEpoch printString , ')' ]
				 ifFalse: [ 'Not installed (IR preview below)' ]) }.
	#( #( 'Cache Hits' #cacheHits )
	   #( 'Cache Misses' #cacheMisses )
	   #( 'Resolves' #resolves )
	   #( 'ORC Direct Leaf Hits' #orcDirectHits )
	   #( 'ORC Rule-Index Hits' #orcIndexHits )
	   #( 'Ambiguous Errors' #ambiguousCount )
	   #( 'Not Found Errors' #notFoundCount )
	   #( 'Active Cache Entries' #activeCacheEntries )
	   #( 'Cache Flushes' #cacheFlushes ) ) do: [ :pair |
		rows add: {
				'VM Telemetry'.
				pair first.
				(stats at: pair second ifAbsent: [ 0 ]) printString } ].
	^ rows asArray
]

{ #category : 'accessing' }
LLVMGenericDispatchPresenter >> statsTable [

	^ statsTable
]

{ #category : 'private' }
LLVMGenericDispatchPresenter >> syncFromDescriptor [

	| desc entry policyName orcLabel ir |
	desc := self descriptor.
	desc ifNil: [
		headerLabel label: 'Not a generic dispatch stub'.
		rulesTable items: #(  ).
		statsTable items: #(  ).
		irText text: (LLVMIRTextStyler style: '; Selected CompiledMethod is not an LLVMGenericDispatch stub.').
		^ self ].

	entry := LLVMGenericDispatch entryForDescriptor: desc.
	policyName := (((desc at: 3) bitAnd: 1) ~= 0)
		              ifTrue: [ 'CLOS' ]
		              ifFalse: [ 'Symmetric' ].
	orcLabel := (entry notNil and: [ entry isCompiledForCurrentEpoch ])
		            ifTrue: [ 'ORC Native Active' ]
		            ifFalse: [ 'VM / IR Preview' ].
	headerLabel label:
		(LLVMGenericDispatchError formatOwner: (desc at: 9) selector: (desc at: 8))
		, '  |  ' , policyName
		, '  |  arity=' , (desc at: 2) printString
		, '  |  rules=' , (desc at: 5) size printString
		, '  |  epoch=' , (desc at: 4) printString
		, '  |  ' , orcLabel.

	rulesTable items: (self ruleRowsForDescriptor: desc).
	statsTable items: (self statsRowsForDescriptor: desc entry: entry).

	ir := [
	      entry
		      ifNotNil: [ entry previewDecisionTreeIR ]
		      ifNil: [
			      LLVMGenericDecisionTreeCompiler
				      compileDescriptor: desc
				      symbolName: nil
				      aotEpoch: 1
				      layout: LLVMTargetLayout defaultOffline ] ]
		      on: Error
		      do: [ :ex | '; Failed to build decision tree IR: ' , ex messageText ].
	irText text: (LLVMIRTextStyler style: ir)
]

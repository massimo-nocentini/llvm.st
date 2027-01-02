"
I am the `LLVMWorkbenchPresenter`, the interactive X-Ray Workbench for Pharo's unified LLVM IR JIT + AOT + Live Tier-3 ORC engine.

Open via `LLVMWorkbenchPresenter open`, `LLVMWorkbenchPresenter openOn: Integer >> #gcd:`, or **World Menu > Tools > LLVM X-Ray Workbench**.

Tabs:
1. **Hot Methods & PIC Telemetry**: live `LLVMOrcEngine>>hotMethodsTop:minScore:` table with resolved `CompiledMethod`s, hot score, OSR counts, Mono/Poly PIC counts, eligibility, ORC status, one-click Promote/Retire/Inspect, and an inline SistaV1 <-> LLVM IR / Diagnostics preview.
2. **Disk ObjectCache & Installed Units**: live `cacheStats` metrics (hits, misses, hit rate, entries, size on disk), cache directory controls (Enable / Disable / Clear Cache), and live Installed ORC Methods table.
3. **Pass 2 vs Live ORC A/B Benchmark**: inline repeatable A/B micro-benchmark comparing Pass 2 Copy-and-Patch JIT vs Live Tier-3 ORC with bit-exact return value parity checks.
"
Class {
	#name : 'LLVMWorkbenchPresenter',
	#superclass : 'SpPresenter',
	#instVars : [
		'engine',
		'headerLabel',
		'toggleOrcButton',
		'reclaimButton',
		'revertPrimitivesButton',
		'resetTelemetryButton',
		'refreshAllButton',
		'notebook',
		'topNInput',
		'minScoreInput',
		'refreshHotButton',
		'promoteHotButton',
		'retireHotButton',
		'inspectHotButton',
		'sendToBenchButton',
		'hotMethodsTable',
		'previewDiagnostics',
		'cacheStatsTable',
		'cacheDirInput',
		'enableCacheButton',
		'disableCacheButton',
		'clearCacheButton',
		'installedTable',
		'benchMethodInput',
		'benchIterationsInput',
		'benchOptDropList',
		'benchCodeText',
		'runBenchButton',
		'benchResultsTable',
		'statusBar'
	],
	#category : 'LLVM-Spec-UI',
	#package : 'LLVM-Spec',
	#tag : 'UI'
}

{ #category : 'world menu' }
LLVMWorkbenchPresenter class >> menuCommandOn: aBuilder [

	<worldMenu>
	(aBuilder item: #LLVMXRayWorkbench)
		label: 'LLVM X-Ray Workbench';
		parent: #Tools;
		order: 62;
		action: [ self open ];
		help: 'Inspect SistaV1 <-> LLVM IR, Pass 2 hot methods & PICs, Disk ObjectCache, and Pass 2 vs Live ORC A/B benchmarks';
		iconName: #smallInspectIt
]

{ #category : 'instance creation' }
LLVMWorkbenchPresenter class >> open [

	^ self new
		  open;
		  yourself
]

{ #category : 'instance creation' }
LLVMWorkbenchPresenter class >> openOn: aCompiledMethod [

	^ self new
		  focusOnMethod: aCompiledMethod;
		  open;
		  yourself
]

{ #category : 'private - layout' }
LLVMWorkbenchPresenter >> buildBenchmarkTabLayout [

	| targetBar controlsBar |
	targetBar := SpBoxLayout newLeftToRight
		             spacing: 6;
		             vAlignCenter;
		             add: (self newLabel label: 'Target:') expand: false;
		             add: benchMethodInput expand: true;
		             add: (self newLabel label: 'Iters:') expand: false;
		             add: benchIterationsInput width: 78;
		             add: (self newLabel label: 'Opt:') expand: false;
		             add: benchOptDropList width: 64;
		             add: runBenchButton expand: false;
		             yourself.
	controlsBar := SpPanedLayout newTopToBottom
		               positionOfSlider: 44 percent;
		               add: benchCodeText;
		               add: benchResultsTable;
		               yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: targetBar expand: false;
		  add: controlsBar;
		  yourself
]

{ #category : 'private - layout' }
LLVMWorkbenchPresenter >> buildCacheTabLayout [

	| cacheControls tables |
	cacheControls := SpBoxLayout newLeftToRight
		                 spacing: 6;
		                 vAlignCenter;
		                 add: (self newLabel label: 'Cache Dir:') expand: false;
		                 add: cacheDirInput expand: true;
		                 add: enableCacheButton expand: false;
		                 add: disableCacheButton expand: false;
		                 add: clearCacheButton expand: false;
		                 yourself.
	tables := SpPanedLayout newLeftToRight
		          positionOfSlider: 45 percent;
		          add: cacheStatsTable;
		          add: installedTable;
		          yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: cacheControls expand: false;
		  add: tables;
		  yourself
]

{ #category : 'private - layout' }
LLVMWorkbenchPresenter >> buildHotMethodsTabLayout [

	| filterBar split |
	filterBar := SpBoxLayout newLeftToRight
		             spacing: 6;
		             vAlignCenter;
		             add: (self newLabel label: 'Top N:') expand: false;
		             add: topNInput width: 52;
		             add: (self newLabel label: 'Min:') expand: false;
		             add: minScoreInput width: 52;
		             add: refreshHotButton expand: false;
		             add: promoteHotButton expand: false;
		             add: retireHotButton expand: false;
		             add: inspectHotButton expand: false;
		             add: sendToBenchButton expand: false;
		             yourself.
	split := SpPanedLayout newTopToBottom
		         positionOfSlider: 52 percent;
		         add: hotMethodsTable;
		         add: previewDiagnostics;
		         yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: filterBar expand: false;
		  add: split;
		  yourself
]

{ #category : 'actions - cache' }
LLVMWorkbenchPresenter >> clearDiskCache [

	[
	self engine clearDiskCache.
	self setStatus: 'Cleared persistent disk ObjectCache.' ]
		on: Error
		do: [ :ex | self setStatus: 'Clear cache failed: ' , ex messageText ].
	self refreshCacheTab
]

{ #category : 'layout' }
LLVMWorkbenchPresenter >> defaultLayout [

	| buttonBar |
	buttonBar := SpBoxLayout newLeftToRight
		             spacing: 6;
		             vAlignCenter;
		             add: toggleOrcButton expand: false;
		             add: reclaimButton expand: false;
		             add: revertPrimitivesButton expand: false;
		             add: resetTelemetryButton expand: false;
		             add: refreshAllButton expand: false;
		             yourself.
	^ SpBoxLayout newTopToBottom
		  spacing: 6;
		  add: headerLabel expand: false;
		  add: buttonBar expand: false;
		  add: notebook;
		  add: statusBar expand: false;
		  yourself
]

{ #category : 'actions - cache' }
LLVMWorkbenchPresenter >> disableDiskCache [

	[
	self engine disableDiskCache.
	self setStatus: 'Disabled persistent disk ObjectCache.' ]
		on: Error
		do: [ :ex | self setStatus: 'Disable cache failed: ' , ex messageText ].
	self refreshCacheTab
]

{ #category : 'actions - cache' }
LLVMWorkbenchPresenter >> enableDiskCache [

	| dir |
	dir := (cacheDirInput text ifNil: [ '' ]) asString trimBoth.
	dir isEmpty ifTrue: [
		self setStatus: 'Enter a cache directory path first.'.
		^ self ].
	[
	self engine enableDiskCacheIn: dir.
	self setStatus: 'Enabled persistent disk ObjectCache in ' , dir ]
		on: Error
		do: [ :ex | self setStatus: 'Enable cache failed: ' , ex messageText ].
	self refreshCacheTab
]

{ #category : 'accessing' }
LLVMWorkbenchPresenter >> engine [

	^ engine ifNil: [ engine := LLVMOrcEngine default ]
]

{ #category : 'accessing' }
LLVMWorkbenchPresenter >> engine: anLLVMOrcEngine [

	engine := anLLVMOrcEngine.
	self refreshAll
]

{ #category : 'actions' }
LLVMWorkbenchPresenter >> focusOnMethod: aCompiledMethod [

	aCompiledMethod ifNil: [ ^ self ].
	previewDiagnostics model:
		(LLVMXRayModel forMethod: aCompiledMethod engine: self engine).
	benchMethodInput text: (self engine methodDisplayNameFor: aCompiledMethod)
]

{ #category : 'private - formatting' }
LLVMWorkbenchPresenter >> formatBytes: anInteger [

	anInteger ifNil: [ ^ '0 B' ].
	anInteger >= (1024 * 1024) ifTrue: [
		^ ((anInteger / (1024.0 * 1024.0)) printShowingDecimalPlaces: 2) , ' MiB' ].
	anInteger >= 1024 ifTrue: [
		^ ((anInteger / 1024.0) printShowingDecimalPlaces: 1) , ' KiB' ].
	^ anInteger printString , ' B'
]

{ #category : 'private - formatting' }
LLVMWorkbenchPresenter >> formatSpeedup: aSpeedupFloat deltaPercent: aDeltaFloat [

	| sign tag |
	aDeltaFloat < -0.05 ifTrue: [
		sign := ''.
		tag := 'faster' ] ifFalse: [
		aDeltaFloat > 0.05 ifTrue: [
			sign := '+'.
			tag := 'slower' ] ifFalse: [
			^ (aSpeedupFloat printShowingDecimalPlaces: 3) , 'x (0.0% tie)' ] ].
	^ (aSpeedupFloat printShowingDecimalPlaces: 3) , 'x (' , sign
	  , (aDeltaFloat printShowingDecimalPlaces: 1) , '% time, ' , tag , ')'
]

{ #category : 'accessing' }
LLVMWorkbenchPresenter >> hotMethodsTable [

	^ hotMethodsTable
]

{ #category : 'initialization' }
LLVMWorkbenchPresenter >> initializeBenchmarkPresenters [

	benchMethodInput := self newTextInput
		                    text: 'SmallInteger>>#gcd:';
		                    placeholder: 'ClassName>>#selector';
		                    yourself.
	benchIterationsInput := self newTextInput text: '50000'.
	benchOptDropList := self newDropList
		                    items: #( 0 1 2 3 );
		                    display: [ :lvl | '-O' , lvl printString ];
		                    selectItem: 3;
		                    yourself.
	benchCodeText := self newCode
		                 beForScripting;
		                 withSyntaxHighlight;
		                 text: '1071 gcd: 462';
		                 yourself.
	runBenchButton := self newButton
		                  label: 'Run A/B';
		                  action: [ self runABBenchmark ];
		                  yourself.
	benchResultsTable := self newTable
		                     addColumn: ((SpStringTableColumn
				                       title: 'Metric'
				                       evaluated: [ :row | row first ]) width: 210);
		                     addColumn: (SpStringTableColumn
				                      title: 'Value'
				                      evaluated: [ :row | row second ]);
		                     yourself
]

{ #category : 'initialization' }
LLVMWorkbenchPresenter >> initializeCachePresenters [

	cacheDirInput := self newTextInput
		                 placeholder: '/path/to/llvm-orc-cache';
		                 yourself.
	enableCacheButton := self newButton
		                     label: 'Enable Cache';
		                     action: [ self enableDiskCache ];
		                     yourself.
	disableCacheButton := self newButton
		                      label: 'Disable Cache';
		                      action: [ self disableDiskCache ];
		                      yourself.
	clearCacheButton := self newButton
		                    label: 'Clear Cache';
		                    action: [ self clearDiskCache ];
		                    yourself.

	cacheStatsTable := self newTable
		                   addColumn: ((SpStringTableColumn
				                     title: 'Disk ObjectCache Metric'
				                     evaluated: [ :row | row first ]) width: 170);
		                   addColumn: (SpStringTableColumn
				                    title: 'Value'
				                    evaluated: [ :row | row second ]);
		                   yourself.

	installedTable := self newTable
		                  addColumn: (SpStringTableColumn
				                   title: 'Installed ORC Method'
				                   evaluated: [ :inst | inst methodDisplayName ]);
		                  addColumn: ((SpStringTableColumn
				                    title: 'Slot'
				                    evaluated: [ :inst | '#' , inst slotHandle printString ])
				                   width: 58);
		                  addColumn: ((SpStringTableColumn
				                    title: 'Flags'
				                    evaluated: [ :inst |
					                    inst flags printString
					                    , (((inst flags bitAnd: 4) ~= 0) ifTrue: [ ' SPEC' ] ifFalse: [ '' ]) ])
				                   width: 78);
		                  addColumn: ((SpStringTableColumn
				                    title: 'Hits'
				                    evaluated: [ :inst |
					                    [ inst hits printString ] on: Error do: [ '-' ] ]) width: 72);
		                  whenActivatedDo: [ :sel |
			                  sel selectedItem ifNotNil: [ :inst |
				                  inst method ifNotNil: [ :m | m inspect ] ] ];
		                  yourself
]

{ #category : 'initialization' }
LLVMWorkbenchPresenter >> initializeHotMethodsPresenters [

	topNInput := self newTextInput text: '50'.
	minScoreInput := self newTextInput text: '1'.
	refreshHotButton := self newButton
		                    label: 'Refresh';
		                    action: [ self refreshHotMethods ];
		                    yourself.
	promoteHotButton := self newButton
		                    label: 'Promote (-O3)';
		                    action: [ self promoteSelectedHotMethod ];
		                    yourself.
	retireHotButton := self newButton
		                   label: 'Retire';
		                   action: [ self retireSelectedHotMethod ];
		                   yourself.
	inspectHotButton := self newButton
		                    label: 'Inspect';
		                    action: [ self inspectSelectedHotMethod ];
		                    yourself.
	sendToBenchButton := self newButton
		                     label: 'Send to A/B';
		                     action: [ self sendSelectedToBenchmark ];
		                     yourself.

	hotMethodsTable := self newTable
		                   addColumn: (SpStringTableColumn
				                    title: 'Method'
				                    evaluated: [ :row | row at: #displayName ]);
		                   addColumn: ((SpStringTableColumn
				                     title: 'Hot Score'
				                     evaluated: [ :row | (row at: #hotScore) printString ])
				                    width: 82);
		                   addColumn: ((SpStringTableColumn
				                     title: 'OSR'
				                     evaluated: [ :row | (row at: #osrCount) printString ])
				                    width: 56);
		                   addColumn: ((SpStringTableColumn
				                     title: 'PICs (M/P)'
				                     evaluated: [ :row |
					                     (row at: #monoPicSites) printString , ' / '
					                     , (row at: #polyPicSites) printString ]) width: 84);
		                   addColumn: ((SpStringTableColumn
				                     title: 'Eligibility'
				                     evaluated: [ :row | row at: #eligibilityLabel ]) width: 84);
		                   addColumn: ((SpStringTableColumn
				                     title: 'ORC'
				                     evaluated: [ :row | row at: #orcLabel ]) width: 92);
		                   whenSelectionChangedDo: [ :sel |
			                   self onHotMethodSelected: sel selectedItem ];
		                   whenActivatedDo: [ :sel | self inspectSelectedHotMethod ];
		                   yourself.

	previewDiagnostics := self instantiate: LLVMCompiledMethodDiagnosticsPresenter
]

{ #category : 'initialization' }
LLVMWorkbenchPresenter >> initializePresenters [

	| hotPage cachePage benchPage |
	headerLabel := self newLabel label: 'LLVM X-Ray Workbench'.
	statusBar := self newLabel label: 'Ready'.

	toggleOrcButton := self newButton
		                   label: 'Enable ORC';
		                   action: [ self toggleOrcEnabled ];
		                   yourself.
	reclaimButton := self newButton
		                 label: 'Reclaim';
		                 action: [ self reclaimRetired ];
		                 yourself.
	revertPrimitivesButton := self newButton
		                          label: 'Revert Prims';
		                          action: [ self revertAllPrimitives ];
		                          yourself.
	resetTelemetryButton := self newButton
		                        label: 'Reset Stats';
		                        action: [ self resetTelemetry ];
		                        yourself.
	refreshAllButton := self newButton
		                    label: 'Refresh All';
		                    action: [ self refreshAll ];
		                    yourself.

	self initializeHotMethodsPresenters.
	self initializeCachePresenters.
	self initializeBenchmarkPresenters.

	hotPage := self newPresenter
		           layout: self buildHotMethodsTabLayout;
		           yourself.
	cachePage := self newPresenter
		             layout: self buildCacheTabLayout;
		             yourself.
	benchPage := self newPresenter
		             layout: self buildBenchmarkTabLayout;
		             yourself.

	notebook := self newNotebook
		            addPageTitle: 'Hot Methods & PICs' provider: [ hotPage ];
		            addPageTitle: 'Disk ObjectCache & Installed' provider: [ cachePage ];
		            addPageTitle: 'Pass 2 vs ORC A/B Benchmark' provider: [ benchPage ];
		            yourself.

	self refreshAll
]

{ #category : 'initialization' }
LLVMWorkbenchPresenter >> initializeWindow: aWindowPresenter [

	aWindowPresenter
		title: 'LLVM X-Ray Workbench';
		initialExtent: 1120 @ 740
]

{ #category : 'actions - hot' }
LLVMWorkbenchPresenter >> revertAllPrimitives [

	[
	| n |
	n := self engine revertAllPrimitives.
	self setStatus: 'Reverted ' , n printString , ' live ORC primitive override(s).' ]
		on: Error
		do: [ :ex | self setStatus: 'Revert primitives failed: ' , ex messageText ].
	self refreshAll
]

{ #category : 'actions - hot' }
LLVMWorkbenchPresenter >> inspectSelectedHotMethod [

	| method |
	method := self selectedHotCompiledMethod.
	method ifNil: [
		self setStatus: 'Select a resolved hot method first.'.
		^ self ].
	method inspect
]

{ #category : 'private' }
LLVMWorkbenchPresenter >> onHotMethodSelected: aRowOrNil [

	| method |
	method := aRowOrNil ifNotNil: [ :r | r at: #method ifAbsent: [ nil ] ].
	method ifNotNil: [
		previewDiagnostics model: (LLVMXRayModel forMethod: method engine: self engine) ]
]

{ #category : 'private' }
LLVMWorkbenchPresenter >> parseMethodReference: aString [
	"Parse 'ClassName>>#selector' or 'ClassName class>>#selector' into a CompiledMethod, or nil."

	| trimmed idx clsPart selPart cls isMeta sel |
	trimmed := (aString ifNil: [ '' ]) asString trimBoth.
	idx := trimmed findString: '>>#' startingAt: 1.
	idx = 0 ifTrue: [ ^ nil ].
	clsPart := (trimmed copyFrom: 1 to: idx - 1) trimBoth.
	selPart := (trimmed copyFrom: idx + 3 to: trimmed size) trimBoth.
	selPart isEmpty ifTrue: [ ^ nil ].
	isMeta := clsPart endsWith: ' class'.
	isMeta ifTrue: [ clsPart := (clsPart allButLast: 6) trimBoth ].
	cls := Smalltalk globals at: clsPart asSymbol ifAbsent: [ ^ nil ].
	cls isBehavior ifFalse: [ ^ nil ].
	isMeta ifTrue: [ cls := cls classSide ].
	sel := selPart asSymbol.
	^ cls compiledMethodAt: sel ifAbsent: [ nil ]
]

{ #category : 'actions - hot' }
LLVMWorkbenchPresenter >> promoteSelectedHotMethod [

	| method |
	method := self selectedHotCompiledMethod.
	method ifNil: [
		self setStatus: 'Select a resolved hot method first.'.
		^ self ].
	promoteHotButton enabled: false.
	self setStatus: 'Compiling ' , (self engine methodDisplayNameFor: method) , ' with LLVM ORC (-O3)...'.
	[
	| msg |
	msg := [
	       | installed |
	       self engine isEnabled ifFalse: [ self engine enable ].
	       installed := self engine compileAndInstall: method optLevel: 3.
	       'Promoted ' , (self engine methodDisplayNameFor: method) , ' -> slot #'
	       , installed slotHandle printString ]
		       on: Error
		       do: [ :ex | 'Promote failed: ' , ex messageText ].
	UIManager default defer: [
		self setStatus: msg.
		self refreshAll ] ] forkAt: Processor userBackgroundPriority
]

{ #category : 'actions' }
LLVMWorkbenchPresenter >> reclaimRetired [

	[
	self engine reclaim.
	self setStatus: 'Reclaimed retired ORC units.' ]
		on: Error
		do: [ :ex | self setStatus: 'Reclaim failed: ' , ex messageText ].
	self refreshCacheTab
]

{ #category : 'refreshing' }
LLVMWorkbenchPresenter >> refreshAll [

	self refreshHeader.
	self refreshHotMethods.
	self refreshCacheTab
]

{ #category : 'refreshing' }
LLVMWorkbenchPresenter >> refreshCacheTab [

	| stats hits misses total hitRate rows installed |
	stats := [ self engine cacheStats ]
		         on: Error
		         do: [ self engine disabledCacheStats ].
	hits := stats at: #hits ifAbsent: [ 0 ].
	misses := stats at: #misses ifAbsent: [ 0 ].
	total := hits + misses.
	hitRate := total > 0
		           ifTrue: [ (((hits * 100.0) / total) printShowingDecimalPlaces: 1) , '%' ]
		           ifFalse: [ '-' ].
	(cacheDirInput text ifNil: [ '' ]) asString trimBoth isEmpty ifTrue: [
		| existingDir |
		existingDir := stats at: #cacheDir ifAbsent: [ '' ].
		existingDir isNotEmpty ifTrue: [ cacheDirInput text: existingDir ] ].

	rows := {
		        { 'Enabled'. ((stats at: #enabled ifAbsent: [ false ]) ifTrue: [ 'Yes' ] ifFalse: [ 'No' ]) }.
		        { 'Directory'. ((stats at: #cacheDir ifAbsent: [ '' ]) ifEmpty: [ '(none)' ]) }.
		        { 'Hits'. hits printString }.
		        { 'Misses'. misses printString }.
		        { 'Hit Rate'. hitRate }.
		        { 'Stores'. (stats at: #stores ifAbsent: [ 0 ]) printString }.
		        { 'Cached Entries'. (stats at: #entryCount ifAbsent: [ 0 ]) printString }.
		        { 'Disk Footprint'. (self formatBytes: (stats at: #bytesOnDisk ifAbsent: [ 0 ])) } }.
	cacheStatsTable items: rows.

	installed := [ self engine installedMethods select: #isValid ]
		             on: Error
		             do: [ #(  ) ].
	installedTable items: installed asArray
]

{ #category : 'refreshing' }
LLVMWorkbenchPresenter >> refreshHeader [

	| avail enabled instCount primCount telemetry |
	avail := self engine isAvailable.
	enabled := avail and: [ self engine isEnabled ].
	telemetry := avail and: [ self engine isTelemetrySupported ].
	instCount := (self engine installedMethods select: #isValid) size.
	primCount := [ self engine activePrimitiveOverrides size ]
		             on: Error
		             do: [ 0 ].
	headerLabel label:
		'LLVM ORC: ' , (avail ifTrue: [ enabled ifTrue: [ 'ENABLED' ] ifFalse: [ 'DISABLED' ] ] ifFalse: [ 'UNAVAILABLE (Offline Preview)' ])
		, '  |  Telemetry: ' , (telemetry ifTrue: [ 'LIVE' ] ifFalse: [ 'Off' ])
		, '  |  Installed: ' , instCount printString
		, '  |  Prim Overrides: ' , primCount printString.
	toggleOrcButton
		label: (enabled ifTrue: [ 'Disable ORC' ] ifFalse: [ 'Enable ORC' ]);
		enabled: avail.
	reclaimButton enabled: avail.
	revertPrimitivesButton enabled: avail.
	enableCacheButton enabled: avail.
	disableCacheButton enabled: avail.
	clearCacheButton enabled: avail.
	promoteHotButton enabled: avail.
	retireHotButton enabled: avail
]

{ #category : 'refreshing' }
LLVMWorkbenchPresenter >> refreshHotMethods [

	| topN minScore raw rows |
	topN := [ (topNInput text asString trimBoth asInteger) max: 1 ]
		        on: Error
		        do: [ 50 ].
	minScore := [ (minScoreInput text asString trimBoth asInteger) max: 0 ]
		            on: Error
		            do: [ 1 ].
	raw := [ self engine hotMethodsTop: topN minScore: minScore ]
		       on: Error
		       do: [ #(  ) ].
	rows := raw collect: [ :entry |
		        | cm display eligLabel orcLabel |
		        cm := [
		              self engine
			              resolveCompiledMethodForHeader: (entry at: #headerOop)
			              hash: (entry at: #hash)
			              bcLen: (entry at: #bcLen)
			              litHash: (entry at: #litHash ifAbsent: [ 0 ]) ]
			              on: Error
			              do: [ nil ].
		        display := cm
			                   ifNotNil: [ self engine methodDisplayNameFor: cm ]
			                   ifNil: [
				                   '<unresolved 0x' , ((entry at: #hash) printStringBase: 16)
				                   , ' (' , (entry at: #bcLen) printString , ' B)>' ].
		        eligLabel := cm
			                     ifNil: [ '-' ]
			                     ifNotNil: [
				                     [
				                     ((LLVMCompiler aotEligibilityFor: cm) isEligible)
					                     ifTrue: [ 'ELIGIBLE' ]
					                     ifFalse: [ 'Ineligible' ] ]
					                     on: Error
					                     do: [ 'Error' ] ].
		        orcLabel := cm
			                    ifNil: [ '-' ]
			                    ifNotNil: [
				                    (self engine isMethodInstalled: cm)
					                    ifTrue: [ 'INSTALLED' ]
					                    ifFalse: [ 'Pass 2' ] ].
		        entry copy
			        at: #method put: cm;
			        at: #displayName put: display;
			        at: #eligibilityLabel put: eligLabel;
			        at: #orcLabel put: orcLabel;
			        yourself ].
	hotMethodsTable items: rows asArray.
	self setStatus:
		'Loaded ' , rows size printString , ' hot methods (top ' , topN printString
		, ', minScore ' , minScore printString , ').'
]

{ #category : 'actions' }
LLVMWorkbenchPresenter >> resetTelemetry [

	[
	self engine resetTelemetry.
	self setStatus: 'Reset Pass 2 hot-method & PIC telemetry.' ]
		on: Error
		do: [ :ex | self setStatus: 'Reset telemetry failed: ' , ex messageText ].
	self refreshHotMethods
]

{ #category : 'actions - hot' }
LLVMWorkbenchPresenter >> retireSelectedHotMethod [

	| method hasLiveSlot |
	method := self selectedHotCompiledMethod.
	method ifNil: [
		self setStatus: 'Select a resolved hot method first.'.
		^ self ].
	hasLiveSlot := self engine installedMethods anySatisfy: [ :each |
		               each method == method and: [ each isValid ] ].
	hasLiveSlot ifFalse: [
		self setStatus: (self engine methodDisplayNameFor: method) , ' has no live ORC slot to retire.'.
		^ self ].
	[
	self engine retireMethodIfInstalled: method.
	self setStatus: 'Retired ' , (self engine methodDisplayNameFor: method) ]
		on: Error
		do: [ :ex | self setStatus: 'Retire failed: ' , ex messageText ].
	self refreshAll
]

{ #category : 'private' }
LLVMWorkbenchPresenter >> benchmarkRowsFromResult: res targetMethod: targetMethod optLevel: optLevel [

	^ {
		  { 'Target Method'. (targetMethod
				     ifNil: [ '(none / expression only)' ]
				     ifNotNil: [ self engine methodDisplayNameFor: targetMethod ]) }.
		  { 'Iterations'. (res at: #iterations) printString }.
		  { 'Pass 2 JIT Wall Time'. ((res at: #pass2Ms) printShowingDecimalPlaces: 3) , ' ms ('
		    , ((res at: #pass2NsPerIter) printShowingDecimalPlaces: 1) , ' ns/iter)' }.
		  { 'Live ORC (-O' , optLevel printString , ') Wall Time'. ((res at: #orcMs)
				     ifNil: [ 'N/A' ]
				     ifNotNil: [ :ms |
					     (ms printShowingDecimalPlaces: 3) , ' ms ('
					     , ((res at: #orcNsPerIter) printShowingDecimalPlaces: 1) , ' ns/iter)' ]) }.
		  { 'Live ORC Hits'. ((res at: #orcHits ifAbsent: [ nil ])
				     ifNil: [ 'N/A' ]
				     ifNotNil: [ :h | h printString ]) }.
		  { 'Speedup (Pass 2 / ORC)'. ((res at: #speedup)
				     ifNil: [ 'N/A' ]
				     ifNotNil: [ :s |
					     self formatSpeedup: s deltaPercent: (res at: #deltaPercent) ]) }.
		  { 'Pass 2 Result'. (res at: #pass2Result) printString }.
		  { 'Live ORC Result'. ((res at: #orcMs)
				     ifNil: [ 'N/A' ]
				     ifNotNil: [ (res at: #orcResult) printString ]) }.
		  { 'Bit-Exact Parity'. ((res at: #resultsMatch) ifTrue: [ 'PASS' ] ifFalse: [ 'MISMATCH' ]) }.
		  { 'Status'. (res at: #note) } }
]

{ #category : 'actions - benchmark' }
LLVMWorkbenchPresenter >> runABBenchmark [
	"Run Pass 2 vs Live ORC A/B benchmark off the UI thread so Morphic stays responsive."

	| targetMethod iters optLevel codeString block |
	targetMethod := self parseMethodReference: benchMethodInput text.
	iters := [ (benchIterationsInput text asString trimBoth asInteger) max: 1 ]
		         on: Error
		         do: [ 50000 ].
	optLevel := benchOptDropList selectedItem ifNil: [ 3 ].
	codeString := (benchCodeText text ifNil: [ '' ]) asString trimBoth.
	codeString isEmpty ifTrue: [
		self setStatus: 'Enter a Smalltalk benchmark expression first.'.
		^ self ].
	block := [
	         OpalCompiler new
		         source: '[ ' , codeString , ' ]';
		         evaluate ]
		         on: Error
		         do: [ :ex |
			         self setStatus: 'Expression error: ' , ex messageText.
			         ^ self ].

	runBenchButton enabled: false.
	self setStatus: 'Running Pass 2 vs ORC A/B benchmark (' , iters printString , ' iterations)...'.
	[
	[
	| runner res rows msg |
	runner := (LLVMMicroBenchmarkRunner
		           engine: self engine
		           targetMethod: targetMethod
		           workload: block
		           iterations: iters)
		          optLevel: optLevel;
		          yourself.
	res := runner run.
	rows := self benchmarkRowsFromResult: res targetMethod: targetMethod optLevel: optLevel.
	msg := 'A/B benchmark complete: ' , (res at: #note).
	UIManager default defer: [
		benchResultsTable items: rows.
		runBenchButton enabled: true.
		self setStatus: msg ] ]
		on: Error
		do: [ :ex |
			UIManager default defer: [
				runBenchButton enabled: true.
				self setStatus: 'Benchmark error: ' , ex messageText ] ] ] forkAt:
		Processor userBackgroundPriority
]

{ #category : 'actions - benchmark' }
LLVMWorkbenchPresenter >> runABBenchmarkSync [
	"Synchronous helper for deterministic tests and headless scripting."

	| targetMethod iters optLevel codeString block runner res rows |
	targetMethod := self parseMethodReference: benchMethodInput text.
	iters := [ (benchIterationsInput text asString trimBoth asInteger) max: 1 ]
		         on: Error
		         do: [ 50000 ].
	optLevel := benchOptDropList selectedItem ifNil: [ 3 ].
	codeString := (benchCodeText text ifNil: [ '' ]) asString trimBoth.
	codeString isEmpty ifTrue: [ ^ nil ].
	block := OpalCompiler new
		         source: '[ ' , codeString , ' ]';
		         evaluate.
	runner := (LLVMMicroBenchmarkRunner
		           engine: self engine
		           targetMethod: targetMethod
		           workload: block
		           iterations: iters)
		          optLevel: optLevel;
		          yourself.
	res := runner run.
	rows := self benchmarkRowsFromResult: res targetMethod: targetMethod optLevel: optLevel.
	benchResultsTable items: rows.
	self setStatus: 'A/B benchmark complete: ' , (res at: #note).
	^ res
]

{ #category : 'private' }
LLVMWorkbenchPresenter >> selectedHotCompiledMethod [

	| item |
	item := hotMethodsTable selectedItem.
	^ item ifNotNil: [ item at: #method ifAbsent: [ nil ] ]
]

{ #category : 'actions - hot' }
LLVMWorkbenchPresenter >> sendSelectedToBenchmark [

	| method |
	method := self selectedHotCompiledMethod.
	method ifNil: [
		self setStatus: 'Select a resolved hot method first.'.
		^ self ].
	benchMethodInput text: (self engine methodDisplayNameFor: method).
	notebook selectPageIndex: 3.
	self setStatus:
		'Loaded ' , (self engine methodDisplayNameFor: method) , ' into A/B Benchmark tab.'
]

{ #category : 'private' }
LLVMWorkbenchPresenter >> setStatus: aString [

	statusBar label: aString
]

{ #category : 'actions' }
LLVMWorkbenchPresenter >> toggleOrcEnabled [

	[
	self engine isEnabled
		ifTrue: [
			self engine disable.
			self setStatus: 'Disabled live LLVM ORC JIT.' ]
		ifFalse: [
			self engine enable.
			self setStatus: 'Enabled live LLVM ORC JIT.' ] ]
		on: Error
		do: [ :ex | self setStatus: 'ORC toggle failed: ' , ex messageText ].
	self refreshAll
]

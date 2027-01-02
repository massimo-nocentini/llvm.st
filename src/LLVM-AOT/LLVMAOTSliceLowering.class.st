"
I lower a pure-Smalltalk SistaV1 `CompiledMethod` within the M9b.1 Pass 3 AOT parity slice into a standalone textual LLVM IR `LLVMModule` (`LLVMAOTCompiledArtifact`) matching `pharo-vm`'s exact Pass 3 AOT / `LLVMOrcPlugin` runtime ABI.

I coordinate four modular emitters:
- `LLVMAOTArithmeticAndSendEmitter`: SmallInteger/SmallFloat64/mixed arithmetic, exact `/`/`\\`/`//`/`bitShift:`, `==`/`~~`, `methodCache` probe + `@llvmir_rt_aot_send_miss` literal sends, and super sends (`235`);
- `LLVMAOTKnownSendEmitter`: M7 Layer B whitelisted known-selector fast paths (`0..10`);
- `LLVMAOTCollectionAndClosureEmitter`: collection/Point fast paths (`@`, `at:`, `at:put:`, `size`, `x`, `y`), literal variables, context-guarded ivar stores, `thisContext` (`82`), `pushNewArray` (`231`), `pushFullClosure` (`249`), and remote temps (`251..253`);
- `LLVMAOTSpecializationAndVectorPass`: M4 `<llvmAotUnroll: N>`, M4 `<llvmAotType:as:>` entry/OSR/post-safepoint specialization chains, and M5 `<llvmAotVectorize>` strip-mined auto-vectorization (`VEC_CHUNK_SIZE = 256`).

Unsupported opcodes (`93`, `94`, `241`, `244`, etc.), primitives, standalone `CompiledBlock`s, and methods > 1024 bytes signal `LLVMOrcUnsupportedMethod`.
"
Class {
	#name : 'LLVMAOTSliceLowering',
	#superclass : 'Object',
	#instVars : [
		'method',
		'targetLayout',
		'forceBailSupport',
		'forceBailAtPC',
		'staticBatchMode',
		'functionNameOverride',
		'specializationsOverride',
		'unrollOverride',
		'vectorizeOverride',
		'branchlessOverride',
		'knownSendMapOverride',
		'picFeedback',
		'speculativeEpoch',
		'usedSpeculation',
		'foldImmediateLiterals',
		'usedLiteralKeying',
		'decoder',
		'headerOop',
		'headerOopHex',
		'bytecodes',
		'bcStart',
		'fnv1a64',
		'fnv1a64Hex',
		'numArgs',
		'numTemps',
		'module',
		'function',
		'builder',
		'vmArg',
		'spArg',
		'fpArg',
		'methodArg',
		'dpcArg',
		'depthVal',
		'spBasePtr',
		'vmNil',
		'vmTrue',
		'vmFalse',
		'vmLimPtr',
		'methodSlot',
		'rcvrSlot',
		'tempSlots',
		'stackSlots',
		'pcEntryBlocks',
		'bailBlocksByPc',
		'rawBailBlocksByPc',
		'forceBailGlobal',
		'arithmeticEmitter',
		'knownSendEmitter',
		'collectionEmitter',
		'specializationPass',
		'fastLoopEmitter',
		'speculativeInliner',
		'escapeAnalyzer',
		'sroaPointSlots',
		'sroaRectSlots',
		'currentInstruction',
		'enableClusterInlining',
		'picResolverBlock',
		'clusterCompiler',
		'inlinedCalleeSnapshots'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> extractSnapshotBytecodesFrom: aCompiledMethod [

	| start end len bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	end < start ifTrue: [ ^ #[  ] ].
	len := end - start + 1.
	bytes := ByteArray new: len.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod basicAt: i) ].
	^ bytes
]

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> isInlinedCalleeSnapshotCurrent: aSnapshotArray [

	| cm |
	(aSnapshotArray isArray and: [ aSnapshotArray size >= 4 ]) ifFalse: [ ^ true ].
	cm := self methodFromInlinedCalleeSnapshot: aSnapshotArray.
	(cm notNil and: [ cm isCompiledMethod ]) ifFalse: [ ^ false ].
	cm header = (aSnapshotArray at: 2) ifFalse: [ ^ false ].
	(self extractSnapshotBytecodesFrom: cm) = (aSnapshotArray at: 3) ifFalse: [ ^ false ].
	^ (LLVMAOTRuntimeABI literalHashForMethod: cm) = (aSnapshotArray at: 4)
]

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> methodFromInlinedCalleeSnapshot: aSnapshotArray [

	| ref |
	ref := aSnapshotArray at: 1.
	^ (ref class == WeakArray and: [ ref size >= 1 ])
		  ifTrue: [ ref at: 1 ]
		  ifFalse: [ ref ]
]

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> snapshotForInlinedCallee: aCompiledMethod [

	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	^ {
		  (WeakArray with: aCompiledMethod).
		  aCompiledMethod header.
		  (self extractSnapshotBytecodesFrom: aCompiledMethod).
		  (LLVMAOTRuntimeABI literalHashForMethod: aCompiledMethod) }
]

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> lowerMethod: aCompiledMethod [

	^ self new lowerMethod: aCompiledMethod
]

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> lowerMethod: aCompiledMethod layout: aTargetLayout [

	^ self new
		  targetLayout: aTargetLayout;
		  lowerMethod: aCompiledMethod
]

{ #category : 'constants' }
LLVMAOTSliceLowering class >> supportedExtAOpcodes [

	^ #( 226 227 228 234 235 240 243 249 )
]

{ #category : 'constants' }
LLVMAOTSliceLowering class >> supportedExtBOpcodes [

	^ #( 232 233 234 235 237 238 239 )
]

{ #category : 'constants' }
LLVMAOTSliceLowering class >> supportedSliceOpcodes [

	| set |
	set := Set new.
	0 to: 83 do: [ :op | set add: op ].
	88 to: 92 do: [ :op | set add: op ].
	95 to: 216 do: [ :op | set add: op ].
	226 to: 229 do: [ :op | set add: op ].
	231 to: 235 do: [ :op | set add: op ].
	237 to: 240 do: [ :op | set add: op ].
	#( 242 243 245 249 ) do: [ :op | set add: op ].
	251 to: 253 do: [ :op | set add: op ].
	^ set
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> bailBlockForPc: curPc depth: curDepth [

	^ bailBlocksByPc at: curPc ifAbsentPut: [
		  | savedBlock bailBlock |
		  savedBlock := builder currentBlock.
		  bailBlock := function appendBlock: 'bail_pc_' , curPc asString.
		  builder positionAtEnd: bailBlock.
		  clusterCompiler ifNotNil: [ :cc |
			  cc emitMaterializeVirtualPointsAtPc: curPc depth: curDepth ].
		  LLVMAOTRuntimeABI
			  emitDirectBailoutOn: builder
			  vm: vmArg
			  fp: fpArg
			  spBase: spBasePtr
			  methodSlot: methodSlot
			  tempSlots: tempSlots
			  stackSlots: stackSlots
			  numArgs: numArgs
			  bcStart: bcStart
			  pc: curPc
			  depth: curDepth
			  layout: targetLayout.
		  builder positionAtEnd: savedBlock.
		  bailBlock ]
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> rawBailBlockForPc: curPc depth: curDepth [
	"Direct bailout block at curPc WITHOUT virtual-point materialization (used after a cold helper has already materialized live virtual Points onto StackPage and reloaded them)."

	^ rawBailBlocksByPc at: { curPc. curDepth } ifAbsentPut: [
		  | savedBlock bailBlock |
		  savedBlock := builder currentBlock.
		  bailBlock := function appendBlock: 'raw_bail_pc_' , curPc asString.
		  builder positionAtEnd: bailBlock.
		  LLVMAOTRuntimeABI
			  emitDirectBailoutOn: builder
			  vm: vmArg
			  fp: fpArg
			  spBase: spBasePtr
			  methodSlot: methodSlot
			  tempSlots: tempSlots
			  stackSlots: stackSlots
			  numArgs: numArgs
			  bcStart: bcStart
			  pc: curPc
			  depth: curDepth
			  layout: targetLayout.
		  builder positionAtEnd: savedBlock.
		  bailBlock ]
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> bcStart [

	^ bcStart
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> builder [

	^ builder
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> decoder [

	^ decoder
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> depthVal [

	^ depthVal
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> fastLoopEmitter [

	^ fastLoopEmitter
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> fpArg [

	^ fpArg
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> function [

	^ function
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> genericPcEntryBlocks [

	^ specializationPass genericPcEntryBlocks
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> method [

	^ method
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> methodArg [

	^ methodArg
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> methodSlot [

	^ methodSlot
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> module [

	^ module
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> numArgs [

	^ numArgs
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> numTemps [

	^ numTemps
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> pcEntryBlocks [

	^ pcEntryBlocks
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> rcvrSlot [

	^ rcvrSlot
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> spArg [

	^ spArg
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> spBasePtr [

	^ spBasePtr
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> specializationPass [

	^ specializationPass
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> stackSlots [

	^ stackSlots
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> tempSlots [

	^ tempSlots
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> vmArg [

	^ vmArg
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> vmFalse [

	^ vmFalse
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> vmLimPtr [

	^ vmLimPtr
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> vmNil [

	^ vmNil
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> vmTrue [

	^ vmTrue
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> speculativeInliner [

	^ speculativeInliner
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> clusterCompiler [

	^ clusterCompiler
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> collectionEmitter [

	^ collectionEmitter
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> currentInstruction [

	^ currentInstruction
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> currentPicSite [

	^ currentInstruction ifNotNil: [ :ins | self picSiteAtPc: ins pc ]
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> escapeAnalyzer [

	^ escapeAnalyzer
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> enableClusterInlining [

	^ enableClusterInlining == true
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> enableClusterInlining: aBoolean [

	enableClusterInlining := aBoolean == true
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> picResolverBlock [

	^ picResolverBlock
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> picResolverBlock: aOneArgBlockOrNil [

	picResolverBlock := aOneArgBlockOrNil
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> picFeedback [

	^ picFeedback
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> picFeedback: aDictionaryOrNil [

	picFeedback := aDictionaryOrNil
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> picSiteAtPc: aZeroBasedPc [

	(picFeedback isNil or: [ speculativeEpoch isNil or: [ speculativeEpoch <= 0 ] ])
		ifTrue: [ ^ nil ].
	^ picFeedback at: aZeroBasedPc ifAbsent: [ nil ]
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> speculativeEpoch [

	^ speculativeEpoch
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> speculativeEpoch: anIntegerOrNil [

	speculativeEpoch := anIntegerOrNil
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> markUsedSpeculation [

	usedSpeculation := true
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> foldImmediateLiterals [
	"Answer whether lowering folds Spur64 immediate literals (`SmallInteger`, `Character`, `SmallFloat64`) directly into inline 64-bit constants (opt-in, default false).
	Non-speculative folded methods carry `LLVMIR_AOT_FLAG_LIT_KEYED` (`32`), so an image-wide `become:` bumps `g_become_epoch` and deactivates the slot (`isMethodInstalled:` answers `false` while execution continues cleanly in Pass 1/Pass 2; calling `compileAndInstall:` again reinstalls it)."

	^ foldImmediateLiterals == true
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> foldImmediateLiterals: aBoolean [
	"Set whether lowering folds Spur64 immediate literals directly into inline 64-bit constants (opt-in, default false).
	Non-speculative folded methods carry `LLVMIR_AOT_FLAG_LIT_KEYED` (`32`), so an image-wide `become:` bumps `g_become_epoch` and deactivates the slot (`isMethodInstalled:` answers `false` while execution continues cleanly in Pass 1/Pass 2; calling `compileAndInstall:` again reinstalls it)."

	foldImmediateLiterals := aBoolean == true
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> usedLiteralKeying [

	^ usedLiteralKeying == true
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> usedSpeculation [

	^ usedSpeculation == true
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> branchlessOverride [

	^ branchlessOverride
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> branchlessOverride: aBooleanOrNil [

	branchlessOverride := aBooleanOrNil
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> forceBailAtPC [

	^ forceBailAtPC
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> forceBailAtPC: anIntegerOrNil [

	forceBailAtPC := anIntegerOrNil
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> forceBailSupport [

	^ forceBailSupport
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> forceBailSupport: aBoolean [

	forceBailSupport := aBoolean
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> functionNameOverride [

	^ functionNameOverride
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> functionNameOverride: aStringOrNil [

	functionNameOverride := aStringOrNil
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> knownSendMapOverride [

	^ knownSendMapOverride
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> knownSendMapOverride: aDictionaryOrNil [

	knownSendMapOverride := aDictionaryOrNil
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> specializationsOverride [

	^ specializationsOverride
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> specializationsOverride: anArrayOrNil [

	specializationsOverride := anArrayOrNil
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> targetLayout [

	^ targetLayout
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> targetLayout: anLLVMTargetLayout [

	targetLayout := anLLVMTargetLayout
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> unrollOverride [

	^ unrollOverride
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> unrollOverride: anIntegerOrNil [

	unrollOverride := anIntegerOrNil
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> staticBatchMode [

	^ staticBatchMode == true
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> staticBatchMode: aBoolean [

	staticBatchMode := aBoolean == true
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> vectorizeOverride [

	^ vectorizeOverride
]

{ #category : 'accessing - options' }
LLVMAOTSliceLowering >> vectorizeOverride: aBooleanOrNil [

	vectorizeOverride := aBooleanOrNil
]

{ #category : 'initialization' }
LLVMAOTSliceLowering >> initialize [

	super initialize.
	targetLayout := LLVMTargetLayout defaultOffline.
	forceBailSupport := false.
	forceBailAtPC := nil.
	staticBatchMode := false.
	specializationsOverride := nil.
	unrollOverride := nil.
	vectorizeOverride := nil.
	knownSendMapOverride := nil.
	picFeedback := nil.
	speculativeEpoch := nil.
	usedSpeculation := false.
	foldImmediateLiterals := false.
	usedLiteralKeying := false.
	inlinedCalleeSnapshots := nil
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> addInlinedCalleeSnapshot: aSnapshotOrNil [

	| incomingCm |
	(aSnapshotOrNil isArray and: [ aSnapshotOrNil size >= 4 ]) ifFalse: [ ^ self ].
	incomingCm := self class methodFromInlinedCalleeSnapshot: aSnapshotOrNil.
	inlinedCalleeSnapshots ifNil: [ inlinedCalleeSnapshots := OrderedCollection new ].
	(inlinedCalleeSnapshots anySatisfy: [ :existing |
		 (self class methodFromInlinedCalleeSnapshot: existing) == incomingCm and: [
			 (existing at: 2) = (aSnapshotOrNil at: 2) and: [
				 (existing at: 3) = (aSnapshotOrNil at: 3) and: [
					 (existing at: 4) = (aSnapshotOrNil at: 4) ] ] ] ])
		ifFalse: [ inlinedCalleeSnapshots add: aSnapshotOrNil ]
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> areRecordedInlinedCalleesCurrent [

	inlinedCalleeSnapshots ifNil: [ ^ true ].
	^ inlinedCalleeSnapshots allSatisfy: [ :snap |
		  self class isInlinedCalleeSnapshotCurrent: snap ]
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> inlinedCalleeSnapshots [

	^ inlinedCalleeSnapshots
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> mergeInlinedCalleeSnapshots: aCollectionOrNil [

	aCollectionOrNil ifNil: [ ^ self ].
	aCollectionOrNil do: [ :snap | self addInlinedCalleeSnapshot: snap ]
]

{ #category : 'accessing - state' }
LLVMAOTSliceLowering >> recordInlinedCallee: aCompiledMethod [

	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ self ].
	self addInlinedCalleeSnapshot: (self class snapshotForInlinedCallee: aCompiledMethod)
]

{ #category : 'helpers - emitters' }
LLVMAOTSliceLowering >> backEdgeTo: targetPc depth: curDepth skipLoopMeta: skipMetaBoolean [
	"Emit volatile stackLimitPtr check and llvmir_rt_aot_events safepoint on a backward branch."

	| loopMetaId targetBlock spCur lim ovf evBlock stayBlock bailRetBlock evSp curMethod methodPtr evIp evRc evOk |
	LLVMAOTRuntimeABI declareAotEventsOn: module.
	loopMetaId := skipMetaBoolean
		              ifTrue: [ nil ]
		              ifFalse: [ specializationPass loopMetadataForHeaderPc: targetPc ].
	targetBlock := specializationPass scalarLoopTargetBlockForPc: targetPc.
	spCur := curDepth = 0
		         ifTrue: [ spBasePtr ]
		         ifFalse: [
			         builder
				         gepI8: spBasePtr
				         offset: (LLVMAOTFrameModel spOffsetFromSpBaseForDepth: curDepth) ].
	ovf := LLVMAOTRuntimeABI
		       emitStackLimitOrWasmHeartbeatCheckOn: builder
		       module: module
		       layout: targetLayout
		       spCur: spCur
		       limPtr: vmLimPtr
		       decrement: 1.
	evBlock := function appendBlock: 'ev_chk'.
	stayBlock := function appendBlock: 'ev_stay'.
	bailRetBlock := function appendBlock: 'ev_bail'.
	builder
		condBr: ovf
		then: evBlock
		else: targetBlock
		branchWeights: module ensureUnlikelyBranchWeightsId
		loopMetadata: loopMetaId.

	builder positionAtEnd: evBlock.
	self emitSpillTemps.
	evSp := self emitSpillStackDepth: curDepth.
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	methodPtr := builder intToPtr: curMethod type: LLVMType ptr.
	evIp := builder gepI8: methodPtr offset: bcStart + targetPc.
	evRc := builder
		        call: 'llvmir_rt_aot_events'
		        returnType: LLVMType i32
		        args: {
				        vmArg.
				        evIp.
				        evSp.
				        fpArg.
				        curMethod.
				        (LLVMValue i32: bcStart + targetPc) }
		        name: 'evrc'.
	evOk := builder icmp: #ne lhs: evRc rhs: (LLVMValue i32: 0).
	builder condBrLikely: evOk trueBlock: stayBlock falseBlock: bailRetBlock.

	builder positionAtEnd: stayBlock.
	self emitReloadDepth: curDepth.
	specializationPass
		emitAfterReloadJumpTo: targetPc
		depth: curDepth
		loopMetadata: loopMetaId
		preferScalarHeader: true.

	builder positionAtEnd: bailRetBlock.
	builder ret: (LLVMValue i64: targetLayout aotBailoutSentinel)
]

{ #category : 'helpers - emitters' }
LLVMAOTSliceLowering >> emitBackEdgeTo: targetPc depth: curDepth [

	^ self backEdgeTo: targetPc depth: curDepth skipLoopMeta: false
]

{ #category : 'helpers - emitters' }
LLVMAOTSliceLowering >> emitReloadDepth: reloadDepth [

	LLVMAOTRuntimeABI
		emitReloadOn: builder
		fp: fpArg
		spBase: spBasePtr
		methodSlot: methodSlot
		rcvrSlot: rcvrSlot
		tempSlots: tempSlots
		stackSlots: stackSlots
		numArgs: numArgs
		stackDepth: reloadDepth
]

{ #category : 'helpers - emitters' }
LLVMAOTSliceLowering >> emitSpillStackDepth: curDepth [

	^ LLVMAOTRuntimeABI
		  emitSpillStackOn: builder
		  spBase: spBasePtr
		  stackSlots: stackSlots
		  depth: curDepth
]

{ #category : 'helpers - emitters' }
LLVMAOTSliceLowering >> emitSpillTemps [

	LLVMAOTRuntimeABI
		emitSpillTempsOn: builder
		fp: fpArg
		tempSlots: tempSlots
		numArgs: numArgs
]

{ #category : 'private' }
LLVMAOTSliceLowering >> isStaticBatchFastLoopPinned [
	"Match lower_pass3_aot.py:11400 has_fast_loop_pin = fast_entry_lbl in ('fl_inj_chk', 'fl_ado_chk', 'fl_kvd_chk')."

	(fastLoopEmitter notNil and: [ fastLoopEmitter hasFastLoop ]) ifFalse: [ ^ false ].
	(fastLoopEmitter respondsTo: #hasFastLoopPin) ifTrue: [
		^ fastLoopEmitter hasFastLoopPin == true ].
	^ #( #inject:into: #associationsDo: #keysAndValuesDo: ) includes: method selector
]

{ #category : 'private' }
LLVMAOTSliceLowering >> isStaticBatchRootExtra [
	"Match lower_pass3_aot.py:11714-11718 is_root_extra for static Pass-3 batch modules."

	| clsName isClassSide selName |
	(decoder instructions anySatisfy: [ :ins | #( 107 126 127 ) includes: ins opcode ]) ifTrue: [
		^ true ].
	(method isKindOf: LLVMAOTMethodSpec)
		ifTrue: [
			clsName := method className.
			isClassSide := method isClassSide ]
		ifFalse: [
			| cls |
			cls := method methodClass.
			isClassSide := cls notNil and: [ cls isClassSide ].
			clsName := cls
				           ifNil: [ '' ]
				           ifNotNil: [ cls name asString ] ].
	selName := method selector asString.
	isClassSide ifTrue: [ ^ false ].
	(clsName = 'Integer' and: [ selName = 'benchFib' or: [ selName = 'gcd:' ] ]) ifTrue: [ ^ true ].
	(clsName = 'SmallInteger' and: [ selName = 'gcd:' ]) ifTrue: [ ^ true ].
	^ clsName = 'Rectangle'
]

{ #category : 'private' }
LLVMAOTSliceLowering >> computeEntryFlags [
	"Entry flag word for runtime_bridge.inc:
	 - Bit 0 (1): method has OSR entry targets;
	 - Bit 1 (2): static batch uses (hasFastLoop or hasM4bHints) matching lower_pass3_aot.py;
	   live ORC sets bit 1 on backward jumps too so looping ORC methods stay pinned under m6;
	 - Bit 2 (4): static batch uses isStaticBatchRootExtra (opcodes 107/126/127, benchFib/gcd:, Rectangle);
	   live ORC sets bit 2 unconditionally so dynamically installed helpers intercept on call 1 with -4 hysteresis;
	 - Bit 3 (8): selective Hybrid pin=auto policy matching M8 lower_pass3_aot.py (including matched fast-loop methods)."

	| flags hasFast |
	hasFast := self staticBatchMode
		           ifTrue: [ self isStaticBatchFastLoopPinned ]
		           ifFalse: [ fastLoopEmitter notNil and: [ fastLoopEmitter hasFastLoop ] ].
	flags := (self staticBatchMode
		          ifTrue: [ self isStaticBatchRootExtra ifTrue: [ 4 ] ifFalse: [ 0 ] ]
		          ifFalse: [ 4 ]).
	decoder osrPCs isNotEmpty ifTrue: [ flags := flags bitOr: 1 ].
	(specializationPass hasM4bHints or: [
		 hasFast or: [ self staticBatchMode not and: [ decoder hasBackwardJump ] ] ]) ifTrue: [
		flags := flags bitOr: 2 ].
	(hasFast or: [ specializationPass shouldPinInHybridAutoWithBytecodeSize: bytecodes size ]) ifTrue: [
		flags := flags bitOr: 8 ].
	self usedLiteralKeying ifTrue: [ flags := flags bitOr: 32 ].
	(self staticBatchMode and: [ specializationPass relaxesArithmetic ]) ifTrue: [
		"LLVMIR_AOT_FLAG_FAST_MATH: the VM enters this static code only for a method with <llvmFastMath>."
		flags := flags bitOr: 64 ].
	^ flags
]

{ #category : 'private' }
LLVMAOTSliceLowering >> emitEntryAndOSRProlog [

	| entryBlock normalBlock osrBlock osrMissBlock osrTag isOsr startPc rcvrPtr rcvr0 osrPCs switchCases genericBlocks variantMaps fastLoopEntry |
	entryBlock := function appendBlock: 'entry'.
	normalBlock := function appendBlock: 'normal_entry'.
	osrBlock := function appendBlock: 'osr_entry'.

	"Pre-create generic and variant entry blocks after 'entry:' so forward/backward jumps resolve cleanly."
	genericBlocks := Dictionary new.
	decoder reachableInstructions do: [ :ins |
		genericBlocks
			at: ins pc
			put: (function appendBlock: 'pc_' , ins pc asString , '_entry') ].
	pcEntryBlocks := genericBlocks.
	specializationPass genericPcEntryBlocks: genericBlocks.

	variantMaps := (1 to: specializationPass specializations size) collect: [ :idx |
		               | vMap pref |
		               pref := specializationPass labelPrefixForIndex: idx.
		               vMap := Dictionary new.
		               decoder reachableInstructions do: [ :ins |
			               vMap
				               at: ins pc
				               put: (function appendBlock: pref , 'pc_' , ins pc asString , '_entry') ].
		               vMap ].

	builder positionAtEnd: entryBlock.
	depthVal := builder and: dpcArg and: (LLVMValue i32: 255) name: 'depth'.
	osrTag := builder lshr: dpcArg by: (LLVMValue i32: 8).

	"Entry-block allocas for SSA promotion by LLVM mem2reg."
	methodSlot := builder alloca: LLVMType i64 name: 'method.slot' align: 8.
	rcvrSlot := builder alloca: LLVMType i64 name: 'rcvr.slot' align: 8.
	tempSlots := (0 to: numTemps - 1) collect: [ :i |
		             builder alloca: LLVMType i64 name: 'tmp.' , i asString align: 8 ].
	stackSlots := (0 to: decoder maxStackDepth) collect: [ :s |
		              builder alloca: LLVMType i64 name: 'stk.' , s asString align: 8 ].
	self emitSroaEntryAllocas.

	"Sound Spur64 ABI entry assumptions: %vm (64B-aligned LLVMIRHotState) and %sp/%fp (8B-aligned StackPage pointers) are non-null and 8-byte aligned on x86_64, aarch64, and wasm64."
	builder
		assumeNonNull: vmArg;
		assumeAligned: vmArg align: 8;
		assumeNonNull: spArg;
		assumeAligned: spArg align: 8;
		assumeNonNull: fpArg;
		assumeAligned: fpArg align: 8.

	"Frame base and VM-lifetime-immutable pinned Spur64 root oops (nilObj, trueObj, falseObj)."
	spBasePtr := builder
		             gepI8: fpArg
		             offset: (LLVMAOTFrameModel spBaseFpOffsetForNumArgs: numArgs numTemps: numTemps).
	vmNil := builder
		         loadInvariant: LLVMType i64
		         from: (builder gepI8: vmArg offset: targetLayout offNilObj)
		         align: 8
		         tbaa: module tbaaVmHotStateId.
	vmTrue := builder
		          loadInvariant: LLVMType i64
		          from: (builder gepI8: vmArg offset: targetLayout offTrueObj)
		          align: 8
		          tbaa: module tbaaVmHotStateId.
	vmFalse := builder
		           loadInvariant: LLVMType i64
		           from: (builder gepI8: vmArg offset: targetLayout offFalseObj)
		           align: 8
		           tbaa: module tbaaVmHotStateId.
	vmLimPtr := builder
		            load: LLVMType ptr
		            from: (builder gepI8: vmArg offset: targetLayout offStackLimitPtr)
		            name: 'vm_limp'
		            align: 8
		            tbaa: module tbaaVmHotStateId.

	builder store: methodArg to: methodSlot align: 8.
	rcvrPtr := builder gepI8: fpArg offset: LLVMAOTFrameModel foxIFReceiver.
	rcvr0 := builder load: LLVMType i64 from: rcvrPtr align: 8 tbaa: module tbaaStackFrameId.
	builder store: rcvr0 to: rcvrSlot align: 8.

	isOsr := builder icmp: #ne lhs: osrTag rhs: (LLVMValue i32: 0).
	builder condBrUnlikely: isOsr trueBlock: osrBlock falseBlock: normalBlock.

	"Normal method entry: load args from StackPage, nil-init local temps, then dispatch via spec guard chain."
	builder positionAtEnd: normalBlock.
	0 to: numArgs - 1 do: [ :i |
		| aPtr aVal |
		aPtr := builder
			        gepI8: fpArg
			        offset: (LLVMAOTFrameModel tempFpOffset: i numArgs: numArgs).
		aVal := builder load: LLVMType i64 from: aPtr align: 8 tbaa: module tbaaStackFrameId.
		builder store: aVal to: (tempSlots at: i + 1) align: 8 ].
	numArgs to: numTemps - 1 do: [ :i |
		builder store: vmNil to: (tempSlots at: i + 1) align: 8 ].
	fastLoopEntry := (self forceBailSupport == true or: [ self forceBailAtPC notNil ])
		                 ifTrue: [ nil ]
		                 ifFalse: [
			                 fastLoopEmitter tryEmitEntryFastLoopFallbackTo: (genericBlocks at: 0) ].
	builder positionAtEnd: normalBlock.
	specializationPass
		emitEntryGuardChainVariantStarts: (variantMaps collect: [ :m | m at: 0 ])
		genericStart: (fastLoopEntry ifNil: [ genericBlocks at: 0 ]).

	"OSR entry: startPc = osrTag - 1; load all temps & switch to matching loop-header PC."
	builder positionAtEnd: osrBlock.
	startPc := builder sub: osrTag and: (LLVMValue i32: 1).
	osrPCs := decoder osrPCs.
	osrMissBlock := function appendBlock: 'osr_miss'.
	osrPCs isEmpty
		ifTrue: [ builder br: osrMissBlock ]
		ifFalse: [
			0 to: numTemps - 1 do: [ :i |
				| tPtr tVal |
				tPtr := builder
					        gepI8: fpArg
					        offset: (LLVMAOTFrameModel tempFpOffset: i numArgs: numArgs).
				tVal := builder load: LLVMType i64 from: tPtr align: 8 tbaa: module tbaaStackFrameId.
				builder store: tVal to: (tempSlots at: i + 1) align: 8 ].
			switchCases := osrPCs collect: [ :opc |
				               opc -> (function appendBlock: 'osr_pc_' , opc asString) ].
			builder switch: startPc default: osrMissBlock cases: switchCases.
			switchCases do: [ :pair |
				| opc osrTargetBlock od |
				opc := pair key.
				osrTargetBlock := pair value.
				od := decoder depthAtPc: opc.
				builder positionAtEnd: osrTargetBlock.
				0 to: od - 1 do: [ :s |
					| sPtr sVal |
					sPtr := builder
						        gepI8: spBasePtr
						        offset: (LLVMAOTFrameModel stackSlotOffsetFromSpBase: s).
					sVal := builder load: LLVMType i64 from: sPtr align: 8 tbaa: module tbaaStackFrameId.
					builder store: sVal to: (stackSlots at: s + 1) align: 8 ].
				specializationPass
					emitOSRGuardChainForPc: opc
					depth: od
					variantTargets: (variantMaps collect: [ :m | m at: opc ])
					genericTarget: (genericBlocks at: opc) ] ].

	"OSR miss: write st->out_{ip,sp,fp,method} and return bailout sentinel (7)."
	builder positionAtEnd: osrMissBlock.
	self emitOSRMissUsingStartPc: startPc.
	^ variantMaps
]

{ #category : 'private' }
LLVMAOTSliceLowering >> emitMethodBodyInstructions [

	| pref |
	pref := specializationPass labelPrefixForIndex: specializationPass activeSpecIndex.
	decoder reachableInstructions do: [ :ins |
		| curPc inDepth entryBlk vecPlan scalarBlk |
		curPc := ins pc.
		inDepth := decoder depthAtPc: curPc.
		entryBlk := pcEntryBlocks at: curPc.
		vecPlan := specializationPass vectorPlanForHeaderPc: curPc.
		scalarBlk := vecPlan ifNotNil: [
			             specializationPass activeScalarBlocksByHdr at: curPc ].

		builder positionAtEnd: entryBlk.
		forceBailAtPC = curPc
			ifTrue: [
				| bailBlk |
				bailBlk := self bailBlockForPc: curPc depth: inDepth.
				builder br: bailBlk.
				scalarBlk ifNotNil: [
					builder positionAtEnd: scalarBlk.
					builder br: bailBlk ] ]
			ifFalse: [
				self forceBailSupport ifTrue: [
					| fbVal fbNz bodyBlk |
					fbVal := builder loadVolatile: LLVMType i32 from: forceBailGlobal align: 4.
					fbNz := builder icmp: #ne lhs: fbVal rhs: (LLVMValue i32: 0).
					bodyBlk := function appendBlock: pref , 'pc_' , curPc asString , '_body'.
					builder
						condBrUnlikely: fbNz
						trueBlock: (self bailBlockForPc: curPc depth: inDepth)
						falseBlock: bodyBlk.
					builder positionAtEnd: bodyBlk ].
				vecPlan ifNotNil: [
					specializationPass
						emitStripMinedVectorLoopForPlan: vecPlan
						scalarHeaderBlock: scalarBlk.
					builder positionAtEnd: scalarBlk ].
				self lowerInstruction: ins inDepth: inDepth ] ]
]

{ #category : 'private' }
LLVMAOTSliceLowering >> emitOSRMissUsingStartPc: startPcVal [

	| tbaaVm mp bo bo64 osrIp |
	tbaaVm := module tbaaVmHotStateId.
	mp := builder intToPtr: methodArg type: LLVMType ptr.
	bo := builder add: startPcVal and: (LLVMValue i32: bcStart).
	bo64 := builder zext: bo to: LLVMType i64.
	osrIp := builder gepI8: mp offset: bo64.
	builder
		store: osrIp
		to: (builder gepI8: vmArg offset: targetLayout offOutIp)
		align: 8
		tbaa: tbaaVm.
	builder
		store: spArg
		to: (builder gepI8: vmArg offset: targetLayout offOutSp)
		align: 8
		tbaa: tbaaVm.
	builder
		store: fpArg
		to: (builder gepI8: vmArg offset: targetLayout offOutFp)
		align: 8
		tbaa: tbaaVm.
	builder
		store: methodArg
		to: (builder gepI8: vmArg offset: targetLayout offOutMethod)
		align: 8
		tbaa: tbaaVm.
	builder
		store: (LLVMValue i64: 0)
		to: (builder gepI8: vmArg offset: targetLayout offOutTos)
		align: 8
		tbaa: tbaaVm.
	builder ret: (LLVMValue i64: targetLayout aotBailoutSentinel)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> emitVariantBodies: variantMaps [

	pcEntryBlocks := specializationPass genericPcEntryBlocks.
	specializationPass activateVariantIndex: 0 pcEntryBlocks: pcEntryBlocks.
	self emitMethodBodyInstructions.

	variantMaps withIndexDo: [ :vMap :specIdx |
		pcEntryBlocks := vMap.
		specializationPass activateVariantIndex: specIdx pcEntryBlocks: vMap.
		self emitMethodBodyInstructions ]
]

{ #category : 'private' }
LLVMAOTSliceLowering >> isBranchlessActive [
	"Delegate to `specializationPass` as the single cached source of truth for the active variant."

	^ specializationPass notNil and: [ specializationPass isBranchlessEnabled ]
]

{ #category : 'private' }
LLVMAOTSliceLowering >> isLoopExitJumpInstruction: jmpIns [
	"Answer true when forward conditional jump `jmpIns` exits a natural loop (jumps past a backward jump spanning `jmpIns`)."

	^ decoder reachableInstructions anySatisfy: [ :bIns |
		  bIns isBackwardJump
			  and: [ bIns jumpTarget <= jmpIns pc
			  and: [ bIns pc >= jmpIns nextPc
			  and: [ jmpIns jumpTarget > bIns pc ] ] ] ]
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerConditionalJump: ins inDepth: inDepth wantTrue: wantTrue [

	| cond matchVal otherVal isMatch isOther checkOtherBlock takenBlock fallBlock bailBlock targetPc useUnpredictable |
	cond := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
	matchVal := wantTrue
		            ifTrue: [ vmTrue ]
		            ifFalse: [ vmFalse ].
	otherVal := wantTrue
		            ifTrue: [ vmFalse ]
		            ifFalse: [ vmTrue ].
	targetPc := ins jumpTarget.
	fallBlock := pcEntryBlocks at: ins nextPc.
	bailBlock := self bailBlockForPc: ins pc depth: inDepth.
	checkOtherBlock := function appendBlock: 'cj_chk'.
	"Never attach !unpredictable to backward jumps, loop-header/OSR targets, or loop-exit conditional branches."
	useUnpredictable := self isBranchlessActive
		                    and: [ ins isBackwardJump not
		                    and: [ (decoder osrPCs includes: targetPc) not
		                    and: [ (self isLoopExitJumpInstruction: ins) not ] ] ].

	isMatch := builder icmp: #eq lhs: cond rhs: matchVal.
	ins isBackwardJump
		ifTrue: [
			takenBlock := function appendBlock: 'cj_back'.
			builder
				condBr: isMatch
				then: takenBlock
				else: checkOtherBlock.
			builder positionAtEnd: takenBlock.
			self emitBackEdgeTo: targetPc depth: inDepth - 1 ]
		ifFalse: [
			builder
				condBr: isMatch
				trueBlock: (pcEntryBlocks at: targetPc)
				falseBlock: checkOtherBlock
				unpredictable: useUnpredictable ].

	builder positionAtEnd: checkOtherBlock.
	isOther := builder icmp: #eq lhs: cond rhs: otherVal.
	builder condBrLikely: isOther trueBlock: fallBlock falseBlock: bailBlock
]

{ #category : 'private - sroa' }
LLVMAOTSliceLowering >> emitSroaEntryAllocas [

	sroaPointSlots := Dictionary new.
	sroaRectSlots := Dictionary new.
	escapeAnalyzer ifNotNil: [
		escapeAnalyzer pointSites asArray sorted do: [ :pc |
			| xSlot ySlot |
			xSlot := builder alloca: LLVMType i64 name: 'sroa.pt.' , pc asString , '.x' align: 8.
			ySlot := builder alloca: LLVMType i64 name: 'sroa.pt.' , pc asString , '.y' align: 8.
			sroaPointSlots at: pc put: { xSlot. ySlot } ].
		escapeAnalyzer rectSites asArray sorted do: [ :pc |
			| ox oy cx cy |
			ox := builder alloca: LLVMType i64 name: 'sroa.rc.' , pc asString , '.ox' align: 8.
			oy := builder alloca: LLVMType i64 name: 'sroa.rc.' , pc asString , '.oy' align: 8.
			cx := builder alloca: LLVMType i64 name: 'sroa.rc.' , pc asString , '.cx' align: 8.
			cy := builder alloca: LLVMType i64 name: 'sroa.rc.' , pc asString , '.cy' align: 8.
			sroaRectSlots at: pc put: { ox. oy. cx. cy } ] ].
	clusterCompiler ifNotNil: [ :cc | cc emitEntryVirtualAllocas ]
]

{ #category : 'private - sroa' }
LLVMAOTSliceLowering >> analyzeEscapes [

	^ LLVMAOTEscapeAnalyzer new
		  trustsLiterals: self staticBatchMode not;
		  analyzeMethod: method decoder: decoder numTemps: numTemps;
		  yourself
]

{ #category : 'private - sroa' }
LLVMAOTSliceLowering >> loadSroaPointCoordFromSource: srcArray isY: isYBool [

	| kind siteId |
	kind := srcArray first.
	siteId := srcArray second.
	kind == #point ifTrue: [
		| pair |
		pair := sroaPointSlots at: siteId.
		^ builder load: LLVMType i64 from: (isYBool ifTrue: [ pair second ] ifFalse: [ pair first ]) align: 8 ].
	kind == #rectOrigin ifTrue: [
		| quad |
		quad := sroaRectSlots at: siteId.
		^ builder load: LLVMType i64 from: (isYBool ifTrue: [ quad at: 2 ] ifFalse: [ quad at: 1 ]) align: 8 ].
	kind == #rectCorner ifTrue: [
		| quad |
		quad := sroaRectSlots at: siteId.
		^ builder load: LLVMType i64 from: (isYBool ifTrue: [ quad at: 4 ] ifFalse: [ quad at: 3 ]) align: 8 ].
	self error: 'Unexpected SROA Point source: ' , srcArray printString
]

{ #category : 'private - sroa' }
LLVMAOTSliceLowering >> tryLowerSroaLiteralSend: ins inDepth: inDepth nextBlock: rawNextBlk [

	| consumer kind |
	escapeAnalyzer ifNil: [ ^ false ].
	consumer := escapeAnalyzer consumerAtPc: ins pc.
	consumer ifNil: [ ^ false ].
	kind := consumer at: #kind.
	kind == #makeRect ifTrue: [
		| quad origSrc cornSrc ox oy cx cy |
		quad := sroaRectSlots at: (consumer at: #allocPc).
		origSrc := consumer at: #originSource.
		cornSrc := consumer at: #cornerSource.
		ox := self loadSroaPointCoordFromSource: origSrc isY: false.
		oy := self loadSroaPointCoordFromSource: origSrc isY: true.
		cx := self loadSroaPointCoordFromSource: cornSrc isY: false.
		cy := self loadSroaPointCoordFromSource: cornSrc isY: true.
		"corner: sorts the coordinates. All are SmallIntegers here, so the tagged values compare like the integers."
		{ { ox. cx. 1. 3 }. { oy. cy. 2. 4 } } do: [ :each |
			| ordered |
			ordered := builder icmp: #slt lhs: each first rhs: each second.
			builder
				store: (builder select: ordered then: each first else: each second)
				to: (quad at: each third)
				align: 8.
			builder
				store: (builder select: ordered then: each second else: each first)
				to: (quad at: each fourth)
				align: 8 ].
		builder store: vmNil to: (stackSlots at: inDepth - 1) align: 8.
		builder br: rawNextBlk.
		^ true ].
	kind == #rectAccessor ifTrue: [
		| sel quad val |
		sel := consumer at: #selector.
		quad := sroaRectSlots at: (consumer at: #source) second.
		(sel == #origin or: [ sel == #corner ]) ifTrue: [
			builder store: vmNil to: (stackSlots at: inDepth) align: 8.
			builder br: rawNextBlk.
			^ true ].
		val := sel == #left
			       ifTrue: [ builder load: LLVMType i64 from: (quad at: 1) align: 8 ]
			       ifFalse: [
				       sel == #top
					       ifTrue: [ builder load: LLVMType i64 from: (quad at: 2) align: 8 ]
					       ifFalse: [
						       sel == #right
							       ifTrue: [ builder load: LLVMType i64 from: (quad at: 3) align: 8 ]
							       ifFalse: [ builder load: LLVMType i64 from: (quad at: 4) align: 8 ] ] ].
		builder store: val to: (stackSlots at: inDepth) align: 8.
		builder br: rawNextBlk.
		^ true ].
	^ false
]

{ #category : 'private - sroa' }
LLVMAOTSliceLowering >> tryLowerSroaSpecialSend: ins inDepth: inDepth nextBlock: rawNextBlk [

	| op |
	op := ins opcode.
	escapeAnalyzer ifNotNil: [
		(op = 107 and: [ escapeAnalyzer isScalarizedPointSite: ins pc ]) ifTrue: [
			| failBlk x y pair |
			failBlk := self bailBlockForPc: ins pc depth: inDepth.
			escapeAnalyzer hasExplicitStackAllocPragma ifFalse: [
				| phdr phdrOk chkBlk |
				phdr := builder
					        load: LLVMType i64
					        from: (builder gepI8: vmArg offset: targetLayout offPointHeader)
					        align: 8
					        tbaa: module tbaaVmHotStateId.
				phdrOk := builder icmp: #ne lhs: phdr rhs: (LLVMValue i64: 0).
				chkBlk := function appendBlock: 'sroa_phdr_ok'.
				builder condBrLikely: phdrOk trueBlock: chkBlk falseBlock: failBlk.
				builder positionAtEnd: chkBlk ].
			x := builder load: LLVMType i64 from: (stackSlots at: inDepth - 1) align: 8.
			y := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
			collectionEmitter emitCheckPointCoord: x label: 'sroa_mpx' failBlock: failBlk.
			collectionEmitter emitCheckPointCoord: y label: 'sroa_mpy' failBlock: failBlk.
			pair := sroaPointSlots at: ins pc.
			builder store: x to: pair first align: 8.
			builder store: y to: pair second align: 8.
			builder store: vmNil to: (stackSlots at: inDepth - 1) align: 8.
			builder br: rawNextBlk.
			^ true ].
		(op = 126 or: [ op = 127 ]) ifTrue: [
			| consumer val |
			consumer := escapeAnalyzer consumerAtPc: ins pc.
			(consumer notNil and: [ (consumer at: #kind) == #pointCoord ]) ifTrue: [
				val := self
					       loadSroaPointCoordFromSource: (consumer at: #source)
					       isY: (consumer at: #isY).
				builder store: val to: (stackSlots at: inDepth) align: 8.
				builder br: rawNextBlk.
				^ true ] ] ].
	(clusterCompiler notNil and: [
		 clusterCompiler
			 tryLowerCallerSpecialPointOp: ins
			 inDepth: inDepth
			 nextBlock: rawNextBlk ]) ifTrue: [ ^ true ].
	^ false
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerDelegatedKnownOrLiteralSend: ins inDepth: inDepth nextBlock: rawNextBlk safepointNextBlock: safepointNextBlk [

	| na outDepth rcvrType argTypes ks specFastNextBlk |
	(self tryLowerSroaLiteralSend: ins inDepth: inDepth nextBlock: rawNextBlk) ifTrue: [ ^ self ].
	na := ins sendNumArgs.
	outDepth := inDepth - na.
	rcvrType := specializationPass stackTypeAtPc: ins pc slot: inDepth - na.
	argTypes := (1 to: na) collect: [ :k |
		            specializationPass stackTypeAtPc: ins pc slot: inDepth - na + k ].
	specFastNextBlk := (specializationPass activeSpecIndex = 0 or: [
		                    (specializationPass stackTypeAtPc: ins nextPc slot: outDepth) isNil ])
		                   ifTrue: [ rawNextBlk ]
		                   ifFalse: [ safepointNextBlk ].

	ks := (clusterCompiler notNil and: [ clusterCompiler hasCallerSendPlanAtPc: ins pc ])
		      ifTrue: [ nil ]
		      ifFalse: [ specializationPass knownSendForLiteralIndex: ins sendLiteralIndex ].
	(ks notNil and: [ ks third = na ]) ifTrue: [
		| slowBlk handled |
		slowBlk := function appendBlock: 'ks_slow'.
		handled := knownSendEmitter
			           tryLowerKnownSend: ins
			           inDepth: inDepth
			           kindId: ks second
			           rcvrType: rcvrType
			           argTypes: argTypes
			           nextBlock: rawNextBlk
			           fallbackBlock: slowBlk.
		handled
			ifTrue: [
				builder positionAtEnd: slowBlk.
				arithmeticEmitter
					lowerLiteralSend: ins
					inDepth: inDepth
					fastNextBlock: specFastNextBlk
					nextBlock: safepointNextBlk.
				^ self ]
			ifFalse: [ function blocks remove: slowBlk ] ].

	arithmeticEmitter
		lowerLiteralSend: ins
		inDepth: inDepth
		fastNextBlock: specFastNextBlk
		nextBlock: safepointNextBlk
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerDelegatedSpecialSend: ins inDepth: inDepth nextBlock: rawNextBlk safepointNextBlock: safepointNextBlk [

	| op na rcvrType argTypes nextTarget |
	(self tryLowerSroaSpecialSend: ins inDepth: inDepth nextBlock: rawNextBlk) ifTrue: [ ^ self ].
	op := ins opcode.
	na := LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1.
	rcvrType := specializationPass stackTypeAtPc: ins pc slot: inDepth - na.
	argTypes := (1 to: na) collect: [ :k |
		            specializationPass stackTypeAtPc: ins pc slot: inDepth - na + k ].

	(#( 107 112 113 114 126 127 ) includes: op) ifTrue: [
		| slowBlk handled |
		slowBlk := function appendBlock: 'col_slow'.
		handled := collectionEmitter
			           tryLowerCollectionOrPointSend: ins
			           inDepth: inDepth
			           nextBlock: rawNextBlk
			           rcvrType: rcvrType
			           argTypes: argTypes
			           fallbackBlock: slowBlk.
		handled
			ifTrue: [
				builder positionAtEnd: slowBlk.
				arithmeticEmitter
					lowerSpecialSend: ins
					inDepth: inDepth
					fastNextBlock: (specializationPass activeSpecIndex = 0
							 ifTrue: [ rawNextBlk ]
							 ifFalse: [ safepointNextBlk ])
					nextBlock: safepointNextBlk
					rcvrType: nil
					argTypes: nil.
				^ self ]
			ifFalse: [ function blocks remove: slowBlk ] ].

	nextTarget := (#( 118 119 120 ) includes: op)
		              ifTrue: [ rawNextBlk ]
		              ifFalse: [ safepointNextBlk ].
	arithmeticEmitter
		lowerSpecialSend: ins
		inDepth: inDepth
		fastNextBlock: rawNextBlk
		nextBlock: nextTarget
		rcvrType: rcvrType
		argTypes: argTypes
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerInstruction: ins inDepth: inDepth [

	| op rawNextBlk outDepth |
	currentInstruction := ins.
	op := ins opcode.
	rawNextBlk := pcEntryBlocks at: ins nextPc ifAbsent: [ nil ].

	"Pushes: ivars (0..15, 226), literal vars (16..31, 227), literals (32..63, 228), temps (64..75, 229)"
	(op between: 0 and: 15) ifTrue: [
		^ self lowerPushIvar: ins index: op inDepth: inDepth ].
	op = 226 ifTrue: [
		^ self lowerPushIvar: ins index: ins ivarIndex inDepth: inDepth ].
	(op between: 16 and: 31) ifTrue: [
		^ collectionEmitter lowerPushLitVar: ins index: op - 16 inDepth: inDepth nextBlock: rawNextBlk ].
	op = 227 ifTrue: [
		^ collectionEmitter lowerPushLitVar: ins index: ins literalIndex inDepth: inDepth nextBlock: rawNextBlk ].
	(op between: 32 and: 63) ifTrue: [
		^ self lowerPushLiteral: ins index: op - 32 inDepth: inDepth ].
	op = 228 ifTrue: [
		^ self lowerPushLiteral: ins index: ins literalIndex inDepth: inDepth ].
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (tempSlots at: ins tempIndex + 1) align: 8.
		builder store: val to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: rawNextBlk ].

	"Push receiver, booleans, nil, 0, 1, thisContext (82), dup (83), constants (232, 233)"
	op = 76 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: rcvrSlot align: 8.
		builder store: val to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: rawNextBlk ].
	op = 77 ifTrue: [ builder store: vmTrue to: (stackSlots at: inDepth + 1) align: 8. ^ builder br: rawNextBlk ].
	op = 78 ifTrue: [ builder store: vmFalse to: (stackSlots at: inDepth + 1) align: 8. ^ builder br: rawNextBlk ].
	op = 79 ifTrue: [ builder store: vmNil to: (stackSlots at: inDepth + 1) align: 8. ^ builder br: rawNextBlk ].
	op = 80 ifTrue: [ builder store: (LLVMValue i64: 1) to: (stackSlots at: inDepth + 1) align: 8. ^ builder br: rawNextBlk ].
	op = 81 ifTrue: [ builder store: (LLVMValue i64: 9) to: (stackSlots at: inDepth + 1) align: 8. ^ builder br: rawNextBlk ].
	op = 82 ifTrue: [ ^ collectionEmitter lowerPushActiveContext: ins inDepth: inDepth nextBlock: rawNextBlk ].
	op = 83 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
		builder store: val to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: rawNextBlk ].
	op = 232 ifTrue: [
		| smi |
		smi := (ins pushIntegerValue bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag.
		builder store: (LLVMValue i64: smi) to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: rawNextBlk ].
	op = 233 ifTrue: [
		| chOop |
		chOop := (ins charCode bitShift: 3) bitOr: LLVMAOTFrameModel spurCharTag.
		builder store: (LLVMValue i64: chOop) to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: rawNextBlk ].

	"Returns (88..92) & extNop (95)"
	op = 88 ifTrue: [ ^ self lowerReturn: ins value: (builder load: LLVMType i64 from: rcvrSlot align: 8) inDepth: inDepth ].
	op = 89 ifTrue: [ ^ self lowerReturn: ins value: vmTrue inDepth: inDepth ].
	op = 90 ifTrue: [ ^ self lowerReturn: ins value: vmFalse inDepth: inDepth ].
	op = 91 ifTrue: [ ^ self lowerReturn: ins value: vmNil inDepth: inDepth ].
	op = 92 ifTrue: [ ^ self lowerReturn: ins value: (builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8) inDepth: inDepth ].
	op = 95 ifTrue: [ ^ builder br: rawNextBlk ].

	"Special sends (96..127), literal sends (128..175, 234), super sends (235)"
	(op between: 96 and: 127) ifTrue: [
		outDepth := decoder depthAtPc: ins nextPc.
		^ self
			  lowerDelegatedSpecialSend: ins
			  inDepth: inDepth
			  nextBlock: rawNextBlk
			  safepointNextBlock: (specializationPass postSafepointNextBlockAtPc: ins nextPc depth: outDepth) ].
	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		outDepth := decoder depthAtPc: ins nextPc.
		^ self
			  lowerDelegatedKnownOrLiteralSend: ins
			  inDepth: inDepth
			  nextBlock: rawNextBlk
			  safepointNextBlock: (specializationPass postSafepointNextBlockAtPc: ins nextPc depth: outDepth) ].
	op = 235 ifTrue: [
		outDepth := decoder depthAtPc: ins nextPc.
		^ arithmeticEmitter
			  lowerSuperSend: ins
			  inDepth: inDepth
			  nextBlock: (specializationPass postSafepointNextBlockAtPc: ins nextPc depth: outDepth) ].

	"Jumps (176..199, 237..239)"
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
		^ self lowerUnconditionalJump: ins inDepth: inDepth ].
	((op between: 184 and: 191) or: [ op = 238 ]) ifTrue: [
		^ self lowerConditionalJump: ins inDepth: inDepth wantTrue: true ].
	((op between: 192 and: 199) or: [ op = 239 ]) ifTrue: [
		^ self lowerConditionalJump: ins inDepth: inDepth wantTrue: false ].

	"Store / pop ivars, temps, arrays, closures, remote temps"
	(op between: 200 and: 207) ifTrue: [
		^ collectionEmitter lowerStoreIvar: ins index: ins ivarIndex pop: true checkContext: false inDepth: inDepth nextBlock: rawNextBlk ].
	op = 240 ifTrue: [
		^ collectionEmitter lowerStoreIvar: ins index: ins ivarIndex pop: true checkContext: true inDepth: inDepth nextBlock: rawNextBlk ].
	op = 243 ifTrue: [
		^ collectionEmitter lowerStoreIvar: ins index: ins ivarIndex pop: false checkContext: true inDepth: inDepth nextBlock: rawNextBlk ].
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
		builder store: val to: (tempSlots at: ins tempIndex + 1) align: 8.
		^ builder br: rawNextBlk ].
	op = 216 ifTrue: [ ^ builder br: rawNextBlk ].
	op = 231 ifTrue: [ ^ collectionEmitter lowerPushNewArray: ins inDepth: inDepth nextBlock: rawNextBlk ].
	op = 249 ifTrue: [ ^ collectionEmitter lowerPushFullClosure: ins inDepth: inDepth nextBlock: rawNextBlk ].
	(op between: 251 and: 253) ifTrue: [ ^ collectionEmitter lowerRemoteTemp: ins inDepth: inDepth nextBlock: rawNextBlk ].

	LLVMOrcUnsupportedMethod
		signalFor: method
		reason: 'Unsupported SistaV1 opcode ' , op asString , ' at pc ' , ins pc asString
]

{ #category : 'lowering' }
LLVMAOTSliceLowering >> lowerMethod: aCompiledMethod [

	^ self lowerMethod: aCompiledMethod allowLiteralHashRetry: true
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerMethod: aCompiledMethod allowLiteralHashRetry: allowRetryBoolean [

	| preLitHash fnName flags variantMaps artifact |
	preLitHash := (foldImmediateLiterals == true and: [
		               aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ] ])
		              ifTrue: [ LLVMAOTRuntimeABI literalHashForMethod: aCompiledMethod ]
		              ifFalse: [ nil ].
	method := aCompiledMethod.
	usedSpeculation := false.
	usedLiteralKeying := false.
	inlinedCalleeSnapshots := nil.
	forceBailGlobal := nil.
	self validateMethod.

	fnName := functionNameOverride ifNil: [
		          LLVMAOTRuntimeABI
			          sanitizeFunctionNameFor: method
			          hashHex: fnv1a64Hex ].
	module := LLVMModule named: fnName.
	targetLayout targetDataLayout ifNotNil: [ :dl | module targetDataLayout: dl ].
	targetLayout targetTriple
		ifNotNil: [ :tr | module targetTriple: tr ]
		ifNil: [
			targetLayout isWasm ifTrue: [
				module targetTriple: 'wasm64-unknown-emscripten' ] ].
	module preserveMostColdHelpers:
		(targetLayout preserveMostColdHelpers == true and: [ targetLayout isWasm not ]).

	self forceBailSupport ifTrue: [
		forceBailGlobal := LLVMAOTRuntimeABI declareForceBailGlobalOn: module ].

	function := module
		            defineFunction: fnName
		            returnType: LLVMType i64
		            paramTypes: {
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType i64.
				            LLVMType i32 }
		            paramNames: #( 'vm' 'sp' 'fp' 'method' 'dpc' )
		            attributes: (targetLayout isWasm
				             ifTrue: [ '' ]
				             ifFalse: [ 'nounwind' ]).
	LLVMAOTRuntimeABI applyAotEntryParameterAttributesTo: function layout: targetLayout.

	vmArg := function argumentAt: 1.
	spArg := function argumentAt: 2.
	fpArg := function argumentAt: 3.
	methodArg := function argumentAt: 4.
	dpcArg := function argumentAt: 5.

	builder := LLVMIRBuilder new.
	builder address32: targetLayout address32.
	builder emitNoundefOnTbaaLoads: true.
	builder emitInvariantGroupOnSpurHeaders:
		(targetLayout isWasm not and: [ builder address32 not ]).
	bailBlocksByPc := Dictionary new.
	rawBailBlocksByPc := Dictionary new.
	pcEntryBlocks := Dictionary new.

	arithmeticEmitter := LLVMAOTArithmeticAndSendEmitter on: self.
	knownSendEmitter := LLVMAOTKnownSendEmitter on: self.
	collectionEmitter := LLVMAOTCollectionAndClosureEmitter on: self.
	speculativeInliner := LLVMAOTSpeculativeInliner on: self.
	specializationPass := LLVMAOTSpecializationAndVectorPass on: self.
	specializationPass prepareFromLowering.
	escapeAnalyzer := self analyzeEscapes.
	(self staticBatchMode not and: [ method isCompiledMethod and: [
		 specializationPass relaxesArithmetic or: [ escapeAnalyzer dependsOnLiterals ] ] ]) ifTrue: [
		"Pragmas and literals are in neither the header nor the bytecodes. The literal hash includes selector and class, so a twin does not get this code. Hash first, then read the literals."
		usedLiteralKeying := true.
		preLitHash ifNil: [
			preLitHash := LLVMAOTRuntimeABI literalHashForMethod: method.
			escapeAnalyzer := self analyzeEscapes ] ].
	clusterCompiler := (LLVMAOTClusterCompiler on: self)
		                   picResolverBlock: picResolverBlock;
		                   yourself.
	clusterCompiler prepareFromLowering.
	fastLoopEmitter := LLVMAOTFastLoopEmitter on: self.

	"Emit entry/normal/OSR prolog FIRST so 'entry:' is always the function's entry block."
	variantMaps := self emitEntryAndOSRProlog.
	self emitVariantBodies: variantMaps.

	(usedLiteralKeying == true and: [ method isCompiledMethod ]) ifTrue: [
		(LLVMAOTRuntimeABI literalHashForMethod: method) = preLitHash ifFalse: [
			allowRetryBoolean ifTrue: [
				^ self lowerMethod: aCompiledMethod allowLiteralHashRetry: false ].
			LLVMOrcError
				signalPrimitive: 'lowerMethod:'
				errorCode: #'stale literal hash'
				pluginMessage:
					'Method literal hash changed concurrently during lowering (stale folded immediate literal)' ] ].

	self areRecordedInlinedCalleesCurrent ifFalse: [
		allowRetryBoolean ifTrue: [
			^ self lowerMethod: aCompiledMethod allowLiteralHashRetry: false ].
		LLVMOrcError
			signalPrimitive: 'lowerMethod:'
			errorCode: #'stale inlined callee'
			pluginMessage:
				'Inlined callee method mutated concurrently during lowering (stale inlined callee)' ].

	module
		addAotEntryNamed: fnName
		headerOopHex: headerOopHex
		fnv1a64Hex: fnv1a64Hex
		bcLen: bytecodes size.
	(usedSpeculation == true and: [ speculativeEpoch notNil and: [ speculativeEpoch > 0 ] ]) ifTrue: [
		module addAotSpeculativeEpoch: speculativeEpoch ].

	flags := self computeEntryFlags.
	artifact := LLVMAOTCompiledArtifact new
		            method: method;
		            module: module;
		            irString: module printIR;
		            functionName: fnName;
		            headerOop: headerOop;
		            headerOopHex: headerOopHex;
		            fnv1a64: fnv1a64;
		            fnv1a64Hex: fnv1a64Hex;
		            bytecodeSize: bytecodes size;
		            flags: flags;
		            osrPCs: decoder osrPCs;
		            reachablePCs: decoder reachablePCs asArray;
		            usedSpeculation: self usedSpeculation;
		            speculativeEpoch: (self usedSpeculation
				             ifTrue: [ speculativeEpoch ]
				             ifFalse: [ nil ]);
		            usedLiteralKeying: self usedLiteralKeying;
		            expectedLiteralHash: (self usedLiteralKeying
				             ifTrue: [ preLitHash ]
				             ifFalse: [ nil ]);
		            inlinedCalleeSnapshots: (inlinedCalleeSnapshots ifNotNil: [ :snaps |
				             snaps isEmpty
					             ifTrue: [ nil ]
					             ifFalse: [ snaps asArray ] ]);
		            yourself.
	^ artifact
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerPushIvar: ins index: ivarIdx inDepth: inDepth [

	| rcvr tag isPtr hdrBlock loadBlock bailBlock rPtr hdr32 ci notFwd notCtx ok ivarPtr val |
	rcvr := builder load: LLVMType i64 from: rcvrSlot align: 8.
	bailBlock := self bailBlockForPc: ins pc depth: inDepth.
	hdrBlock := function appendBlock: 'iv_hdr'.
	loadBlock := function appendBlock: 'iv_ld'.

	tag := builder and: rcvr and: (LLVMValue i64: 7).
	isPtr := builder icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	builder condBrLikely: isPtr trueBlock: hdrBlock falseBlock: bailBlock.

	builder positionAtEnd: hdrBlock.
	rPtr := builder intToPtr: rcvr type: LLVMType ptr.
	builder assumeSpurObjectPtr: rPtr.
	hdr32 := builder load: LLVMType i32 from: rPtr align: 8 tbaa: module tbaaSpurHeaderId.
	ci := builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	notFwd := builder
		          icmp: #ne
		          lhs: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	notCtx := builder icmp: #ne lhs: ci rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassContextIndex).
	ok := builder and: notFwd and: notCtx.
	builder condBrLikely: ok trueBlock: loadBlock falseBlock: bailBlock.

	builder positionAtEnd: loadBlock.
	ivarPtr := builder gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ivarIdx).
	val := builder load: LLVMType i64 from: ivarPtr align: 8 tbaa: module tbaaSpurPayloadId.
	builder store: val to: (stackSlots at: inDepth + 1) align: 8.
	builder br: (pcEntryBlocks at: ins nextPc)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> canFoldImmediateLiterals [

	^ self foldImmediateLiterals
		  and: [ self staticBatchMode not
		  and: [ method notNil
		  and: [ method isCompiledMethod
		  and: [ self forceBailSupport ~= true
		  and: [ forceBailAtPC isNil
		  and: [ targetLayout isNil or: [ targetLayout isWasm not ] ] ] ] ] ] ]
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerPushLiteral: ins index: litIdx inDepth: inDepth [

	| curMethod mPtr litPtr val |
	(self canFoldImmediateLiterals and: [
		 litIdx >= 0 and: [ litIdx < method numLiterals ] ]) ifTrue: [
		| immOop |
		immOop := LLVMAOTRuntimeABI immediateOopFor: (method literalAt: litIdx + 1).
		immOop ifNotNil: [
			| signedImm |
			signedImm := immOop >= 16r8000000000000000
				             ifTrue: [ immOop - 16r10000000000000000 ]
				             ifFalse: [ immOop ].
			usedLiteralKeying := true.
			builder store: (LLVMValue i64: signedImm) to: (stackSlots at: inDepth + 1) align: 8.
			^ builder br: (pcEntryBlocks at: ins nextPc) ] ].
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	mPtr := builder intToPtr: curMethod type: LLVMType ptr.
	builder assumeSpurObjectPtr: mPtr.
	litPtr := builder gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: litIdx).
	val := builder load: LLVMType i64 from: litPtr align: 8 tbaa: module tbaaSpurMethodLiteralId.
	builder store: val to: (stackSlots at: inDepth + 1) align: 8.
	builder br: (pcEntryBlocks at: ins nextPc)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerReturn: ins value: retVal inDepth: inDepth [
	"Always guard married frames (*(i8*)(fp - 22) != 0) and base frames (*(ptr*)fp == null)."

	| tbaaSf hcPtr hcByte isUnmarried callerFp notBase isFast fastBlock slowBlock retSp curMethod mPtr retIp |
	LLVMAOTRuntimeABI declareReturnOn: module.
	tbaaSf := module tbaaStackFrameId.
	hcPtr := builder gepI8: fpArg offset: LLVMAOTFrameModel foxIFrameHasContextByteOffset.
	hcByte := builder
		          load: LLVMType i8
		          from: hcPtr
		          align: 1
		          tbaa: tbaaSf
		          range: (module
				           ensureRangeIdLow: 0
				           high: LLVMAOTFrameModel foxIFrameHasContextRangeHigh
				           bitWidth: 8).
	isUnmarried := builder icmp: #eq lhs: hcByte rhs: (LLVMValue i8: 0).
	callerFp := builder load: LLVMType ptr from: fpArg align: 8 tbaa: tbaaSf.
	notBase := builder icmp: #ne lhs: callerFp rhs: LLVMValue nullPtr.
	isFast := builder and: isUnmarried and: notBase.

	fastBlock := function appendBlock: 'ret_fast'.
	slowBlock := function appendBlock: 'ret_slow'.
	builder condBrLikely: isFast trueBlock: fastBlock falseBlock: slowBlock.

	builder positionAtEnd: fastBlock.
	builder ret: retVal.

	builder positionAtEnd: slowBlock.
	self emitSpillTemps.
	retSp := self emitSpillStackDepth: inDepth.
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	mPtr := builder intToPtr: curMethod type: LLVMType ptr.
	retIp := builder gepI8: mPtr offset: bcStart + ins pc.
	builder
		call: 'llvmir_rt_return'
		returnType: LLVMType void
		args: {
				vmArg.
				retIp.
				retSp.
				fpArg.
				curMethod.
				retVal.
				(LLVMValue i32: 0) }.
	builder ret: (LLVMValue i64: targetLayout aotBailoutSentinel)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerUnconditionalJump: ins inDepth: inDepth [

	ins isBackwardJump ifTrue: [
		^ self emitBackEdgeTo: ins jumpTarget depth: inDepth ].
	builder br: (pcEntryBlocks at: ins jumpTarget)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> validateMethod [

	| supported extAOps extBOps |
	(method isKindOf: LLVMAOTMethodSpec)
		ifTrue: [
			headerOop := method headerOop.
			headerOopHex := LLVMAOTRuntimeABI hex64: headerOop.
			((headerOop bitShift: -63) ~= 1 or: [ (headerOop bitAnd: 7) ~= 1 ]) ifTrue: [
				LLVMOrcUnsupportedMethod signalFor: method reason: 'Method does not use the SistaV1 bytecode set' ].
			(headerOop bitAnd: 16r80000) ~= 0 ifTrue: [
				LLVMOrcUnsupportedMethod signalFor: method reason: 'Method has primitive (pure Smalltalk only)' ].
			bcStart := method bcStart.
			bytecodes := method bytecodes.
			(bytecodes isEmpty or: [ bytecodes size > 1024 ]) ifTrue: [
				LLVMOrcUnsupportedMethod signalFor: method reason: 'Bytecode length outside 1..1024' ].
			fnv1a64 := method fnv1a64.
			fnv1a64Hex := LLVMAOTRuntimeABI hex64: fnv1a64.
			numArgs := method numArgs.
			numTemps := method numTemps ]
		ifFalse: [
			| start end |
			method isCompiledMethod ifFalse: [
				LLVMOrcUnsupportedMethod signalFor: method reason: 'Target is not a CompiledMethod' ].
			(method respondsTo: #isCompiledBlock) ifTrue: [
				method isCompiledBlock ifTrue: [
					LLVMOrcUnsupportedMethod signalFor: method reason: 'CompiledBlock is not supported standalone' ] ].

			headerOop := LLVMAOTFrameModel headerOopForMethod: method.
			headerOopHex := LLVMAOTRuntimeABI hex64: headerOop.

			(method primitive ~= 0 or: [ (headerOop bitAnd: 16r80000) ~= 0 ]) ifTrue: [
				LLVMOrcUnsupportedMethod
					signalFor: method
					reason: 'Method has primitive ' , method primitive asString , ' (pure Smalltalk only)' ].
			(method basicSize - method endPC) ~= 5 ifTrue: [
				LLVMOrcUnsupportedMethod
					signalFor: method
					reason: 'Unexpected method trailer size ' , (method basicSize - method endPC) asString ].

			bcStart := LLVMAOTFrameModel bcStartForHeaderOop: headerOop.
			bcStart ~= (method initialPC + 7) ifTrue: [
				LLVMOrcUnsupportedMethod signalFor: method reason: 'Method header bcStart mismatch' ].

			start := method initialPC.
			end := method endPC.
			(end < start or: [ end - start + 1 > 1024 ]) ifTrue: [
				LLVMOrcUnsupportedMethod signalFor: method reason: 'Bytecode length outside 1..1024' ].
			bytecodes := ByteArray new: end - start + 1.
			start to: end do: [ :i | bytecodes at: i - start + 1 put: (method at: i) ].

			fnv1a64 := LLVMAOTRuntimeABI fnv1a64ForHeaderOop: headerOop bytecodes: bytecodes.
			fnv1a64Hex := LLVMAOTRuntimeABI hex64: fnv1a64.
			numArgs := method numArgs.
			numTemps := method numTemps ].

	decoder := LLVMSistaDecoder decodeBytecodes: bytecodes.
	supported := self class supportedSliceOpcodes.
	extAOps := self class supportedExtAOpcodes.
	extBOps := self class supportedExtBOpcodes.

	decoder reachableInstructions do: [ :ins |
		| op |
		op := ins opcode.
		(supported includes: op) ifFalse: [
			LLVMOrcUnsupportedMethod
				signalFor: method
				reason: 'Opcode ' , op asString , ' at pc ' , ins pc asString , ' is outside the AOT lowering slice' ].
		(ins hasExtA and: [ (extAOps includes: op) not ]) ifTrue: [
			LLVMOrcUnsupportedMethod
				signalFor: method
				reason: 'Unsupported extA on opcode ' , op asString , ' at pc ' , ins pc asString ].
		(ins hasExtB and: [ (extBOps includes: op) not ]) ifTrue: [
			LLVMOrcUnsupportedMethod
				signalFor: method
				reason: 'Unsupported extB on opcode ' , op asString , ' at pc ' , ins pc asString ] ]
]

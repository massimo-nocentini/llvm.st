"
I verify `LLVMAOTFastLoopEmitter`, fast-loop entry wiring and Hybrid pin=auto bit-3 flags in `LLVMAOTSliceLowering`, `LLVMOrcPlugin` whitelist compliance (zero non-exported helpers), and opt-in deferred/idle tier-up and batch promotion APIs on `LLVMOrcEngine`.

Pure-IR and queue tests run on stock Pharo 12..15 VMs; live ORC execution tests skip cleanly via `#skipUnlessPluginAvailable` when `LLVMOrcPlugin` is absent.
"
Class {
	#name : 'LLVMAOTFastLoopTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'installedUnits',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasIdleTierUp'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'constants' }
LLVMAOTFastLoopTest class >> allowedOrcExternalGlobals [

	^ #( 'llvmir_aot_ksel' 'llvmir_aot_chunks' 'llvmir_aot_force_bail' )
]

{ #category : 'constants' }
LLVMAOTFastLoopTest class >> allowedOrcExternalHelpers [

	^ #(
		'llvmir_rt_aot_events'
		'llvmir_rt_aot_send_miss'
		'llvmir_rt_return'
		'llvmir_rt_generic'
		'llvmir_rt_overflow'
		'llvmir_rt_arith_mixed'
		'llvmir_rt_float_box'
		'llvmir_rt_marry_this_context'
		'llvmir_rt_marry_for_closure'
		'llvmir_rt_context_ivar'
		'llvmir_rt_aot_prim'
		'llvmir_rt_exec_method'
		'llvmir_rt_aot_tierup_jit'
		'llvmir_aot_exec_e0'
		'llvmir_aot_try_adopt_word_ci'
		'llvmir_aot_is_bitxor_sel'
		'llvmir_aot_verify_ksel'
		'llvmir_aot_retired_stub'
		'memcpy' 'memmove' 'memset' 'fmod' 'sqrt' 'bzero' '__bzero'
	)
]

{ #category : 'helpers' }
LLVMAOTFastLoopTest >> assertIRUsesOnlyAllowedOrcExternals: anLLVMModule [
	"Verify every external declaration and global in anLLVMModule is in LLVMOrcPlugin's strict whitelist."

	| allowedFns allowedGlobs |
	allowedFns := self class allowedOrcExternalHelpers.
	allowedGlobs := self class allowedOrcExternalGlobals.

	anLLVMModule declarations do: [ :declLine |
		| atIdx sym rest |
		atIdx := declLine indexOf: $@.
		self assert: atIdx > 0.
		rest := declLine copyFrom: atIdx + 1 to: declLine size.
		sym := (rest copyUpTo: $() trimBoth.
		(sym beginsWith: 'llvm.') ifFalse: [
			self
				assert: (allowedFns includes: sym)
				description: 'Disallowed external function declaration for ORC: ' , declLine ] ].

	anLLVMModule globals do: [ :globLine |
		| atIdx sym rest |
		atIdx := globLine indexOf: $@.
		self assert: atIdx > 0.
		rest := globLine copyFrom: atIdx + 1 to: globLine size.
		sym := (rest copyUpTo: $=) trimBoth.
		self
			assert: (allowedGlobs includes: sym)
			description: 'Disallowed external global declaration for ORC: ' , globLine ]
]

{ #category : 'helpers' }
LLVMAOTFastLoopTest >> installMethod: aCompiledMethod [

	| installed |
	installed := engine compileAndInstall: aCompiledMethod.
	installedUnits add: installed unit.
	^ installed
]

{ #category : 'helpers' }
LLVMAOTFastLoopTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMAOTFastLoopTest >> defaultTimeLimit [

	^ 120 seconds
]

{ #category : 'running' }
LLVMAOTFastLoopTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	installedUnits := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasIdleTierUp := engine isAutoCompileOnIdleEnabled
]

{ #category : 'helpers' }
LLVMAOTFastLoopTest >> skipUnlessPluginAvailable [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ]
]

{ #category : 'running' }
LLVMAOTFastLoopTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	[ engine clearPendingTierUpQueue ] on: Error do: [ :ignore | ].
	[ wasAutoCompile ifNotNil: [ engine autoCompilePragmas: wasAutoCompile ] ]
		on: Error
		do: [ :ignore | ].
	[ wasAutoTierUp ifNotNil: [ engine autoTierUp: wasAutoTierUp ] ]
		on: Error
		do: [ :ignore | ].
	LLVMOrcEngine isAvailable ifTrue: [
		installedUnits ifNotNil: [
			installedUnits reverseDo: [ :u |
				u isValid ifTrue: [
					[ u retire ] on: Error do: [ :ignore | ] ] ] ].
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		wasEnabled ifNotNil: [
			[ engine enable: wasEnabled ] on: Error do: [ :ignore | ] ] ].
	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	wasIdleTierUp := nil.
	wasAutoTierUp := nil.
	wasAutoCompile := nil.
	wasEnabled := nil.
	installedUnits := nil.
	temporaryClasses := nil.
	super tearDown
]

{ #category : 'tests - IR' }
LLVMAOTFastLoopTest >> testArrayedCollectionAndNonMatchingMethodRejection [

	| cls synthDoCm synthDoLow synthDoArt customInjCm customInjLow customInjArt fbLow fbArt |
	cls := self newTempClassNamed: #LLVMAOTFastLoopRejectFixture slots: #(  ).

	"Exact SequenceableCollection>>#do: source compiled on a class matches #sequenceableDo (independent of .sources presence)."
	cls compile: 'do: aBlock
	1 to: self size do: [ :index | aBlock value: (self at: index) ]'.
	synthDoCm := cls >> #do:.
	synthDoLow := LLVMAOTSliceLowering new.
	synthDoArt := synthDoLow lowerMethod: synthDoCm.
	self assert: synthDoLow fastLoopEmitter hasFastLoop.
	self assert: synthDoLow fastLoopEmitter matchedPattern equals: #sequenceableDo.
	self assert: (synthDoArt flags bitAnd: 8) equals: 8.
	self assertIRUsesOnlyAllowedOrcExternals: synthDoArt module.

	"Non-matching #inject:into: implementation is NOT matched by fast-loop specialization."
	cls compile: 'inject: init into: blk
	| acc |
	acc := init.
	1 to: self size do: [ :i | acc := blk value: acc value: (self at: i) ].
	^ acc'.
	customInjCm := cls >> #inject:into:.
	customInjLow := LLVMAOTSliceLowering new.
	customInjArt := customInjLow lowerMethod: customInjCm.
	self deny: customInjLow fastLoopEmitter hasFastLoop.
	self assert: (customInjArt flags bitAnd: 8) equals: 0.
	self deny: (customInjArt irString includesSubstring: 'fl_inj_chk').

	"forceBailAtPC: 0 / forceBailSupport: true bypasses entry fast loop so per-PC bailout remains exact."
	fbLow := LLVMAOTSliceLowering new
		         forceBailAtPC: 0;
		         yourself.
	fbArt := fbLow lowerMethod: (Collection >> #inject:into:).
	self deny: fbLow fastLoopEmitter hasFastLoop.
	self assert: (fbArt flags bitAnd: 8) equals: 0.
	self assert: (fbArt irString includesSubstring: 'br label %bail_pc_0')
]

{ #category : 'tests - IR' }
LLVMAOTFastLoopTest >> testInjectIntoFastLoopIRAndFlags [

	| lowering artifact ir noJitLowering noJitArt noJitIr |
	lowering := LLVMAOTSliceLowering new.
	artifact := lowering lowerMethod: (Collection >> #inject:into:).
	ir := artifact irString.

	self assert: lowering fastLoopEmitter hasFastLoop.
	self assert: lowering fastLoopEmitter matchedPattern equals: #injectInto.
	"Bit 1 (2) + Bit 2 (4) + Bit 3 (8 = Hybrid pin=auto) = 14 (no OSR targets in Collection>>#inject:into:)"
	self assert: artifact flags equals: 14.

	"Verify entry wiring, aotFastFlags (offset 280), inner CompiledBlock, and pure Array guards."
	self assert: (ir includesSubstring: 'br label %fl_inj_chk').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 280').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 288').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 440').
	self assert: (ir includesSubstring: '7022864876367012214').
	self assert: (ir includesSubstring: '979727724').
	self assert: (ir includesSubstring: ', 74').

	"Verify all 5 Pattern-1 binary SmallInteger leaf block encodings + overflow intrinsics."
	#( 1583366464 1583366209 1583432000 1583890752 1583890497 ) do: [ :w |
		self assert: (ir includesSubstring: w asString) ].
	self assert: (ir includesSubstring: '@llvm.sadd.with.overflow.i64').
	self assert: (ir includesSubstring: '@llvm.ssub.with.overflow.i64').
	self assert: (ir includesSubstring: '@llvm.smul.with.overflow.i64').

	"Verify 256-iteration heartbeat, reload, M1 pure-leaf scan/eval fallback, married/base return guard, and ORC whitelist safety."
	self assert: (ir includesSubstring: 'and i64 %phi').
	self assert: (ir includesSubstring: 'load volatile ptr').
	self assert: (ir includesSubstring: '@llvmir_rt_aot_events').
	self assert: (ir includesSubstring: '@llvmir_rt_return').
	self assert: (ir includesSubstring: 'fl_inj_leaf_hdr:').
	self assert: (ir includesSubstring: 'define internal i32 @llvmir_aot_scan_leaf(').
	self assert: (ir includesSubstring: 'define internal i64 @llvmir_aot_eval_leaf(').
	self assertIRUsesOnlyAllowedOrcExternals: artifact module.

	"Verify non-JIT target layout uses offAotArrayClassIdx = 320."
	noJitLowering := LLVMAOTSliceLowering new
		                 targetLayout: LLVMTargetLayout defaultNativeX86_64NoJIT;
		                 yourself.
	noJitArt := noJitLowering lowerMethod: (Collection >> #inject:into:).
	noJitIr := noJitArt irString.
	self assert: (noJitIr includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 320').
	self assertIRUsesOnlyAllowedOrcExternals: noJitArt module
]

{ #category : 'tests - IR' }
LLVMAOTFastLoopTest >> testSequenceableDoFastLoopIRAndFlags [

	| lowering artifact ir |
	lowering := LLVMAOTSliceLowering new.
	artifact := lowering lowerMethod: (SequenceableCollection >> #do:).
	ir := artifact irString.

	self assert: lowering fastLoopEmitter hasFastLoop.
	self assert: lowering fastLoopEmitter matchedPattern equals: #sequenceableDo.
	"Bit 0 (1 OSR) + Bit 1 (2) + Bit 2 (4) + Bit 3 (8 Hybrid pin=auto) = 15."
	self assert: artifact flags equals: 15.

	self assert: (ir includesSubstring: 'br label %fl_do_chk').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 280').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 288').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 440').
	"Verify immutability & PermSpace guards on remote tempVector, heartbeat, and mid-loop yield to %pc_6_entry."
	self assert: (ir includesSubstring: '8388608').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 120').
	self assert: (ir includesSubstring: 'fl_do_p2_hdr:').
	self assert: (ir includesSubstring: 'fl_do_pr_hdr:').
	self assert: (ir includesSubstring: 'fdp_tv_acc:').
	self assert: (ir includesSubstring: 'br label %pc_6_entry').
	self assert: (ir includesSubstring: '@llvmir_rt_aot_events').
	self assert: (ir includesSubstring: '@llvmir_rt_return').
	self deny: (ir includesSubstring: 'llvmir_aot_scan_leaf').
	self deny: (ir includesSubstring: 'llvmir_aot_eval_leaf').
	self assertIRUsesOnlyAllowedOrcExternals: artifact module
]

{ #category : 'tests - IR' }
LLVMAOTFastLoopTest >> testDictionaryAndNumberToDoFastLoopHeartbeatReloadIR [

	| adoLow adoArt adoIr adoBcStart kvdLow kvdArt kvdIr todoLow todoArt todoIr |
	adoLow := LLVMAOTSliceLowering new.
	adoArt := adoLow lowerMethod: (Dictionary >> #associationsDo:).
	adoIr := adoArt irString.
	adoBcStart := adoLow bcStart.
	self assert: adoLow fastLoopEmitter hasFastLoop.
	self assert: adoLow fastLoopEmitter matchedPattern equals: #dictionaryAssociationsDo.
	self assert: (adoIr includesSubstring: 'fl_ado_empty:').
	self assert: (adoIr includesSubstring: 'fado_empty_ret_slow:').
	self assert: (adoIr includesSubstring: 'i64 ' , (adoBcStart + 4) asString).
	self assert: (adoIr includesSubstring: 'i64 ' , (adoBcStart + 14) asString).
	self assert: (adoIr includesSubstring: 'fa_rev_dict:').
	self assert: (adoIr includesSubstring: 'fa_rev_hash:').
	self assert: (adoIr includesSubstring: ', 4194303').
	self assertIRUsesOnlyAllowedOrcExternals: adoArt module.

	kvdLow := LLVMAOTSliceLowering new.
	kvdArt := kvdLow lowerMethod: (Dictionary >> #keysAndValuesDo:).
	kvdIr := kvdArt irString.
	self assert: kvdLow fastLoopEmitter hasFastLoop.
	self assert: kvdLow fastLoopEmitter matchedPattern equals: #dictionaryKeysAndValuesDo.
	self assert: (kvdIr includesSubstring: 'fkp_rev_dict:').
	self assert: (kvdIr includesSubstring: 'fkp_rev_hash:').
	self assert: (kvdIr includesSubstring: 'fkp_tvr_acc:').
	self assert: (kvdIr includesSubstring: 'fk_rev_dict:').
	self assert: (kvdIr includesSubstring: 'fk_rev_hash:').
	self assertIRUsesOnlyAllowedOrcExternals: kvdArt module.

	todoLow := LLVMAOTSliceLowering new.
	todoArt := todoLow lowerMethod: (Number >> #to:do:).
	todoIr := todoArt irString.
	self assert: todoLow fastLoopEmitter hasFastLoop.
	self assert: todoLow fastLoopEmitter matchedPattern equals: #numberToDo.
	self assert: (todoIr includesSubstring: 'ftp_tvr_acc:').
	self assertIRUsesOnlyAllowedOrcExternals: todoArt module
]

{ #category : 'tests' }
LLVMAOTFastLoopTest >> testEveryLoopPollsForEventsEach256Turns [
	"A gate enters its _hb block when the low 8 bits of the index are 0 (bits 3 to 10 of a tagged one), and that block compares the stack pointer with the limit."

	| strides gates |
	strides := 0.
	gates := 0.
	{
		(Collection >> #inject:into:).
		(SequenceableCollection >> #do:).
		(Dictionary >> #associationsDo:).
		(Dictionary >> #keysAndValuesDo:).
		(Number >> #to:do:) } do: [ :method |
		| lines |
		lines := (LLVMAOTSliceLowering new lowerMethod: method) irString lines.
		lines withIndexDo: [ :line :i |
			((line includesSubstring: ' = and i64 %phi.') and: [
				 (line endsWith: ', 255') or: [ line endsWith: ', 2040' ] ]) ifTrue: [
				strides := strides + 1 ].
			(line endsWith: '_hb:') ifTrue: [
				gates := gates + 1.
				self assert: (lines anySatisfy: [ :each |
						 (each beginsWith: '  br i1 ') and: [
							 each includesSubstring: ', label %' , line allButLast , ', label ' ] ]).
				self assert: ((lines at: i + 1) includesSubstring: '= load volatile ptr, ptr %vm_limp').
				self assert: ((lines at: i + 2) includesSubstring: '= icmp ult ptr ').
				self assert: ((lines at: i + 3) beginsWith: '  br i1 ') ] ] ].
	self assert: gates equals: 9.
	self assert: strides equals: 9
]

{ #category : 'tests' }
LLVMAOTFastLoopTest >> testPollsOfLoopsLeaveTheLoopWhenEventsWait [
	"A gate with an untagged index skips index 0 only, and its _hb block goes on with the body unless events wait. Then it goes to the block that handles them, or back to the start of the method."

	| gates |
	gates := 0.
	{
		(Collection >> #inject:into:).
		(SequenceableCollection >> #do:).
		(Dictionary >> #associationsDo:).
		(Dictionary >> #keysAndValuesDo:).
		(Number >> #to:do:) } do: [ :method |
		| lines targetsOf |
		lines := (LLVMAOTSliceLowering new lowerMethod: method) irString lines asArray.
		targetsOf := [ :branch | (branch substrings: ', ') select: [ :each | each beginsWith: '%' ] ].
		lines withIndexDo: [ :line :i |
			(line endsWith: '_hb:') ifTrue: [
				| gate gateAt body poll |
				gates := gates + 1.
				gateAt := lines findFirst: [ :each |
					          (each beginsWith: '  br i1 ') and: [
						          each includesSubstring: ', label %' , line allButLast , ', ' ] ].
				gate := targetsOf value: (lines at: gateAt).
				body := gate third.
				poll := targetsOf value: (lines at: i + 3).
				self assert: poll third equals: body.
				self assert: ((poll second endsWith: '_hb_call') or: [ poll second = '%pc_0_entry' ]).
				method selector = #to:do: ifFalse: [
					self assert: ((lines at: gateAt - 4) matchesRegex: '  %cmp\.\d+ = icmp ne i64 %phi\.\d+, 0').
					self assert: ((lines at: gateAt - 3) matchesRegex: '  %and\.\d+ = and i64 %phi\.\d+, 255').
					self assert: ((lines at: gateAt - 2) matchesRegex: '  %cmp\.\d+ = icmp eq i64 %and\.\d+, 0').
					self assert: ((lines at: gateAt - 1) matchesRegex: '  %and\.\d+ = and i1 %cmp\.\d+, %cmp\.\d+') ] ] ] ].
	self assert: gates equals: 9
]

{ #category : 'tests - tier-up' }
LLVMAOTFastLoopTest >> testOrcEngineOptInTierUpQueueAndPromotion [

	| freshEngine cls m1 m2 m3 m4 mPrim oldM1 idleCount summary1 summary2 pkgSummary hotSummary |
	"1. Default/fresh engine must have zero background processes and tier-up disabled."
	freshEngine := LLVMOrcEngine new.
	[
		self deny: freshEngine autoTierUp.
		self deny: freshEngine isAutoCompileOnIdleEnabled.
		self assert: freshEngine pendingTierUpCount equals: 0.
		self assert: (freshEngine instVarNamed: #tierUpProcess) isNil.
		"Fast short-circuit must not probe primitives when idle/empty."
		freshEngine onMethodChanged: nil.
		freshEngine onClassRemoved: nil.
		self assert: (freshEngine instVarNamed: #cachedAvailable) isNil ]
		ensure: [
			freshEngine disableAutoCompileOnIdle.
			freshEngine uninstallSystemHooks ].

	"2. Enqueue deduplication, invalid/primitive/modified/removed pruning, and bounded budget drain."
	engine clearPendingTierUpQueue.
	engine disableAutoCompilePragmas.
	engine enableAutoTierUp.

	cls := self newTempClassNamed: #LLVMAOTFastLoopTierUpFixture slots: #(  ).
	cls compile: 'fOne: x
	<llvmAot>
	^ x + 1'.
	cls compile: 'fTwo: x
	<llvmJit: #eager>
	^ x + 2'.
	cls compile: 'fThree: x ^ x * 3'.
	cls compile: 'fFour: x ^ x - 4'.
	cls compile: 'fPrim: x <primitive: 1> ^ x'.

	m1 := cls >> #fOne:.
	m2 := cls >> #fTwo:.
	m3 := cls >> #fThree:.
	m4 := cls >> #fFour:.
	mPrim := cls >> #fPrim:.

	"m1 and m2 were already auto-enqueued via MethodAdded when autoTierUp = true."
	self assert: engine pendingTierUpCount >= 2.
	self deny: (engine enqueueForTierUp: m1).
	self deny: (engine enqueueForTierUp: nil).
	self deny: (engine enqueueForTierUp: 42).
	self assert: (engine enqueueMethodsForTierUp: { m3. m4. m3 }) equals: 2.

	"Modify fOne: -> old m1 must be evicted from queue and replaced by new m1."
	oldM1 := m1.
	cls compile: 'fOne: x
	<llvmAot>
	^ x + 10'.
	m1 := cls >> #fOne:.
	self deny: (engine pendingTierUpMethods includes: oldM1).
	self assert: (engine pendingTierUpMethods includes: m1).

	"Remove fFour: -> evicted cleanly from queue."
	cls removeSelector: #fFour:.
	self deny: (engine pendingTierUpMethods includes: m4).

	"Bounded per-tick drain leaves remaining entries intact."
	summary1 := engine processPendingTierUps: 2.
	self assert: (summary1 includesKey: #compiled).
	self assert: (summary1 includesKey: #skipped).
	self assert: (summary1 includesKey: #failed).
	self assert: (summary1 at: #failed) equals: 0.
	self assert: (summary1 at: #remaining) equals: engine pendingTierUpCount.
	self assert: engine pendingTierUpCount >= 1.

	"3. promoteMethods:, promotePackageNamed:, promotePragmaMethods, promoteHotMethods:"
	summary2 := engine promoteMethods: { m1. m2. mPrim. oldM1. nil }.
	self assert: (summary2 at: #failed) equals: 0.
	self assert: ((summary2 at: #compiled) + (summary2 at: #skipped)) equals: 5.

	pkgSummary := engine promotePackageNamed: 'LLVM-Orc-Tests-Temp'.
	self assert: (pkgSummary at: #failed) equals: 0.
	self assert: ((pkgSummary at: #compiled) + (pkgSummary at: #skipped)) >= 3.

	hotSummary := engine promoteHotMethods: { (Collection >> #inject:into:). (SequenceableCollection >> #do:) }.
	self assert: (hotSummary at: #failed) equals: 0.
	self assert: ((hotSummary at: #compiled) + (hotSummary at: #skipped)) equals: 2.

	"4. Opt-in background idle worker starts cleanly, drains queue, and stops cleanly on disable."
	engine clearPendingTierUpQueue.
	engine enqueueMethodsForTierUp: { m1. m2. m3 }.
	engine enableAutoCompileOnIdleWithBudget: 2 delayMs: 10.
	self assert: engine isAutoCompileOnIdleEnabled.
	idleCount := 0.
	[ engine pendingTierUpCount > 0 and: [ idleCount < 30 ] ] whileTrue: [
		(Delay forMilliseconds: 15) wait.
		idleCount := idleCount + 1 ].
	self assert: engine pendingTierUpCount equals: 0.
	engine disableAutoCompileOnIdle.
	self deny: engine isAutoCompileOnIdleEnabled.
	self assert: (engine instVarNamed: #tierUpProcess) isNil
]

{ #category : 'tests - live' }
LLVMAOTFastLoopTest >> testLiveInjectIntoPattern1ExecutionOverflowAndCustomFallback [

	| inst bigArr bigExpected ovArr ovExpected customArr ordCol |
	self skipUnlessPluginAvailable.
	engine enable.
	inst := self installMethod: (Collection >> #inject:into:).
	self assert: inst flags equals: 14.

	"1. All 5 Pattern-1 binary SmallInteger leaf blocks on small and >256 arrays."
	self assert: (#(  ) inject: 42 into: [ :acc :x | acc + x ]) equals: 42.
	self assert: (#( 1 2 3 4 5 ) inject: 10 into: [ :acc :x | acc + x ]) equals: 25.
	self assert: (#( 1 2 3 4 5 ) inject: 10 into: [ :acc :x | x + acc ]) equals: 25.
	self assert: (#( 1 2 3 4 5 ) inject: 100 into: [ :acc :x | acc - x ]) equals: 85.
	self assert: (#( 2 3 4 ) inject: 5 into: [ :acc :x | acc * x ]) equals: 120.
	self assert: (#( 2 3 4 ) inject: 5 into: [ :acc :x | x * acc ]) equals: 120.

	bigArr := (1 to: 600) asArray.
	bigExpected := 600 * 601 // 2.
	self assert: (bigArr inject: 0 into: [ :acc :x | acc + x ]) equals: bigExpected.
	self assert: (bigArr inject: 0 into: [ :acc :x | x + acc ]) equals: bigExpected.

	"2. Overflow rollback -> clean fallback to pc_0_entry producing exact LargeInteger."
	ovArr := Array with: 10 with: 20 with: 30.
	ovExpected := SmallInteger maxVal - 15 + 60.
	self assert: (ovArr inject: SmallInteger maxVal - 15 into: [ :acc :x | acc + x ]) equals: ovExpected.
	self assert: ((Array with: SmallInteger maxVal with: 2) inject: 1 into: [ :acc :x | acc * x ]) equals: SmallInteger maxVal * 2.

	"3. Non-SmallInteger element/initial accumulator + custom block fallback + non-Array receiver fallback."
	self assert: (#( 1 2.5 3 ) inject: 0 into: [ :acc :x | acc + x ]) equals: 6.5.
	self assert: (#( 1 2 3 ) inject: 0.5 into: [ :acc :x | acc + x ]) equals: 6.5.
	customArr := #( 1 2 3 4 ).
	self assert: (customArr inject: 0 into: [ :acc :x | acc bitXor: x ]) equals: 4.
	self assert: (customArr inject: 0 into: [ :acc :x | acc bitOr: x ]) equals: 7.
	self assert: (#( 10 50 30 90 20 ) inject: 0 into: [ :acc :x | acc > x ifTrue: [ acc ] ifFalse: [ x ] ]) equals: 90.
	self assert: (#( nil nil 77 88 ) inject: nil into: [ :acc :x | acc ifNil: [ x ] ifNotNil: [ acc ] ]) equals: 77.
	self assert: (customArr inject: 0 into: [ :acc :x | acc + (x * 2) ]) equals: 20.
	ordCol := OrderedCollection withAll: #( 10 20 30 ).
	self assert: (ordCol inject: 0 into: [ :acc :x | acc + x ]) equals: 60.
	self assert: (#[ 1 2 3 4 ] inject: 0 into: [ :acc :x | acc + x ]) equals: 10.
	self assert: inst hits >= 10
]

{ #category : 'tests - live' }
LLVMAOTFastLoopTest >> testLivePromotionAndIdleTierUpExecution [

	| cls obj mA mB summary1 summary2 |
	self skipUnlessPluginAvailable.
	engine enable.
	engine clearPendingTierUpQueue.
	engine disableAutoCompilePragmas.

	cls := self newTempClassNamed: #LLVMAOTFastLoopLivePromoteFixture slots: #(  ).
	cls compile: 'sumStep: n
	<llvmAot>
	| s |
	s := 0.
	1 to: n do: [ :i | s := s + i ].
	^ s'.
	cls compile: 'mulTwo: x ^ x * 2'.
	cls compile: 'primBad: x <primitive: 1> ^ x'.
	obj := cls new.
	mA := cls >> #sumStep:.
	mB := cls >> #mulTwo:.

	summary1 := engine promoteMethods: { mA. cls >> #primBad:. mA }.
	self assert: (summary1 at: #compiled) equals: 1.
	self assert: (summary1 at: #skipped) equals: 2.
	self assert: (summary1 at: #failed) equals: 0.
	(summary1 at: #compiledMethods) do: [ :im | installedUnits add: im unit ].
	self assert: (obj sumStep: 10) equals: 55.

	engine enqueueForTierUp: mB.
	summary2 := engine processPendingTierUps: 4.
	self assert: (summary2 at: #compiled) equals: 1.
	self assert: (summary2 at: #remaining) equals: 0.
	(summary2 at: #compiledMethods) do: [ :im | installedUnits add: im unit ].
	self assert: (obj mulTwo: 21) equals: 42.

	"Verify idle worker processes queued methods and cooperative disableAutoCompileOnIdle shuts down cleanly."
	cls compile: 'addThree: x ^ x + 3'.
	engine enqueueForTierUp: (cls >> #addThree:).
	engine enableAutoCompileOnIdleWithBudget: 2 delayMs: 5.
	1 to: 50 do: [ :ignored |
		engine pendingTierUpCount = 0 ifFalse: [ (Delay forMilliseconds: 10) wait ] ].
	engine disableAutoCompileOnIdle.
	self assert: engine pendingTierUpCount equals: 0.
	self deny: engine isAutoCompileOnIdleEnabled.
	(engine installedMethods select: [ :im | im method == (cls >> #addThree:) ]) do: [ :im |
		installedUnits add: im unit ].
	self assert: (obj addThree: 39) equals: 42.

	"Verify hot fast-loop promotion runs cleanly."
	(engine promoteHotMethods: { (Collection >> #inject:into:) }) at: #compiledMethods
		ifPresent: [ :ims | ims do: [ :im | installedUnits add: im unit ] ]
]

{ #category : 'tests - live' }
LLVMAOTFastLoopTest >> testLiveSequenceableDoPattern2ExecutionYieldAndFallback [

	| inst s bigArr ovArr mixedArr customOut |
	self skipUnlessPluginAvailable.
	engine enable.
	inst := self installMethod: (SequenceableCollection >> #do:).
	self assert: inst flags equals: 15.

	"1. Empty array and trivial pure 1-arg leaf blocks."
	s := 42.
	#(  ) do: [ :x | s := s + x ].
	self assert: s equals: 42.
	#( 1 2 3 ) do: [ :x | ].
	#( 1 2 3 ) do: [ :x | x ].
	#( 1 2 3 ) do: [ :x | x + 1 ].

	"2. Pattern-2 remote-temp accumulators across small and >256 arrays."
	s := 10.
	#( 1 2 3 4 5 ) do: [ :x | s := s + x ].
	self assert: s equals: 25.

	s := 10.
	#( 1 2 3 4 5 ) do: [ :x | s := x + s ].
	self assert: s equals: 25.

	s := 100.
	#( 10 20 30 ) do: [ :x | s := s - x ].
	self assert: s equals: 40.

	s := 2.
	#( 3 4 5 ) do: [ :x | s := s * x ].
	self assert: s equals: 120.

	s := 2.
	#( 3 4 5 ) do: [ :x | s := x * s ].
	self assert: s equals: 120.

	s := 0.
	#( 10 20 30 40 ) do: [ :x | s := s + 1 ].
	self assert: s equals: 4.

	bigArr := (1 to: 600) asArray.
	s := 0.
	bigArr do: [ :x | s := s + x ].
	self assert: s equals: 600 * 601 // 2.

	"3. Mid-loop SmallInteger overflow yield to pc_6_entry."
	ovArr := Array with: 5 with: 10 with: 20.
	s := SmallInteger maxVal - 10.
	ovArr do: [ :x | s := s + x ].
	self assert: s equals: SmallInteger maxVal - 10 + 35.

	"4. Non-SmallInteger element yield and custom-block fallback."
	mixedArr := #( 1 2 3.5 4 ).
	s := 0.
	mixedArr do: [ :x | s := s + x ].
	self assert: s equals: 10.5.

	customOut := OrderedCollection new.
	#( 2 4 6 ) do: [ :x | customOut add: x * 10 ].
	self assert: customOut asArray equals: #( 20 40 60 ).
	self assert: inst hits >= 10
]

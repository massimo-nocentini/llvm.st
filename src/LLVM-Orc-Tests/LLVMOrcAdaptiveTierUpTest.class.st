"
I verify Milestone 2 Stage 1A adaptive Tier-3 auto-promotion and Pass 2 hot-method/PIC telemetry on `LLVMOrcEngine` and `LLVMOrcPicSite`.

Pure-Smalltalk and mock-engine unit tests run on all VMs (including stock VMs without `LLVMOrcPlugin`); live telemetry & zero-pragma adaptive promotion tests skip cleanly via `#skipUnlessLiveTelemetry` when `LLVMOrcEngine default isTelemetrySupported` is `false`.
"
Class {
	#name : 'LLVMOrcAdaptiveTierUpTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'temporaryEngines',
		'savedEnvAdaptive',
		'hadEnvAdaptive',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasAutoCompileOnIdle',
		'wasAutoPromoteAdaptive'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMOrcAdaptiveTierUpTest >> newMockTelemetryEngine [
	"Create an anonymous LLVMOrcEngine subclass with controllable availability, enabled state, and mockable telemetry primitives."

	| cls eng |
	cls := LLVMOrcEngine newAnonymousSubclass.
	cls addInstVarNamed: #mockAvailable.
	cls addInstVarNamed: #mockEnabled.
	cls addInstVarNamed: #mockHotTuples.
	cls addInstVarNamed: #mockPicProfiles.
	cls addInstVarNamed: #mockHotCalls.
	cls addInstVarNamed: #mockResetCalls.
	cls addInstVarNamed: #mockCompileLog.
	cls addInstVarNamed: #mockInstalledSet.
	cls addInstVarNamed: #mockFailingSet.
	cls compile: 'isAvailable ^ mockAvailable == true'.
	cls compile: 'isEnabled ^ mockEnabled == true'.
	cls compile: 'useAsyncCompile ^ false'.
	cls compile: 'shouldUseAsyncCompileForPromote ^ false'.
	cls compile: 'primitiveInfo ^ #(2 ''23.1.7'' ''x86_64-pc-linux-gnu'' ''generic'' '''' true)'.
	cls compile: 'primitiveRegistryStats ^ #(0 0 0 0 16 0 1 0 0 0)'.
	cls compile: 'primitiveCacheStats ^ #(false '''' 0 0 0 0 0)'.
	cls compile: 'primitiveSlotFor: aCompiledMethod
	^ (mockInstalledSet includes: aCompiledMethod)
		ifTrue: [ 1 ]
		ifFalse: [ nil ]'.
	cls compile: 'primitiveHotMethods: maxCount minScore: minScore
	mockHotCalls := mockHotCalls + 1.
	^ (mockHotTuples select: [ :t | (t at: 4) >= minScore ])
		first: ((mockHotTuples count: [ :t | (t at: 4) >= minScore ]) min: maxCount)'.
	cls compile: 'primitivePicProfileFor: aCompiledMethod
	^ mockPicProfiles at: aCompiledMethod ifAbsent: [ #(1 #()) ]'.
	cls compile: 'primitiveResetTelemetry
	mockResetCalls := mockResetCalls + 1.
	^ true'.
	cls compile: 'compileAndInstall: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil
	mockCompileLog add: aCompiledMethod.
	(mockFailingSet includes: aCompiledMethod) ifTrue: [
		LLVMOrcError signal: ''Simulated lowering/ORC failure'' ].
	mockInstalledSet add: aCompiledMethod.
	^ aCompiledMethod'.
	cls compile: 'mockHotTuples: anArray mockHotTuples := anArray'.
	cls compile: 'mockPicProfiles ^ mockPicProfiles'.
	cls compile: 'mockHotCalls ^ mockHotCalls'.
	cls compile: 'mockResetCalls ^ mockResetCalls'.
	cls compile: 'mockCompileLog ^ mockCompileLog'.
	cls compile: 'mockInstalledSet ^ mockInstalledSet'.
	cls compile: 'mockFailingSet ^ mockFailingSet'.
	eng := cls new.
	eng instVarNamed: #mockAvailable put: true.
	eng instVarNamed: #mockEnabled put: true.
	eng instVarNamed: #mockHotTuples put: #(  ).
	eng instVarNamed: #mockPicProfiles put: IdentityDictionary new.
	eng instVarNamed: #mockHotCalls put: 0.
	eng instVarNamed: #mockResetCalls put: 0.
	eng instVarNamed: #mockCompileLog put: OrderedCollection new.
	eng instVarNamed: #mockInstalledSet put: IdentitySet new.
	eng instVarNamed: #mockFailingSet put: IdentitySet new.
	temporaryEngines add: eng.
	^ eng
]

{ #category : 'helpers' }
LLVMOrcAdaptiveTierUpTest >> newTempClassNamed: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		old removeFromSystem ].
	cls := (Object << aSymbol package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMOrcAdaptiveTierUpTest >> removeEnvVar: aKey [

	[ OSEnvironment current removeKey: aKey ]
		on: Error
		do: [ :ignore | ]
]

{ #category : 'helpers' }
LLVMOrcAdaptiveTierUpTest >> setEnvVar: aKey to: aValueString [

	OSEnvironment current at: aKey put: aValueString
]

{ #category : 'running' }
LLVMOrcAdaptiveTierUpTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	temporaryEngines := OrderedCollection new.
	hadEnvAdaptive := false.
	savedEnvAdaptive := nil.
	[
		savedEnvAdaptive := OSEnvironment current at: 'PHARO_LLVM_ORC_ADAPTIVE'.
		hadEnvAdaptive := true ]
		on: Error
		do: [ :ignore | hadEnvAdaptive := false ].
	self removeEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE'.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasAutoPromoteAdaptive := engine autoPromoteAdaptive.
	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false
]

{ #category : 'helpers' }
LLVMOrcAdaptiveTierUpTest >> skipUnlessLiveTelemetry [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine isTelemetrySupported ifFalse: [
		self skip: 'Loaded LLVMOrcPlugin/VM does not support Pass 2 telemetry primitives' ]
]

{ #category : 'running' }
LLVMOrcAdaptiveTierUpTest >> tearDown [

	hadEnvAdaptive
		ifTrue: [ [ self setEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE' to: savedEnvAdaptive ] on: Error do: [ :ignore | ] ]
		ifFalse: [ self removeEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE' ].

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].

	temporaryEngines ifNotNil: [
		temporaryEngines reverseDo: [ :eng |
			[ eng disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
			[ eng uninstallSystemHooks ] on: Error do: [ :ignore | ] ] ].

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].

	engine autoCompilePragmas: wasAutoCompile == true.
	engine autoTierUp: wasAutoTierUp == true.
	engine autoPromoteAdaptive: wasAutoPromoteAdaptive == true.
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine enable: wasEnabled == true ] on: Error do: [ :ignore | ] ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'tests' }
LLVMOrcAdaptiveTierUpTest >> testEngineForgetsARemovedMethodWhateverItTracks [
	"The engine ignores system changes only when it tracks no method at all. Here it tracks one method in one table, and it must forget the method when the method or its class is removed."

	#( #pendingTierUpQueue #upgradeFailedMethods #reprofiledOnceMethods #reprofilingHotMethods #resolvedKeyCache )
		do: [ :table |
			{
				[ :cls | cls removeSelector: #tracked ].
				[ :cls | cls removeFromSystem ] } do: [ :remove |
				| cls method eng |
				cls := self newTempClassNamed: #LLVMOrcForgetFixture.
				cls compile: 'tracked ^ 42'.
				method := cls >> #tracked.
				eng := LLVMOrcEngine new.
				temporaryEngines add: eng.
				eng autoCompilePragmas: false.
				eng autoTierUp: false.
				eng installSystemHooks.
				table == #pendingTierUpQueue ifTrue: [
					eng instVarNamed: #pendingTierUpSet put: (IdentitySet with: method) ].
				eng
					instVarNamed: table
					put: (table == #resolvedKeyCache
							 ifTrue: [ Dictionary with: 1 -> method ]
							 ifFalse: [
								 table == #pendingTierUpQueue
									 ifTrue: [ OrderedCollection with: method ]
									 ifFalse: [ IdentitySet with: method ] ]).
				remove value: cls.
				self
					assert: (eng instVarNamed: table) isEmpty
					description: table , ' keeps a removed method' ] ]
]

{ #category : 'helpers' }
LLVMOrcAdaptiveTierUpTest >> tupleForMethod: aCompiledMethod score: hotScore osr: osrCount sites: numSites mono: monoSites poly: polySites [

	| key |
	key := engine methodKeyFor: aCompiledMethod.
	^ {
		  (key at: 1).
		  (key at: 2).
		  (key at: 3).
		  hotScore.
		  osrCount.
		  numSites.
		  monoSites.
		  polySites }
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testAdaptiveEnvOptOut [

	| eng cls hotCm |
	cls := self newTempClassNamed: #LLVMOrcAdaptiveEnvFixture.
	cls compile: 'loopSum: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s'.
	hotCm := cls >> #loopSum:.

	eng := self newMockTelemetryEngine.
	eng mockHotTuples: { (self tupleForMethod: hotCm score: 120 osr: 4 sites: 2 mono: 2 poly: 0) }.

	"Default is false: the idle worker promotes nothing"
	self deny: eng autoPromoteAdaptive.
	self assert: (eng statusReport includesSubstring: 'autoPromoteAdaptive: false').
	eng idleWorkerStep.
	self assert: eng mockCompileLog isEmpty.

	"Explicit setter opt-in, then opt-out"
	eng autoPromoteAdaptive: true.
	self assert: eng autoPromoteAdaptive.
	self assert: (eng statusReport includesSubstring: 'autoPromoteAdaptive: true').
	eng autoPromoteAdaptive: false.
	self deny: eng autoPromoteAdaptive.
	self assert: (eng statusReport includesSubstring: 'autoPromoteAdaptive: false').
	eng idleWorkerStep.
	self assert: eng mockCompileLog isEmpty.

	"Re-enable via accessor"
	eng enableAutoPromoteAdaptive.
	self assert: eng autoPromoteAdaptive.

	"Environment variable PHARO_LLVM_ORC_ADAPTIVE=0 (and false/off/no) disables autoPromoteAdaptive and idle polling"
	#( '0' ' 0 ' 'false' 'FALSE' 'off' 'no' ) do: [ :val |
		self setEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE' to: val.
		self deny: eng autoPromoteAdaptive.
		self assert: (eng statusReport includesSubstring: 'autoPromoteAdaptive: false').
		eng idleWorkerStep.
		self assert: eng mockCompileLog isEmpty ].

	"Clearing env var restores the explicit opt-in and allows idleWorkerStep to promote"
	self removeEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE'.
	self assert: eng autoPromoteAdaptive.
	eng idleWorkerStep.
	self assert: (eng mockCompileLog includes: hotCm)
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testAdaptiveEnvOptIn [
	"PHARO_LLVM_ORC_ADAPTIVE=1 (and true/on/yes) turns adaptive promotion on over the default and over the setter; an unknown value changes nothing."

	| eng cls hotCm |
	cls := self newTempClassNamed: #LLVMOrcAdaptiveEnvOptInFixture.
	cls compile: 'twice: n ^ n + n'.
	hotCm := cls >> #twice:.
	eng := self newMockTelemetryEngine.
	eng mockHotTuples: { (self tupleForMethod: hotCm score: 120 osr: 4 sites: 2 mono: 2 poly: 0) }.

	#( '1' ' 1 ' 'true' 'TRUE' 'on' 'yes' ) do: [ :val |
		self setEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE' to: val.
		self assert: eng autoPromoteAdaptive ].
	eng disableAutoPromoteAdaptive.
	self assert: eng autoPromoteAdaptive.

	self setEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE' to: 'maybe'.
	self deny: eng autoPromoteAdaptive.
	eng idleWorkerStep.
	self assert: eng mockCompileLog isEmpty.

	self setEnvVar: 'PHARO_LLVM_ORC_ADAPTIVE' to: '1'.
	eng idleWorkerStep.
	self assert: (eng mockCompileLog includes: hotCm)
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testEnablingAdaptiveWakesRunningIdleWorker [
	"With adaptive promotion off, the idle worker sleeps until a method is queued. Opting in must wake it."

	| eng cls hotCm deadline |
	cls := self newTempClassNamed: #LLVMOrcAdaptiveWakeFixture.
	cls compile: 'thrice: n ^ n + n + n'.
	hotCm := cls >> #thrice:.
	eng := self newMockTelemetryEngine.
	eng mockHotTuples: { (self tupleForMethod: hotCm score: 120 osr: 4 sites: 2 mono: 2 poly: 0) }.

	eng enableAutoCompileOnIdleWithBudget: 2 delayMs: 5.
	(Delay forMilliseconds: 100) wait.
	self assert: eng mockHotCalls equals: 0.
	self assert: eng mockCompileLog isEmpty.

	eng enableAutoPromoteAdaptive.
	deadline := Time millisecondClockValue + 5000.
	[ (eng mockCompileLog includes: hotCm) or: [ Time millisecondClockValue > deadline ] ]
		whileFalse: [ (Delay forMilliseconds: 10) wait ].
	eng disableAutoCompileOnIdle.
	self assert: (eng mockCompileLog includes: hotCm)
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testAdaptiveHotMethodSelectionFiltersIneligibleAndBackoff [

	| cls anonCls eng mEligible mNever mExclude mInstalled mFailing mAnon mPrim summary1 summary2 summary3 report |
	cls := self newTempClassNamed: #LLVMOrcAdaptiveFilterFixture.
	cls compile: 'eligibleHot: n
	| s i t |
	s := 0.
	i := 1.
	t := 2.
	[ i <= n ] whileTrue: [
		s := s + i + t.
		i := i + 1 ].
	^ s'.
	cls compile: 'neverHot: n
	<llvmJit: #never>
	| a b |
	a := n + 1.
	b := a * 2.
	^ a + b - 1'.
	cls compile: 'excludedHot: n
	<llvmAotExclude>
	| a b c |
	a := n + 2.
	b := a - 1.
	c := b * 2.
	^ a + b + c'.
	cls compile: 'alreadyInstalledHot: n
	| a b |
	a := n * 2.
	b := a + 1.
	^ (a bitXor: b) + 2'.
	cls compile: 'failingHot: n
	| a b c d |
	a := n + 1.
	b := a + 2.
	c := b - 1.
	d := c * 2.
	^ d + a - b'.

	anonCls := Object newAnonymousSubclass.
	anonCls compile: 'anonHot: n
	| p q r s t |
	p := n + 1.
	q := p + 2.
	r := q * 2.
	s := r - 1.
	t := s bitXor: p.
	^ t + q + r'.

	mEligible := cls >> #eligibleHot:.
	mNever := cls >> #neverHot:.
	mExclude := cls >> #excludedHot:.
	mInstalled := cls >> #alreadyInstalledHot:.
	mFailing := cls >> #failingHot:.
	mAnon := anonCls >> #anonHot:.
	mPrim := SmallInteger >> #+.

	eng := self newMockTelemetryEngine.
	self deny: (eng isMethodEligibleForAdaptivePromotion: mAnon).
	self deny: (eng isMethodEligibleForAdaptivePromotion: mNever).
	self deny: (eng isMethodEligibleForAdaptivePromotion: mExclude).
	self deny: (eng isMethodEligibleForAdaptivePromotion: mPrim).
	self assert: (eng isMethodEligibleForAdaptivePromotion: mEligible).

	eng mockInstalledSet add: mInstalled.
	eng mockFailingSet add: mFailing.
	eng mockHotTuples: {
		(self tupleForMethod: mEligible score: 200 osr: 5 sites: 2 mono: 2 poly: 0).
		(self tupleForMethod: mNever score: 180 osr: 2 sites: 1 mono: 1 poly: 0).
		(self tupleForMethod: mExclude score: 160 osr: 1 sites: 1 mono: 1 poly: 0).
		(self tupleForMethod: mInstalled score: 150 osr: 0 sites: 1 mono: 1 poly: 0).
		(self tupleForMethod: mFailing score: 140 osr: 0 sites: 1 mono: 1 poly: 0).
		(self tupleForMethod: mAnon score: 130 osr: 0 sites: 0 mono: 0 poly: 0) }.

	"Explicit promotion works with the default (adaptive promotion off)"
	self deny: eng autoPromoteAdaptive.
	summary1 := eng promoteAdaptiveHotMethods.
	self assert: (summary1 at: #considered) equals: 6.
	self assert: (summary1 at: #resolved) equals: 5.
	self assert: (summary1 at: #promoted) equals: 1.
	self assert: (summary1 at: #skippedIneligible) equals: 2.
	self assert: (summary1 at: #failed) equals: 1.
	self assert: (eng isMethodInstalled: mEligible).
	self deny: (eng isMethodInstalled: mNever).
	self deny: (eng isMethodInstalled: mExclude).
	self deny: (eng isMethodInstalled: mFailing).
	self deny: (eng isMethodInstalled: mAnon).
	self assert: eng mockCompileLog asArray equals: { mEligible. mFailing }.
	self assert: eng adaptivePromotedCount equals: 1.
	self assert: eng adaptiveFailedCount equals: 3.

	"statusReport exposes telemetry & adaptive fields"
	report := eng statusReport.
	self assert: (report includesSubstring: 'telemetrySupported: true').
	self assert: (report includesSubstring: 'autoPromoteAdaptive: false').
	self assert: (report includesSubstring: 'adaptivePromotedCount: 1').
	self assert: (report includesSubstring: 'adaptiveFailedCount: 3').

	"Second call: backoff MUST skip mNever, mExclude, and mFailing without retrying compile!"
	eng mockCompileLog removeAll.
	summary2 := eng promoteAdaptiveHotMethods.
	self assert: (summary2 at: #promoted) equals: 0.
	self assert: (summary2 at: #failed) equals: 0.
	self assert: (summary2 at: #skippedIneligible) equals: 3.
	self assert: eng mockCompileLog isEmpty.

	"resetTelemetry clears backoff and promoted counters so mFailing can be retried once fixed"
	self assert: eng resetTelemetry.
	self assert: eng mockResetCalls equals: 1.
	self assert: eng adaptiveFailedCount equals: 0.
	self assert: eng adaptivePromotedCount equals: 0.

	eng mockFailingSet remove: mFailing.
	summary3 := eng promoteAdaptiveHotMethods.
	self assert: (summary3 at: #promoted) equals: 1.
	self assert: (eng isMethodInstalled: mFailing).
	self assert: eng mockCompileLog asArray equals: { mFailing }
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testAdaptiveTelemetryReportComputesExactMonomorphismPercent [

	| cls eng m1 m2 report top profile |
	cls := self newTempClassNamed: #LLVMOrcAdaptiveReportFixture.
	cls compile: 'hotA: x
	| a b c d |
	a := x + 1.
	b := a * 2.
	c := b bitXor: a.
	d := c - 1 + b.
	^ d + a'.
	cls compile: 'hotB: x
	| p q r s |
	p := x * 2.
	q := p + 2.
	r := q bitAnd: p.
	s := r + q - 1.
	^ s * 2'.
	m1 := cls >> #hotA:.
	m2 := cls >> #hotB:.

	eng := self newMockTelemetryEngine.
	eng mockHotTuples: {
		(self tupleForMethod: m1 score: 500 osr: 10 sites: 5 mono: 3 poly: 1).
		(self tupleForMethod: m2 score: 250 osr: 2 sites: 3 mono: 2 poly: 0).
		#( 16r8000000000000001 16r123456789ABCDEF0 12 100 0 2 1 1 ) }.

	"Totals: numSites = 5+3+2 = 10; mono = 3+2+1 = 6; poly = 1+0+1 = 2; empty = 1+1+0 = 2; populated = 8.
	 monoPercent = 6 / 8 * 100.0 = 75.0; monoOfAllPercent = 6 / 10 * 100.0 = 60.0"
	report := eng adaptiveTelemetryReportTop: 10 minScore: 0.
	self assert: (report at: #totalHotMethods) equals: 3.
	self assert: (report at: #resolvedMethods) equals: 2.
	self assert: (report at: #totalPicSites) equals: 10.
	self assert: (report at: #monoPicSites) equals: 6.
	self assert: (report at: #polyPicSites) equals: 2.
	self assert: (report at: #emptyPicSites) equals: 2.
	self assert: (report at: #populatedPicSites) equals: 8.
	self assert: ((report at: #monoPercent) closeTo: 75.0).
	self assert: ((report at: #monoOfAllPercent) closeTo: 60.0).

	top := report at: #topMethods.
	self assert: top size equals: 3.
	self assert: ((top at: 1) at: #methodName) equals: 'LLVMOrcAdaptiveReportFixture>>#hotA:'.
	self assert: ((top at: 1) at: #hotScore) equals: 500.
	self assert: ((top at: 1) at: #osrCount) equals: 10.
	self assert: ((top at: 1) at: #monoPicSites) equals: 3.
	self assert: ((top at: 1) at: #polyPicSites) equals: 1.
	self assert: ((top at: 2) at: #methodName) equals: 'LLVMOrcAdaptiveReportFixture>>#hotB:'.
	self assert: (((top at: 3) at: #methodName) includesSubstring: '<unresolved').

	"Also verify picProfileFor: decodes sites into LLVMOrcPicSite objects with exact counts"
	eng mockPicProfiles
		at: m1
		put: {
			7.
			{
				#( 4 1 0 0 0 0 0 0 ).
				{ 8. 1. 1. 42. ((eng methodKeyFor: m2) at: 1). ((eng methodKeyFor: m2) at: 2). ((eng methodKeyFor: m2) at: 3). 0 }.
				#( 12 0 2 43 0 0 0 256 ).
				#( 16 1 3 44 0 0 0 1 ).
				#( 20 1 4 0 0 0 0 0 ) } }.
	profile := eng picProfileFor: m1.
	self assert: (profile at: #aotEpoch) equals: 7.
	self assert: (profile at: #method) identicalTo: m1.
	self assert: (profile at: #sites) size equals: 5.
	self assert: (profile at: #monoCount) equals: 3.
	self assert: (profile at: #polyCount) equals: 1.
	self assert: (profile at: #emptyCount) equals: 1.
	self assert: (((profile at: #sites) at: 2) resolveCalleeUsing: eng) identicalTo: m2
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testIdleWorkerDrainsExplicitQueueBeforeAdaptivePoll [

	| cls eng mPragma mHot |
	cls := self newTempClassNamed: #LLVMOrcIdleOrderFixture.
	cls compile: 'pragmaMethod: x
	<llvmAot>
	^ x + 1'.
	cls compile: 'hotUnannotated: x
	| u v w |
	u := x + 2.
	v := u * 2.
	w := v bitXor: u.
	^ w + 1'.
	mPragma := cls >> #pragmaMethod:.
	mHot := cls >> #hotUnannotated:.

	eng := self newMockTelemetryEngine.
	eng mockHotTuples: { (self tupleForMethod: mHot score: 90 osr: 1 sites: 1 mono: 1 poly: 0) }.
	eng instVarNamed: #autoCompileOnIdle put: true.
	eng enableAutoPromoteAdaptive.
	eng enqueueForTierUp: mPragma.

	"Step 1 drains explicit queue first and does NOT run adaptive poll yet"
	eng idleWorkerStep.
	self assert: eng mockCompileLog asArray equals: { mPragma }.
	self assert: eng pendingTierUpCount equals: 0.
	self deny: (eng isMethodInstalled: mHot).

	"Step 2 (queue empty) runs adaptive poll and promotes unannotated hot method"
	eng idleWorkerStep.
	self assert: (eng isMethodInstalled: mHot).
	self assert: eng mockCompileLog asArray equals: { mPragma. mHot }
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testPicSiteTupleDecodingAndPredicates [

	| sEmpty sPure sQuick sPrim sPoly dict |
	sEmpty := LLVMOrcPicSite fromPrimitiveTuple: #( 0 1 0 0 0 0 0 0 ).
	self assert: sEmpty bcOff equals: 0.
	self assert: sEmpty nargs equals: 1.
	self assert: sEmpty state equals: 0.
	self assert: sEmpty isEmpty.
	self deny: sEmpty isMonomorphic.
	self deny: sEmpty isPolymorphic.
	self deny: sEmpty isPopulated.
	self assert: sEmpty stateName equals: #empty.
	self assert: sEmpty calleeMethodKey isNil.

	sPure := LLVMOrcPicSite fromPrimitiveTuple: #( 14 2 1 35 16r80000001 16rABCDEF01 24 0 ).
	self deny: sPure isEmpty.
	self assert: sPure isMonomorphic.
	self assert: sPure isMonomorphicPure.
	self deny: sPure isMonomorphicQuick.
	self deny: sPure isMonomorphicPrimitive.
	self deny: sPure isPolymorphic.
	self assert: sPure isPopulated.
	self assert: sPure stateName equals: #monoPure.
	self assert: sPure rcvrClassIdx equals: 35.
	self assert: sPure calleeHeaderOop equals: 16r80000001.
	self assert: sPure calleeHash equals: 16rABCDEF01.
	self assert: sPure calleeBcLen equals: 24.
	self assert: sPure calleePrimIdx equals: 0.
	self assert: sPure calleeMethodKey equals: #( 16r80000001 16rABCDEF01 24 ).
	dict := sPure asDictionary.
	self assert: (dict at: #bcOff) equals: 14.
	self assert: (dict at: #stateName) equals: #monoPure.
	self assert: (dict at: #rcvrClassIdx) equals: 35.
	self assert: (sPure printString includesSubstring: 'state=monoPure').
	self assert: (sPure printString includesSubstring: 'bcOff=14').
	self assert: sPure equals: (LLVMOrcPicSite fromPrimitiveTuple: #( 14 2 1 35 16r80000001 16rABCDEF01 24 0 )).

	sQuick := LLVMOrcPicSite fromPrimitiveTuple: #( 20 0 2 50 16r80000009 16r11223344 4 264 ).
	self assert: sQuick isMonomorphic.
	self assert: sQuick isMonomorphicQuick.
	self assert: sQuick stateName equals: #monoQuick.
	self assert: sQuick calleePrimIdx equals: 264.

	sPrim := LLVMOrcPicSite fromPrimitiveTuple: #( 28 1 3 1 16r80000011 16r55667788 5 1 ).
	self assert: sPrim isMonomorphic.
	self assert: sPrim isMonomorphicPrimitive.
	self assert: sPrim stateName equals: #monoPrim.
	self assert: (sPrim printString includesSubstring: 'prim=1').

	sPoly := LLVMOrcPicSite fromPrimitiveTuple: #( 32 1 4 0 0 0 0 0 ).
	self deny: sPoly isEmpty.
	self deny: sPoly isMonomorphic.
	self assert: sPoly isPolymorphic.
	self assert: sPoly isPopulated.
	self assert: sPoly stateName equals: #poly.
	self assert: sPoly calleeMethodKey isNil.

	self should: [ LLVMOrcPicSite fromPrimitiveTuple: #( 1 2 3 ) ] raise: LLVMOrcError
]

{ #category : 'tests - unit' }
LLVMOrcAdaptiveTierUpTest >> testTelemetryGracefulFallbackOnUnsupportedPlugin [

	| cls cm |
	cls := self newTempClassNamed: #LLVMOrcUnsupportedTelemetryFixture.
	cls compile: 'sample: x ^ x + 1'.
	cm := cls >> #sample:.

	#( #'not found' #'unsupported operation' ) do: [ :errCode |
		| sub eng probeCount profile summary report |
		sub := LLVMOrcEngine newAnonymousSubclass.
		sub addInstVarNamed: #probeCount.
		sub addInstVarNamed: #errSym.
		sub compile: 'isAvailable ^ true'.
		sub compile: 'isEnabled ^ true'.
		sub compile: 'primitiveInfo ^ #(1 ''23.1.7'' ''x86_64-pc-linux-gnu'' ''generic'' '''' true)'.
		sub compile: 'primitiveRegistryStats ^ #(0 0 0 0 16 0 1 0 0 0)'.
		sub compile: 'primitiveCacheStats ^ #(false '''' 0 0 0 0 0)'.
		sub compile: 'primitiveHotMethods: maxCount minScore: minScore
	probeCount := probeCount + 1.
	LLVMOrcError signalPrimitive: ''primitiveHotMethods'' errorCode: errSym pluginMessage: ''unsupported'''.
		sub compile: 'primitivePicProfileFor: m
	LLVMOrcError signalPrimitive: ''primitivePicProfileFor'' errorCode: errSym pluginMessage: ''unsupported'''.
		sub compile: 'primitiveResetTelemetry
	LLVMOrcError signalPrimitive: ''primitiveResetTelemetry'' errorCode: errSym pluginMessage: ''unsupported'''.
		sub compile: 'probeCount ^ probeCount'.

		eng := sub new.
		eng instVarNamed: #probeCount put: 0.
		eng instVarNamed: #errSym put: errCode.
		temporaryEngines add: eng.

		self deny: eng isTelemetrySupported.
		"Session-cached: second call must not re-probe"
		self deny: eng isTelemetrySupported.
		probeCount := eng probeCount.
		self assert: probeCount equals: 1.

		self assert: (eng hotMethodsTop: 8 minScore: 0) isEmpty.
		profile := eng picProfileFor: cm.
		self assert: (profile at: #sites) isEmpty.
		self assert: (profile at: #monoCount) equals: 0.
		self assert: (profile at: #polyCount) equals: 0.
		self assert: (profile at: #emptyCount) equals: 0.
		self deny: eng resetTelemetry.

		summary := eng promoteAdaptiveHotMethods.
		self assert: (summary at: #considered) equals: 0.
		self assert: (summary at: #promoted) equals: 0.

		report := eng statusReport.
		self assert: (report includesSubstring: 'telemetrySupported: false').

		"Idle worker starts, runs, and stops without errors when telemetry is unsupported"
		eng idleWorkerStep.
		eng enableAutoCompileOnIdleWithBudget: 2 delayMs: 20.
		(Delay forMilliseconds: 30) wait.
		eng disableAutoCompileOnIdle.
		self deny: eng isAutoCompileOnIdleEnabled ]
]

{ #category : 'tests - live' }
LLVMOrcAdaptiveTierUpTest >> testLiveHotUnannotatedMethodAppearsInTelemetryAndSurvivesGC [

	| cls obj hotCm hotKey hotBefore hotAfter profileBefore profileAfter |
	self skipUnlessLiveTelemetry.
	engine disable.

	cls := self newTempClassNamed: #LLVMOrcLiveTelemetryGCFixture.
	cls compile: 'bumpStep: x
	^ x + 3'.
	cls compile: 'hotGcLoop: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := self bumpStep: acc.
		i := i + 1 ].
	^ acc'.

	hotCm := cls >> #hotGcLoop:.
	hotKey := engine methodKeyFor: hotCm.
	obj := cls new.

	"Reset telemetry AFTER compiling temporary fixture methods so OpalCompiler does not crowd out the fixture."
	engine resetTelemetry.

	"Warm up in Pass 2 JIT (with OSR and monomorphic send to #bumpStep:)"
	1 to: 50 do: [ :k |
		self assert: (obj hotGcLoop: 200) equals: 600 ].

	hotBefore := engine hotMethodsTop: 128 minScore: 1.
	self
		assert: (hotBefore anySatisfy: [ :e |
			 { (e at: #headerOop). (e at: #hash). (e at: #bcLen) } = hotKey ])
		description: 'Expected hot unannotated method to appear in Pass 2 telemetry'.

	profileBefore := engine picProfileFor: hotCm.
	self assert: (profileBefore at: #monoCount) >= 1.

	"Force full GC and verify telemetry & PIC profile survive intact"
	Smalltalk garbageCollect.
	Smalltalk garbageCollect.

	hotAfter := engine hotMethodsTop: 128 minScore: 1.
	self
		assert: (hotAfter anySatisfy: [ :e |
			 { (e at: #headerOop). (e at: #hash). (e at: #bcLen) } = hotKey ])
		description: 'Expected hot method telemetry to survive garbage collection'.

	profileAfter := engine picProfileFor: hotCm.
	self assert: (profileAfter at: #monoCount) >= 1.
	self assert: ((profileAfter at: #sites) anySatisfy: [ :s | s isMonomorphic ])
]

{ #category : 'tests - live' }
LLVMOrcAdaptiveTierUpTest >> testLiveManyArgumentSendsAreCompiled [
	"Only a method that Pass 2 has compiled has PIC sites. A send or a super send with 8 to 15
	 arguments must not make it decline the method, and it takes a PIC like the shorter ones:
	 from 3 arguments on the stencils are send_pic_n and send_super_pic_n."

	| base sub object |
	self skipUnlessLiveTelemetry.
	engine disable.
	base := self newTempClassNamed: #LLVMOrcLiveManyArgsBase.
	sub := (base << #LLVMOrcLiveManyArgsSub package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: sub.
	3 to: 15 do: [ :n |
		| pattern send names |
		names := (1 to: n) collect: [ :i | 'a' , i printString ].
		pattern := ' ' join: (names collect: [ :a | a , ': ' , a ]).
		send := ' ' join: ((1 to: n) collect: [ :i | 'a' , i printString , ': k' ]).
		base compile: pattern , ' ^ a1 + a' , n printString.
		sub compile: pattern , ' ^ 1 + (super ' , pattern , ')'.
		sub compile: 'send' , n printString , ': k ^ self ' , send.
		"Activations by #perform: are not counted for the tier-up: call from a loop"
		sub compile: 'loop' , n printString , ': count | sum | sum := 0.
	1 to: count do: [ :i | sum := sum + (self send' , n printString , ': i) ].
	^ sum' ].
	object := sub new.
	engine resetTelemetry.
	3 to: 15 do: [ :n |
		| selector |
		selector := ('send' , n printString , ':') asSymbol.
		5 timesRepeat: [
			self assert: (object perform: ('loop' , n printString , ':') asSymbol with: 100) equals: 100 * 101 + 100 ].
		{
			(sub >> selector) -> false.
			(sub >> (String streamContents: [ :s |
					  1 to: n do: [ :i | s << 'a' << i printString << ':' ] ]) asSymbol) -> true } do: [ :each |
			| sites |
			sites := (engine picProfileFor: each key) at: #sites.
			self
				assert: (sites anySatisfy: [ :site | site nargs = n and: [ site isSuperSend = each value ] ])
				description: [ each key printString , ' is not compiled with a PIC for its send' ] ] ]
]

{ #category : 'tests - live' }
LLVMOrcAdaptiveTierUpTest >> testLivePicProfileInvalidatedOnMethodRecompile [

	| cls obj callerCm profileBefore epochBefore profileAfter epochAfter |
	self skipUnlessLiveTelemetry.
	engine disable.

	cls := self newTempClassNamed: #LLVMOrcLivePicInvalidationFixture.
	cls compile: 'stepDelta: x
	^ x + 1'.
	cls compile: 'callerLoop: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := self stepDelta: acc.
		i := i + 1 ].
	^ acc'.

	callerCm := cls >> #callerLoop:.
	obj := cls new.
	engine resetTelemetry.
	1 to: 50 do: [ :k |
		self assert: (obj callerLoop: 100) equals: 100 ].

	profileBefore := engine picProfileFor: callerCm.
	epochBefore := profileBefore at: #aotEpoch.
	self assert: (profileBefore at: #monoCount) >= 1.

	"Recompile the callee method: VM bumps aotEpoch and invalidates stale PIC entries"
	cls compile: 'stepDelta: x
	^ x + 2'.

	profileAfter := engine picProfileFor: callerCm.
	epochAfter := profileAfter at: #aotEpoch.
	self assert: epochAfter > epochBefore.
	self assert: (profileAfter at: #monoCount) equals: 0.

	"Re-executing callerLoop: uses the newly compiled callee cleanly"
	self assert: (obj callerLoop: 100) equals: 200
]

{ #category : 'tests - live' }
LLVMOrcAdaptiveTierUpTest >> testLiveZeroPragmaAdaptivePromotionInstallsAndExecutesNativeORC [

	| cls obj cm summary installed |
	self skipUnlessLiveTelemetry.
	engine enable.

	cls := self newTempClassNamed: #LLVMOrcLiveAdaptivePromoFixture.
	cls compile: 'sumCubesPlusSeven: n
	| acc i |
	acc := 7.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + (i * i * i).
		i := i + 1 ].
	^ acc'.

	cm := cls >> #sumCubesPlusSeven:.
	self deny: (engine isMethodInstalled: cm).

	"Reset telemetry AFTER compiling temporary fixture methods so OpalCompiler does not crowd out the fixture."
	engine resetTelemetry.

	"Warm up the unannotated loop in Pass 2 over many heartbeats of 2 ms, each of which adds 32 to its score (40 ms on Linux x86_64, where 20 calls are just one heartbeat: a faster machine may miss it)."
	obj := cls new.
	1 to: 400 do: [ :k |
		self assert: (obj sumCubesPlusSeven: 20000) equals: 40004000100000007 ].

	summary := engine promoteAdaptiveHotMethods.
	self assert: (summary at: #promoted) >= 1.
	self assert: (engine isMethodInstalled: cm).

	"Execute native ORC code and verify exact result + native ORC hit counter"
	self assert: (obj sumCubesPlusSeven: 10) equals: 3032.
	installed := engine installedMethods detect: [ :im | im method == cm ].
	self assert: installed hits >= 1.

	"Retire cleanly"
	self assert: (engine retireMethod: cm).
	self deny: (engine isMethodInstalled: cm)
]

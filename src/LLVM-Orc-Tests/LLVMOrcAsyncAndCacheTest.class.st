"
I verify `LLVMOrcEngine`'s non-blocking asynchronous compilation API (`#compileIRAsync:name:optLevel:`, `#compileAndInstallAsync:`, `#cancelAsyncJob:`, `#useAsyncCompile`, stale-method aborts, snapshot/shutdown cancellation, graceful fallback on older/missing plugins) and persistent disk `ObjectCache` + Perf/GDB option facade (`#enableDiskCacheIn:`, `#disableDiskCache`, `#diskCacheMaxMB:`, `#cacheStats`, `#clearDiskCache`, `#enablePerfSupport:`, `#enableGdbSupport:`, `#statusReport`).

Pure-Smalltalk and mock-engine tests run on all VMs; live plugin tests skip cleanly via `#skip` when `LLVMOrcPlugin` (or its async/cache primitives) is not loaded in the running VM.
"
Class {
	#name : 'LLVMOrcAsyncAndCacheTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'temporaryEngines',
		'temporaryDirs',
		'installedUnits',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasAutoCompileOnIdle',
		'wasAutoStartOnResume',
		'wasAutoStartIdleOnResume',
		'wasUseAsyncCompile',
		'wasCacheEnabled',
		'wasCacheDir'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMOrcAsyncAndCacheTest >> newMockEngineAvailable: availBool [

	| cls eng |
	cls := LLVMOrcEngine newAnonymousSubclass.
	cls addInstVarNamed: #mockAvailable.
	cls compile: 'isAvailable ^ mockAvailable == true'.
	eng := cls new.
	eng instVarNamed: #mockAvailable put: availBool.
	temporaryEngines add: eng.
	^ eng
]

{ #category : 'helpers' }
LLVMOrcAsyncAndCacheTest >> newTempCacheDir [
	"The plugin creates it, with the permissions that it wants."

	| dir |
	dir := FileLocator temp
	       / ('pharo-orc-cache-test-' , UUID new asString36).
	temporaryDirs add: dir.
	^ dir
]

{ #category : 'helpers' }
LLVMOrcAsyncAndCacheTest >> newTempClassNamed: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		old removeFromSystem ].
	cls := (Object << aSymbol package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMOrcAsyncAndCacheTest >> setUp [

	| cStats |
	super setUp.
	temporaryClasses := OrderedCollection new.
	temporaryEngines := OrderedCollection new.
	temporaryDirs := OrderedCollection new.
	installedUnits := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasAutoStartOnResume := engine autoStartOnResume.
	wasAutoStartIdleOnResume := engine autoStartIdleOnResume.
	wasUseAsyncCompile := engine instVarNamed: #useAsyncCompile.
	cStats := engine cacheStats.
	wasCacheEnabled := (cStats at: #enabled ifAbsent: [ false ]) == true.
	wasCacheDir := (cStats at: #cacheDir ifAbsent: [ '' ]) asString.
	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false
]

{ #category : 'helpers' }
LLVMOrcAsyncAndCacheTest >> skipUnlessAsyncPluginAvailable [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine isAsyncCompileSupported ifFalse: [
		self skip: 'Loaded LLVMOrcPlugin does not support async/cache primitives' ]
]

{ #category : 'running' }
LLVMOrcAsyncAndCacheTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false.

	installedUnits ifNotNil: [
		installedUnits reverseDo: [ :u |
			[ u retire ] on: Error do: [ :ignore | ] ] ].

	temporaryEngines ifNotNil: [
		temporaryEngines reverseDo: [ :eng |
			[ eng disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
			[ eng uninstallSystemHooks ] on: Error do: [ :ignore | ] ] ].

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].

	(LLVMOrcEngine isAvailable and: [ engine isAsyncCompileSupported ]) ifTrue: [
		wasCacheEnabled
			ifTrue: [ [ engine enableDiskCacheIn: wasCacheDir ] on: Error do: [ :ignore | ] ]
			ifFalse: [ [ engine disableDiskCache ] on: Error do: [ :ignore | ] ] ].

	temporaryDirs ifNotNil: [
		temporaryDirs reverseDo: [ :dir |
			[ dir exists ifTrue: [ dir ensureDeleteAll ] ]
				on: Error
				do: [ :ignore | ] ] ].

	engine useAsyncCompile: wasUseAsyncCompile.
	wasAutoStartOnResume == true
		ifTrue: [ engine enableAutoStartOnResumeWithIdle: wasAutoStartIdleOnResume == true ]
		ifFalse: [ engine disableAutoStartOnResume ].
	engine autoCompilePragmas: wasAutoCompile == true.
	engine autoTierUp: wasAutoTierUp == true.
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine enable: wasEnabled == true ] on: Error do: [ :ignore | ] ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'tests - live' }
LLVMOrcAsyncAndCacheTest >> testAsyncCancelIsSafe [

	| cls cm lowering artifact sem semaIndex jobHandle cancelled pollResult healthCm healthInst obj |
	self skipUnlessAsyncPluginAvailable.
	engine enable.

	cls := self newTempClassNamed: #LLVMOrcAsyncCancelFixture.
	cls compile: 'cancelTarget: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (i * 3) + 1.
		i := i + 1 ].
	^ s'.
	cls compile: 'afterCancelHealth: x
	^ (x * 7) + 5'.

	cm := cls >> #cancelTarget:.
	lowering := LLVMAOTSliceLowering new
		            targetLayout: engine vmLayout;
		            yourself.
	artifact := lowering lowerMethod: cm.

	sem := Semaphore new.
	semaIndex := Smalltalk registerExternalObject: sem.
	[
		jobHandle := engine
			             primitiveCompileAsync: artifact irString
			             name: artifact functionName
			             opt: 2
			             semaphoreIndex: semaIndex.
		self assert: (jobHandle isInteger and: [ jobHandle > 0 ]).
		cancelled := engine cancelAsyncJob: jobHandle.
		self assert: (cancelled == true or: [ cancelled == false ]).
		"If the worker already finished before cancel took effect, retire the produced unit cleanly."
		pollResult := [ engine primitivePollAsync: jobHandle ]
			              on: LLVMOrcError
			              do: [ :ignore | nil ].
		(pollResult isArray and: [ (pollResult at: 1) = 1 ]) ifTrue: [
			[ engine primitiveRetireUnit: (pollResult at: 2) ]
				on: Error
				do: [ :ignore | ] ] ]
		ensure: [ Smalltalk unregisterExternalObject: sem ].

	"Engine must remain completely healthy after cancellation"
	healthCm := cls >> #afterCancelHealth:.
	healthInst := engine compileAndInstallAsync: healthCm optLevel: 2.
	self assert: healthInst notNil.
	installedUnits add: healthInst unit.
	obj := cls new.
	self assert: (obj afterCancelHealth: 6) equals: 47.
	self assert: healthInst hits >= 1
]

{ #category : 'tests - live' }
LLVMOrcAsyncAndCacheTest >> testAsyncCompileAndInstallExecutesAndYieldsVMThread [

	| cls obj methods stopFlag ticks counterProc installed |
	self skipUnlessAsyncPluginAvailable.
	engine enable.
	engine disableDiskCache.

	cls := self newTempClassNamed: #LLVMOrcAsyncExecFixture.
	cls compile: 'sumTo: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s'.
	cls compile: 'polyLoop: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + (i * i) - i.
		i := i + 1 ].
	^ acc'.
	methods := {
		           (cls >> #sumTo:).
		           (cls >> #polyLoop:) }.

	stopFlag := false.
	ticks := 0.
	counterProc := [
		               [ stopFlag ] whileFalse: [
			               ticks := ticks + 1.
			               Processor yield ] ] forkAt: Processor activePriority.
	[
		installed := methods collect: [ :cm |
			             | im |
			             im := engine compileAndInstallAsync: cm optLevel: 2.
			             self assert: im notNil.
			             installedUnits add: im unit.
			             im ] ]
		ensure: [
			stopFlag := true.
			[ counterProc terminate ] on: Error do: [ :ignore | ] ].

	self assert: ticks >= 1 description: 'Expected concurrent Pharo process to run during async ORC compilation'.
	obj := cls new.
	self assert: (obj sumTo: 1000) equals: 500500.
	self assert: (obj polyLoop: 10) equals: 330.
	installed with: methods do: [ :im :cm |
		self assert: im isValid.
		self assert: im hits >= 1.
		self assert: (engine slotFor: cm) notNil ]
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testAsyncShutdownAndDisableIdleCancelInFlightJobs [

	| eng cls cm userDone userUnit userErr deadline semCountBefore semCountAfter userHandle idleHandle userHandle2 idleHandle2 userDone2 userErr2 |
	cls := self newTempClassNamed: #LLVMOrcIdleVsUserCancelFixture.
	cls compile: 'idleWork: x ^ x + 1'.
	cm := cls >> #idleWork:.

	eng := self newMockEngineAvailable: true.
	eng class addInstVarNamed: #mockNextHandle.
	eng class addInstVarNamed: #mockCancelledSet.
	eng class addInstVarNamed: #mockReadyMap.
	eng class addInstVarNamed: #mockCancelLog.
	eng class addInstVarNamed: #mockSemaByHandle.
	eng class compile: 'isEnabled ^ true'.
	eng class compile: 'vmLayout ^ LLVMTargetLayout defaultOffline'.
	eng class compile: 'primitiveCacheStats ^ #(false '''' 0 0 0 0 0)'.
	eng class compile: 'primitiveCompileAsync: ir name: n opt: o semaphoreIndex: idx
	| h |
	mockNextHandle := mockNextHandle + 1.
	h := mockNextHandle.
	mockSemaByHandle at: h put: idx.
	^ h'.
	eng class compile: 'primitivePollAsync: handle
	(mockCancelledSet includes: handle) ifTrue: [ ^ #(-2 nil nil false) ].
	(mockReadyMap includesKey: handle) ifTrue: [
		^ { 1. (mockReadyMap at: handle). nil. false } ].
	^ #(0 nil nil false)'.
	eng class compile: 'primitiveCancelAsync: handle
	mockCancelledSet add: handle.
	mockCancelLog add: handle.
	^ true'.
	eng class compile: 'mockCancelLog ^ mockCancelLog'.
	eng class compile: 'mockReadyMap ^ mockReadyMap'.
	eng class compile: 'mockSemaByHandle ^ mockSemaByHandle'.
	eng instVarNamed: #mockNextHandle put: 100.
	eng instVarNamed: #mockCancelledSet put: Set new.
	eng instVarNamed: #mockReadyMap put: Dictionary new.
	eng instVarNamed: #mockCancelLog put: OrderedCollection new.
	eng instVarNamed: #mockSemaByHandle put: Dictionary new.

	semCountBefore := Smalltalk externalObjects count: [ :each | each notNil ].

	"1. Start a user-initiated async compile AND an idle-worker async compile concurrently.
	    disableAutoCompileOnIdle MUST cancel ONLY the idle job and NEVER cancel the user job!"
	userDone := Semaphore new.
	userUnit := nil.
	userErr := nil.
	[
		[ userUnit := eng compileIRAsync: 'define void @user_job() { ret void }' name: 'user_job' optLevel: 2 timeoutMs: 5000 ]
			on: LLVMOrcError
			do: [ :ex | userErr := ex ].
		userDone signal ] fork.

	deadline := Time millisecondClockValue + 1000.
	[
		(eng instVarNamed: #inFlightAsyncJobs) isEmpty
			and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 5) wait ].
	self assert: (eng instVarNamed: #inFlightAsyncJobs) size equals: 1.
	userHandle := (eng instVarNamed: #inFlightAsyncJobs) keys anyOne.

	self assert: (eng enqueueForTierUp: cm).
	eng enableAutoCompileOnIdleWithBudget: 1 delayMs: 20.
	deadline := Time millisecondClockValue + 1500.
	[
		(eng instVarNamed: #idleInFlightAsyncJobs) isEmpty
			and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 5) wait ].
	self assert: (eng instVarNamed: #idleInFlightAsyncJobs) size equals: 1.
	idleHandle := (eng instVarNamed: #idleInFlightAsyncJobs) keys anyOne.
	self deny: idleHandle = userHandle.

	eng disableAutoCompileOnIdle.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng mockCancelLog includes: idleHandle).
	self deny: (eng mockCancelLog includes: userHandle)
		description: 'disableAutoCompileOnIdle must NEVER cancel user-initiated async compile jobs'.
	self assert: (eng instVarNamed: #idleInFlightAsyncJobs) isEmpty.
	self assert: ((eng instVarNamed: #inFlightAsyncJobs) includesKey: userHandle).
	self assert: userErr isNil.

	"Allow the uncancelled user job to finish normally and verify atomic unit tracking"
	eng mockReadyMap at: userHandle put: 701.
	((eng instVarNamed: #inFlightAsyncJobs) at: userHandle ifAbsent: [ nil ]) ifNotNil: [ :s | s signal ].
	self deny: (userDone waitTimeoutMilliseconds: 1000).
	self assert: userErr isNil.
	self assert: userUnit notNil.
	self assert: userUnit handle equals: 701.
	self assert: ((eng instVarNamed: #activeUnits) includesKey: 701).
	self assert: (eng instVarNamed: #inFlightAsyncJobs) isEmpty.

	"2. handleSessionShutDown: MUST cancel ALL in-flight jobs (both user-initiated and idle-worker)"
	eng mockCancelLog removeAll.
	userDone2 := Semaphore new.
	userErr2 := nil.
	[
		[ eng compileIRAsync: 'define void @user_job2() { ret void }' name: 'user_job2' optLevel: 2 timeoutMs: 5000 ]
			on: LLVMOrcError
			do: [ :ex | userErr2 := ex ].
		userDone2 signal ] fork.

	deadline := Time millisecondClockValue + 1000.
	[
		(eng instVarNamed: #inFlightAsyncJobs) isEmpty
			and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 5) wait ].
	self assert: (eng instVarNamed: #inFlightAsyncJobs) size equals: 1.
	userHandle2 := (eng instVarNamed: #inFlightAsyncJobs) keys anyOne.

	self assert: (eng enqueueForTierUp: cm).
	eng enableAutoCompileOnIdleWithBudget: 1 delayMs: 20.
	deadline := Time millisecondClockValue + 1500.
	[
		(eng instVarNamed: #idleInFlightAsyncJobs) isEmpty
			and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 5) wait ].
	self assert: (eng instVarNamed: #idleInFlightAsyncJobs) size equals: 1.
	idleHandle2 := (eng instVarNamed: #idleInFlightAsyncJobs) keys anyOne.

	eng handleSessionShutDown: true.
	self deny: (userDone2 waitTimeoutMilliseconds: 1000).
	self assert: userErr2 notNil.
	self assert: (userErr2 messageText asLowercase includesSubstring: 'cancel').
	self assert: (eng mockCancelLog includes: userHandle2).
	self assert: (eng mockCancelLog includes: idleHandle2).
	self assert: (eng instVarNamed: #inFlightAsyncJobs) isEmpty.
	self assert: (eng instVarNamed: #idleInFlightAsyncJobs) isEmpty.
	self deny: eng isAutoCompileOnIdleEnabled.
	semCountAfter := Smalltalk externalObjects count: [ :each | each notNil ].
	self assert: semCountAfter equals: semCountBefore
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testAsyncTimeoutAndTerminationCancelBeforeUnregisteringSemaphore [

	| eng semCountBefore semCountAfter caught freshSem freshIdx proc deadline |
	eng := self newMockEngineAvailable: true.
	eng class addInstVarNamed: #mockNextHandle.
	eng class addInstVarNamed: #mockSemaIndexByHandle.
	eng class addInstVarNamed: #mockSemRegisteredAtCancel.
	eng class addInstVarNamed: #mockCancelledHandles.
	eng class addInstVarNamed: #mockReadyHandle.
	eng class compile: 'primitiveCacheStats ^ #(false '''' 0 0 0 0 0)'.
	eng class compile: 'primitiveCompileAsync: ir name: n opt: o semaphoreIndex: idx
	| h |
	mockNextHandle := mockNextHandle + 1.
	h := mockNextHandle.
	mockSemaIndexByHandle at: h put: idx.
	^ h'.
	eng class compile: 'primitivePollAsync: handle
	mockReadyHandle = handle ifTrue: [ ^ #(1 505 nil false) ].
	(mockCancelledHandles includes: handle) ifTrue: [ ^ #(-2 nil nil false) ].
	^ #(0 nil nil false)'.
	eng class compile: 'primitiveCancelAsync: handle
	| idx extSem |
	idx := mockSemaIndexByHandle at: handle ifAbsent: [ nil ].
	extSem := (idx notNil and: [ idx >= 1 and: [ idx <= Smalltalk externalObjects size ] ])
		          ifTrue: [ Smalltalk externalObjects at: idx ]
		          ifFalse: [ nil ].
	mockSemRegisteredAtCancel at: handle put: (extSem isKindOf: Semaphore).
	"Simulate C++ plugin zeroing job.sema_index under mutex on cancel so no late signal can fire"
	mockSemaIndexByHandle at: handle put: 0.
	mockCancelledHandles add: handle.
	^ true'.
	eng class compile: 'mockSemRegisteredAtCancel ^ mockSemRegisteredAtCancel'.
	eng class compile: 'mockCancelledHandles ^ mockCancelledHandles'.
	eng class compile: 'mockSemaIndexByHandle ^ mockSemaIndexByHandle'.
	eng instVarNamed: #mockNextHandle put: 200.
	eng instVarNamed: #mockSemaIndexByHandle put: Dictionary new.
	eng instVarNamed: #mockSemRegisteredAtCancel put: Dictionary new.
	eng instVarNamed: #mockCancelledHandles put: Set new.
	eng instVarNamed: #mockReadyHandle put: nil.

	semCountBefore := Smalltalk externalObjects count: [ :each | each notNil ].

	"1. Timeout path: cancelAsyncJob: runs BEFORE Smalltalk unregisterExternalObject: sem,
	    cleans up tracking & external semaphore table, and leaves freshly registered semaphores uncorrupted."
	caught := nil.
	[ eng compileIRAsync: 'define void @slow() { ret void }' name: 'slow' optLevel: 2 timeoutMs: 25 ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught messageText asLowercase includesSubstring: 'timed out').
	self assert: (eng mockCancelledHandles includes: 201).
	self
		assert: (eng mockSemRegisteredAtCancel at: 201 ifAbsent: [ false ])
		description: 'cancelAsyncJob: must run BEFORE Smalltalk unregisterExternalObject: sem in ensure:'.
	self assert: (eng mockSemaIndexByHandle at: 201) equals: 0.
	self assert: (eng instVarNamed: #inFlightAsyncJobs) isEmpty.
	semCountAfter := Smalltalk externalObjects count: [ :each | each notNil ].
	self assert: semCountAfter equals: semCountBefore.

	"Verify a freshly registered semaphore (reusing any freed external object slot) receives no spurious signal"
	freshSem := Semaphore new.
	freshIdx := Smalltalk registerExternalObject: freshSem.
	self assert: (freshIdx isInteger and: [ freshIdx > 0 ]).
	[ self assert: (freshSem waitTimeoutMilliseconds: 25) ]
		ensure: [ Smalltalk unregisterExternalObject: freshSem ].
	self assert: (Smalltalk externalObjects count: [ :each | each notNil ]) equals: semCountBefore.

	"2. Process termination path mid-wait: ensure: still cancels BEFORE unregistering external semaphore"
	proc := [
		eng compileIRAsync: 'define void @term() { ret void }' name: 'term' optLevel: 2 timeoutMs: 5000 ]
		        fork.
	deadline := Time millisecondClockValue + 1000.
	[
		(eng instVarNamed: #inFlightAsyncJobs) isEmpty
			and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 5) wait ].
	self assert: ((eng instVarNamed: #inFlightAsyncJobs) includesKey: 202).

	proc terminate.
	deadline := Time millisecondClockValue + 1000.
	[ proc isTerminated not and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 5) wait ].
	self assert: proc isTerminated.
	self assert: (eng mockCancelledHandles includes: 202).
	self
		assert: (eng mockSemRegisteredAtCancel at: 202 ifAbsent: [ false ])
		description: 'On process termination, cancelAsyncJob: must still run BEFORE unregisterExternalObject:'.
	self assert: (eng instVarNamed: #inFlightAsyncJobs) isEmpty.
	self assert: (Smalltalk externalObjects count: [ :each | each notNil ]) equals: semCountBefore.

	freshSem := Semaphore new.
	freshIdx := Smalltalk registerExternalObject: freshSem.
	[ self assert: (freshSem waitTimeoutMilliseconds: 25) ]
		ensure: [ Smalltalk unregisterExternalObject: freshSem ].
	self assert: (Smalltalk externalObjects count: [ :each | each notNil ]) equals: semCountBefore.

	"3. Ready poll path: poll + activeUnits tracking happen atomically in one lock critical: block"
	eng instVarNamed: #mockReadyHandle put: 203.
	self assert: (eng compileIRAsync: 'define void @ok() { ret void }' name: 'ok' optLevel: 2 timeoutMs: 1000) handle equals: 505.
	self assert: ((eng instVarNamed: #activeUnits) includesKey: 505).
	self assert: (eng instVarNamed: #inFlightAsyncJobs) isEmpty.
	self assert: (Smalltalk externalObjects count: [ :each | each notNil ]) equals: semCountBefore
]

{ #category : 'tests - live' }
LLVMOrcAsyncAndCacheTest >> testDiskObjectCacheHitAndClear [

	| cacheDir cls obj cm inst1 inst2 inst3 stats0 stats1 stats2 objFiles removed statsAfter |
	self skipUnlessAsyncPluginAvailable.
	engine enable.

	cacheDir := self newTempCacheDir.
	cls := self newTempClassNamed: #LLVMOrcDiskCacheFixture.
	cls compile: 'cachedSum: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (i * 2).
		i := i + 1 ].
	^ s'.
	cm := cls >> #cachedSum:.
	obj := cls new.

	[
		engine enableDiskCacheIn: cacheDir pathString.
		engine diskCacheMaxMB: 64.
		engine clearDiskCache.

		stats0 := engine cacheStats.
		self assert: (stats0 at: #enabled).
		self assert: ((stats0 at: #cacheDir) includesSubstring: cacheDir basename).
		self assert: (stats0 at: #entryCount) equals: 0.

		"1. Cold compile -> cache miss + store"
		inst1 := engine compileAndInstall: cm optLevel: 2.
		installedUnits add: inst1 unit.
		self assert: (obj cachedSum: 50) equals: 2550.
		self assert: inst1 hits >= 1.

		stats1 := engine cacheStats.
		self assert: (stats1 at: #misses) >= 1.
		self assert: (stats1 at: #stores) >= 1.
		self assert: (stats1 at: #entryCount) >= 1.
		self assert: (stats1 at: #bytesOnDisk) > 0.

		"2. Retire & recompile exact same method -> cache hit"
		inst1 retire.
		engine reclaim.
		inst2 := engine compileAndInstall: cm optLevel: 2.
		installedUnits add: inst2 unit.
		self assert: (obj cachedSum: 50) equals: 2550.
		self assert: inst2 hits >= 1.

		stats2 := engine cacheStats.
		self assert: (stats2 at: #hits) > (stats1 at: #hits).
		self assert: (stats2 at: #hits) >= 1.

		"3. Corrupt .orcobj file on disk -> safely ignored and rebuilt"
		objFiles := cacheDir allChildren select: [ :f |
			            f isFile and: [ f basename endsWith: '.orcobj' ] ].
		objFiles ifEmpty: [ objFiles := cacheDir allChildren select: #isFile ].
		self assert: objFiles isNotEmpty.
		objFiles do: [ :f |
			f ensureDelete.
			f binaryWriteStreamDo: [ :ws | ws nextPutAll: #[ 16rDE 16rAD 16rBE 16rEF 1 2 3 ] ] ].

		inst2 retire.
		engine reclaim.
		inst3 := engine compileAndInstall: cm optLevel: 2.
		installedUnits add: inst3 unit.
		self assert: (obj cachedSum: 50) equals: 2550.
		self assert: inst3 hits >= 1.

		"4. Clear disk cache removes entries"
		removed := engine clearDiskCache.
		self assert: removed >= 1.
		statsAfter := engine cacheStats.
		self assert: (statsAfter at: #entryCount) equals: 0 ]
		ensure: [
			[ engine disableDiskCache ] on: Error do: [ :ignore | ] ]
]

{ #category : 'tests' }
LLVMOrcAsyncAndCacheTest >> testEveryCompilationTracksItsUnit [
	"Each way to compile answers a unit that the engine tracks as active, so that #retireAll and #activeUnits find it. Units of uFFI stubs are marked."

	| eng uffiIR |
	eng := self newMockEngineAvailable: true.
	eng class
		compile: 'isEnabled ^ true';
		compile: 'primitiveCompile: ir name: name opt: opt ^ 1';
		compile: 'primitiveCompileBitcode: bitcode name: name opt: opt ^ 2';
		compile: 'primitiveCompileAsync: ir name: name opt: opt semaphoreIndex: index ^ 30';
		compile: 'primitivePollAsync: job ^ #( 1 3 nil )';
		compile: 'primitiveCompilePrimitive: ir symbol: symbol name: name opt: opt ^ 4';
		compile: 'primitiveInstallGenericDispatcherId: id epoch: epoch ir: ir symbol: symbol opt: opt ^ 5'.
	uffiIR := 'ir !llvmir.orc.uffi'.
	{
		{ [ eng compileIR: 'ir' name: 'a' optLevel: 1 ]. 1. 'a'. false }.
		{ [ eng compileIR: uffiIR name: 'a' optLevel: 1 ]. 1. 'a'. true }.
		{ [ eng compileBitcode: #[ 1 ] name: 'b' optLevel: 1 ]. 2. 'b'. false }.
		{ [ eng compileIRAsync: 'ir' name: 'c' optLevel: 1 ]. 3. 'c'. false }.
		{ [ eng compileIRAsync: uffiIR name: 'c' optLevel: 1 ]. 3. 'c'. true }.
		{ [ eng compilePrimitiveIR: 'ir' symbol: 's' name: nil optLevel: 1 ]. 4. 'live_prim_s'. false }.
		{ [ eng installGenericDispatcherId: 7 epoch: 8 ir: 'ir' symbol: 's' optLevel: 1 ]. 5. 'gd_7_e8'. false } }
		do: [ :case |
			| unit |
			unit := case first value.
			self assert: unit handle equals: case second.
			self assert: unit name equals: case third.
			self assert: unit optLevel equals: 1.
			self assert: unit isUffiStub equals: case fourth.
			self assert: (eng activeUnits identityIncludes: unit) ]
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testIdlePromoteUsesAsyncCompileWithoutHoldingLock [

	| eng cls cm asyncCalls lockWasFreeDuringAsync summary |
	eng := self newMockEngineAvailable: true.
	eng class addInstVarNamed: #asyncCalls.
	eng class addInstVarNamed: #lockWasFree.
	eng class compile: 'isEnabled ^ true'.
	eng class compile: 'primitiveCacheStats ^ #(false '''' 0 0 0 0 0)'.
	eng class compile: 'compileAndInstallAsync: aCompiledMethod optLevel: optLevel
	| done probe |
	asyncCalls add: aCompiledMethod.
	done := Semaphore new.
	probe := false.
	[
		self lock critical: [ probe := true ].
		done signal ] forkAt: Processor activePriority + 1.
	done waitTimeoutMilliseconds: 500.
	lockWasFree := probe.
	^ nil'.
	eng class compile: 'asyncCalls ^ asyncCalls'.
	eng class compile: 'lockWasFree ^ lockWasFree'.
	eng instVarNamed: #asyncCalls put: OrderedCollection new.
	eng instVarNamed: #lockWasFree put: false.

	cls := self newTempClassNamed: #LLVMOrcIdleAsyncPromoteFixture.
	cls compile: 'work: x ^ x + 1'.
	cm := cls >> #work:.

	self assert: eng isAsyncCompileSupported.
	self assert: eng useAsyncCompile.
	self assert: (eng enqueueForTierUp: cm).

	summary := eng processPendingTierUps: 1.
	asyncCalls := eng asyncCalls.
	lockWasFreeDuringAsync := eng lockWasFree.
	self assert: (asyncCalls includes: cm).
	self assert: lockWasFreeDuringAsync description: 'Engine lock must NOT be held during async compilation'.
	self assert: (summary at: #skipped) equals: 1.
	self assert: (summary at: #failed) equals: 0
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testOlderPluginFallbackToSyncCompile [

	| eng syncCalls unit semCountBefore semCountAfter cStats |
	eng := self newMockEngineAvailable: true.
	eng class addInstVarNamed: #syncCalls.
	eng class compile: 'primitiveCacheStats
	LLVMOrcError signalPrimitive: ''primitiveCacheStats'' errorCode: #''not found'' pluginMessage: '''''.
	eng class compile: 'primitiveClearCache
	LLVMOrcError signalPrimitive: ''primitiveClearCache'' errorCode: #''not found'' pluginMessage: '''''.
	eng class compile: 'primitiveCompileAsync: ir name: n opt: o semaphoreIndex: idx
	LLVMOrcError signalPrimitive: ''primitiveCompileAsync'' errorCode: #''not found'' pluginMessage: '''''.
	eng class compile: 'compileIR: ir name: n optLevel: o
	syncCalls add: { ir. n. o }.
	^ LLVMOrcCodeUnit engine: self handle: 77 name: n optLevel: o'.
	eng class compile: 'syncCalls ^ syncCalls'.
	eng instVarNamed: #syncCalls put: OrderedCollection new.

	self deny: eng isAsyncCompileSupported.
	self deny: eng useAsyncCompile.
	cStats := eng cacheStats.
	self deny: (cStats at: #enabled).
	self assert: (cStats at: #entryCount) equals: 0.
	self assert: eng clearDiskCache equals: 0.

	semCountBefore := Smalltalk externalObjects count: [ :each | each notNil ].
	unit := eng compileIRAsync: 'define void @f() { ret void }' name: 'f' optLevel: 2.
	semCountAfter := Smalltalk externalObjects count: [ :each | each notNil ].

	self assert: unit handle equals: 77.
	self assert: eng syncCalls size equals: 1.
	self assert: (eng syncCalls first at: 2) equals: 'f'.
	self assert: semCountAfter equals: semCountBefore
]

{ #category : 'tests - live' }
LLVMOrcAsyncAndCacheTest >> testPerfAndGdbOptionsToggle [

	| cls cm lowering artifact unit prevEnabled |
	self skipUnlessAsyncPluginAvailable.
	unit := nil.
	prevEnabled := engine isEnabled.
	[
		engine enable.
		"Before the first JIT compilation in a fresh VM session, toggling perf/gdb succeeds;
		 if an earlier test already initialized LLJIT, post-init rejection is verified below."
		[
			engine enablePerfSupport: true.
			engine enablePerfSupport: false.
			engine enableGdbSupport: true.
			engine enableGdbSupport: false ]
			on: LLVMOrcError
			do: [ :ignore | ].

		"Ensure LLJIT has been initialized via a minimal valid JIT compilation."
		cls := self newTempClassNamed: #LLVMOrcPerfGdbFixture.
		cls compile: 'probePerfGdb: x ^ x + 1'.
		cm := cls >> #probePerfGdb:.
		lowering := LLVMAOTSliceLowering new
			            targetLayout: engine vmLayout;
			            yourself.
		artifact := lowering lowerMethod: cm.
		unit := engine
			        compileIR: artifact irString
			        name: artifact functionName
			        optLevel: 0.
		self assert: unit isValid.

		"After JIT initialization, setting 'perf' or 'gdb' must raise LLVMOrcError instead of silently succeeding."
		self should: [ engine enablePerfSupport: true ] raise: LLVMOrcError.
		self should: [ engine enableGdbSupport: true ] raise: LLVMOrcError ]
		ensure: [
			unit ifNotNil: [ [ unit retire ] on: Error do: [ :ignore | ] ].
			[ engine enablePerfSupport: false ] on: Error do: [ :ignore | ].
			[ engine enableGdbSupport: false ] on: Error do: [ :ignore | ].
			[ engine enable: prevEnabled ] on: Error do: [ :ignore | ] ]
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testUnsupportedOperationNotMisclassifiedAsPrimitiveNotFound [

	| eng freshEng errNotFound errUnsupportedPoison errUnsupportedEmpty errNilEmpty errNilMsg errBadArg caught clearCaught |
	eng := self newMockEngineAvailable: true.
	eng class addInstVarNamed: #syncCalls.
	eng class compile: 'primitiveCacheStats ^ #(false '''' 0 0 0 0 0)'.
	eng class compile: 'primitiveCompileAsync: ir name: n opt: o semaphoreIndex: idx
	LLVMOrcError
		signalPrimitive: ''primitiveCompileAsync''
		errorCode: #''unsupported operation''
		pluginMessage: ''LLVMOrcPlugin is poisoned after an LLVM fatal error; restart the VM'''.
	eng class compile: 'primitiveClearCache
	LLVMOrcError
		signalPrimitive: ''primitiveClearCache''
		errorCode: #''unsupported operation''
		pluginMessage: ''LLVMOrcPlugin is poisoned'''.
	eng class compile: 'compileIR: ir name: n optLevel: o
	syncCalls add: { ir. n. o }.
	^ LLVMOrcCodeUnit engine: self handle: 88 name: n optLevel: o'.
	eng class compile: 'syncCalls ^ syncCalls'.
	eng instVarNamed: #syncCalls put: OrderedCollection new.

	"1. Direct isPrimitiveNotFoundError: classification checks"
	errNotFound := LLVMOrcError new
		               primitiveName: 'primitiveCompileAsync';
		               errorCode: #'not found';
		               pluginMessage: '';
		               yourself.
	errUnsupportedPoison := LLVMOrcError new
		                        primitiveName: 'primitiveCompileAsync';
		                        errorCode: #'unsupported operation';
		                        pluginMessage: 'LLVMOrcPlugin is poisoned after an LLVM fatal error; restart the VM';
		                        yourself.
	errUnsupportedEmpty := LLVMOrcError new
		                       primitiveName: 'primitiveCompileAsync';
		                       errorCode: #'unsupported operation';
		                       pluginMessage: '';
		                       yourself.
	errNilEmpty := LLVMOrcError new
		               primitiveName: 'primitiveCompileAsync';
		               errorCode: nil;
		               pluginMessage: '';
		               yourself.
	errNilMsg := LLVMOrcError new
		             primitiveName: 'primitiveCompileAsync';
		             errorCode: nil;
		             pluginMessage: 'generic failure';
		             yourself.
	errBadArg := LLVMOrcError new
		             primitiveName: 'primitiveCompileAsync';
		             errorCode: #'bad argument';
		             pluginMessage: '';
		             yourself.

	self assert: (eng isPrimitiveNotFoundError: errNotFound).
	self deny: (eng isPrimitiveNotFoundError: errUnsupportedPoison).
	self deny: (eng isPrimitiveNotFoundError: errUnsupportedEmpty).
	self deny: (eng isPrimitiveNotFoundError: errNilEmpty).
	self deny: (eng isPrimitiveNotFoundError: errNilMsg).
	self deny: (eng isPrimitiveNotFoundError: errBadArg).
	self deny: (eng isPrimitiveNotFoundError: nil).

	"2. Poisoned #'unsupported operation' must propagate, NOT fall back to sync, and NOT flip cachedAsyncSupported to false"
	self assert: eng isAsyncCompileSupported.
	self assert: (eng instVarNamed: #cachedAsyncSupported) equals: true.

	caught := nil.
	[ eng compileIRAsync: 'define void @f() { ret void }' name: 'f' optLevel: 2 ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: caught errorCode equals: #'unsupported operation'.
	self assert: eng syncCalls isEmpty.
	self assert: (eng instVarNamed: #cachedAsyncSupported) equals: true.
	self assert: eng isAsyncCompileSupported.

	clearCaught := nil.
	[ eng clearDiskCache ]
		on: LLVMOrcError
		do: [ :ex | clearCaught := ex ].
	self assert: clearCaught notNil.
	self assert: clearCaught errorCode equals: #'unsupported operation'.

	"3. Fresh engine seeing #'unsupported operation' during probe must not cache cachedAsyncSupported := false"
	freshEng := self newMockEngineAvailable: true.
	freshEng class compile: 'primitiveCacheStats
	LLVMOrcError signalPrimitive: ''primitiveCacheStats'' errorCode: #''unsupported operation'' pluginMessage: ''poisoned'''.
	self deny: freshEng isAsyncCompileSupported.
	self assert: (freshEng instVarNamed: #cachedAsyncSupported) isNil
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testStaleMethodDetectionAndAsyncAbortBeforeInstall [

	| eng cls cm1 cm2 result |
	eng := self newMockEngineAvailable: true.
	cls := self newTempClassNamed: #LLVMOrcStaleMethodFixture.
	cls compile: 'calc: x ^ x + 1'.
	cm1 := cls >> #calc:.

	"1. Direct isMethodStillCurrent: checks"
	self assert: (eng isMethodStillCurrent: cm1).
	self assert: (eng isMethodStillCurrent: cm1 class: cls selector: #calc:).
	self deny: (eng isMethodStillCurrent: nil).
	self deny: (eng isMethodStillCurrent: 123).

	cls compile: 'calc: x ^ x + 2'.
	cm2 := cls >> #calc:.
	self deny: (eng isMethodStillCurrent: cm1).
	self deny: (eng isMethodStillCurrent: cm1 class: cls selector: #calc:).
	self assert: (eng isMethodStillCurrent: cm2).
	self assert: (eng isMethodStillCurrent: cm2 class: cls selector: #calc:).

	cls removeSelector: #calc:.
	self deny: (eng isMethodStillCurrent: cm2).

	"2. compileAndInstallAsync: aborts & retires unit if method is edited while compiling off-thread"
	cls compile: 'calc: x ^ x + 10'.
	cm1 := cls >> #calc:.

	eng class addInstVarNamed: #retiredUnits.
	eng class addInstVarNamed: #registerCalled.
	eng class addInstVarNamed: #targetClass.
	eng class compile: 'vmLayout ^ LLVMTargetLayout defaultOffline'.
	eng class compile: 'compileIRAsync: ir name: n optLevel: o
	| u |
	u := LLVMOrcCodeUnit engine: self handle: 99 name: n optLevel: o.
	targetClass compile: ''calc: x ^ x + 999''.
	^ u'.
	eng class compile: 'retireCodeUnit: aCodeUnit
	retiredUnits add: aCodeUnit.
	aCodeUnit markRetired.
	^ 0'.
	eng class compile: 'registerUnit: u entry: e method: m flags: f artifact: a
	registerCalled := true.
	^ nil'.
	eng class compile: 'retiredUnits ^ retiredUnits'.
	eng class compile: 'registerCalled ^ registerCalled'.
	eng instVarNamed: #retiredUnits put: OrderedCollection new.
	eng instVarNamed: #registerCalled put: false.
	eng instVarNamed: #targetClass put: cls.

	result := eng compileAndInstallAsync: cm1 optLevel: 2.
	self assert: result isNil.
	self deny: eng registerCalled.
	self assert: eng retiredUnits size equals: 1.
	self assert: eng retiredUnits first handle equals: 99.
	self assert: eng retiredUnits first isRetired.
	self assert: eng installsInFlight equals: 0
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testStatusReportIncludesAsyncAndEnabledDiskCache [

	| eng report |
	eng := self newMockEngineAvailable: true.
	eng class compile: 'primitiveInfo ^ #(1 ''23.0.0'' ''x86_64-pc-linux-gnu'' ''generic'' '''' true)'.
	eng class compile: 'primitiveRegistryStats ^ #(0 0 0 0 16 0 1 0 0 0)'.
	eng class compile: 'primitiveCacheStats ^ #(true ''/tmp/mock-orc-cache'' 7 3 3 12345 3)'.

	self assert: eng isAsyncCompileSupported.
	self assert: eng useAsyncCompile.
	report := eng statusReport.
	self assert: (report includesSubstring: 'asyncCompile: true').
	self assert: (report includesSubstring: 'diskCache: enabled').
	self assert: (report includesSubstring: '/tmp/mock-orc-cache').
	self assert: (report includesSubstring: 'entries=3').
	self assert: (report includesSubstring: 'bytes=12345').
	self assert: (report includesSubstring: 'hits=7').
	self assert: (report includesSubstring: 'misses=3').
	self assert: (report includesSubstring: 'stores=3').

	eng useAsyncCompile: false.
	self deny: eng useAsyncCompile.
	self deny: eng shouldUseAsyncCompile.
	report := eng statusReport.
	self assert: (report includesSubstring: 'asyncCompile: false')
]

{ #category : 'tests - unit' }
LLVMOrcAsyncAndCacheTest >> testUnavailablePluginSafeDefaults [

	| eng stats report caught |
	eng := self newMockEngineAvailable: false.

	self deny: eng isAsyncCompileSupported.
	self deny: eng useAsyncCompile.
	self deny: eng shouldUseAsyncCompile.

	stats := eng cacheStats.
	self assert: (stats isKindOf: Dictionary).
	self deny: (stats at: #enabled).
	self assert: (stats at: #cacheDir) equals: ''.
	self assert: (stats at: #hits) equals: 0.
	self assert: (stats at: #misses) equals: 0.
	self assert: (stats at: #stores) equals: 0.
	self assert: (stats at: #bytesOnDisk) equals: 0.
	self assert: (stats at: #entryCount) equals: 0.

	self assert: eng clearDiskCache equals: 0.

	caught := nil.
	[ eng compileIRAsync: 'define void @f() { ret void }' name: 'f' optLevel: 2 ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught messageText asLowercase includesSubstring: 'not available').

	report := eng statusReport.
	self assert: (report includesSubstring: 'LLVMOrcEngine: unavailable').
	self assert: (report includesSubstring: 'asyncCompile: false')
]

{ #category : 'tests' }
LLVMOrcAsyncAndCacheTest >> testAsyncCompilationWorksInAForkedChild [
	"The child has no compiler thread: jobs of the parent must end there and new ones must compile."

	| call source poll pid status units kill |
	self skipUnlessAsyncPluginAvailable.
	Smalltalk os isWindows ifTrue: [ self skip: 'Not for Windows' ].
	engine enable.
	units := OrderedCollection new.
	call := [ :declaration :expression |
	        | unit |
	        unit := engine
		                compilePrimitiveIR: declaration , '
declare i64 @llvmir_prim_stack_value(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @p() {
  %s = alloca i32
  store i32 -1, ptr %s
  %oop = call i64 @llvmir_prim_stack_value(i64 0)
  %a = ashr i64 %oop, 3
  %arg = trunc i64 %a to i32
  ' , expression , '
  %x = sext i32 %r to i64
  %sh = shl i64 %x, 3
  %res = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %res)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}'
		                symbol: 'p'
		                name: 'fork_probe'
		                optLevel: 1.
	        units add: unit ].
	source := 'define i64 @d(ptr %vm, ptr %sp, ptr %fp, i64 %m, i32 %pc) nounwind { ret i64 0 }
!llvmir.aot.entries = !{!0}
!0 = !{!"d", !"0x1", !"0x2", i32 4}'.
	poll := [ :job :pause |
	        | answer count |
	        count := 0.
	        [
	        answer := (engine primitivePollAsync: job) first.
	        answer = 0 and: [ count < 1000 ] ] whileTrue: [
		        count := count + 1.
		        engine invokePrimitiveUnit: pause with: 10000 ].
	        answer ].
	[
	| fork exit wait pause before |
	fork := call value: 'declare i32 @fork()' value: '%r = call i32 @fork()'.
	exit := call value: 'declare void @_exit(i32)' value: '%r = add i32 %arg, 0
  call void @_exit(i32 %arg)'.
	wait := call
		        value: 'declare i32 @waitpid(i32, ptr, i32)'
		        value: '%w = call i32 @waitpid(i32 %arg, ptr %s, i32 1)
  %r = load i32, ptr %s'.
	kill := call value: 'declare i32 @kill(i32, i32)' value: '%r = call i32 @kill(i32 %arg, i32 9)'.
	pause := call
		         value: 'declare i32 @usleep(i32)'
		         value: '%r = call i32 @usleep(i32 %arg)'.
	before := (1 to: 8) collect: [ :i |
		          engine
			          primitiveCompileAsync: source
			          name: 'before_fork'
			          opt: 2
			          semaphoreIndex: 0 ].
	pid := engine invokePrimitiveUnit: fork with: 0.
	pid = 0 ifTrue: [ "the child: never return to the test runner"
		| result |
		result := [
		          ((before collect: [ :job | poll value: job value: pause ])
			           allSatisfy: [ :answer | answer = 1 or: [ answer = -1 ] ])
			          ifFalse: [ 3 ]
			          ifTrue: [
				          (poll
					           value: (engine
							            primitiveCompileAsync: source
							            name: 'after_fork'
							            opt: 0
							            semaphoreIndex: 0)
					           value: pause) = 1
					          ifTrue: [ 42 ]
					          ifFalse: [ 4 ] ] ]
			          on: Error
			          do: [ :ex | ex return: 5 ].
		engine invokePrimitiveUnit: exit with: result ].
	self assert: pid > 0.
	status := -1.
	1 to: 3000 do: [ :i |
		status = -1 ifTrue: [
			status := engine invokePrimitiveUnit: wait with: pid.
			status = -1 ifTrue: [ engine invokePrimitiveUnit: pause with: 10000 ] ] ].
	self assert: status >> 8 equals: 42.
	before do: [ :job | self assert: (poll value: job value: pause) equals: 1 ] ] ensure: [
		(pid isNotNil and: [ pid > 0 and: [ status = -1 ] ]) ifTrue: [
			engine invokePrimitiveUnit: kill with: pid ].
		units do: [ :each | engine retireCodeUnit: each ] ]
]

{ #category : 'tests - live' }
LLVMOrcAsyncAndCacheTest >> testCacheDirectoryOfOtherUsersIsRefused [

	| dir chmod mode refused |
	self skipUnlessAsyncPluginAvailable.
	Smalltalk os isWindows ifTrue: [ self skip: 'Not for Windows' ].
	engine enable.
	chmod := [ :modeString :aDir |
	         self assert: (LibC runCommand: 'chmod ' , modeString , ' "' , aDir pathString , '"') equals: 0 ].
	mode := [ :aDir | aDir permissions asString ].
	refused := [ :aDir |
	           [ engine enableDiskCacheIn: aDir. false ]
		           on: LLVMOrcError
		           do: [ :ex | ex return: true ] ].

	dir := self newTempCacheDir.
	self assert: (engine enableDiskCacheIn: dir / 'a' / 'b').
	self assert: (mode value: dir) equals: 'rwx------'.
	self assert: (mode value: dir / 'a' / 'b') equals: 'rwx------'.

	"Writable by the group: refused, and not changed"
	chmod value: '770' value: dir / 'a' / 'b'.
	self assert: (refused value: dir / 'a' / 'b').
	self assert: (mode value: dir / 'a' / 'b') equals: 'rwxrwx---'.
	chmod value: '707' value: dir / 'a' / 'b'.
	self assert: (refused value: dir / 'a' / 'b').
	chmod value: '700' value: dir / 'a' / 'b'.
	self assert: (engine enableDiskCacheIn: dir / 'a' / 'b').

	"A parent in which everybody can rename"
	chmod value: '777' value: dir.
	self assert: (refused value: dir / 'a' / 'b').
	chmod value: '1777' value: dir.
	self assert: (engine enableDiskCacheIn: dir / 'a' / 'b').
	engine disableDiskCache
]

{ #category : 'tests - live' }
LLVMOrcAsyncAndCacheTest >> testOldTemporaryFilesOfTheCacheAreCountedAndRemoved [
	"They stay when a VM is killed while it writes."

	| dir write cls old young stats |
	self skipUnlessAsyncPluginAvailable.
	Smalltalk os isWindows ifTrue: [ self skip: 'Not for Windows' ].
	engine enable.
	dir := self newTempCacheDir.
	self assert: (engine enableDiskCacheIn: dir).
	write := [ :name |
	         (dir / name) binaryWriteStreamDo: [ :s |
		         s nextPutAll: (ByteArray new: 1000) ].
	         dir / name ].
	old := write value: 'aa.orcobj.tmp.1.1'.
	young := write value: 'bb.orcobj.tmp.1.2'.
	self assert: (LibC runCommand: 'touch -t 202001010000 "' , old pathString , '"') equals: 0.
	stats := engine cacheStats.
	self assert: (stats at: #bytesOnDisk) equals: 2000.
	self assert: (stats at: #entryCount) equals: 0.

	cls := self newTempClassNamed: #LLVMOrcTempFileProbe.
	cls compile: 'twice: n ^ n + n'.
	installedUnits add: (engine compileAndInstall: cls >> #twice:) unit.
	self assert: (engine cacheStats at: #entryCount) equals: 1.
	self deny: old exists.
	self assert: young exists.
	engine clearDiskCache.
	self deny: young exists.
	engine disableDiskCache
]

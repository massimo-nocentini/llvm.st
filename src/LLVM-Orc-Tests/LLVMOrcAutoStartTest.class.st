"
I verify snapshot-safe `shutDown:` and opt-in co-bootstrapped `autoStartOnResume` / `autoStartIdleOnResume` lifecycle behavior on `LLVMOrcEngine`, including `configureCoBootstrappedDefaults`, `PHARO_LLVM_ORC=0` kill-switch suppression, headless vs interactive / `PHARO_LLVM_ORC_IDLE=1` idle-worker gating, graceful inertness when `LLVMOrcPlugin` is unavailable, `statusReport` output, and live auto-enable when `LLVMOrcPlugin` is present.
"
Class {
	#name : 'LLVMOrcAutoStartTest',
	#superclass : 'TestCase',
	#instVars : [
		'temporaryClasses',
		'temporaryEngines',
		'savedEnvOrc',
		'savedEnvOrcIdle',
		'hadEnvOrc',
		'hadEnvOrcIdle',
		'wasDefaultEnabled',
		'wasDefaultAutoCompile',
		'wasDefaultAutoTierUp',
		'wasDefaultAutoStart',
		'wasDefaultAutoStartIdle',
		'wasDefaultIdleRunning'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMOrcAutoStartTest >> newMockEngineAvailable: availBool interactive: interactiveBool [
	"Create an anonymous LLVMOrcEngine subclass with controllable availability, interactivity, and enable call recording."

	| cls eng |
	cls := LLVMOrcEngine newAnonymousSubclass.
	cls addInstVarNamed: #mockAvailable.
	cls addInstVarNamed: #mockInteractive.
	cls addInstVarNamed: #mockEnabled.
	cls addInstVarNamed: #enableCallCount.
	cls compile: 'isAvailable ^ mockAvailable == true'.
	cls compile: 'isInteractiveSession ^ mockInteractive == true'.
	cls compile: 'enable: aBoolean
	enableCallCount := (enableCallCount ifNil: [ 0 ]) + 1.
	mockEnabled := aBoolean == true.
	^ mockEnabled'.
	cls compile: 'isEnabled ^ mockEnabled == true'.
	cls compile: 'enableCallCount ^ enableCallCount ifNil: [ 0 ]'.
	cls compile: 'mockInteractive: aBool mockInteractive := aBool == true'.
	cls compile: 'mockAvailable: aBool mockAvailable := aBool == true'.
	cls compile: 'resetMockCalls enableCallCount := 0. mockEnabled := false'.
	eng := cls new.
	eng instVarNamed: #mockAvailable put: availBool.
	eng instVarNamed: #mockInteractive put: interactiveBool.
	eng instVarNamed: #mockEnabled put: false.
	eng instVarNamed: #enableCallCount put: 0.
	temporaryEngines add: eng.
	^ eng
]

{ #category : 'helpers' }
LLVMOrcAutoStartTest >> newTempClassNamed: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		old removeFromSystem ].
	cls := (Object << aSymbol package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMOrcAutoStartTest >> removeEnvVar: aKey [

	[ OSEnvironment current removeKey: aKey ]
		on: Error
		do: [ :ignore | ]
]

{ #category : 'helpers' }
LLVMOrcAutoStartTest >> setEnvVar: aKey to: aValueString [

	OSEnvironment current at: aKey put: aValueString
]

{ #category : 'running' }
LLVMOrcAutoStartTest >> setUp [

	| def |
	super setUp.
	temporaryClasses := OrderedCollection new.
	temporaryEngines := OrderedCollection new.
	hadEnvOrc := false.
	savedEnvOrc := nil.
	[
		savedEnvOrc := OSEnvironment current at: 'PHARO_LLVM_ORC'.
		hadEnvOrc := true ]
		on: Error
		do: [ :ignore | hadEnvOrc := false ].
	hadEnvOrcIdle := false.
	savedEnvOrcIdle := nil.
	[
		savedEnvOrcIdle := OSEnvironment current at: 'PHARO_LLVM_ORC_IDLE'.
		hadEnvOrcIdle := true ]
		on: Error
		do: [ :ignore | hadEnvOrcIdle := false ].
	def := LLVMOrcEngine default.
	wasDefaultEnabled := def isEnabled.
	wasDefaultAutoCompile := def autoCompilePragmas.
	wasDefaultAutoTierUp := def autoTierUp.
	wasDefaultAutoStart := def autoStartOnResume.
	wasDefaultAutoStartIdle := def autoStartIdleOnResume.
	wasDefaultIdleRunning := def isAutoCompileOnIdleEnabled.
	[ def disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	def autoCompilePragmas: false.
	def autoTierUp: false
]

{ #category : 'running' }
LLVMOrcAutoStartTest >> tearDown [

	| def |
	hadEnvOrc
		ifTrue: [ [ self setEnvVar: 'PHARO_LLVM_ORC' to: savedEnvOrc ] on: Error do: [ :ignore | ] ]
		ifFalse: [ self removeEnvVar: 'PHARO_LLVM_ORC' ].
	hadEnvOrcIdle
		ifTrue: [ [ self setEnvVar: 'PHARO_LLVM_ORC_IDLE' to: savedEnvOrcIdle ] on: Error do: [ :ignore | ] ]
		ifFalse: [ self removeEnvVar: 'PHARO_LLVM_ORC_IDLE' ].

	temporaryEngines ifNotNil: [
		temporaryEngines reverseDo: [ :eng |
			[ eng disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
			[ eng retireAll ] on: Error do: [ :ignore | ].
			[ eng uninstallSystemHooks ] on: Error do: [ :ignore | ] ] ].

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].

	def := LLVMOrcEngine default.
	[ def disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	wasDefaultAutoStart == true
		ifTrue: [ def enableAutoStartOnResumeWithIdle: wasDefaultAutoStartIdle == true ]
		ifFalse: [ def disableAutoStartOnResume ].
	def autoCompilePragmas: wasDefaultAutoCompile == true.
	def autoTierUp: wasDefaultAutoTierUp == true.
	LLVMOrcEngine isAvailable ifTrue: [
		[ def reclaim ] on: Error do: [ :ignore | ].
		[ def enable: wasDefaultEnabled == true ] on: Error do: [ :ignore | ] ].
	wasDefaultIdleRunning == true ifTrue: [
		[ def enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testConfigureCoBootstrappedDefaultsAndFlagAccessors [

	| eng |
	eng := LLVMOrcEngine new.
	temporaryEngines add: eng.

	"Fresh engine is strictly opt-in (all auto-start flags default false)"
	self deny: eng autoStartOnResume.
	self deny: eng isAutoStartOnResumeEnabled.
	self deny: eng autoStartIdleOnResume.
	self deny: eng isAutoStartIdleOnResumeEnabled.
	self deny: eng autoCompilePragmas.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	"Explicit enable / disable accessors"
	eng enableAutoStartOnResume.
	self assert: eng autoStartOnResume.
	self assert: eng isAutoStartOnResumeEnabled.
	self deny: eng autoStartIdleOnResume.

	eng enableAutoStartOnResumeWithIdle: true.
	self assert: eng autoStartOnResume.
	self assert: eng autoStartIdleOnResume.
	self assert: eng isAutoStartIdleOnResumeEnabled.

	eng enableAutoStartOnResumeWithIdle: false.
	self assert: eng autoStartOnResume.
	self deny: eng autoStartIdleOnResume.

	eng disableAutoStartOnResume.
	self deny: eng autoStartOnResume.
	self deny: eng autoStartIdleOnResume.

	"configureCoBootstrappedDefaults turns the auto-start off, whatever it was, and has no side effects"
	eng enableAutoStartOnResumeWithIdle: true.
	eng configureCoBootstrappedDefaults.
	self deny: eng autoStartOnResume.
	self deny: eng isAutoStartOnResumeEnabled.
	self deny: eng autoStartIdleOnResume.
	self deny: eng isAutoStartIdleOnResumeEnabled.
	self assert: eng autoCompilePragmas.
	self assert: (eng instVarNamed: #hooksInstalled) equals: true.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.
	self assert: (eng instVarNamed: #cachedAvailable) isNil
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testHandleSessionShutDownStopsIdleWorkerPreservingPreferences [

	| eng |
	eng := LLVMOrcEngine new.
	temporaryEngines add: eng.
	eng configureCoBootstrappedDefaults.
	eng enableAutoStartOnResumeWithIdle: true.
	eng enableAutoCompileOnIdleWithBudget: 2 delayMs: 20.
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) notNil.

	eng handleSessionShutDown: true.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.
	self assert: eng autoStartOnResume.
	self assert: eng autoStartIdleOnResume.
	self assert: eng autoCompilePragmas.

	"Also verify shutDown: delegation"
	eng enableAutoCompileOnIdleWithBudget: 2 delayMs: 20.
	self assert: eng isAutoCompileOnIdleEnabled.
	eng shutDown: false.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.
	self assert: eng autoStartOnResume.
	self assert: eng autoStartIdleOnResume.
	self assert: eng autoCompilePragmas
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testHandleSessionStartUpHeadlessVsInteractiveAndIdleEnvGating [

	| eng |
	self removeEnvVar: 'PHARO_LLVM_ORC'.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.

	eng := self newMockEngineAvailable: true interactive: false.
	eng configureCoBootstrappedDefaults.
	eng enableAutoStartOnResumeWithIdle: true.

	"1. Headless without PHARO_LLVM_ORC_IDLE=1: plugin enabled, NO idle worker spawned"
	eng handleSessionStartUp.
	self assert: eng enableCallCount equals: 1.
	self assert: eng isEnabled.
	self assert: eng autoCompilePragmas.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	"2. Headless WITH PHARO_LLVM_ORC_IDLE=1: plugin enabled AND idle worker started"
	eng resetMockCalls.
	self setEnvVar: 'PHARO_LLVM_ORC_IDLE' to: '1'.
	eng handleSessionStartUp.
	self assert: eng enableCallCount equals: 1.
	self assert: eng isEnabled.
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) notNil.
	eng handleSessionShutDown: true.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.

	"3. Interactive session: plugin enabled AND idle worker started"
	eng resetMockCalls.
	eng mockInteractive: true.
	eng handleSessionStartUp.
	self assert: eng enableCallCount equals: 1.
	self assert: eng isEnabled.
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) notNil.
	eng handleSessionShutDown: true.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	"4. Interactive with autoStartIdleOnResume = false: plugin enabled, NO idle worker"
	eng resetMockCalls.
	eng enableAutoStartOnResumeWithIdle: false.
	eng handleSessionStartUp.
	self assert: eng enableCallCount equals: 1.
	self assert: eng isEnabled.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	"5. autoStartOnResume = false: startup does not enable plugin or start idle worker"
	eng resetMockCalls.
	eng disableAutoStartOnResume.
	eng handleSessionStartUp.
	self assert: eng enableCallCount equals: 0.
	self deny: eng isEnabled.
	self deny: eng isAutoCompileOnIdleEnabled
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testHandleSessionStartUpKillSwitchAndUnavailableInertness [

	| eng unavailEng |
	"1. Kill switch PHARO_LLVM_ORC=0 suppresses the opted-in handleSessionStartUp activation, also with PHARO_LLVM_ORC_IDLE=1"
	self setEnvVar: 'PHARO_LLVM_ORC' to: '0'.
	self setEnvVar: 'PHARO_LLVM_ORC_IDLE' to: '1'.
	eng := self newMockEngineAvailable: true interactive: true.
	eng configureCoBootstrappedDefaults.
	self assert: eng enableCallCount equals: 0.
	self deny: eng isEnabled.
	eng handleSessionStartUp.
	self assert: eng enableCallCount equals: 0.
	self deny: eng isAutoCompileOnIdleEnabled.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.
	eng enableAutoStartOnResumeWithIdle: true.
	eng handleSessionStartUp.
	self assert: eng enableCallCount equals: 0.
	self deny: eng isEnabled.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	"Whitespace and case-insensitive false/off/no values also suppress activation"
	#( ' 0 ' 'false' 'FALSE' ' False ' 'off' 'OFF' 'no' ' No ' ) do: [ :val |
		self setEnvVar: 'PHARO_LLVM_ORC' to: val.
		eng handleSessionStartUp.
		self assert: eng enableCallCount equals: 0.
		self deny: eng isEnabled.
		self deny: eng isAutoCompileOnIdleEnabled ].
	self removeEnvVar: 'PHARO_LLVM_ORC'.

	"Without kill switch, interactive configureCoBootstrappedDefaults neither enables the plugin nor spawns the idle worker"
	eng configureCoBootstrappedDefaults.
	self assert: eng enableCallCount equals: 0.
	self deny: eng isEnabled.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	"2. Unavailable plugin (stock/Wasm/zero-LLVM VM) is completely inert with zero errors or threads"
	unavailEng := self newMockEngineAvailable: false interactive: true.
	unavailEng configureCoBootstrappedDefaults.
	unavailEng enableAutoStartOnResumeWithIdle: true.
	unavailEng handleSessionStartUp.
	self assert: unavailEng enableCallCount equals: 0.
	self deny: unavailEng isEnabled.
	self deny: unavailEng isAutoCompileOnIdleEnabled.
	self assert: (unavailEng instVarNamed: #tierUpProcess) isNil
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testLiveAutoStartOnResumeWhenPluginAvailable [

	| eng cls |
	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	self removeEnvVar: 'PHARO_LLVM_ORC'.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.

	eng := LLVMOrcEngine new.
	temporaryEngines add: eng.
	eng disable.
	self deny: eng isEnabled.

	"0. By default handleSessionStartUp leaves the live plugin disabled, and accepting an <llvmAot> method compiles nothing"
	eng configureCoBootstrappedDefaults.
	eng handleSessionStartUp.
	self deny: eng isEnabled.
	self deny: eng isAutoCompileOnIdleEnabled.
	cls := self newTempClassNamed: #LLVMOrcLiveAutoStartFixture.
	cls compile: 'triplePlusOne: x
	<llvmAot>
	^ (x * 3) + 1'.
	self assert: (eng slotFor: (cls >> #triplePlusOne:)) isNil.
	self assert: eng installedMethods isEmpty.

	"1. Kill switch PHARO_LLVM_ORC=0 keeps live plugin disabled across handleSessionStartUp"
	eng enableAutoStartOnResumeWithIdle: true.
	self setEnvVar: 'PHARO_LLVM_ORC' to: '0'.
	eng handleSessionStartUp.
	self deny: eng isEnabled.
	self deny: eng isAutoCompileOnIdleEnabled.
	self removeEnvVar: 'PHARO_LLVM_ORC'.

	"2. Without kill switch: handleSessionStartUp enables live plugin and respects autoCompilePragmas while keeping idle worker off in headless mode"
	eng handleSessionStartUp.
	self assert: eng isEnabled.
	self assert: eng autoCompilePragmas.
	eng isInteractiveSession ifFalse: [
		self deny: eng isAutoCompileOnIdleEnabled.
		self assert: (eng instVarNamed: #tierUpProcess) isNil ].

	cls compile: 'doublePlusOne: x
	<llvmAot>
	^ (x * 2) + 1'.
	self assert: (eng slotFor: (cls >> #doublePlusOne:)) notNil.
	self assert: (cls new doublePlusOne: 20) equals: 41.

	"3. Class-side shutDown: / startUp: delegation on Default works cleanly"
	LLVMOrcEngine shutDown: true.
	self deny: LLVMOrcEngine default isAutoCompileOnIdleEnabled
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testCoBootstrappedIdleWorkerEnqueuesExistingAndNewAotPragmas [

	| cls eng mAll mNative mWasm mPlain mNew mWasmNew deadline |
	self removeEnvVar: 'PHARO_LLVM_ORC'.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.

	cls := self newTempClassNamed: #LLVMOrcCoBootIdleWorkFixture.
	cls compile: 'aotAll: x
	<llvmAot>
	^ x + 1'.
	cls compile: 'aotNative: x
	<llvmAot: #native>
	^ x + 2'.
	cls compile: 'aotWasm: x
	<llvmAot: #wasm>
	^ x + 3'.
	cls compile: 'plainMethod: x
	^ x + 4'.
	mAll := cls >> #aotAll:.
	mNative := cls >> #aotNative:.
	mWasm := cls >> #aotWasm:.
	mPlain := cls >> #plainMethod:.

	eng := self newMockEngineAvailable: true interactive: true.
	eng class addInstVarNamed: #enqueuedMethods.
	eng class addInstVarNamed: #bgCompiles.
	eng class addInstVarNamed: #syncCompiles.
	eng class compile: 'enqueueForTierUp: aCompiledMethod
	| added |
	added := super enqueueForTierUp: aCompiledMethod.
	added ifTrue: [ enqueuedMethods add: aCompiledMethod ].
	^ added'.
	eng class compile: 'compileAndInstall: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil
	Processor activeProcess == tierUpProcess
		ifTrue: [ bgCompiles add: aCompiledMethod ]
		ifFalse: [ syncCompiles add: aCompiledMethod ].
	^ nil'.
	eng class compile: 'enqueuedMethods ^ enqueuedMethods'.
	eng class compile: 'bgCompiles ^ bgCompiles'.
	eng class compile: 'syncCompiles ^ syncCompiles'.
	eng instVarNamed: #enqueuedMethods put: OrderedCollection new.
	eng instVarNamed: #bgCompiles put: OrderedCollection new.
	eng instVarNamed: #syncCompiles put: OrderedCollection new.
	eng useAsyncCompile: false.

	eng configureCoBootstrappedDefaults.
	eng enableAutoStartOnResumeWithIdle: true.
	eng handleSessionStartUp.

	"1. maybeAutoStartOnResume enqueues existing native <llvmAot> methods (skipping #wasm & plain) and starts idle worker"
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng enqueuedMethods includes: mAll).
	self assert: (eng enqueuedMethods includes: mNative).
	self deny: (eng enqueuedMethods includes: mWasm).
	self deny: (eng enqueuedMethods includes: mPlain).

	deadline := Time millisecondClockValue + 2000.
	[
		((eng bgCompiles includes: mAll) and: [ eng bgCompiles includes: mNative ]) not
			and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 10) wait ].
	self assert: (eng bgCompiles includes: mAll).
	self assert: (eng bgCompiles includes: mNative).
	self assert: eng syncCompiles isEmpty.

	"Drain remaining queue so worker settles into wake-semaphore sleep"
	deadline := Time millisecondClockValue + 2000.
	[ eng pendingTierUpCount > 0 and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 10) wait ].
	self assert: eng pendingTierUpCount equals: 0.

	"2. Under autoCompilePragmas + autoCompileOnIdle, onMethodChanged: enqueues new <llvmAot> non-blockingly and wakes worker"
	cls compile: 'aotAddedLater: x
	<llvmAot>
	^ x * 3'.
	cls compile: 'aotWasmLater: x
	<llvmAot: #wasm>
	^ x * 4'.
	mNew := cls >> #aotAddedLater:.
	mWasmNew := cls >> #aotWasmLater:.

	self assert: eng syncCompiles isEmpty.
	self assert: (eng enqueuedMethods includes: mNew).
	self deny: (eng enqueuedMethods includes: mWasmNew).

	deadline := Time millisecondClockValue + 2000.
	[ (eng bgCompiles includes: mNew) not and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
		(Delay forMilliseconds: 10) wait ].
	self assert: (eng bgCompiles includes: mNew).
	self deny: (eng bgCompiles includes: mWasmNew).
	self assert: eng syncCompiles isEmpty
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testSaveWithoutQuitRestoresIdleWorker [

	| eng savedDefault |
	self removeEnvVar: 'PHARO_LLVM_ORC'.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.

	eng := self newMockEngineAvailable: true interactive: true.
	eng configureCoBootstrappedDefaults.
	eng enableAutoCompileOnIdleWithBudget: 2 delayMs: 20.
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) notNil.

	"1. handleSessionShutDown: false + handleSessionStartUp: false restores idle worker"
	eng handleSessionShutDown: false.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	eng handleSessionStartUp: false.
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) notNil.

	"2. shutDown: false + startUp: false (and class-side LLVMOrcEngine shutDown:/startUp: false) restores idle worker"
	eng shutDown: false.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.
	eng startUp: false.
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) notNil.

	savedDefault := LLVMOrcEngine classVarNamed: #Default.
	[
		LLVMOrcEngine classVarNamed: #Default put: eng.
		LLVMOrcEngine shutDown: false.
		self deny: eng isAutoCompileOnIdleEnabled.
		LLVMOrcEngine startUp: false.
		self assert: eng isAutoCompileOnIdleEnabled.
		self assert: (eng instVarNamed: #tierUpProcess) notNil ]
		ensure: [ LLVMOrcEngine classVarNamed: #Default put: savedDefault ].

	"3. If idle worker was NOT running before save-without-quit, startUp: false must NOT start it"
	eng disableAutoCompileOnIdle.
	self deny: eng isAutoCompileOnIdleEnabled.
	eng handleSessionShutDown: false.
	eng handleSessionStartUp: false.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.

	"4. Kill switch PHARO_LLVM_ORC=false prevents restart after save-without-quit"
	eng enableAutoCompileOnIdleWithBudget: 2 delayMs: 20.
	self assert: eng isAutoCompileOnIdleEnabled.
	eng handleSessionShutDown: false.
	self setEnvVar: 'PHARO_LLVM_ORC' to: 'false'.
	eng handleSessionStartUp: false.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil.
	self removeEnvVar: 'PHARO_LLVM_ORC'.

	"5. Unavailable plugin prevents restart after save-without-quit"
	eng enableAutoCompileOnIdleWithBudget: 2 delayMs: 20.
	eng handleSessionShutDown: false.
	eng mockAvailable: false.
	eng handleSessionStartUp: false.
	self deny: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) isNil
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testStatusReportIncludesAutoStartFields [

	| unavailEng report liveEng liveReport |
	unavailEng := self newMockEngineAvailable: false interactive: false.
	report := unavailEng statusReport.
	self assert: (report includesSubstring: 'autoStartOnResume: false').
	self assert: (report includesSubstring: 'autoStartIdleOnResume: false').

	unavailEng configureCoBootstrappedDefaults.
	report := unavailEng statusReport.
	self assert: (report includesSubstring: 'autoStartOnResume: false').
	self assert: (report includesSubstring: 'autoStartIdleOnResume: false').

	unavailEng enableAutoStartOnResumeWithIdle: true.
	report := unavailEng statusReport.
	self assert: (report includesSubstring: 'autoStartOnResume: true').
	self assert: (report includesSubstring: 'autoStartIdleOnResume: true').

	LLVMOrcEngine isAvailable ifTrue: [
		liveEng := LLVMOrcEngine new.
		temporaryEngines add: liveEng.
		liveReport := liveEng statusReport.
		self assert: (liveReport includesSubstring: 'LLVMOrcEngine: available').
		self assert: (liveReport includesSubstring: 'autoStartOnResume: false').
		self assert: (liveReport includesSubstring: 'autoStartIdleOnResume: false').
		liveEng configureCoBootstrappedDefaults.
		liveReport := liveEng statusReport.
		self assert: (liveReport includesSubstring: 'autoStartOnResume: false').
		self assert: (liveReport includesSubstring: 'autoStartIdleOnResume: false').
		liveEng enableAutoStartOnResumeWithIdle: true.
		liveReport := liveEng statusReport.
		self assert: (liveReport includesSubstring: 'autoStartOnResume: true').
		self assert: (liveReport includesSubstring: 'autoStartIdleOnResume: true') ]
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testNothingStartsByDefaultWhenAnImageOpens [

	self removeEnvVar: 'PHARO_LLVM_ORC'.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.
	#( true false ) do: [ :interactive |
		| eng |
		eng := self newMockEngineAvailable: true interactive: interactive.
		#( false true ) do: [ :configured |
			configured ifTrue: [ eng configureCoBootstrappedDefaults ].
			eng handleSessionShutDown: true.
			eng startUp: true.
			self assert: eng enableCallCount equals: 0.
			self deny: eng isEnabled.
			self deny: eng isAutoCompileOnIdleEnabled.
			self assert: (eng instVarNamed: #tierUpProcess) isNil.
			self assert: eng pendingTierUpCount equals: 0 ] ]
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testIdleEnvironmentVariableIsAnOptInOfItsOwn [
	"PHARO_LLVM_ORC_IDLE=1 needs none of the settings of the image"

	| eng |
	self removeEnvVar: 'PHARO_LLVM_ORC'.
	self setEnvVar: 'PHARO_LLVM_ORC_IDLE' to: '1'.
	eng := self newMockEngineAvailable: true interactive: false.
	eng configureCoBootstrappedDefaults.
	eng startUp: true.
	self assert: eng enableCallCount equals: 1.
	self assert: eng isEnabled.
	self assert: eng isAutoCompileOnIdleEnabled.
	self assert: (eng instVarNamed: #tierUpProcess) notNil.
	self deny: eng autoStartOnResume.
	self deny: eng autoStartIdleOnResume
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testLoadingResetsTheStoredAutoStartOfAnOlderImage [

	| eng savedDefault |
	eng := self newMockEngineAvailable: true interactive: true.
	eng enableAutoStartOnResumeWithIdle: true.
	savedDefault := LLVMOrcEngine classVarNamed: #Default.
	[
		LLVMOrcEngine classVarNamed: #Default put: eng.
		LLVMOrcEngine initialize ]
		ensure: [ LLVMOrcEngine classVarNamed: #Default put: savedDefault ].
	self deny: eng autoStartOnResume.
	self deny: eng autoStartIdleOnResume
]

{ #category : 'tests' }
LLVMOrcAutoStartTest >> testLiveCompileAndInstallByHandEnablesThePlugin [
	"Without auto-start the plugin is disabled when the image opens: a compilation by hand must work all the same"

	| eng cls method worker |
	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	self removeEnvVar: 'PHARO_LLVM_ORC'.
	self removeEnvVar: 'PHARO_LLVM_ORC_IDLE'.
	eng := LLVMOrcEngine new.
	temporaryEngines add: eng.
	cls := self newTempClassNamed: #LLVMOrcLiveByHandFixture.
	cls compile: 'addSeven: x
	^ x + 7'.
	method := cls >> #addSeven:.
	eng disable.

	"The kill switch still refuses"
	self setEnvVar: 'PHARO_LLVM_ORC' to: '0'.
	self should: [ eng compileAndInstall: method ] raise: LLVMOrcError.
	self deny: eng isEnabled.
	self removeEnvVar: 'PHARO_LLVM_ORC'.

	"The background worker does not enable the plugin"
	worker := eng instVarNamed: #tierUpProcess.
	eng instVarNamed: #tierUpProcess put: Processor activeProcess.
	[ self should: [ eng compileAndInstall: method ] raise: LLVMOrcError ]
		ensure: [ eng instVarNamed: #tierUpProcess put: worker ].
	self deny: eng isEnabled.

	eng compileAndInstall: method.
	self assert: eng isEnabled.
	self assert: (eng slotFor: method) notNil.
	self assert: (cls new addSeven: 35) equals: 42.
	self deny: eng isAutoCompileOnIdleEnabled.

	"and without blocking the VM"
	eng retireMethod: method.
	eng disable.
	eng compileAndInstallAsync: method.
	self assert: eng isEnabled.
	self assert: (eng slotFor: method) notNil.
	self assert: (cls new addSeven: 35) equals: 42
]

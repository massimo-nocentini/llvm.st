"
I am the Smalltalk runtime facade for `pharo-vm`'s embedded LLVM 23 ORC JIT plugin (`LLVMOrcPlugin`).

I expose all 14 named primitives of `LLVMOrcPlugin`, provide a high-level `#compileAndInstall:` pipeline via `LLVMAOTSliceLowering`, offer batch/package/`<llvmAot>` pragma compilation helpers (`#compileAndInstallMethods:`, `#compileAndInstallPackageNamed:`, `#compileAndInstallAllPragmaMethods`), opt-in automatic Tier-3 recompilation (`#autoCompilePragmas`), diagnostic reporting (`#statusReport`, `#topInstalledMethods:`), gracefully report `isAvailable = false` on stock or WebAssembly VMs without the plugin, automatically retire stale compiled methods on `MethodModified`, `MethodRemoved`, `ClassRemoved`, `ClassModifiedClassDefinition`, and `PackageRemoved` via `SystemAnnouncer`, and invalidate stale native handles across image snapshot/restart via `SessionManager`.
"
Class {
	#name : 'LLVMOrcEngine',
	#superclass : 'Object',
	#instVars : [
		'cachedLayout',
		'cachedLayoutSession',
		'cachedAvailable',
		'cachedSession',
		'activeUnits',
		'installedBySlot',
		'hooksInstalled',
		'lock',
		'autoCompilePragmas',
		'installsInFlight',
		'autoTierUp',
		'autoCompileOnIdle',
		'pendingTierUpQueue',
		'pendingTierUpSet',
		'tierUpProcess',
		'tierUpBudget',
		'tierUpIdleDelayMs',
		'tierUpOptLevel',
		'tierUpStopSemaphore',
		'tierUpWakeSemaphore',
		'idleWorkerWasRunningBeforeShutDown',
		'autoStartOnResume',
		'autoStartIdleOnResume'
	],
	#classVars : [
		'Default'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'accessing' }
LLVMOrcEngine class >> default [

	^ Default ifNil: [ Default := self new ]
]

{ #category : 'class initialization' }
LLVMOrcEngine class >> initialize [

	SessionManager default registerSystemClassNamed: self name
]

{ #category : 'testing' }
LLVMOrcEngine class >> isAvailable [

	^ self default isAvailable
]

{ #category : 'accessing' }
LLVMOrcEngine class >> resetDefault [

	Default ifNotNil: [ :eng |
		[ eng disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
		[ eng retireAll ] on: Error do: [ :ignore | ].
		eng uninstallSystemHooks ].
	Default := nil
]

{ #category : 'system startup' }
LLVMOrcEngine class >> shutDown: quitting [

	Default ifNotNil: [ :eng | eng handleSessionShutDown: quitting ]
]

{ #category : 'system startup' }
LLVMOrcEngine class >> startUp: resuming [

	Default ifNotNil: [ :eng | eng startUp: resuming ]
]

{ #category : 'class initialization' }
LLVMOrcEngine class >> unload [
	"Unregister from SessionManager and retire/reset the default engine instance."

	self resetDefault.
	[ SessionManager default unregisterClassNamed: self name ]
		on: Error
		do: [ :ignore | ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> activeUnits [

	^ self lock critical: [ activeUnits values select: [ :u | u isValid ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> addBehaviorAndClassSide: aBehaviorOrNil to: anIdentitySet [

	aBehaviorOrNil ifNil: [ ^ self ].
	anIdentitySet add: aBehaviorOrNil.
	(aBehaviorOrNil respondsTo: #instanceSide) ifTrue: [
		aBehaviorOrNil instanceSide ifNotNil: [ :inst | anIdentitySet add: inst ] ].
	(aBehaviorOrNil respondsTo: #classSide) ifTrue: [
		aBehaviorOrNil classSide ifNotNil: [ :cls | anIdentitySet add: cls ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> aotTargetForMethod: aCompiledMethod [
	"Answer #all, #native, or #wasm if aCompiledMethod carries a single valid <llvmAot> or <llvmAot:> pragma, or nil otherwise."

	| matching pragma target |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	matching := aCompiledMethod pragmas select: [ :p |
		            p selector == #llvmAot or: [ p selector == #llvmAot: ] ].
	matching size = 1 ifFalse: [ ^ nil ].
	pragma := matching first.
	pragma selector == #llvmAot ifTrue: [ ^ #all ].
	pragma arguments isEmpty ifTrue: [ ^ nil ].
	target := pragma arguments first.
	(target isString and: [ #( #all #native #wasm ) includes: target asSymbol ])
		ifTrue: [ ^ target asSymbol ].
	^ nil
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoCompilePragmas [

	^ autoCompilePragmas == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoCompilePragmas: aBoolean [

	autoCompilePragmas := aBoolean == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoStartIdleOnResume [

	^ autoStartIdleOnResume == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoStartOnResume [

	^ autoStartOnResume == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoTierUp [

	^ autoTierUp == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoTierUp: aBoolean [

	autoTierUp := aBoolean == true
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod [

	^ self compileAndInstall: aCompiledMethod optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel [

	^ self
		  compileAndInstall: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: false
		  forceBailAtPC: nil
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel forceBailAtPC: aPcOrNil [

	^ self
		  compileAndInstall: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: false
		  forceBailAtPC: aPcOrNil
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean [

	^ self
		  compileAndInstall: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: aBoolean
		  forceBailAtPC: nil
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstall: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil [
	"Lower aCompiledMethod to LLVM IR using the live VM layout, compile via LLVMOrcPlugin, and register entry 0."

	^ self lock critical: [
		  | lowering artifact unit installed |
		  installsInFlight := (installsInFlight ifNil: [ 0 ]) + 1.
		  [
			  lowering := LLVMAOTSliceLowering new
				              targetLayout: self vmLayout;
				              forceBailSupport: aBoolean;
				              forceBailAtPC: aPcOrNil;
				              yourself.
			  artifact := lowering lowerMethod: aCompiledMethod.
			  unit := self
				          compileIR: artifact irString
				          name: artifact functionName
				          optLevel: optLevel.
			  [
				  self retireMethod: aCompiledMethod.
				  installed := self
					               registerUnit: unit
					               entry: 0
					               method: aCompiledMethod
					               flags: artifact flags
					               artifact: artifact ]
				  on: Error
				  do: [ :ex |
					  [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
					  ex pass ].
			  installed ]
			  ensure: [ installsInFlight := installsInFlight - 1 ] ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAllPragmaMethods [
	"Discover all <llvmAot> and <llvmAot: #all|#native> methods in the image and compile/install them at default optLevel 2."

	^ self compileAndInstallAllPragmaMethodsOptLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAllPragmaMethodsOptLevel: optLevel [
	"Discover all <llvmAot> and <llvmAot: #all|#native> methods in the image (skipping <llvmAot: #wasm>-only methods) and compile/install them at optLevel."

	^ self compileAndInstallMethods: self discoveredNativePragmaMethods optLevel: optLevel
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallMethods: aMethodCollection [
	"Compile and install every eligible method in aMethodCollection at default optLevel 2."

	^ self compileAndInstallMethods: aMethodCollection optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallMethods: aMethodCollection optLevel: optLevel [
	"Compile and install every eligible method in aMethodCollection, returning a Dictionary with #installed -> OrderedCollection and #skipped -> OrderedCollection of (method -> reason)."

	| installed skipped |
	installed := OrderedCollection new.
	skipped := OrderedCollection new.
	aMethodCollection do: [ :method |
		[ installed add: (self compileAndInstall: method optLevel: optLevel) ]
			on: LLVMOrcUnsupportedMethod , LLVMOrcError
			do: [ :ex |
				| reason |
				reason := (ex messageText ifNil: [ '' ]) ifEmpty: [ ex class name asString ].
				skipped add: method -> reason ] ].
	^ Dictionary new
		  at: #installed put: installed;
		  at: #skipped put: skipped;
		  yourself
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallPackageNamed: aPackageNameString [
	"Compile and install all eligible methods in the named package at default optLevel 2."

	^ self compileAndInstallPackageNamed: aPackageNameString optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallPackageNamed: aPackageNameString optLevel: optLevel [
	"Compile and install all eligible methods in the named package (Pharo 12 RPackageOrganizer and Pharo 14+ PackageOrganizer compatible) at optLevel."

	^ self compileAndInstallMethods: (self discoveredMethodsInPackageNamed: aPackageNameString) optLevel: optLevel
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileBitcode: aByteArray name: aNameString optLevel: optLevel [

	^ self lock critical: [
		  | handle unit |
		  handle := self
			            primitiveCompileBitcode: aByteArray
			            name: aNameString
			            opt: optLevel.
		  unit := LLVMOrcCodeUnit
			          engine: self
			          handle: handle
			          name: aNameString
			          optLevel: optLevel.
		  activeUnits at: handle put: unit.
		  unit ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileIR: anIRString name: aNameString optLevel: optLevel [

	^ self lock critical: [
		  | handle unit |
		  handle := self
			            primitiveCompile: anIRString
			            name: aNameString
			            opt: optLevel.
		  unit := LLVMOrcCodeUnit
			          engine: self
			          handle: handle
			          name: aNameString
			          optLevel: optLevel.
		  activeUnits at: handle put: unit.
		  unit ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> configureCoBootstrappedDefaults [
	"Configure this engine for co-bootstrapped LLVM-native images: enable automatic ORC activation, idle tier-up (in interactive sessions or when PHARO_LLVM_ORC_IDLE=1), and <llvmAot> auto-compilation on future session startups, while remaining side-effect-free (no background threads or primitive failures) during headless image builds."

	autoStartOnResume := true.
	autoStartIdleOnResume := true.
	autoCompilePragmas := true.
	self installSystemHooks.
	(self isInteractiveSession and: [
		 self isOrcDisabledByEnvironment not and: [ self isAvailable ] ]) ifTrue: [
		[ self enable ] on: LLVMOrcError do: [ :ignore | ] ].
	^ self
]

{ #category : 'controlling' }
LLVMOrcEngine >> disable [

	^ self enable: false
]

{ #category : 'controlling' }
LLVMOrcEngine >> disableAutoCompileOnIdle [
	"Cooperatively stop any opt-in background idle tier-up worker without interrupting in-flight installs."

	| proc stopSem wakeSem deadline |
	self lock critical: [
		autoCompileOnIdle := false.
		proc := tierUpProcess.
		stopSem := tierUpStopSemaphore.
		wakeSem := tierUpWakeSemaphore ].
	stopSem ifNotNil: [ stopSem signal ].
	wakeSem ifNotNil: [ wakeSem signal ].
	(proc notNil and: [ proc ~~ Processor activeProcess ]) ifTrue: [
		deadline := Time millisecondClockValue + 2000.
		[ (proc isTerminated not or: [ self lock critical: [ installsInFlight > 0 ] ])
			and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
			(Delay forMilliseconds: 5) wait ] ].
	self lock critical: [
		(tierUpProcess == proc and: [ proc isNil or: [ proc isTerminated ] ]) ifTrue: [
			tierUpProcess := nil.
			tierUpStopSemaphore := nil.
			tierUpWakeSemaphore := nil ] ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> disableAutoCompilePragmas [

	self autoCompilePragmas: false
]

{ #category : 'controlling' }
LLVMOrcEngine >> disableAutoStartOnResume [

	autoStartOnResume := false.
	autoStartIdleOnResume := false
]

{ #category : 'controlling' }
LLVMOrcEngine >> disableAutoTierUp [

	self disableAutoCompileOnIdle.
	autoTierUp := false
]

{ #category : 'controlling' }
LLVMOrcEngine >> enable [

	^ self enable: true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enable: aBoolean [

	^ self primitiveEnable: aBoolean
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoCompileOnIdle [
	"Opt-in background idle tier-up worker draining queued methods in small bounded per-tick batches."

	^ self
		  enableAutoCompileOnIdleWithBudget: self tierUpBudget
		  delayMs: self tierUpIdleDelayMs
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoCompileOnIdleWithBudget: budgetInteger delayMs: delayMsInteger [
	"Start an opt-in low-priority background worker processing at most `budgetInteger` queued methods every `delayMsInteger` ms."

	| budget delayMs |
	budget := (budgetInteger ifNil: [ 4 ]) max: 1.
	delayMs := (delayMsInteger ifNil: [ 50 ]) max: 1.
	self lock critical: [
		| proc |
		(autoCompileOnIdle ~~ true and: [
			 tierUpProcess notNil and: [
				 tierUpProcess isTerminated or: [ self installsInFlight = 0 ] ] ]) ifTrue: [
			(tierUpProcess ~~ Processor activeProcess and: [ tierUpProcess isTerminated not ]) ifTrue: [
				[ tierUpProcess terminate ] on: Error do: [ :ignore | ] ].
			tierUpProcess := nil.
			tierUpStopSemaphore := nil.
			tierUpWakeSemaphore := nil ].
		autoTierUp := true.
		autoCompileOnIdle := true.
		tierUpBudget := budget.
		tierUpIdleDelayMs := delayMs.
		(tierUpProcess notNil and: [ tierUpProcess isTerminated not ]) ifTrue: [ ^ self ].
		tierUpStopSemaphore := Semaphore new.
		tierUpWakeSemaphore := Semaphore new.
		proc := [ self tierUpWorkerLoop ] newProcess.
		proc priority: Processor userBackgroundPriority.
		proc name: 'LLVMOrcEngine Idle TierUp'.
		tierUpProcess := proc.
		proc resume ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoCompilePragmas [

	self autoCompilePragmas: true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoStartOnResume [

	autoStartOnResume := true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoStartOnResumeWithIdle: aBoolean [

	autoStartOnResume := true.
	autoStartIdleOnResume := aBoolean == true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoTierUp [

	autoTierUp := true
]

{ #category : 'tier-up' }
LLVMOrcEngine >> enqueueForTierUp: aCompiledMethod [
	"Thread-safely enqueue a valid, not-yet-installed method for deferred tier-up. Returns true if newly enqueued."

	| wakeSem |
	wakeSem := nil.
	self lock critical: [
		| queue set |
		(self isMethodValidForTierUp: aCompiledMethod) ifFalse: [ ^ false ].
		(self isMethodAlreadyInstalled: aCompiledMethod) ifTrue: [ ^ false ].
		set := self pendingTierUpSet.
		(set includes: aCompiledMethod) ifTrue: [ ^ false ].
		queue := self pendingTierUpQueue.
		set add: aCompiledMethod.
		queue addLast: aCompiledMethod.
		queue size = 1 ifTrue: [ wakeSem := tierUpWakeSemaphore ] ].
	wakeSem ifNotNil: [ wakeSem signal ].
	^ true
]

{ #category : 'tier-up' }
LLVMOrcEngine >> enqueueMethodsForTierUp: aMethodCollection [
	"Enqueue all valid, non-duplicate methods from aMethodCollection. Returns number newly enqueued."

	| added |
	added := 0.
	aMethodCollection do: [ :m |
		(self enqueueForTierUp: m) ifTrue: [ added := added + 1 ] ].
	^ added
]

{ #category : 'tier-up' }
LLVMOrcEngine >> clearPendingTierUpQueue [

	self lock critical: [
		self pendingTierUpQueue removeAll.
		self pendingTierUpSet removeAll ]
]

{ #category : 'system startup' }
LLVMOrcEngine >> handleSessionShutDown: quitting [
	"Cooperatively stop any running background idle tier-up worker before image snapshot/quit while preserving autoStartOnResume, autoStartIdleOnResume, and autoCompilePragmas preferences for the next session, and remember whether the idle worker was active so save-without-quit can resume it."

	idleWorkerWasRunningBeforeShutDown := autoCompileOnIdle == true.
	[ self disableAutoCompileOnIdle ]
		on: Error
		do: [ :ignore | ]
]

{ #category : 'system startup' }
LLVMOrcEngine >> handleSessionStartUp: isSessionResuming [
	"When resuming in a new VM session, reset stale worker/session state immediately without stalling startup and optionally auto-start ORC. When continuing in the same VM session after save-without-quit, restart the idle tier-up worker if it was running before snapshot."

	isSessionResuming == true ifTrue: [
		idleWorkerWasRunningBeforeShutDown := false.
		^ self handleSessionStartUp ].
	idleWorkerWasRunningBeforeShutDown == true ifTrue: [
		idleWorkerWasRunningBeforeShutDown := false.
		(self isOrcDisabledByEnvironment not and: [ self isAvailable ]) ifTrue: [
			[ self enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ] ]
]

{ #category : 'system startup' }
LLVMOrcEngine >> handleSessionStartUp [
	"Invalidate all handles, cached plugin availability, and cached VM layout from a previous VM session after image snapshot/restart without stalling startup on stale prior-session processes or a held prior-session Monitor."

	| oldProc oldSem oldWakeSem |
	idleWorkerWasRunningBeforeShutDown := false.
	autoCompileOnIdle := false.
	oldProc := tierUpProcess.
	oldSem := tierUpStopSemaphore.
	oldWakeSem := tierUpWakeSemaphore.
	tierUpProcess := nil.
	tierUpStopSemaphore := nil.
	tierUpWakeSemaphore := nil.
	oldSem ifNotNil: [ [ oldSem signal ] on: Error do: [ :ignore | ] ].
	oldWakeSem ifNotNil: [ [ oldWakeSem signal ] on: Error do: [ :ignore | ] ].
	(oldProc notNil and: [ oldProc ~~ Processor activeProcess and: [ oldProc isTerminated not ] ]) ifTrue: [
		[ oldProc terminate ] on: Error do: [ :ignore | ] ].
	lock := Monitor new.
	self lock critical: [
		installsInFlight := 0.
		activeUnits values do: [ :u | u markRetired ].
		installedBySlot values do: [ :m | m markRetired ].
		activeUnits := Dictionary new.
		installedBySlot := Dictionary new.
		self pendingTierUpQueue removeAll.
		self pendingTierUpSet removeAll.
		cachedLayout := nil.
		cachedLayoutSession := nil.
		cachedAvailable := nil.
		cachedSession := nil ].
	self installSystemHooks.
	self maybeAutoStartOnResume
]

{ #category : 'querying' }
LLVMOrcEngine >> info [

	| arr |
	arr := self primitiveInfo.
	arr ifNil: [
		LLVMOrcError
			signalPrimitive: 'primitiveInfo'
			errorCode: nil
			pluginMessage: 'LLVMOrcPlugin is not available in this VM' ].
	^ Dictionary new
		  at: #abiVersion put: (arr at: 1);
		  at: #llvmVersion put: (arr at: 2);
		  at: #hostTriple put: (arr at: 3);
		  at: #hostCpu put: (arr at: 4);
		  at: #hostFeatures put: (arr at: 5);
		  at: #enabled put: (arr at: 6);
		  yourself
]

{ #category : 'initialization' }
LLVMOrcEngine >> initialize [

	super initialize.
	lock := Monitor new.
	activeUnits := Dictionary new.
	installedBySlot := Dictionary new.
	hooksInstalled := false.
	autoCompilePragmas := false.
	autoTierUp := false.
	autoCompileOnIdle := false.
	autoStartOnResume := false.
	autoStartIdleOnResume := false.
	pendingTierUpQueue := OrderedCollection new.
	pendingTierUpSet := IdentitySet new.
	tierUpProcess := nil.
	tierUpStopSemaphore := nil.
	tierUpWakeSemaphore := nil.
	idleWorkerWasRunningBeforeShutDown := false.
	tierUpBudget := 4.
	tierUpIdleDelayMs := 50.
	tierUpOptLevel := 2.
	installsInFlight := 0.
	self installSystemHooks
]

{ #category : 'testing' }
LLVMOrcEngine >> isAutoCompileOnIdleEnabled [

	^ autoCompileOnIdle == true
]

{ #category : 'testing' }
LLVMOrcEngine >> isAutoStartIdleOnResumeEnabled [

	^ autoStartIdleOnResume == true
]

{ #category : 'testing' }
LLVMOrcEngine >> isAutoStartOnResumeEnabled [

	^ autoStartOnResume == true
]

{ #category : 'system hooks' }
LLVMOrcEngine >> installSystemHooks [

	| announcer target |
	hooksInstalled == true ifTrue: [ ^ self ].
	announcer := SystemAnnouncer uniqueInstance.
	target := (announcer respondsTo: #weak)
		          ifTrue: [ announcer weak ]
		          ifFalse: [ announcer ].
	Smalltalk globals
		at: #MethodAdded
		ifPresent: [ :cls | target when: cls send: #onMethodChanged: to: self ].
	Smalltalk globals
		at: #MethodModified
		ifPresent: [ :cls | target when: cls send: #onMethodChanged: to: self ].
	Smalltalk globals
		at: #MethodRemoved
		ifPresent: [ :cls | target when: cls send: #onMethodChanged: to: self ].
	Smalltalk globals
		at: #ClassRemoved
		ifPresent: [ :cls | target when: cls send: #onClassRemoved: to: self ].
	Smalltalk globals
		at: #ClassModifiedClassDefinition
		ifPresent: [ :cls | target when: cls send: #onClassRemoved: to: self ].
	Smalltalk globals
		at: #PackageRemoved
		ifPresent: [ :cls | target when: cls send: #onClassRemoved: to: self ].
	hooksInstalled := true
]

{ #category : 'accessing' }
LLVMOrcEngine >> installedMethods [

	^ self lock critical: [ installedBySlot values select: [ :m | m isValid ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> installedMethodRegistryKeyFor: anInstalledMethod [
	"Return { headerOop. fnv1a64. bcLen } from anInstalledMethod's artifact when present, or compute from its method directly."

	anInstalledMethod artifact ifNotNil: [ :art |
		^ { art headerOop. art fnv1a64. art bytecodeSize } ].
	^ self methodRegistryKeyFor: anInstalledMethod method
]

{ #category : 'accessing' }
LLVMOrcEngine >> installsInFlight [

	^ installsInFlight ifNil: [ 0 ]
]

{ #category : 'private' }
LLVMOrcEngine >> isAlreadyRetiredError: anLLVMOrcError [

	| msg |
	msg := (anLLVMOrcError pluginMessage ifNil: [ anLLVMOrcError messageText ])
		       ifNil: [ '' ].
	^ msg includesSubstring: 'already retired'
]

{ #category : 'testing' }
LLVMOrcEngine >> isAvailable [

	| currentSession raw |
	currentSession := Smalltalk session.
	(cachedAvailable notNil and: [ cachedSession == currentSession ]) ifTrue: [
		^ cachedAvailable ].
	raw := self primitiveInfo.
	cachedAvailable := raw isArray and: [ raw size >= 6 ].
	cachedSession := currentSession.
	^ cachedAvailable
]

{ #category : 'testing' }
LLVMOrcEngine >> isEnabled [

	self isAvailable ifFalse: [ ^ false ].
	^ self info at: #enabled
]

{ #category : 'testing' }
LLVMOrcEngine >> isInteractiveSession [

	^ [ Smalltalk isInteractive ]
		  on: Error
		  do: [ false ]
]

{ #category : 'private' }
LLVMOrcEngine >> environmentVariableNamed: aNameString [

	^ [ (OSEnvironment current at: aNameString ifAbsent: [ '' ]) asString trimBoth ]
		  on: Error
		  do: [ '' ]
]

{ #category : 'private' }
LLVMOrcEngine >> isOrcDisabledByEnvironment [

	^ #( '0' 'false' 'off' 'no' ) includes:
		  (self environmentVariableNamed: 'PHARO_LLVM_ORC') asLowercase
]

{ #category : 'private' }
LLVMOrcEngine >> isOrcIdleForcedByEnvironment [

	^ (self environmentVariableNamed: 'PHARO_LLVM_ORC_IDLE') = '1'
]

{ #category : 'system startup' }
LLVMOrcEngine >> maybeAutoStartOnResume [
	"Optionally activate LLVMOrcPlugin (and, in interactive sessions or when PHARO_LLVM_ORC_IDLE=1, enqueue existing native <llvmAot> methods and start the background idle tier-up worker) on session startup when autoStartOnResume is enabled and not suppressed by PHARO_LLVM_ORC."

	autoStartOnResume == true ifFalse: [ ^ self ].
	self isOrcDisabledByEnvironment ifTrue: [ ^ self ].
	self isAvailable ifFalse: [ ^ self ].
	[ self enable ] on: LLVMOrcError do: [ :ignore | ^ self ].
	self shouldStartIdleWorkerOnResume ifTrue: [
		[ self enqueueMethodsForTierUp: self discoveredNativePragmaMethods ]
			on: Error
			do: [ :ignore | ].
		[ self enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> shouldStartIdleWorkerOnResume [

	^ autoStartIdleOnResume == true and: [
		  self isInteractiveSession or: [ self isOrcIdleForcedByEnvironment ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> isNativeAotPragmaMethod: aCompiledMethod [
	"Answer whether aCompiledMethod carries <llvmAot>, <llvmAot: #all>, or <llvmAot: #native> (skipping <llvmAot: #wasm>-only methods)."

	| target |
	target := self aotTargetForMethod: aCompiledMethod.
	^ target == #all or: [ target == #native ]
]

{ #category : 'querying' }
LLVMOrcEngine >> lastError [

	^ self primitiveLastError
]

{ #category : 'private' }
LLVMOrcEngine >> lock [

	^ lock ifNil: [ lock := Monitor new ]
]

{ #category : 'private' }
LLVMOrcEngine >> methodRegistryKeyFor: aCompiledMethod [
	"Compute the VM AOT registry key { headerOop. fnv1a64. bcLen } directly from aCompiledMethod, or nil if invalid."

	| headerOop start end bcLen bytecodes fnv1a64 |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	headerOop := LLVMAOTFrameModel headerOopForMethod: aCompiledMethod.
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bcLen := (end - start + 1) max: 0.
	bytecodes := ByteArray new: bcLen.
	start to: end do: [ :i | bytecodes at: i - start + 1 put: (aCompiledMethod at: i) ].
	fnv1a64 := LLVMAOTRuntimeABI fnv1a64ForHeaderOop: headerOop bytecodes: bytecodes.
	^ { headerOop. fnv1a64. bcLen }
]

{ #category : 'private' }
LLVMOrcEngine >> methodSortKeyFor: aCompiledMethod [

	| clsName |
	clsName := aCompiledMethod methodClass
		           ifNil: [ '' ]
		           ifNotNil: [ :cls | (cls name ifNil: [ '' ]) asString ].
	^ clsName , '>>#' , (aCompiledMethod selector ifNil: [ '' ]) asString
]

{ #category : 'system hooks' }
LLVMOrcEngine >> onClassRemoved: anAnnouncement [

	(self installsInFlight = 0 and: [
		 installedBySlot isEmpty and: [
			 pendingTierUpQueue isNil or: [ pendingTierUpQueue isEmpty ] ] ]) ifTrue: [ ^ self ].
	self lock critical: [
		| affectedBehaviors pkg matches hasLiveSlots |
		hasLiveSlots := installedBySlot isEmpty not.
		(hasLiveSlots not and: [ self pendingTierUpQueue isEmpty ]) ifTrue: [ ^ self ].
		anAnnouncement ifNil: [ ^ self ].
		affectedBehaviors := IdentitySet new.
		pkg := nil.
		(anAnnouncement respondsTo: #classRemoved) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement classRemoved to: affectedBehaviors ].
		(anAnnouncement respondsTo: #classAffected) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement classAffected to: affectedBehaviors ].
		(anAnnouncement respondsTo: #oldClassDefinition) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement oldClassDefinition to: affectedBehaviors ].
		(anAnnouncement respondsTo: #newClassDefinition) ifTrue: [
			self addBehaviorAndClassSide: anAnnouncement newClassDefinition to: affectedBehaviors ].
		(anAnnouncement respondsTo: #package) ifTrue: [
			pkg := anAnnouncement package.
			(pkg notNil and: [ pkg respondsTo: #definedClasses ]) ifTrue: [
				pkg definedClasses do: [ :each |
					self addBehaviorAndClassSide: each to: affectedBehaviors ] ] ].
		self prunePendingQueueForBehaviors: affectedBehaviors package: pkg.
		(hasLiveSlots and: [ self isAvailable ]) ifFalse: [ ^ self ].
		matches := (installedBySlot values select: [ :im |
			            im isValid and: [
				            (affectedBehaviors includes: im methodClass)
					            or: [
						            (im method notNil and: [
							             affectedBehaviors includes: im method methodClass ])
							            or: [
								            pkg notNil and: [
									            im method notNil and: [
										            (im method respondsTo: #package) and: [
											            im method package == pkg ] ] ] ] ] ] ]) asArray.
		matches do: [ :im |
			im isValid ifTrue: [
				[ self retireInstalledMethod: im ]
					on: LLVMOrcError
					do: [ :ignore | ] ] ] ]
]

{ #category : 'system hooks' }
LLVMOrcEngine >> onMethodChanged: anAnnouncement [

	| annClass methodRemovedClass |
	(self installsInFlight = 0 and: [
		 installedBySlot isEmpty and: [
			 autoCompilePragmas ~= true and: [
				 autoTierUp ~= true and: [
					 pendingTierUpQueue isNil or: [ pendingTierUpQueue isEmpty ] ] ] ] ]) ifTrue: [ ^ self ].
	anAnnouncement ifNil: [ ^ self ].
	annClass := anAnnouncement class.
	methodRemovedClass := Smalltalk globals at: #MethodRemoved ifAbsent: [ nil ].
	(annClass == methodRemovedClass and: [
		 self installsInFlight = 0 and: [
			 installedBySlot isEmpty and: [
				 pendingTierUpQueue isNil or: [ pendingTierUpQueue isEmpty ] ] ] ]) ifTrue: [ ^ self ].
	self lock critical: [
		| oldMethod newMethod |
		(installedBySlot isEmpty and: [
			 autoCompilePragmas ~= true and: [
				 autoTierUp ~= true and: [ self pendingTierUpQueue isEmpty ] ] ]) ifTrue: [ ^ self ].
		oldMethod := nil.
		newMethod := nil.
		annClass == methodRemovedClass
			ifTrue: [ oldMethod := anAnnouncement methodRemoved ]
			ifFalse: [
				annClass == (Smalltalk globals at: #MethodAdded ifAbsent: [ nil ])
					ifTrue: [ newMethod := anAnnouncement methodAdded ]
					ifFalse: [
						annClass == (Smalltalk globals at: #MethodModified ifAbsent: [ nil ])
							ifTrue: [
								oldMethod := anAnnouncement oldMethod.
								newMethod := anAnnouncement newMethod ]
							ifFalse: [
								(anAnnouncement respondsTo: #oldMethod)
									ifTrue: [
										oldMethod := anAnnouncement oldMethod.
										newMethod := (anAnnouncement respondsTo: #newMethod)
											             ifTrue: [ anAnnouncement newMethod ]
											             ifFalse: [
												             (anAnnouncement respondsTo: #method)
													             ifTrue: [ anAnnouncement method ]
													             ifFalse: [ nil ] ] ]
									ifFalse: [
										(anAnnouncement respondsTo: #methodRemoved)
											ifTrue: [ oldMethod := anAnnouncement methodRemoved ]
											ifFalse: [
												(anAnnouncement respondsTo: #methodAdded)
													ifTrue: [ newMethod := anAnnouncement methodAdded ]
													ifFalse: [
														(anAnnouncement respondsTo: #method)
															ifTrue: [ oldMethod := anAnnouncement method ] ] ] ] ] ] ].
		oldMethod ifNotNil: [
			self removePendingMethod: oldMethod.
			installedBySlot isEmpty ifFalse: [
				self retireMethodIfInstalled: oldMethod ] ].
		autoCompilePragmas == true
			ifTrue: [
				autoCompileOnIdle == true
					ifTrue: [
						(newMethod notNil and: [ self isNativeAotPragmaMethod: newMethod ]) ifTrue: [
							self enqueueForTierUp: newMethod ] ]
					ifFalse: [
						(newMethod notNil and: [
							 self isAvailable and: [
								 self isEnabled and: [ self isNativeAotPragmaMethod: newMethod ] ] ]) ifTrue: [
							[ self compileAndInstall: newMethod ]
								on: Error
								do: [ :ignore | ] ] ] ]
			ifFalse: [
				(autoTierUp == true and: [ self shouldAutoEnqueueMethod: newMethod ]) ifTrue: [
					self enqueueForTierUp: newMethod ] ] ]
]

{ #category : 'tier-up' }
LLVMOrcEngine >> pendingTierUpCount [

	^ self lock critical: [ self pendingTierUpQueue size ]
]

{ #category : 'tier-up' }
LLVMOrcEngine >> pendingTierUpMethods [

	^ self lock critical: [ self pendingTierUpQueue asArray ]
]

{ #category : 'tier-up' }
LLVMOrcEngine >> processPendingTierUps [
	"Drain up to the default per-tick budget from the deferred tier-up queue."

	^ self processPendingTierUps: self tierUpBudget
]

{ #category : 'tier-up' }
LLVMOrcEngine >> processPendingTierUps: maxCountInteger [
	"Drain up to maxCountInteger queued methods in FIFO order, skipping obsolete/removed/installed methods."

	| budget batch summary remaining |
	budget := (maxCountInteger ifNil: [ 0 ]) max: 0.
	batch := OrderedCollection new.
	self lock critical: [
		| queue set |
		queue := self pendingTierUpQueue.
		set := self pendingTierUpSet.
		[ batch size < budget and: [ queue isNotEmpty ] ] whileTrue: [
			| nextM |
			nextM := queue removeFirst.
			set remove: nextM ifAbsent: [ ].
			batch add: nextM ] ].
	summary := self promoteMethods: batch optLevel: self tierUpOptLevel.
	remaining := self pendingTierUpCount.
	summary at: #remaining put: remaining.
	^ summary
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promoteHotMethods [
	"Safely promote up to 32 discovered hot/pragma/fast-loop methods to ORC AOT."

	^ self promoteHotMethods: 32
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promoteHotMethods: aCollectionOrPackageOrLimit [
	"Promote either an explicit method collection, a package name, or up to N discovered hot/pragma/fast-loop methods."

	aCollectionOrPackageOrLimit isInteger ifTrue: [
		^ self promoteMethods: (self discoveredHotMethodsLimit: aCollectionOrPackageOrLimit) ].
	aCollectionOrPackageOrLimit isString ifTrue: [
		^ self promotePackageNamed: aCollectionOrPackageOrLimit ].
	^ self promoteMethods: aCollectionOrPackageOrLimit
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promoteMethods: aMethodCollection [

	^ self promoteMethods: aMethodCollection optLevel: self tierUpOptLevel
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promoteMethods: aMethodCollection optLevel: optLevel [
	"Safely compile and install each eligible, valid, not-already-installed method in aMethodCollection,
	returning a Dictionary with #compiled -> N, #skipped -> M, #failed -> K."

	| compiledCount skippedCount failedCount compiledMethods skippedDetails failedDetails pluginReady |
	compiledCount := 0.
	skippedCount := 0.
	failedCount := 0.
	compiledMethods := OrderedCollection new.
	skippedDetails := OrderedCollection new.
	failedDetails := OrderedCollection new.
	pluginReady := self isAvailable and: [ self isEnabled ].

	aMethodCollection do: [ :method |
		self lock critical: [
			(self isMethodValidForTierUp: method)
				ifFalse: [
					skippedCount := skippedCount + 1.
					skippedDetails add: method -> 'obsolete, uninstalled, or not a CompiledMethod' ]
				ifTrue: [
					(self isMethodAlreadyInstalled: method)
						ifTrue: [
							skippedCount := skippedCount + 1.
							skippedDetails add: method -> 'already installed' ]
						ifFalse: [
							pluginReady
								ifFalse: [
									skippedCount := skippedCount + 1.
									skippedDetails add: method -> (self isAvailable
											 ifTrue: [ 'ORC engine is disabled' ]
											 ifFalse: [ 'LLVMOrcPlugin is not available' ]) ]
								ifTrue: [
									[
										| installed |
										installed := self compileAndInstall: method optLevel: optLevel.
										compiledCount := compiledCount + 1.
										compiledMethods add: installed ]
										on: Error
										do: [ :ex |
											| reason |
											reason := (ex messageText ifNil: [ '' ]) ifEmpty: [ ex class name asString ].
											(ex isKindOf: LLVMOrcUnsupportedMethod)
												ifTrue: [
													skippedCount := skippedCount + 1.
													skippedDetails add: method -> reason ]
												ifFalse: [
													failedCount := failedCount + 1.
													failedDetails add: method -> reason ] ] ] ] ] ].
		Processor yield ].

	^ Dictionary new
		  at: #compiled put: compiledCount;
		  at: #skipped put: skippedCount;
		  at: #failed put: failedCount;
		  at: #compiledMethods put: compiledMethods;
		  at: #skippedDetails put: skippedDetails;
		  at: #failedDetails put: failedDetails;
		  yourself
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promotePackageNamed: aPackageNameString [

	^ self promotePackageNamed: aPackageNameString optLevel: self tierUpOptLevel
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promotePackageNamed: aPackageNameString optLevel: optLevel [

	^ self promoteMethods: (self discoveredMethodsInPackageNamed: aPackageNameString) optLevel: optLevel
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promotePragmaMethods [

	^ self promotePragmaMethodsOptLevel: self tierUpOptLevel
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promotePragmaMethodsOptLevel: optLevel [

	^ self promoteMethods: self discoveredNativePragmaMethods optLevel: optLevel
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> discoveredHotMethodsLimit: limitInteger [

	| limit seen out fastRoots |
	limit := (limitInteger ifNil: [ 0 ]) max: 0.
	limit = 0 ifTrue: [ ^ #(  ) ].
	seen := IdentitySet new.
	out := OrderedCollection new.
	fastRoots := {
		             (Collection -> #inject:into:).
		             (SequenceableCollection -> #do:).
		             (Number -> #to:do:).
		             (Dictionary -> #associationsDo:).
		             (Dictionary -> #keysAndValuesDo:).
		             (Point -> #+).
		             (Point -> #-) }.
	fastRoots do: [ :pair |
		out size < limit ifTrue: [
			(pair key compiledMethodAt: pair value ifAbsent: [ nil ]) ifNotNil: [ :m |
				((seen includes: m) not and: [
					 (self isMethodValidForTierUp: m) and: [ (self isMethodAlreadyInstalled: m) not ] ]) ifTrue: [
					seen add: m.
					out add: m ] ] ] ].
	self discoveredNativePragmaMethods do: [ :m |
		out size < limit ifTrue: [
			((seen includes: m) not and: [
				 (self isMethodValidForTierUp: m) and: [ (self isMethodAlreadyInstalled: m) not ] ]) ifTrue: [
				seen add: m.
				out add: m ] ] ].
	^ out
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> discoveredMethodsInPackageNamed: aPackageNameString [

	| pkg |
	pkg := self packageNamed: aPackageNameString.
	^ (pkg methods select: [ :each |
		   each notNil and: [ each isCompiledMethod ] ]) sorted: [ :a :b |
		  (self methodSortKeyFor: a) <= (self methodSortKeyFor: b) ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> discoveredNativePragmaMethods [

	| methods |
	methods := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(self isNativeAotPragmaMethod: method) ifTrue: [
					methods add: method ] ] ] ].
	^ methods sorted: [ :a :b |
		  (self methodSortKeyFor: a) <= (self methodSortKeyFor: b) ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> hasJitEagerPragma: aCompiledMethod [

	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	^ aCompiledMethod pragmas anySatisfy: [ :p |
		  p selector == #llvmJit:
			  and: [ p arguments isNotEmpty and: [ p arguments first == #eager ] ] ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> isMethodAlreadyInstalled: aCompiledMethod [

	^ self lock critical: [
		  installedBySlot values anySatisfy: [ :im |
			  im isValid and: [ im method == aCompiledMethod ] ] ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> isMethodValidForTierUp: aCompiledMethod [

	| cls sel |
	aCompiledMethod ifNil: [ ^ false ].
	aCompiledMethod isCompiledMethod ifFalse: [ ^ false ].
	((aCompiledMethod respondsTo: #isCompiledBlock) and: [ aCompiledMethod isCompiledBlock ])
		ifTrue: [ ^ false ].
	cls := aCompiledMethod methodClass.
	cls ifNil: [ ^ false ].
	((cls respondsTo: #isObsolete) and: [ cls isObsolete ]) ifTrue: [ ^ false ].
	sel := aCompiledMethod selector.
	sel ifNil: [ ^ false ].
	^ (cls compiledMethodAt: sel ifAbsent: [ nil ]) == aCompiledMethod
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> pendingTierUpQueue [

	^ pendingTierUpQueue ifNil: [ pendingTierUpQueue := OrderedCollection new ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> pendingTierUpSet [

	^ pendingTierUpSet ifNil: [ pendingTierUpSet := IdentitySet new ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> prunePendingQueueForBehaviors: affectedBehaviors package: pkgOrNil [

	| queue set kept |
	queue := self pendingTierUpQueue.
	queue isEmpty ifTrue: [ ^ self ].
	set := self pendingTierUpSet.
	kept := queue reject: [ :m |
		        | cls drop |
		        cls := m methodClass.
		        drop := (self isMethodValidForTierUp: m) not
			                or: [ (affectedBehaviors includes: cls)
			                or: [ pkgOrNil notNil and: [ (m respondsTo: #package) and: [ m package == pkgOrNil ] ] ] ].
		        drop ifTrue: [ set remove: m ifAbsent: [ ] ].
		        drop ].
	pendingTierUpQueue := kept
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> removePendingMethod: aCompiledMethod [

	| queue set |
	queue := self pendingTierUpQueue.
	queue isEmpty ifTrue: [ ^ self ].
	set := self pendingTierUpSet.
	(set includes: aCompiledMethod) ifFalse: [ ^ self ].
	set remove: aCompiledMethod ifAbsent: [ ].
	pendingTierUpQueue := queue reject: [ :each | each == aCompiledMethod ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> shouldAutoEnqueueMethod: aCompiledMethod [

	(self isMethodValidForTierUp: aCompiledMethod) ifFalse: [ ^ false ].
	^ (self isNativeAotPragmaMethod: aCompiledMethod)
		  or: [ self hasJitEagerPragma: aCompiledMethod ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> tierUpBudget [

	^ tierUpBudget ifNil: [ tierUpBudget := 4 ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> tierUpIdleDelayMs [

	^ tierUpIdleDelayMs ifNil: [ tierUpIdleDelayMs := 50 ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> tierUpOptLevel [

	^ tierUpOptLevel ifNil: [ tierUpOptLevel := 2 ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> tierUpWorkerLoop [

	| startSession stopSem wakeSem |
	startSession := Smalltalk session.
	self lock critical: [
		stopSem := tierUpStopSemaphore.
		wakeSem := tierUpWakeSemaphore ].
	[ autoCompileOnIdle == true and: [ Smalltalk session == startSession ] ] whileTrue: [
		self pendingTierUpCount = 0
			ifTrue: [
				wakeSem
					ifNotNil: [ wakeSem wait ]
					ifNil: [ (Delay forMilliseconds: self tierUpIdleDelayMs) wait ] ]
			ifFalse: [
				1 to: self tierUpBudget do: [ :ignored |
					(autoCompileOnIdle == true and: [
						 Smalltalk session == startSession and: [ self pendingTierUpCount > 0 ] ]) ifTrue: [
						[ self processPendingTierUps: 1 ]
							on: Error
							do: [ :ignore | ] ] ].
				(autoCompileOnIdle == true and: [
					 Smalltalk session == startSession and: [ self pendingTierUpCount > 0 ] ]) ifTrue: [
					stopSem
						ifNotNil: [ stopSem waitTimeoutMilliseconds: self tierUpIdleDelayMs ]
						ifNil: [ (Delay forMilliseconds: self tierUpIdleDelayMs) wait ] ] ] ].
	self lock critical: [
		tierUpProcess == Processor activeProcess ifTrue: [ tierUpProcess := nil ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> packageNamed: aPackageNameString [
	"Look up a package by String or Symbol across Pharo 12-13 (RPackageOrganizer) and Pharo 14+ (PackageOrganizer)."

	| org nameStr |
	aPackageNameString isString ifFalse: [
		(aPackageNameString notNil and: [ aPackageNameString respondsTo: #methods ])
			ifTrue: [ ^ aPackageNameString ].
		LLVMOrcError signal: 'Invalid package name: ' , aPackageNameString printString ].
	org := (Smalltalk globals
		        at: #PackageOrganizer
		        ifAbsent: [ Smalltalk globals at: #RPackageOrganizer ifAbsent: [ nil ] ])
		       ifNotNil: [ :cls | cls default ].
	org ifNil: [
		LLVMOrcError signal: 'No PackageOrganizer or RPackageOrganizer available in this image' ].
	nameStr := aPackageNameString asString.
	^ org
		  packageNamed: nameStr
		  ifAbsent: [
			  org
				  packageNamed: nameStr asSymbol
				  ifAbsent: [ LLVMOrcError signal: 'Package not found: ' , nameStr ] ]
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCompile: irString name: nameString opt: optLevel [

	<primitive: 'primitiveCompile' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompile' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCompileBitcode: aByteArray name: nameString opt: optLevel [

	<primitive: 'primitiveCompileBitcode' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompileBitcode' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveEnable: aBoolean [

	<primitive: 'primitiveEnable' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveEnable' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInfo [

	<primitive: 'primitiveInfo' module: 'LLVMOrcPlugin' error: ec>
	^ nil
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveLastError [

	<primitive: 'primitiveLastError' module: 'LLVMOrcPlugin' error: ec>
	^ ''
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveReclaim [

	<primitive: 'primitiveReclaim' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveReclaim' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRegister: unitHandle entry: zeroBasedIdx method: aCompiledMethod flags: flagsInt [

	<primitive: 'primitiveRegister' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRegister' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRegistryStats [

	<primitive: 'primitiveRegistryStats' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRegistryStats' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRetireSlot: slotHandle [

	<primitive: 'primitiveRetireSlot' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRetireSlot' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRetireUnit: unitHandle [

	<primitive: 'primitiveRetireUnit' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRetireUnit' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveSetOption: keyString value: intOrBool [

	<primitive: 'primitiveSetOption' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveSetOption' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveSlotFor: aCompiledMethod [

	<primitive: 'primitiveSlotFor' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveSlotFor' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveSlotStats: slotHandleOrRawIndex [

	<primitive: 'primitiveSlotStats' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveSlotStats' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveVMLayout [

	<primitive: 'primitiveVMLayout' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveVMLayout' errorCode: ec
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> reclaim [

	^ self primitiveReclaim
]

{ #category : 'private' }
LLVMOrcEngine >> recordOrcError: anLLVMOrcError defaultPrimitive: aPrimitiveName into: errArray [

	(errArray at: 1) ifNotNil: [ ^ self ].
	errArray at: 1 put: (anLLVMOrcError primitiveName ifNil: [ aPrimitiveName ]).
	errArray at: 2 put: anLLVMOrcError errorCode.
	errArray at: 3 put: (anLLVMOrcError pluginMessage ifNil: [ anLLVMOrcError messageText ])
]

{ #category : 'registration' }
LLVMOrcEngine >> registerUnit: aCodeUnit entry: zeroBasedIdx method: aCompiledMethod flags: flagsInt [

	^ self
		  registerUnit: aCodeUnit
		  entry: zeroBasedIdx
		  method: aCompiledMethod
		  flags: flagsInt
		  artifact: nil
]

{ #category : 'registration' }
LLVMOrcEngine >> registerUnit: aCodeUnit entry: zeroBasedIdx method: aCompiledMethod flags: flagsInt artifact: anArtifactOrNil [

	^ self lock critical: [
		  | slotHandle installed |
		  installsInFlight := (installsInFlight ifNil: [ 0 ]) + 1.
		  [
			  self retireDisplacedMethodsMatchingMethod: aCompiledMethod.
			  slotHandle := self
				                primitiveRegister: aCodeUnit handle
				                entry: zeroBasedIdx
				                method: aCompiledMethod
				                flags: flagsInt.
			  installed := LLVMOrcInstalledMethod
				               engine: self
				               unit: aCodeUnit
				               slotHandle: slotHandle
				               method: aCompiledMethod
				               entryIndex: zeroBasedIdx
				               flags: flagsInt
				               artifact: anArtifactOrNil.
			  aCodeUnit addInstalledMethod: installed.
			  installedBySlot at: slotHandle put: installed.
			  installed ]
			  ensure: [ installsInFlight := installsInFlight - 1 ] ]
]

{ #category : 'querying' }
LLVMOrcEngine >> registryStats [

	| arr |
	arr := self primitiveRegistryStats.
	^ Dictionary new
		  at: #staticCount put: (arr at: 1);
		  at: #liveCount put: (arr at: 2);
		  at: #retiredCount put: (arr at: 3);
		  at: #totalSlots put: (arr at: 4);
		  at: #htabSize put: (arr at: 5);
		  at: #maxBcLen put: (arr at: 6);
		  at: #aotEpoch put: (arr at: 7);
		  at: #totalMatches put: (arr at: 8);
		  at: #activeUnits put: (arr at: 9);
		  at: #retiredPendingUnits put: (arr at: 10);
		  yourself
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireAll [
	"Retire all tracked ORC units and slots, continuing across failures and signaling the first non-already-retired error at the end."

	^ self lock critical: [
		  | retiredCount firstErr units slots |
		  retiredCount := 0.
		  firstErr := { nil. nil. nil }.
		  units := activeUnits values asArray.
		  units do: [ :u |
			  u isValid ifTrue: [
				  [ retiredCount := retiredCount + (self retireCodeUnit: u) ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex) ifFalse: [
							  self
								  recordOrcError: ex
								  defaultPrimitive: 'primitiveRetireUnit'
								  into: firstErr ] ] ] ].
		  slots := installedBySlot values asArray.
		  slots do: [ :im |
			  im isValid ifTrue: [
				  [
					  (self retireInstalledMethod: im) == true ifTrue: [
						  retiredCount := retiredCount + 1 ] ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex) ifFalse: [
							  self
								  recordOrcError: ex
								  defaultPrimitive: 'primitiveRetireSlot'
								  into: firstErr ] ] ] ].
		  self signalDeferredOrcError: firstErr.
		  retiredCount ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireCodeUnit: aCodeUnit [

	^ self lock critical: [
		  | count |
		  aCodeUnit isValid ifFalse: [ ^ 0 ].
		  count := 0.
		  [ count := self primitiveRetireUnit: aCodeUnit handle ]
			  ensure: [
				  aCodeUnit markRetired.
				  activeUnits removeKey: aCodeUnit handle ifAbsent: [ ].
				  aCodeUnit installedMethods do: [ :m |
					  installedBySlot removeKey: m slotHandle ifAbsent: [ ] ] ].
		  count ]
]

{ #category : 'private' }
LLVMOrcEngine >> retireDisplacedMethodsMatchingMethod: aCompiledMethod [
	"Retire any tracked live slots whose (headerOop, fnv1a64, bcLen) key matches aCompiledMethod, even when artifact is nil."

	| targetKey matches |
	targetKey := self methodRegistryKeyFor: aCompiledMethod.
	targetKey ifNil: [ ^ self ].
	matches := (installedBySlot values select: [ :im |
		            im isValid and: [ (self installedMethodRegistryKeyFor: im) = targetKey ] ])
		           asArray.
	matches do: [ :im |
		im isValid ifTrue: [
			[ self retireInstalledMethod: im ]
				on: LLVMOrcError
				do: [ :ignore | ] ] ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireInstalledMethod: anInstalledMethod [

	^ self lock critical: [
		  | res unit |
		  anInstalledMethod isValid ifFalse: [ ^ false ].
		  unit := anInstalledMethod unit.
		  res := false.
		  [
			  res := [ self primitiveRetireSlot: anInstalledMethod slotHandle ]
				         on: LLVMOrcError
				         do: [ :ex |
					         (self isAlreadyRetiredError: ex)
						         ifTrue: [ false ]
						         ifFalse: [ ex pass ] ] ]
			  ensure: [
				  anInstalledMethod markRetired.
				  installedBySlot removeKey: anInstalledMethod slotHandle ifAbsent: [ ].
				  self retireUnitIfNoValidMethods: unit ].
		  res ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireMethod: aCompiledMethod [
	"Retire any tracked ORC slot(s) currently installed for aCompiledMethod. Returns true if any slot was retired."

	^ self lock critical: [
		  | retiredAny matches firstErr |
		  retiredAny := false.
		  firstErr := { nil. nil. nil }.
		  matches := (installedBySlot values select: [ :im |
			              im isValid and: [ im method == aCompiledMethod ] ]) asArray.
		  matches do: [ :im |
			  im isValid ifTrue: [
				  [
					  self retireInstalledMethod: im.
					  retiredAny := true ]
					  on: LLVMOrcError
					  do: [ :ex |
						  (self isAlreadyRetiredError: ex)
							  ifTrue: [ retiredAny := true ]
							  ifFalse: [
								  self
									  recordOrcError: ex
									  defaultPrimitive: 'primitiveRetireSlot'
									  into: firstErr ] ] ] ].
		  self signalDeferredOrcError: firstErr.
		  retiredAny ]
]

{ #category : 'private' }
LLVMOrcEngine >> retireMethodIfInstalled: aCompiledMethod [

	self isAvailable ifFalse: [ ^ self ].
	[ self retireMethod: aCompiledMethod ]
		on: LLVMOrcError
		do: [ :ignore | ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireSlot: slotHandle [

	^ self lock critical: [
		  | res |
		  [ res := self primitiveRetireSlot: slotHandle ]
			  ensure: [
				  (installedBySlot removeKey: slotHandle ifAbsent: [ nil ]) ifNotNil: [ :im |
					  im markRetired.
					  self retireUnitIfNoValidMethods: im unit ] ].
		  res ]
]

{ #category : 'lifecycle' }
LLVMOrcEngine >> retireUnit: unitHandle [

	^ self lock critical: [
		  | count |
		  [ count := self primitiveRetireUnit: unitHandle ]
			  ensure: [
				  (activeUnits removeKey: unitHandle ifAbsent: [ nil ]) ifNotNil: [ :u |
					  u markRetired.
					  u installedMethods do: [ :im |
						  installedBySlot removeKey: im slotHandle ifAbsent: [ ] ] ] ].
		  count ]
]

{ #category : 'private' }
LLVMOrcEngine >> retireUnitIfNoValidMethods: aCodeUnitOrNil [

	(aCodeUnitOrNil notNil and: [
		 aCodeUnitOrNil isValid and: [
			 aCodeUnitOrNil installedMethods noneSatisfy: [ :each | each isValid ] ] ]) ifTrue: [
		[ self retireCodeUnit: aCodeUnitOrNil ]
			on: LLVMOrcError
			do: [ :ignore | ] ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> setOption: keyString value: intOrBool [

	^ self primitiveSetOption: keyString value: intOrBool
]

{ #category : 'private' }
LLVMOrcEngine >> signalDeferredOrcError: errArray [

	(errArray at: 1) ifNil: [ ^ self ].
	LLVMOrcError
		signalPrimitive: (errArray at: 1)
		errorCode: (errArray at: 2)
		pluginMessage: (errArray at: 3)
]

{ #category : 'private' }
LLVMOrcEngine >> signalPrimitiveFailure: aPrimitiveName errorCode: ec [

	LLVMOrcError
		signalPrimitive: aPrimitiveName
		errorCode: ec
		pluginMessage: self lastError
]

{ #category : 'querying' }
LLVMOrcEngine >> slotFor: aCompiledMethod [

	^ self primitiveSlotFor: aCompiledMethod
]

{ #category : 'querying' }
LLVMOrcEngine >> slotStats: slotHandleOrRawIndex [

	| arr |
	arr := self primitiveSlotStats: slotHandleOrRawIndex.
	^ Dictionary new
		  at: #state put: (arr at: 1);
		  at: #unitId put: (arr at: 2);
		  at: #flags put: (arr at: 3);
		  at: #bcLen put: (arr at: 4);
		  at: #hits put: (arr at: 5);
		  at: #hashHex put: (arr at: 6);
		  at: #headerHex put: (arr at: 7);
		  yourself
]

{ #category : 'system startup' }
LLVMOrcEngine >> shutDown: quitting [

	self handleSessionShutDown: quitting
]

{ #category : 'system startup' }
LLVMOrcEngine >> startUp: resuming [

	self handleSessionStartUp: resuming
]

{ #category : 'diagnostics' }
LLVMOrcEngine >> statusReport [
	"Answer a concise multi-line String summarizing availability, enabled state, host CPU/triple, active units, slot counts, total matches, and top installed methods by hits."

	| info stats top |
	self isAvailable ifFalse: [
		^ String streamContents: [ :s |
			  s
				  nextPutAll: 'LLVMOrcEngine: unavailable (LLVMOrcPlugin not loaded)'; lf;
				  nextPutAll: '  enabled: false'; lf;
				  nextPutAll: '  autoCompilePragmas: '; print: self autoCompilePragmas;
				  nextPutAll: ', autoStartOnResume: '; print: self autoStartOnResume;
				  nextPutAll: ', autoStartIdleOnResume: '; print: self autoStartIdleOnResume; lf;
				  nextPutAll: '  activeUnits: '; print: self activeUnits size;
				  nextPutAll: ', trackedSlots: '; print: self installedMethods size ] ].
	info := [ self info ] on: LLVMOrcError do: [ :ignore | nil ].
	stats := [ self registryStats ] on: LLVMOrcError do: [ :ignore | nil ].
	top := self topInstalledMethods: 5.
	^ String streamContents: [ :s |
		  s
			  nextPutAll: 'LLVMOrcEngine: available (';
			  nextPutAll: (info ifNotNil: [ (info at: #llvmVersion ifAbsent: [ '?' ]) asString ] ifNil: [ '?' ]);
			  nextPutAll: ', abi=';
			  print: (info ifNotNil: [ info at: #abiVersion ifAbsent: [ '?' ] ] ifNil: [ '?' ]);
			  nextPut: $); lf;
			  nextPutAll: '  enabled: '; print: (info ifNotNil: [ info at: #enabled ifAbsent: [ false ] ] ifNil: [ false ]);
			  nextPutAll: ', autoCompilePragmas: '; print: self autoCompilePragmas;
			  nextPutAll: ', autoStartOnResume: '; print: self autoStartOnResume;
			  nextPutAll: ', autoStartIdleOnResume: '; print: self autoStartIdleOnResume; lf.
		  info ifNotNil: [
			  s
				  nextPutAll: '  host: ';
				  nextPutAll: (info at: #hostCpu ifAbsent: [ '?' ]) asString;
				  nextPutAll: ' (';
				  nextPutAll: (info at: #hostTriple ifAbsent: [ '?' ]) asString;
				  nextPut: $); lf ].
		  stats ifNotNil: [
			  s
				  nextPutAll: '  units: active='; print: (stats at: #activeUnits ifAbsent: [ 0 ]);
				  nextPutAll: ', tracked='; print: self activeUnits size;
				  nextPutAll: ', pendingReclaim='; print: (stats at: #retiredPendingUnits ifAbsent: [ 0 ]);
				  nextPutAll: ', epoch='; print: (stats at: #aotEpoch ifAbsent: [ 0 ]); lf;
				  nextPutAll: '  slots: live='; print: (stats at: #liveCount ifAbsent: [ 0 ]);
				  nextPutAll: ', static='; print: (stats at: #staticCount ifAbsent: [ 0 ]);
				  nextPutAll: ', retired='; print: (stats at: #retiredCount ifAbsent: [ 0 ]);
				  nextPutAll: ', total='; print: (stats at: #totalSlots ifAbsent: [ 0 ]);
				  nextPutAll: ', matches='; print: (stats at: #totalMatches ifAbsent: [ 0 ]); lf ].
		  top isEmpty
			  ifTrue: [ s nextPutAll: '  topInstalledMethods: none' ]
			  ifFalse: [
				  s nextPutAll: '  topInstalledMethods:'; lf.
				  top withIndexDo: [ :im :idx |
					  | hits |
					  hits := [ im hits ] on: LLVMOrcError do: [ :ignore | 0 ].
					  idx > 1 ifTrue: [ s lf ].
					  s
						  nextPutAll: '    ';
						  print: idx;
						  nextPutAll: '. ';
						  nextPutAll: im methodDisplayName;
						  nextPutAll: ' (hits=';
						  print: hits;
						  nextPutAll: ', slot=';
						  print: im slotHandle;
						  nextPut: $) ] ] ]
]

{ #category : 'diagnostics' }
LLVMOrcEngine >> topInstalledMethods: limitInteger [
	"Answer up to limitInteger live installed methods sorted by descending execution hit count."

	| valid pairs sorted count |
	(limitInteger isNil or: [ limitInteger <= 0 ]) ifTrue: [ ^ #(  ) ].
	valid := self installedMethods.
	valid isEmpty ifTrue: [ ^ #(  ) ].
	pairs := valid collect: [ :im |
		         | hits |
		         hits := self isAvailable
			                 ifTrue: [ [ im hits ] on: LLVMOrcError do: [ :ignore | 0 ] ]
			                 ifFalse: [ 0 ].
		         im -> hits ].
	sorted := pairs asArray sorted: [ :a :b |
		          a value = b value
			          ifTrue: [ a key slotHandle <= b key slotHandle ]
			          ifFalse: [ a value > b value ] ].
	count := limitInteger min: sorted size.
	^ (sorted copyFrom: 1 to: count) collect: #key
]

{ #category : 'system hooks' }
LLVMOrcEngine >> uninstallSystemHooks [

	SystemAnnouncer uniqueInstance unsubscribe: self.
	hooksInstalled := false
]

{ #category : 'querying' }
LLVMOrcEngine >> vmLayout [

	^ self lock critical: [
		  | layout |
		  (cachedLayout notNil and: [ cachedLayoutSession == Smalltalk session ]) ifTrue: [
			  ^ cachedLayout ].
		  layout := LLVMTargetLayout fromPrimitiveResult: self primitiveVMLayout.
		  layout validateStrictLiveLayout.
		  cachedLayout := layout.
		  cachedLayoutSession := Smalltalk session.
		  cachedLayout ]
]

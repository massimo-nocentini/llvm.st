"
I am the Smalltalk runtime facade for `pharo-vm`'s embedded LLVM 23 ORC JIT plugin (`LLVMOrcPlugin`).

I expose all named primitives of `LLVMOrcPlugin` (core synchronous compilation/registry primitives plus non-blocking asynchronous compilation and persistent disk `ObjectCache` primitives), provide synchronous (`#compileAndInstall:`) and non-blocking asynchronous (`#compileAndInstallAsync:`) pipelines via `LLVMAOTSliceLowering`, offer batch/package/`<llvmAot>` pragma compilation helpers (`#compileAndInstallMethods:`, `#compileAndInstallPackageNamed:`, `#compileAndInstallAllPragmaMethods`), opt-in automatic Tier-3 recompilation (`#autoCompilePragmas`), diagnostic reporting (`#statusReport`, `#topInstalledMethods:`, `#cacheStats`), gracefully report `isAvailable = false` on stock or WebAssembly VMs without the plugin, automatically retire stale compiled methods on `MethodModified`, `MethodRemoved`, `ClassRemoved`, `ClassModifiedClassDefinition`, and `PackageRemoved` via `SystemAnnouncer`, and cleanly cancel in-flight async jobs and invalidate stale native handles across image snapshot/restart via `SessionManager`.
"
Class {
	#name : 'LLVMOrcEngine',
	#superclass : 'Object',
	#instVars : [
		'cachedLayout',
		'cachedLayoutSession',
		'cachedAvailable',
		'cachedSession',
		'cachedAsyncSupported',
		'cachedAsyncSession',
		'cachedTelemetrySupported',
		'cachedTelemetrySession',
		'cachedGenericDispatcherSupported',
		'cachedGenericDispatcherSession',
		'cachedUffiSupported',
		'cachedUffiSession',
		'cachedInvokePrimitiveSupported',
		'cachedInvokePrimitiveSession',
		'cachedCompileObjectSupported',
		'cachedCompileObjectSession',
		'activeUnits',
		'installedBySlot',
		'primitiveOverrides',
		'genericDispatcherUnits',
		'inFlightAsyncJobs',
		'idleInFlightAsyncJobs',
		'hooksInstalled',
		'lock',
		'autoCompilePragmas',
		'installsInFlight',
		'autoTierUp',
		'autoCompileOnIdle',
		'useAsyncCompile',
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
		'autoStartIdleOnResume',
		'autoPromoteAdaptive',
		'adaptiveMinScore',
		'adaptiveBatchSize',
		'adaptiveOptLevel',
		'adaptivePollIntervalMs',
		'lastAdaptivePollMs',
		'adaptiveFailedKeys',
		'adaptivePromotedCount',
		'methodHeaderBcIndex',
		'resolvedKeyCache',
		'methodKeyIndexSession',
		'lastMethodIndexRebuildMs',
		'useSpeculativePicFeedback',
		'twoTierPromotion',
		'adaptiveWarmOptLevel',
		'adaptiveHotOptLevel',
		'adaptiveHotHitsThreshold',
		'adaptiveUpgradedCount',
		'upgradingMethods',
		'reprofilingHotMethods',
		'reprofiledOnceMethods',
		'upgradeFailedMethods',
		'foldImmediateLiterals'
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

	SessionManager default registerSystemClassNamed: self name.
	"The default engine of an image that loaded an older version still holds the old defaults of autoPromoteAdaptive (true) and, after #configureCoBootstrappedDefaults, of autoStartOnResume and autoStartIdleOnResume (true)."
	Default ifNotNil: [ :eng |
		eng
			disableAutoPromoteAdaptive;
			disableAutoStartOnResume ]
]

{ #category : 'accessing' }
LLVMOrcEngine class >> invalidateDefaultMethodHeaderIndex [

	Default ifNotNil: [ :eng | eng invalidateMethodHeaderIndex ]
]

{ #category : 'testing' }
LLVMOrcEngine class >> isAvailable [

	^ self default isAvailable
]

{ #category : 'hashing' }
LLVMOrcEngine class >> literalHashFor: aCompiledMethod [
	"Compute the exact GC-invariant 64-bit FNV-1a literal hash matching pharo-vm C `llvmir_aot_compute_lit_hash`."

	^ LLVMAOTRuntimeABI literalHashForMethod: aCompiledMethod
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

	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	^ LLVMAOTPragmaPlugin aotTargetForMethod: aCompiledMethod
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveBatchSize [

	^ adaptiveBatchSize ifNil: [ adaptiveBatchSize := 8 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveBatchSize: anInteger [

	adaptiveBatchSize := (anInteger ifNil: [ 8 ]) max: 1
]

{ #category : 'querying' }
LLVMOrcEngine >> adaptiveFailedCount [

	^ self lock critical: [ self adaptiveFailedKeys size ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> adaptiveFailedKeys [

	^ adaptiveFailedKeys ifNil: [ adaptiveFailedKeys := Set new ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveMinScore [

	^ adaptiveMinScore ifNil: [ adaptiveMinScore := 32 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveMinScore: anInteger [

	adaptiveMinScore := (anInteger ifNil: [ 32 ]) max: 0
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveOptLevel [

	^ adaptiveOptLevel ifNil: [ 2 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveOptLevel: anInteger [

	adaptiveOptLevel := ((anInteger ifNil: [ 2 ]) max: 0) min: 3
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveHotHitsThreshold [

	^ adaptiveHotHitsThreshold ifNil: [ 64 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveHotHitsThreshold: anInteger [

	adaptiveHotHitsThreshold := (anInteger ifNil: [ 64 ]) max: 1
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveHotOptLevel [

	^ adaptiveHotOptLevel ifNil: [ 3 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveHotOptLevel: anInteger [

	adaptiveHotOptLevel := ((anInteger ifNil: [ 3 ]) max: 1) min: 3
]

{ #category : 'querying' }
LLVMOrcEngine >> adaptiveUpgradedCount [

	^ adaptiveUpgradedCount ifNil: [ 0 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveWarmOptLevel [

	^ adaptiveWarmOptLevel ifNil: [ 1 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptiveWarmOptLevel: anInteger [

	adaptiveWarmOptLevel := ((anInteger ifNil: [ 1 ]) max: 0) min: 3
]

{ #category : 'accessing' }
LLVMOrcEngine >> effectiveAdaptiveInitialOptLevel [

	^ self twoTierPromotion
		  ifTrue: [ self adaptiveWarmOptLevel ]
		  ifFalse: [ self adaptiveOptLevel ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> twoTierPromotion [
	"Answer whether adaptive Tier-3 promotion uses two-tier fast -O1 warm compilation followed by automatic -O3 + cluster-inlining upgrade once slot hits cross adaptiveHotHitsThreshold (default true; opt-out via #twoTierPromotion: false or PHARO_LLVM_ORC_TWOTIER=0)."

	self isTwoTierDisabledByEnvironment ifTrue: [ ^ false ].
	^ twoTierPromotion ifNil: [ true ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> twoTierPromotion: aBoolean [

	twoTierPromotion := aBoolean == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptivePollIntervalMs [

	^ adaptivePollIntervalMs ifNil: [ adaptivePollIntervalMs := 500 ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> adaptivePollIntervalMs: anInteger [

	adaptivePollIntervalMs := (anInteger ifNil: [ 500 ]) max: 10
]

{ #category : 'querying' }
LLVMOrcEngine >> adaptivePromotedCount [

	^ adaptivePromotedCount ifNil: [ 0 ]
]

{ #category : 'telemetry' }
LLVMOrcEngine >> adaptiveTelemetryReport [
	"Answer a monomorphism & hot-method telemetry summary Dictionary across up to 64 hot methods."

	^ self adaptiveTelemetryReportTop: 64 minScore: 0
]

{ #category : 'telemetry' }
LLVMOrcEngine >> adaptiveTelemetryReportTop: maxCount minScore: minScore [
	"Aggregate Pass 2 hot-method and PIC monomorphism telemetry across up to maxCount hot methods with score >= minScore."

	| entries resolvedCount totalSites monoSites polySites emptySites populatedSites monoPercent monoOfAllPercent topMethods |
	entries := self hotMethodsTop: maxCount minScore: minScore.
	resolvedCount := 0.
	totalSites := 0.
	monoSites := 0.
	polySites := 0.
	emptySites := 0.
	topMethods := OrderedCollection new: entries size.
	entries do: [ :entry |
		| headerOop hash bcLen litHash numSites mono poly empty method methodName |
		headerOop := entry at: #headerOop ifAbsent: [ 0 ].
		hash := entry at: #hash ifAbsent: [ 0 ].
		bcLen := entry at: #bcLen ifAbsent: [ 0 ].
		litHash := entry at: #litHash ifAbsent: [ 0 ].
		numSites := (entry at: #numPicSites ifAbsent: [ 0 ]) max: 0.
		mono := (entry at: #monoPicSites ifAbsent: [ 0 ]) max: 0.
		poly := (entry at: #polyPicSites ifAbsent: [ 0 ]) max: 0.
		empty := (numSites - mono - poly) max: 0.
		method := self
			          resolveCompiledMethodForHeader: headerOop
			          hash: hash
			          bcLen: bcLen
			          litHash: litHash.
		method
			ifNotNil: [
				resolvedCount := resolvedCount + 1.
				methodName := self methodDisplayNameFor: method ]
			ifNil: [
				methodName := '<unresolved ' , (LLVMAOTRuntimeABI hex64: hash) , '>' ].
		totalSites := totalSites + numSites.
		monoSites := monoSites + mono.
		polySites := polySites + poly.
		emptySites := emptySites + empty.
		topMethods add: (Dictionary new
				 at: #methodName put: methodName;
				 at: #method put: method;
				 at: #hotScore put: (entry at: #hotScore ifAbsent: [ 0 ]);
				 at: #osrCount put: (entry at: #osrCount ifAbsent: [ 0 ]);
				 at: #numPicSites put: numSites;
				 at: #monoPicSites put: mono;
				 at: #polyPicSites put: poly;
				 at: #emptyPicSites put: empty;
				 yourself) ].
	populatedSites := monoSites + polySites.
	monoPercent := populatedSites > 0
		               ifTrue: [ (monoSites * 100.0) / populatedSites ]
		               ifFalse: [ 0.0 ].
	monoOfAllPercent := totalSites > 0
		                    ifTrue: [ (monoSites * 100.0) / totalSites ]
		                    ifFalse: [ 0.0 ].
	^ Dictionary new
		  at: #totalHotMethods put: entries size;
		  at: #resolvedMethods put: resolvedCount;
		  at: #totalPicSites put: totalSites;
		  at: #monoPicSites put: monoSites;
		  at: #polyPicSites put: polySites;
		  at: #emptyPicSites put: emptySites;
		  at: #populatedPicSites put: populatedSites;
		  at: #monoPercent put: monoPercent;
		  at: #monoOfAllPercent put: monoOfAllPercent;
		  at: #topMethods put: topMethods asArray;
		  yourself
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoPromoteAdaptive [
	"Answer whether the idle worker may promote hot methods without a pragma from Pass 2 telemetry. The default is false, because this makes many workloads slower: opt in via #enableAutoPromoteAdaptive or PHARO_LLVM_ORC_ADAPTIVE=1. PHARO_LLVM_ORC_ADAPTIVE, when set to a recognised value, wins over the setter in both directions."

	self isAdaptiveDisabledByEnvironment ifTrue: [ ^ false ].
	self isAdaptiveEnabledByEnvironment ifTrue: [ ^ true ].
	^ autoPromoteAdaptive == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> autoPromoteAdaptive: aBoolean [
	"Set whether the idle worker runs the adaptive promotion poll. Wake a worker that is already running: while this is off it sleeps until a method is queued, so it would not notice the change."

	autoPromoteAdaptive := aBoolean == true.
	autoPromoteAdaptive ifTrue: [
		(self lock critical: [ tierUpWakeSemaphore ]) ifNotNil: [ :sem | sem signal ] ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> disableAutoPromoteAdaptive [

	self autoPromoteAdaptive: false
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoPromoteAdaptive [
	"Opt in to adaptive promotion. It runs in the idle worker, so it also needs #enable and #enableAutoCompileOnIdle (#enableAutoStartOnResumeWithIdle: true does both when the image opens in an interactive session). Explicit calls such as #promoteAdaptiveHotMethods do not depend on this setting."

	self autoPromoteAdaptive: true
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

{ #category : 'caching' }
LLVMOrcEngine >> cacheStats [
	"Answer a Dictionary of persistent disk ObjectCache statistics, or safe disabled defaults when LLVMOrcPlugin is unavailable or lacks cache primitives."

	| arr |
	self isAvailable ifFalse: [ ^ self disabledCacheStats ].
	arr := [ self primitiveCacheStats ]
		       on: LLVMOrcError
		       do: [ :ignore | nil ].
	(arr isArray and: [ arr size >= 7 ]) ifFalse: [ ^ self disabledCacheStats ].
	^ Dictionary new
		  at: #enabled put: (arr at: 1) == true;
		  at: #cacheDir put: ((arr at: 2) ifNil: [ '' ]) asString;
		  at: #hits put: (arr at: 3);
		  at: #misses put: (arr at: 4);
		  at: #stores put: (arr at: 5);
		  at: #bytesOnDisk put: (arr at: 6);
		  at: #entryCount put: (arr at: 7);
		  yourself
]

{ #category : 'private' }
LLVMOrcEngine >> cancelAllInFlightAsyncJobs [
	"Cancel all tracked in-flight async compile jobs (both user-initiated and idle-worker) and wake any waiting Smalltalk processes."

	| entries |
	entries := self lock critical: [
		           | list |
		           list := self inFlightAsyncJobs associations asArray
		                   , self idleInFlightAsyncJobs associations asArray.
		           self inFlightAsyncJobs removeAll.
		           self idleInFlightAsyncJobs removeAll.
		           list ].
	self cancelInFlightEntries: entries
]

{ #category : 'private' }
LLVMOrcEngine >> cancelIdleInFlightAsyncJobs [
	"Cancel only idle-worker in-flight async compile jobs and wake their waiting Smalltalk processes, leaving user-initiated async compiles untouched."

	| entries |
	entries := self lock critical: [
		           | list |
		           list := self idleInFlightAsyncJobs associations asArray.
		           self idleInFlightAsyncJobs removeAll.
		           list ].
	self cancelInFlightEntries: entries
]

{ #category : 'private' }
LLVMOrcEngine >> cancelInFlightEntries: anAssociationArray [
	"Cancel the given (jobHandle -> sem) entries in the plugin before waking their Smalltalk waiters."

	anAssociationArray do: [ :assoc |
		self isAvailable ifTrue: [
			[ self primitiveCancelAsync: assoc key ]
				on: Error
				do: [ :ignore | ] ].
		assoc value ifNotNil: [ :sem |
			[ sem signal ] on: Error do: [ :ignore | ] ] ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> cancelAsyncJob: jobHandle [
	"Cancel an in-flight async ORC compile job, remove it from tracking, and wake any waiter. Answers Boolean."

	| sem cancelled |
	jobHandle ifNil: [ ^ false ].
	sem := nil.
	cancelled := false.
	[
		self lock critical: [
			sem := self inFlightAsyncJobs
				       removeKey: jobHandle
				       ifAbsent: [
					       self idleInFlightAsyncJobs removeKey: jobHandle ifAbsent: [ nil ] ].
			self isAvailable ifTrue: [
				cancelled := self primitiveCancelAsync: jobHandle ] ] ]
		ensure: [
			sem ifNotNil: [ [ sem signal ] on: Error do: [ :ignore | ] ] ].
	^ cancelled
]

{ #category : 'caching' }
LLVMOrcEngine >> clearDiskCache [
	"Remove all entries from the persistent disk ObjectCache. Answers the count of removed entries, or 0 if unavailable."

	self isAvailable ifFalse: [ ^ 0 ].
	^ [ self primitiveClearCache ]
		  on: LLVMOrcError
		  do: [ :ex |
			  (self isPrimitiveNotFoundError: ex)
				  ifTrue: [ 0 ]
				  ifFalse: [ ex pass ] ]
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
	"Lower aCompiledMethod to LLVM IR using the live VM layout (and optional Pass 2 speculative PIC feedback), compile via LLVMOrcPlugin, and register entry 0. Falls back cleanly to non-speculative lowering if the speculative epoch goes stale before registration, and re-lowers once if an immediate literal is mutated in place via objectAt:put: between lowering and registration."

	| layout allowSpec litRetries |
	layout := self vmLayout.
	allowSpec := true.
	litRetries := 0.
	^ self lock critical: [
		  | installed done |
		  installsInFlight := (installsInFlight ifNil: [ 0 ]) + 1.
		  [
			  installed := nil.
			  done := false.
			  [ done ] whileFalse: [
				  | picInputs artifact unit |
				  picInputs := allowSpec
					               ifTrue: [ self speculativePicInputsFor: aCompiledMethod ]
					               ifFalse: [ nil ].
				  artifact := [
					              self
						              lowerMethod: aCompiledMethod
						              withPicFeedback: (picInputs ifNotNil: [ picInputs first ])
						              speculativeEpoch: (picInputs ifNotNil: [ picInputs second ])
						              layout: layout
						              forceBailSupport: aBoolean
						              forceBailAtPC: aPcOrNil
						              optLevel: optLevel ]
					              on: LLVMOrcError
					              do: [ :ex |
						              (allowSpec and: [ self isStaleInlinedCalleeError: ex ])
							              ifTrue: [
								              allowSpec := false.
								              nil ]
							              ifFalse: [ ex pass ] ].
				  artifact ifNotNil: [
					  unit := self
						          compileIR: artifact irString
						          name: artifact functionName
						          optLevel: optLevel.
					  [
						  installed := self
							               registerUnit: unit
							               entry: 0
							               method: aCompiledMethod
							               flags: artifact flags
							               artifact: artifact.
						  done := true ]
						  on: Error
						  do: [ :ex |
							  [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
							  (allowSpec and: [
								   artifact usedSpeculation and: [ self isStaleSpeculativeEpochError: ex ] ])
								  ifTrue: [ allowSpec := false ]
								  ifFalse: [
									  (litRetries < 1 and: [
										   artifact usedLiteralKeying and: [ self isStaleLiteralHashError: ex ] ])
										  ifTrue: [ litRetries := litRetries + 1 ]
										  ifFalse: [ ex pass ] ] ] ] ].
			  installed ]
			  ensure: [ installsInFlight := installsInFlight - 1 ] ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAsync: aCompiledMethod [

	^ self compileAndInstallAsync: aCompiledMethod optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAsync: aCompiledMethod optLevel: optLevel [

	^ self
		  compileAndInstallAsync: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: false
		  forceBailAtPC: nil
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAsync: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil [
	"Lower aCompiledMethod to LLVM IR (with optional Pass 2 speculative PIC feedback), compile asynchronously off the VM thread without holding self lock, then re-verify method identity under self lock before installing. Falls back cleanly to non-speculative compilation if a speculative epoch goes stale during async compilation. Returns nil if the method was modified or removed during off-thread compilation."

	| picInputs |
	picInputs := self speculativePicInputsFor: aCompiledMethod.
	^ self
		  compileAndInstallAsync: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: aBoolean
		  forceBailAtPC: aPcOrNil
		  picFeedback: (picInputs ifNotNil: [ picInputs first ])
		  speculativeEpoch: (picInputs ifNotNil: [ picInputs second ])
		  allowSpeculativeFallback: picInputs notNil
]

{ #category : 'private' }
LLVMOrcEngine >> compileAndInstallUpgradeAsync: aCompiledMethod optLevel: optLevel [
	"Asynchronously compile and install a hot-tier upgrade for an already-installed warm method, aborting cleanly without resurrecting the method if its warm slot was retired while compiling off-thread."

	| picInputs |
	picInputs := self speculativePicInputsFor: aCompiledMethod.
	^ self
		  compileAndInstallAsync: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: false
		  forceBailAtPC: nil
		  picFeedback: (picInputs ifNotNil: [ picInputs first ])
		  speculativeEpoch: (picInputs ifNotNil: [ picInputs second ])
		  allowSpeculativeFallback: picInputs notNil
		  requireInstalled: true
]

{ #category : 'private' }
LLVMOrcEngine >> compileAndInstallAsync: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil picFeedback: picFeedbackDictOrNil speculativeEpoch: epochOrNil allowSpeculativeFallback: allowFallbackBoolean [

	^ self
		  compileAndInstallAsync: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: aBoolean
		  forceBailAtPC: aPcOrNil
		  picFeedback: picFeedbackDictOrNil
		  speculativeEpoch: epochOrNil
		  allowSpeculativeFallback: allowFallbackBoolean
		  requireInstalled: false
]

{ #category : 'private' }
LLVMOrcEngine >> compileAndInstallAsync: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil picFeedback: picFeedbackDictOrNil speculativeEpoch: epochOrNil allowSpeculativeFallback: allowFallbackBoolean requireInstalled: requireInstalledBoolean [

	^ self
		  compileAndInstallAsync: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: aBoolean
		  forceBailAtPC: aPcOrNil
		  picFeedback: picFeedbackDictOrNil
		  speculativeEpoch: epochOrNil
		  allowSpeculativeFallback: allowFallbackBoolean
		  requireInstalled: requireInstalledBoolean
		  allowLiteralHashRetry: true
]

{ #category : 'private' }
LLVMOrcEngine >> compileAndInstallAsync: aCompiledMethod optLevel: optLevel forceBailSupport: aBoolean forceBailAtPC: aPcOrNil picFeedback: picFeedbackDictOrNil speculativeEpoch: epochOrNil allowSpeculativeFallback: allowFallbackBoolean requireInstalled: requireInstalledBoolean allowLiteralHashRetry: allowLitRetryBoolean [

	| origClass origSelector layout artifact unit committed staleEpochRetry staleLitRetry |
	origClass := aCompiledMethod methodClass.
	origSelector := aCompiledMethod selector.
	layout := self vmLayout.
	artifact := [
		            self
			            lowerMethod: aCompiledMethod
			            withPicFeedback: picFeedbackDictOrNil
			            speculativeEpoch: epochOrNil
			            layout: layout
			            forceBailSupport: aBoolean
			            forceBailAtPC: aPcOrNil
			            optLevel: optLevel ]
		            on: LLVMOrcError
		            do: [ :ex |
			            (allowFallbackBoolean == true and: [ self isStaleInlinedCalleeError: ex ])
				            ifTrue: [
					            ^ self
						              compileAndInstallAsync: aCompiledMethod
						              optLevel: optLevel
						              forceBailSupport: aBoolean
						              forceBailAtPC: aPcOrNil
						              picFeedback: nil
						              speculativeEpoch: nil
						              allowSpeculativeFallback: false
						              requireInstalled: requireInstalledBoolean
						              allowLiteralHashRetry: allowLitRetryBoolean ].
			            ex pass ].
	unit := self
		        compileIRAsync: artifact irString
		        name: artifact functionName
		        optLevel: optLevel.
	committed := false.
	staleEpochRetry := false.
	staleLitRetry := false.
	[
		| result |
		result := self lock critical: [
			          | installed |
			          installsInFlight := (installsInFlight ifNil: [ 0 ]) + 1.
			          [
				          ((self
					            isMethodStillCurrent: aCompiledMethod
					            class: origClass
					            selector: origSelector)
					           and: [
						           requireInstalledBoolean ~= true or: [
							           self hasTrackedValidSlotForMethod: aCompiledMethod ] ])
					          ifFalse: [
						          [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
						          committed := true.
						          installed := nil ]
					          ifTrue: [
						          (self
							           isArtifact: artifact
							           literalHashCurrentForMethod: aCompiledMethod)
							          ifFalse: [
								          [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
								          committed := true.
								          allowLitRetryBoolean == true
									          ifTrue: [ staleLitRetry := true ]
									          ifFalse: [
										          self retireDeadVMExpiredSlotsForMethod: aCompiledMethod ].
								          installed := nil ]
							          ifTrue: [
								          [
									          installed := self
										                       registerUnit: unit
										                       entry: 0
										                       method: aCompiledMethod
										                       flags: artifact flags
										                       artifact: artifact.
									          committed := true ]
									          on: Error
									          do: [ :ex |
										          [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
										          committed := true.
										          (allowFallbackBoolean == true and: [
											           artifact usedSpeculation and: [
												           self isStaleSpeculativeEpochError: ex ] ])
											          ifTrue: [
												          staleEpochRetry := true.
												          installed := nil ]
											          ifFalse: [
												          (artifact usedLiteralKeying and: [
													           self isStaleLiteralHashError: ex ])
													          ifTrue: [
														          allowLitRetryBoolean == true
															          ifTrue: [ staleLitRetry := true ]
															          ifFalse: [
																          self retireDeadVMExpiredSlotsForMethod: aCompiledMethod ].
														          installed := nil ]
													          ifFalse: [ ex pass ] ] ] ] ].
				          installed ]
				          ensure: [ installsInFlight := installsInFlight - 1 ] ].
		(staleEpochRetry or: [ staleLitRetry ]) ifFalse: [ ^ result ] ]
		ifCurtailed: [
			committed ifFalse: [
				[ self retireCodeUnit: unit ] on: Error do: [ :ignore | ] ] ].
	staleLitRetry ifTrue: [
		| freshPic |
		freshPic := allowFallbackBoolean == true
			            ifTrue: [ self speculativePicInputsFor: aCompiledMethod ]
			            ifFalse: [ nil ].
		^ self
			  compileAndInstallAsync: aCompiledMethod
			  optLevel: optLevel
			  forceBailSupport: aBoolean
			  forceBailAtPC: aPcOrNil
			  picFeedback: (freshPic ifNotNil: [ freshPic first ])
			  speculativeEpoch: (freshPic ifNotNil: [ freshPic second ])
			  allowSpeculativeFallback: (allowFallbackBoolean == true and: [ freshPic notNil ])
			  requireInstalled: requireInstalledBoolean
			  allowLiteralHashRetry: false ].
	^ self
		  compileAndInstallAsync: aCompiledMethod
		  optLevel: optLevel
		  forceBailSupport: aBoolean
		  forceBailAtPC: aPcOrNil
		  picFeedback: nil
		  speculativeEpoch: nil
		  allowSpeculativeFallback: false
		  requireInstalled: requireInstalledBoolean
		  allowLiteralHashRetry: allowLitRetryBoolean
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAllFFIMethods [
	"Discover all active eligible UnifiedFFI same-thread callout methods registered in FFIMethodRegistry and compile/install direct C-ABI ORC trampolines at default optLevel 2."

	^ self compileAndInstallAllFFIMethodsOptLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallAllFFIMethodsOptLevel: optLevel [
	"Discover all active eligible UnifiedFFI same-thread callout methods registered in FFIMethodRegistry and compile/install direct C-ABI ORC trampolines at optLevel."

	self isUffiCalloutSupported ifFalse: [
		^ Dictionary new
			  at: #installed put: OrderedCollection new;
			  at: #skipped put: OrderedCollection new;
			  yourself ].
	^ self compileAndInstallMethods: self discoveredFFIMethods optLevel: optLevel
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallCoreHotspots [
	"Compile and install core Pharo hashed-collection probe & lookup hotspots (Set/Dictionary/IdentitySet/IdentityDictionary>>#scanFor:, HashedCollection>>#findElementOrNil:, Dictionary>>#at:ifAbsent:/#at:put:/#includesKey:, Set>>#includes:/#add:) with branchless probe hints and live Pass 2 PIC specialization without modifying any core Pharo package."

	^ self compileAndInstallCoreHotspotsOptLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallCoreHotspotsOptLevel: optLevel [

	^ self compileAndInstallMethods: self discoveredCoreHotspotMethods optLevel: optLevel
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallFFIMethod: aCompiledMethod [

	^ self compileAndInstallFFIMethod: aCompiledMethod optLevel: 2
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileAndInstallFFIMethod: aCompiledMethod optLevel: optLevel [
	"Compile and install a direct C-ABI ORC callout trampoline for an eligible UnifiedFFI callout CompiledMethod."

	self isAvailable ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveCompile'
			errorCode: nil
			pluginMessage: 'LLVMOrcPlugin is not available in this VM' ].
	self isUffiCalloutSupported ifFalse: [
		LLVMOrcUnsupportedMethod
			signalFor: aCompiledMethod
			reason: 'Loaded LLVMOrcPlugin / VM does not advertise uffiCalloutSupported' ].
	(LLVMUFFIStubCompiler canCompileMethod: aCompiledMethod) ifFalse: [
		LLVMOrcUnsupportedMethod
			signalFor: aCompiledMethod
			reason: 'Method is not an eligible same-thread UnifiedFFI callout' ].
	^ self compileAndInstall: aCompiledMethod optLevel: optLevel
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

	self enableForExplicitCompile.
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

	self enableForExplicitCompile.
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
		  unit isUffiStub: (anIRString includesSubstring: '!llvmir.orc.uffi').
		  activeUnits at: handle put: unit.
		  unit ]
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileIRAsync: anIRString name: aNameString optLevel: optLevel [

	^ self
		  compileIRAsync: anIRString
		  name: aNameString
		  optLevel: optLevel
		  timeoutMs: 30000
]

{ #category : 'compiling' }
LLVMOrcEngine >> compileIRAsync: anIRString name: aNameString optLevel: optLevel timeoutMs: timeoutMs [
	"Compile LLVM IR off the VM thread using LLVMOrcPlugin's async compilation primitives without holding self lock while waiting. Falls back cleanly to synchronous compileIR:name:optLevel: on older plugins lacking async primitives."

	^ self
		  compileIRAsync: anIRString
		  name: aNameString
		  optLevel: optLevel
		  timeoutMs: timeoutMs
		  isIdle: self isIdleWorkerProcess
]

{ #category : 'private' }
LLVMOrcEngine >> compileIRAsync: anIRString name: aNameString optLevel: optLevel timeoutMs: timeoutMs isIdle: isIdleBoolean [
	"Compile LLVM IR off the VM thread using LLVMOrcPlugin's async compilation primitives without holding self lock while waiting. Tracks idle-worker jobs separately from user-initiated jobs, performs poll + unit tracking atomically under self lock, and always cancels the job before unregistering the external semaphore in ensure:."

	| timeout sem semaIndex jobHandle completed fallbackToSync startSession deadline isIdle |
	self isAvailable ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveCompileAsync'
			errorCode: nil
			pluginMessage: 'LLVMOrcPlugin is not available in this VM' ].
	isIdle := isIdleBoolean == true.
	isIdle ifFalse: [ self enableForExplicitCompile ].
	timeout := (timeoutMs ifNil: [ 30000 ]) max: 1.
	sem := Semaphore new.
	semaIndex := Smalltalk registerExternalObject: sem.
	jobHandle := nil.
	completed := false.
	fallbackToSync := false.
	startSession := Smalltalk session.
	[
		[
			self lock critical: [
				(isIdle and: [ autoCompileOnIdle ~~ true ]) ifTrue: [
					completed := true.
					LLVMOrcError
						signalPrimitive: 'primitiveCompileAsync'
						errorCode: nil
						pluginMessage: 'Async ORC compilation cancelled' ].
				jobHandle := self
					             primitiveCompileAsync: anIRString
					             name: aNameString
					             opt: optLevel
					             semaphoreIndex: semaIndex.
				(isIdle
					 ifTrue: [ self idleInFlightAsyncJobs ]
					 ifFalse: [ self inFlightAsyncJobs ]) at: jobHandle put: sem ] ]
			on: LLVMOrcError
			do: [ :ex |
				(self isPrimitiveNotFoundError: ex)
					ifTrue: [
						cachedAsyncSupported := false.
						cachedAsyncSession := Smalltalk session.
						fallbackToSync := true ]
					ifFalse: [ ex pass ] ].
		fallbackToSync ifFalse: [
			deadline := Time millisecondClockValue + timeout.
			[
				| pollResult status unit errMsg waitMs |
				Smalltalk session == startSession ifFalse: [
					completed := true.
					LLVMOrcError
						signalPrimitive: 'primitivePollAsync'
						errorCode: nil
						pluginMessage: 'VM session changed during async ORC compilation' ].
				unit := nil.
				errMsg := nil.
				self lock critical: [
					pollResult := self primitivePollAsync: jobHandle.
					status := pollResult at: 1.
					status = 1 ifTrue: [
						| unitHandle |
						unitHandle := pollResult at: 2.
						self removeInFlightAsyncJob: jobHandle.
						unit := LLVMOrcCodeUnit
							        engine: self
							        handle: unitHandle
							        name: aNameString
							        optLevel: optLevel.
						unit isUffiStub: (anIRString includesSubstring: '!llvmir.orc.uffi').
						activeUnits at: unitHandle put: unit.
						completed := true ].
					status = -1 ifTrue: [
						errMsg := (pollResult at: 3) ifNil: [ 'Async ORC compilation failed' ].
						self removeInFlightAsyncJob: jobHandle.
						completed := true ].
					status = -2 ifTrue: [
						self removeInFlightAsyncJob: jobHandle.
						completed := true ] ].
				status = 1 ifTrue: [ ^ unit ].
				status = -1 ifTrue: [
					LLVMOrcError
						signalPrimitive: 'primitivePollAsync'
						errorCode: nil
						pluginMessage: errMsg ].
				status = -2 ifTrue: [
					LLVMOrcError
						signalPrimitive: 'primitivePollAsync'
						errorCode: nil
						pluginMessage: 'Async ORC compilation cancelled' ].
				Time millisecondClockValue >= deadline ifTrue: [
					LLVMOrcError
						signalPrimitive: 'primitiveCompileAsync'
						errorCode: nil
						pluginMessage:
							'Async ORC compilation timed out after ' , timeout asString , ' ms' ].
				waitMs := ((deadline - Time millisecondClockValue) min: 50) max: 1.
				sem waitTimeoutMilliseconds: waitMs ] repeat ] ]
		ensure: [
			(completed not and: [
				 jobHandle notNil and: [ Smalltalk session == startSession ] ]) ifTrue: [
				[ self cancelAsyncJob: jobHandle ]
					on: Error
					do: [ :ignore | ] ].
			semaIndex ifNotNil: [
				[ Smalltalk unregisterExternalObject: sem ]
					on: Error
					do: [ :ignore | ] ] ].
	fallbackToSync ifTrue: [
		^ self compileIR: anIRString name: aNameString optLevel: optLevel ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> configureCoBootstrappedDefaults [
	"Configure this engine for co-bootstrapped LLVM-native images: once the plugin is enabled, <llvmAot> methods are compiled when they are accepted. ORC does not start by itself, neither now nor when the image opens: that takes #enableAutoStartOnResume or #enableAutoStartOnResumeWithIdle: (saved with the image), or PHARO_LLVM_ORC_IDLE=1 for one session."

	self disableAutoStartOnResume.
	autoCompilePragmas := true.
	self installSystemHooks.
	^ self
]

{ #category : 'controlling' }
LLVMOrcEngine >> disable [

	^ self enable: false
]

{ #category : 'controlling' }
LLVMOrcEngine >> disableAutoCompileOnIdle [
	"Cooperatively stop any opt-in background idle tier-up worker without interrupting in-flight installs or user-initiated async compiles, cancelling only idle-worker in-flight async compile jobs so shutdown/snapshot completes promptly."

	| proc stopSem wakeSem deadline |
	self lock critical: [
		autoCompileOnIdle := false.
		proc := tierUpProcess.
		stopSem := tierUpStopSemaphore.
		wakeSem := tierUpWakeSemaphore ].
	[ self cancelIdleInFlightAsyncJobs ] on: Error do: [ :ignore | ].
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

{ #category : 'caching' }
LLVMOrcEngine >> disableDiskCache [

	^ self setOption: 'cacheDir' value: ''
]

{ #category : 'private' }
LLVMOrcEngine >> disabledCacheStats [

	^ Dictionary new
		  at: #enabled put: false;
		  at: #cacheDir put: '';
		  at: #hits put: 0;
		  at: #misses put: 0;
		  at: #stores put: 0;
		  at: #bytesOnDisk put: 0;
		  at: #entryCount put: 0;
		  yourself
]

{ #category : 'caching' }
LLVMOrcEngine >> diskCacheMaxMB: megabytesInteger [

	^ self setOption: 'cacheMaxMB' value: megabytesInteger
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
	"Opt in to enabling the plugin whenever this image opens. The choice is saved with the image; #disableAutoStartOnResume opts out again."

	autoStartOnResume := true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoStartOnResumeWithIdle: aBoolean [
	"As #enableAutoStartOnResume. When aBoolean is true, interactive sessions also start the background worker, which compiles the <llvmAot> methods of the image."

	autoStartOnResume := true.
	autoStartIdleOnResume := aBoolean == true
]

{ #category : 'private' }
LLVMOrcEngine >> enableForExplicitCompile [
	"The plugin is not enabled when an image opens. Enable it for whoever asks for a compilation, so that #compileAndInstall: works without #enable. The background worker never enables it: after #disable it must stay off. PHARO_LLVM_ORC=0 keeps it off. When the plugin refuses, the compilation that follows reports why."

	self isIdleWorkerProcess ifTrue: [ ^ self ].
	self isAvailable ifFalse: [ ^ self ].
	self isOrcDisabledByEnvironment ifTrue: [ ^ self ].
	[ self isEnabled ifFalse: [ self enable ] ]
		on: LLVMOrcError
		do: [ :ignore | ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableAutoTierUp [

	autoTierUp := true
]

{ #category : 'caching' }
LLVMOrcEngine >> enableDiskCacheIn: aDirectoryPathString [

	| pathStr |
	pathStr := (aDirectoryPathString respondsTo: #pathString)
		           ifTrue: [ aDirectoryPathString pathString ]
		           ifFalse: [ aDirectoryPathString asString ].
	^ self setOption: 'cacheDir' value: pathStr
]

{ #category : 'controlling' }
LLVMOrcEngine >> enableGdbSupport: aBoolean [

	^ self setOption: 'gdb' value: aBoolean == true
]

{ #category : 'controlling' }
LLVMOrcEngine >> enablePerfSupport: aBoolean [

	^ self setOption: 'perf' value: aBoolean == true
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
	"Cooperatively stop any running background idle tier-up worker and cancel any in-flight async compile jobs before image snapshot/quit while preserving autoStartOnResume, autoStartIdleOnResume, and autoCompilePragmas preferences for the next session, and remember whether the idle worker was active so save-without-quit can resume it."

	idleWorkerWasRunningBeforeShutDown := autoCompileOnIdle == true.
	[ self cancelAllInFlightAsyncJobs ]
		on: Error
		do: [ :ignore | ].
	[ self disableAutoCompileOnIdle ]
		on: Error
		do: [ :ignore | ].
	quitting == true ifTrue: [
		[ self uninstallAllGenericDispatchers ]
			on: Error
			do: [ :ignore | ].
		[ self revertAllPrimitives ]
			on: Error
			do: [ :ignore | ] ]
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
	"Invalidate all handles, in-flight async jobs, cached plugin availability, and cached VM layout from a previous VM session after image snapshot/restart without stalling startup on stale prior-session processes or a held prior-session Monitor."

	| oldProc oldSem oldWakeSem oldAsyncSems |
	idleWorkerWasRunningBeforeShutDown := false.
	autoCompileOnIdle := false.
	oldProc := tierUpProcess.
	oldSem := tierUpStopSemaphore.
	oldWakeSem := tierUpWakeSemaphore.
	oldAsyncSems := (inFlightAsyncJobs
		                 ifNil: [ #(  ) ]
		                 ifNotNil: [ inFlightAsyncJobs values asArray ])
	                , (idleInFlightAsyncJobs
		                   ifNil: [ #(  ) ]
		                   ifNotNil: [ idleInFlightAsyncJobs values asArray ]).
	tierUpProcess := nil.
	tierUpStopSemaphore := nil.
	tierUpWakeSemaphore := nil.
	inFlightAsyncJobs := Dictionary new.
	idleInFlightAsyncJobs := Dictionary new.
	oldSem ifNotNil: [ [ oldSem signal ] on: Error do: [ :ignore | ] ].
	oldWakeSem ifNotNil: [ [ oldWakeSem signal ] on: Error do: [ :ignore | ] ].
	oldAsyncSems do: [ :sem |
		sem ifNotNil: [ [ sem signal ] on: Error do: [ :ignore | ] ] ].
	(oldProc notNil and: [ oldProc ~~ Processor activeProcess and: [ oldProc isTerminated not ] ]) ifTrue: [
		[ oldProc terminate ] on: Error do: [ :ignore | ] ].
	lock := Monitor new.
	self lock critical: [
		installsInFlight := 0.
		activeUnits values do: [ :u | u markRetired ].
		installedBySlot values do: [ :m | m markRetired ].
		self primitiveOverrides values do: [ :po | po markReverted ].
		activeUnits := Dictionary new.
		installedBySlot := Dictionary new.
		primitiveOverrides := Dictionary new.
		genericDispatcherUnits := Dictionary new.
		inFlightAsyncJobs := Dictionary new.
		idleInFlightAsyncJobs := Dictionary new.
		self pendingTierUpQueue removeAll.
		self pendingTierUpSet removeAll.
		self upgradingMethods removeAll.
		self reprofilingHotMethods removeAll.
		self reprofiledOnceMethods removeAll.
		self upgradeFailedMethods removeAll.
		cachedLayout := nil.
		cachedLayoutSession := nil.
		cachedAvailable := nil.
		cachedSession := nil.
		cachedAsyncSupported := nil.
		cachedAsyncSession := nil.
		cachedTelemetrySupported := nil.
		cachedTelemetrySession := nil.
		cachedGenericDispatcherSupported := nil.
		cachedGenericDispatcherSession := nil.
		cachedUffiSupported := nil.
		cachedUffiSession := nil.
		cachedInvokePrimitiveSupported := nil.
		cachedInvokePrimitiveSession := nil.
		cachedCompileObjectSupported := nil.
		cachedCompileObjectSession := nil.
		lastAdaptivePollMs := nil.
		adaptiveFailedKeys := Set new.
		adaptivePromotedCount := 0.
		methodHeaderBcIndex := nil.
		resolvedKeyCache := nil.
		methodKeyIndexSession := nil.
		lastMethodIndexRebuildMs := nil ].
	self installSystemHooks.
	self maybeAutoStartOnResume
]

{ #category : 'querying' }
LLVMOrcEngine >> info [

	| arr dict |
	arr := self primitiveInfo.
	arr ifNil: [
		LLVMOrcError
			signalPrimitive: 'primitiveInfo'
			errorCode: nil
			pluginMessage: 'LLVMOrcPlugin is not available in this VM' ].
	dict := Dictionary new
		        at: #abiVersion put: (arr at: 1);
		        at: #llvmVersion put: (arr at: 2);
		        at: #hostTriple put: (arr at: 3);
		        at: #hostCpu put: (arr at: 4);
		        at: #hostFeatures put: (arr at: 5);
		        at: #enabled put: (arr at: 6);
		        yourself.
	arr size >= 7 ifTrue: [ dict at: #pipeline put: (arr at: 7) ].
	arr size >= 8 ifTrue: [ dict at: #hotColdSplit put: (arr at: 8) == true ].
	arr size >= 9 ifTrue: [
		dict at: #preserveMostColdHelpers put: (arr at: 9) == true ].
	arr size >= 10 ifTrue: [
		dict at: #matrixIntrinsicsSupported put: (arr at: 10) == true ].
	arr size >= 11 ifTrue: [
		dict at: #uffiCalloutSupported put: (arr at: 11) == true ].
	^ dict
]

{ #category : 'controlling' }
LLVMOrcEngine >> hotColdSplitEnabled [
	"Answer whether LLVM HotColdSplittingPass is enabled in LLVMOrcPlugin (default true at -O2/-O3)."

	self isAvailable ifFalse: [ ^ false ].
	^ self info at: #hotColdSplit ifAbsent: [ false ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> hotColdSplitEnabled: aBoolean [

	^ self setOption: 'hotColdSplit' value: aBoolean == true
]

{ #category : 'controlling' }
LLVMOrcEngine >> pipelineMode [
	"Answer the active LLVMOrcPlugin PassBuilder pipeline mode ('spur64' or 'default')."

	self isAvailable ifFalse: [ ^ 'unavailable' ].
	^ self info at: #pipeline ifAbsent: [ 'default' ]
]

{ #category : 'controlling' }
LLVMOrcEngine >> pipelineMode: aModeStringOrSymbol [
	"Select the LLVMOrcPlugin PassBuilder optimization pipeline ('spur64' or 'default')."

	^ self setOption: 'pipeline' value: aModeStringOrSymbol asString
]

{ #category : 'querying' }
LLVMOrcEngine >> preserveMostColdHelpers [
	"Answer whether the running VM compiled the 7 AOT-only cold helpers with preserve_mostcc."

	self isAvailable ifFalse: [ ^ false ].
	^ self info at: #preserveMostColdHelpers ifAbsent: [ false ]
]

{ #category : 'initialization' }
LLVMOrcEngine >> initialize [

	super initialize.
	lock := Monitor new.
	activeUnits := Dictionary new.
	installedBySlot := Dictionary new.
	primitiveOverrides := Dictionary new.
	genericDispatcherUnits := Dictionary new.
	inFlightAsyncJobs := Dictionary new.
	idleInFlightAsyncJobs := Dictionary new.
	hooksInstalled := false.
	autoCompilePragmas := false.
	autoTierUp := false.
	autoCompileOnIdle := false.
	useAsyncCompile := nil.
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
	cachedTelemetrySupported := nil.
	cachedTelemetrySession := nil.
	autoPromoteAdaptive := false.
	adaptiveMinScore := 32.
	adaptiveBatchSize := 8.
	adaptiveOptLevel := 2.
	adaptivePollIntervalMs := 500.
	lastAdaptivePollMs := nil.
	adaptiveFailedKeys := Set new.
	adaptivePromotedCount := 0.
	methodHeaderBcIndex := nil.
	resolvedKeyCache := nil.
	methodKeyIndexSession := nil.
	lastMethodIndexRebuildMs := nil.
	useSpeculativePicFeedback := true.
	foldImmediateLiterals := false.
	self installSystemHooks
]

{ #category : 'private' }
LLVMOrcEngine >> idleInFlightAsyncJobs [

	^ idleInFlightAsyncJobs ifNil: [ idleInFlightAsyncJobs := Dictionary new ]
]

{ #category : 'private' }
LLVMOrcEngine >> inFlightAsyncJobs [

	^ inFlightAsyncJobs ifNil: [ inFlightAsyncJobs := Dictionary new ]
]

{ #category : 'private' }
LLVMOrcEngine >> isIdleWorkerProcess [

	^ tierUpProcess notNil and: [ Processor activeProcess == tierUpProcess ]
]

{ #category : 'private' }
LLVMOrcEngine >> removeInFlightAsyncJob: jobHandle [

	self inFlightAsyncJobs removeKey: jobHandle ifAbsent: [ ].
	self idleInFlightAsyncJobs removeKey: jobHandle ifAbsent: [ ]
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
LLVMOrcEngine >> isAsyncCompileSupported [
	"Answer whether the loaded LLVMOrcPlugin supports the additive async compilation and persistent disk ObjectCache primitives (cached per VM session)."

	| currentSession raw |
	self isAvailable ifFalse: [ ^ false ].
	currentSession := Smalltalk session.
	(cachedAsyncSupported notNil and: [ cachedAsyncSession == currentSession ]) ifTrue: [
		^ cachedAsyncSupported ].
	raw := [ self primitiveCacheStats ]
		       on: LLVMOrcError
		       do: [ :ex |
			       (self isPrimitiveNotFoundError: ex) ifTrue: [
				       cachedAsyncSupported := false.
				       cachedAsyncSession := currentSession ].
			       ^ false ].
	cachedAsyncSupported := raw isArray and: [ raw size >= 7 ].
	cachedAsyncSession := currentSession.
	^ cachedAsyncSupported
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
LLVMOrcEngine >> isAdaptiveDisabledByEnvironment [

	^ #( '0' 'false' 'off' 'no' ) includes:
		  (self environmentVariableNamed: 'PHARO_LLVM_ORC_ADAPTIVE') asLowercase
]

{ #category : 'private' }
LLVMOrcEngine >> isAdaptiveEnabledByEnvironment [

	^ #( '1' 'true' 'on' 'yes' ) includes:
		  (self environmentVariableNamed: 'PHARO_LLVM_ORC_ADAPTIVE') asLowercase
]

{ #category : 'private' }
LLVMOrcEngine >> isTwoTierDisabledByEnvironment [

	^ #( '0' 'false' 'off' 'no' ) includes:
		  (self environmentVariableNamed: 'PHARO_LLVM_ORC_TWOTIER') asLowercase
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
	"Off by default. Activate LLVMOrcPlugin on session startup when autoStartOnResume was enabled or PHARO_LLVM_ORC_IDLE=1, unless PHARO_LLVM_ORC suppresses it. When autoStartIdleOnResume was enabled too and the session is interactive, or when PHARO_LLVM_ORC_IDLE=1, also enqueue the existing native <llvmAot> methods and start the background idle tier-up worker."

	(autoStartOnResume == true or: [ self isOrcIdleForcedByEnvironment ]) ifFalse: [ ^ self ].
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

	^ self isOrcIdleForcedByEnvironment or: [
		  autoStartIdleOnResume == true and: [ self isInteractiveSession ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> isMethodStillCurrent: aCompiledMethod [
	"Answer true if aCompiledMethod is still the currently installed, non-obsolete CompiledMethod in its methodClass under its selector."

	^ self isMethodValidForTierUp: aCompiledMethod
]

{ #category : 'private' }
LLVMOrcEngine >> isMethodStillCurrent: aCompiledMethod class: expectedClass selector: expectedSelector [
	"Answer true if aCompiledMethod is still installed unmodified at expectedClass>>expectedSelector and expectedClass is not obsolete."

	(self isMethodStillCurrent: aCompiledMethod) ifFalse: [ ^ false ].
	expectedClass ifNil: [ ^ false ].
	expectedSelector ifNil: [ ^ false ].
	((expectedClass respondsTo: #isObsolete) and: [ expectedClass isObsolete ]) ifTrue: [
		^ false ].
	aCompiledMethod methodClass == expectedClass ifFalse: [ ^ false ].
	aCompiledMethod selector == expectedSelector ifFalse: [ ^ false ].
	^ (expectedClass compiledMethodAt: expectedSelector ifAbsent: [ nil ]) == aCompiledMethod
]

{ #category : 'testing' }
LLVMOrcEngine >> isMethodInstalled: aCompiledMethod [
	"Answer true if aCompiledMethod is currently installed in a live ORC slot or registered in the VM AOT registry."

	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	(self isMethodAlreadyInstalled: aCompiledMethod) ifTrue: [ ^ true ].
	self isAvailable ifFalse: [ ^ false ].
	^ [ (self primitiveSlotFor: aCompiledMethod) notNil ]
		  on: LLVMOrcError
		  do: [ :ignore | false ]
]

{ #category : 'testing' }
LLVMOrcEngine >> isFFIMethodEligible: aCompiledMethod [
	"Answer whether aCompiledMethod is an already-generated same-thread UnifiedFFI callout method eligible for direct ORC C-ABI trampoline compilation."

	^ LLVMUFFIStubCompiler canCompileMethod: aCompiledMethod
]

{ #category : 'testing' }
LLVMOrcEngine >> isUffiCalloutSupported [
	"Answer whether the loaded LLVMOrcPlugin and running VM support !llvmir.orc.uffi UnifiedFFI direct C-ABI callout stubs (cached per VM session)."

	| currentSession info |
	self isAvailable ifFalse: [ ^ false ].
	currentSession := Smalltalk session.
	(cachedUffiSupported notNil and: [ cachedUffiSession == currentSession ]) ifTrue: [
		^ cachedUffiSupported ].
	info := [ self info ] on: Error do: [ :ignore | ^ false ].
	cachedUffiSupported := (info at: #uffiCalloutSupported ifAbsent: [ false ]) == true.
	cachedUffiSession := currentSession.
	^ cachedUffiSupported
]

{ #category : 'testing' }
LLVMOrcEngine >> isTelemetrySupported [
	"Answer whether the loaded LLVMOrcPlugin and running VM support Pass 2 hot-method and PIC telemetry primitives (cached per VM session)."

	| currentSession raw |
	self isAvailable ifFalse: [ ^ false ].
	currentSession := Smalltalk session.
	(cachedTelemetrySupported notNil and: [ cachedTelemetrySession == currentSession ]) ifTrue: [
		^ cachedTelemetrySupported ].
	raw := [ self primitiveHotMethods: 1 minScore: 0 ]
		       on: LLVMOrcError
		       do: [ :ex |
			       (self isTelemetryUnsupportedError: ex) ifTrue: [
				       cachedTelemetrySupported := false.
				       cachedTelemetrySession := currentSession ].
			       ^ false ].
	cachedTelemetrySupported := raw isArray.
	cachedTelemetrySession := currentSession.
	^ cachedTelemetrySupported
]

{ #category : 'private' }
LLVMOrcEngine >> isTelemetryUnsupportedError: anLLVMOrcError [
	"Answer true if anLLVMOrcError indicates telemetry primitives are absent (older plugin: #'not found') or unsupported by the running VM ABI (ABI-v1 VM: #'unsupported operation')."

	| code |
	anLLVMOrcError ifNil: [ ^ false ].
	code := anLLVMOrcError errorCode.
	^ code == #'not found' or: [ code == #'unsupported operation' ]
]

{ #category : 'private' }
LLVMOrcEngine >> isPrimitiveNotFoundError: anLLVMOrcError [
	"Answer true only if anLLVMOrcError indicates the named external primitive is absent in an older LLVMOrcPlugin build (#'not found' / PrimErrNotFound). Never classify #'unsupported operation' (returned by a poisoned plugin) or nil/empty error codes as primitive-not-found."

	anLLVMOrcError ifNil: [ ^ false ].
	^ anLLVMOrcError errorCode == #'not found'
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

{ #category : 'hashing' }
LLVMOrcEngine >> literalHashFor: aCompiledMethod [
	"Compute the exact GC-invariant 64-bit FNV-1a literal hash matching pharo-vm C `llvmir_aot_compute_lit_hash`."

	^ self class literalHashFor: aCompiledMethod
]

{ #category : 'lowering' }
LLVMOrcEngine >> lowerMethod: aCompiledMethod withPicFeedback: aPicProfileOrMapOrNil [
	"Lower aCompiledMethod using either a PIC profile Dictionary (#aotEpoch/#sites), a bcOff->LLVMOrcPicSite Dictionary, or nil."

	| picMap epoch |
	picMap := nil.
	epoch := nil.
	aPicProfileOrMapOrNil ifNotNil: [ :fb |
		(fb isKindOf: Dictionary) ifTrue: [
			(fb includesKey: #sites)
				ifTrue: [
					epoch := fb at: #aotEpoch ifAbsent: [ nil ].
					picMap := Dictionary new.
					(fb at: #sites ifAbsent: [ #(  ) ]) do: [ :site |
						(site isMonomorphic or: [ site isPolymorphic or: [ site isEntrySignatureSite ] ])
							ifTrue: [
								site isMonomorphicPure ifTrue: [ site resolveCalleeUsing: self ].
								picMap at: site bcOff put: site ] ].
					(fb at: #entrySite ifAbsent: [ nil ]) ifNotNil: [ :es |
						picMap at: es bcOff put: es ] ]
				ifFalse: [
					picMap := fb.
					epoch := 1 ] ] ].
	^ self
		  lowerMethod: aCompiledMethod
		  withPicFeedback: picMap
		  speculativeEpoch: epoch
		  layout: (self isAvailable
				   ifTrue: [ self vmLayout ]
				   ifFalse: [ LLVMTargetLayout defaultOffline ])
		  forceBailSupport: false
		  forceBailAtPC: nil
		  optLevel: 3
]

{ #category : 'private' }
LLVMOrcEngine >> hostTripleForLayout: aLayout [

	(aLayout notNil and: [
		 (aLayout respondsTo: #targetTriple) and: [
			 aLayout targetTriple notNil and: [ aLayout targetTriple isNotEmpty ] ] ])
		ifTrue: [ ^ aLayout targetTriple ].
	self isAvailable ifTrue: [
		([ self info at: #hostTriple ifAbsent: [ nil ] ]
			 on: Error
			 do: [ :ignore | nil ]) ifNotNil: [ :tr |
			tr isNotEmpty ifTrue: [ ^ tr ] ] ].
	^ 'x86_64-unknown-linux-gnu'
]

{ #category : 'private' }
LLVMOrcEngine >> shouldForceBranchlessForCoreMethod: aCompiledMethod [
	"Answer true when aCompiledMethod is a core Pharo open-addressing hash-table probe loop (Set/Dictionary/IdentitySet/IdentityDictionary>>#scanFor:) without an explicit <llvmBranchless> pragma, enabling branchless !unpredictable lowering without dirtying core packages."

	| cls |
	(aCompiledMethod isCompiledMethod and: [ aCompiledMethod selector == #scanFor: ])
		ifFalse: [ ^ false ].
	cls := aCompiledMethod methodClass.
	cls ifNil: [ ^ false ].
	^ #( #Set #Dictionary #IdentitySet #IdentityDictionary #HashedCollection )
		  includes: cls name
]

{ #category : 'private' }
LLVMOrcEngine >> lowerMethod: aCompiledMethod withPicFeedback: picFeedbackDictOrNil speculativeEpoch: epochOrNil layout: aLayout forceBailSupport: aBoolean forceBailAtPC: aPcOrNil [

	^ self
		  lowerMethod: aCompiledMethod
		  withPicFeedback: picFeedbackDictOrNil
		  speculativeEpoch: epochOrNil
		  layout: aLayout
		  forceBailSupport: aBoolean
		  forceBailAtPC: aPcOrNil
		  optLevel: 3
]

{ #category : 'private' }
LLVMOrcEngine >> lowerMethod: aCompiledMethod withPicFeedback: picFeedbackDictOrNil speculativeEpoch: epochOrNil layout: aLayout forceBailSupport: aBoolean forceBailAtPC: aPcOrNil optLevel: optLevelInt [

	| lowering effOpt |
	(aPcOrNil isNil and: [
		 aCompiledMethod isCompiledMethod and: [
			 (self isAvailable not or: [ self isUffiCalloutSupported ]) and: [
				 LLVMUFFIStubCompiler canCompileMethod: aCompiledMethod ] ] ]) ifTrue: [
		^ LLVMUFFIStubCompiler
			  compileMethod: aCompiledMethod
			  layout: aLayout
			  triple: (self hostTripleForLayout: aLayout)
			  speculativeEpoch: epochOrNil
			  forceBailSupport: aBoolean ].
	effOpt := optLevelInt ifNil: [ 2 ].
	lowering := LLVMAOTSliceLowering new
		            targetLayout: aLayout;
		            forceBailSupport: aBoolean;
		            forceBailAtPC: aPcOrNil;
		            foldImmediateLiterals: self foldImmediateLiterals;
		            picFeedback: picFeedbackDictOrNil;
		            speculativeEpoch: epochOrNil;
		            enableClusterInlining: effOpt >= 2;
		            picResolverBlock: [ :cm | self picMapAtEpoch: epochOrNil forMethod: cm ];
		            yourself.
	(self shouldForceBranchlessForCoreMethod: aCompiledMethod) ifTrue: [
		lowering branchlessOverride: true ].
	^ lowering lowerMethod: aCompiledMethod
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> picMapAtEpoch: expectedEpoch forMethod: aCompiledMethod [
	"Query Pass 2 PIC profile for a callee CompiledMethod during multi-method cluster compilation, returning a bcOff->LLVMOrcPicSite Dictionary iff the live epoch matches expectedEpoch."

	| profile sites entrySite map |
	(expectedEpoch isInteger and: [ expectedEpoch > 0 ]) ifFalse: [ ^ nil ].
	(self useSpeculativePicFeedback and: [ self isTelemetrySupported ]) ifFalse: [ ^ nil ].
	profile := [ self picProfileFor: aCompiledMethod ]
		           on: Error
		           do: [ :ignore | ^ nil ].
	(profile at: #aotEpoch ifAbsent: [ 0 ]) = expectedEpoch ifFalse: [ ^ nil ].
	sites := profile at: #sites ifAbsent: [ #(  ) ].
	entrySite := profile at: #entrySite ifAbsent: [ nil ].
	map := Dictionary new.
	sites do: [ :site |
		(site isMonomorphic or: [ site isPolymorphic ]) ifTrue: [
			site isMonomorphicPure ifTrue: [ site resolveCalleeUsing: self ].
			map at: site bcOff put: site ] ].
	entrySite ifNotNil: [ map at: entrySite bcOff put: entrySite ].
	^ map
]

{ #category : 'private' }
LLVMOrcEngine >> isArtifactInlinedCalleesCurrent: anArtifactOrNil [
	"Answer false when any inlined callee snapshot recorded on `anArtifactOrNil` no longer matches that callee CompiledMethod's live header, bytecodes, or literal hash."

	| snaps |
	anArtifactOrNil ifNil: [ ^ true ].
	(anArtifactOrNil respondsTo: #inlinedCalleeSnapshots) ifFalse: [ ^ true ].
	snaps := anArtifactOrNil inlinedCalleeSnapshots.
	(snaps isNil or: [ snaps isEmpty ]) ifTrue: [ ^ true ].
	^ snaps allSatisfy: [ :snap |
		  LLVMAOTSliceLowering isInlinedCalleeSnapshotCurrent: snap ]
]

{ #category : 'private' }
LLVMOrcEngine >> isArtifact: anArtifactOrNil literalHashCurrentForMethod: aCompiledMethod [
	"Answer false when `anArtifactOrNil` folded immediate literals (`usedLiteralKeying`) under an `expectedLiteralHash` that no longer matches `aCompiledMethod`'s live literal hash."

	(anArtifactOrNil notNil and: [
		 anArtifactOrNil usedLiteralKeying and: [
			 anArtifactOrNil expectedLiteralHash notNil ] ]) ifFalse: [ ^ true ].
	^ (self literalHashFor: aCompiledMethod) = anArtifactOrNil expectedLiteralHash
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> isStaleInlinedCalleeError: anError [

	| msg |
	(anError isKindOf: LLVMOrcError) ifFalse: [ ^ false ].
	anError errorCode == #'stale inlined callee' ifTrue: [ ^ true ].
	msg := ((anError pluginMessage ifNil: [ anError messageText ]) ifNil: [ '' ]) asLowercase.
	^ msg includesSubstring: 'inlined callee'
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> isStaleLiteralHashError: anError [

	| msg |
	(anError isKindOf: LLVMOrcError) ifFalse: [ ^ false ].
	anError errorCode == #'stale literal hash' ifTrue: [ ^ true ].
	msg := ((anError pluginMessage ifNil: [ anError messageText ]) ifNil: [ '' ]) asLowercase.
	^ msg includesSubstring: 'literal hash changed'
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> isStaleSpeculativeEpochError: anError [

	| code msg |
	(anError isKindOf: LLVMOrcError) ifFalse: [ ^ false ].
	(self isStaleLiteralHashError: anError) ifTrue: [ ^ false ].
	(self isStaleInlinedCalleeError: anError) ifTrue: [ ^ true ].
	code := anError errorCode.
	code == #'no modification' ifTrue: [ ^ true ].
	msg := ((anError pluginMessage ifNil: [ anError messageText ]) ifNil: [ '' ]) asLowercase.
	^ (msg includesSubstring: 'stale') or: [ msg includesSubstring: 'epoch' ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> speculativePicInputsFor: aCompiledMethod [
	"Query Pass 2 PIC profile for aCompiledMethod and return { picMap. epoch } when usable monomorphic, polymorphic (!prof), or entry-frame type feedback is present, or nil."

	| profile epoch sites entrySite picMap hasUsable |
	(self useSpeculativePicFeedback and: [ self isTelemetrySupported ]) ifFalse: [ ^ nil ].
	profile := [ self picProfileFor: aCompiledMethod ]
		           on: Error
		           do: [ :ignore | ^ nil ].
	epoch := profile at: #aotEpoch ifAbsent: [ 0 ].
	sites := profile at: #sites ifAbsent: [ #(  ) ].
	entrySite := profile at: #entrySite ifAbsent: [ nil ].
	(epoch isInteger and: [ epoch > 0 and: [ sites isNotEmpty or: [ entrySite notNil ] ] ])
		ifFalse: [ ^ nil ].
	picMap := Dictionary new.
	hasUsable := false.
	sites do: [ :site |
		site isMonomorphic ifTrue: [
			site isMonomorphicPure ifTrue: [ site resolveCalleeUsing: self ].
			picMap at: site bcOff put: site.
			(site isMonomorphicQuick
				 or: [ (site isMonomorphicPure and: [ site resolvedCalleeMethod notNil ])
				 or: [ (LLVMAOTSpeculativeInliner
					        isEligibleForSpeculativeIntrinsicSite: site
					        nargs: site nargs)
				 or: [ (LLVMAOTSpecializationAndVectorPass
					        typeNameForSpurClassIndex: site rcvrClassIdx) notNil
				 or: [ (site isArg0Monomorphic and: [
					        (LLVMAOTSpecializationAndVectorPass
						         typeNameForSpurClassIndex: site arg0ClassIdx) notNil ])
				 or: [ site isArg1Monomorphic and: [
					       (LLVMAOTSpecializationAndVectorPass
						        typeNameForSpurClassIndex: site arg1ClassIdx) notNil ] ] ] ] ] ])
				ifTrue: [ hasUsable := true ] ].
		site isPolymorphic ifTrue: [
			picMap at: site bcOff put: site.
			hasUsable := true ] ].
	entrySite ifNotNil: [
		picMap at: entrySite bcOff put: entrySite.
		((entrySite isEntryRcvrMonomorphic and: [
			  (LLVMAOTSpecializationAndVectorPass
				   typeNameForSpurClassIndex: entrySite rcvrClassIdx) notNil ])
			 or: [
				 (0 to: 3) anySatisfy: [ :ai |
					 (entrySite isEntryArgMonomorphicAt: ai) and: [
						 (LLVMAOTSpecializationAndVectorPass
							  typeNameForSpurClassIndex: (entrySite entryArgClassIdxAt: ai)) notNil ] ] ])
			ifTrue: [ hasUsable := true ] ].
	hasUsable ifFalse: [ ^ nil ].
	^ { picMap. epoch }
]

{ #category : 'private' }
LLVMOrcEngine >> lock [

	^ lock ifNil: [ lock := Monitor new ]
]

{ #category : 'querying' }
LLVMOrcEngine >> methodKeyFor: aCompiledMethod [
	"Compute the VM AOT registry key { headerOop. fnv1a64. bcLen } directly from aCompiledMethod, or nil if invalid."

	^ self methodRegistryKeyFor: aCompiledMethod
]

{ #category : 'private' }
LLVMOrcEngine >> methodDisplayNameFor: aCompiledMethod [

	| clsName |
	clsName := aCompiledMethod methodClass
		           ifNil: [ '<anonymous>' ]
		           ifNotNil: [ :cls | (cls name ifNil: [ cls printString ]) asString ].
	^ clsName , '>>#' , (aCompiledMethod selector ifNil: [ '?' ]) asString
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
			 self hasTrackedUpgradeState not and: [
				 (pendingTierUpQueue isNil or: [ pendingTierUpQueue isEmpty ]) and: [
					 resolvedKeyCache isNil or: [ resolvedKeyCache isEmpty ] ] ] ] ]) ifTrue: [ ^ self ].
	self lock critical: [
		| affectedBehaviors pkg matches hasLiveSlots |
		hasLiveSlots := installedBySlot isEmpty not.
		(hasLiveSlots not and: [
			 self hasTrackedUpgradeState not and: [
				 self pendingTierUpQueue isEmpty and: [
					 resolvedKeyCache isNil or: [ resolvedKeyCache isEmpty ] ] ] ]) ifTrue: [ ^ self ].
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
		resolvedKeyCache ifNotNil: [ :cache |
			| staleKeys |
			staleKeys := OrderedCollection new.
			cache keysAndValuesDo: [ :k :m |
				((self isMethodValidForTierUp: m) not or: [
					 affectedBehaviors includes: m methodClass ]) ifTrue: [ staleKeys add: k ] ].
			staleKeys do: [ :k | cache removeKey: k ifAbsent: [ ] ] ].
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
			 self hasTrackedUpgradeState not and: [
				 autoCompilePragmas ~= true and: [
					 autoTierUp ~= true and: [
						 (pendingTierUpQueue isNil or: [ pendingTierUpQueue isEmpty ]) and: [
							 methodHeaderBcIndex isNil and: [
								 resolvedKeyCache isNil or: [ resolvedKeyCache isEmpty ] ] ] ] ] ] ] ]) ifTrue: [ ^ self ].
	anAnnouncement ifNil: [ ^ self ].
	annClass := anAnnouncement class.
	methodRemovedClass := Smalltalk globals at: #MethodRemoved ifAbsent: [ nil ].
	(annClass == methodRemovedClass and: [
		 self installsInFlight = 0 and: [
			 installedBySlot isEmpty and: [
				 self hasTrackedUpgradeState not and: [
					 (pendingTierUpQueue isNil or: [ pendingTierUpQueue isEmpty ]) and: [
						 methodHeaderBcIndex isNil and: [
							 resolvedKeyCache isNil or: [ resolvedKeyCache isEmpty ] ] ] ] ] ] ]) ifTrue: [ ^ self ].
	self lock critical: [
		| oldMethod newMethod |
		(installedBySlot isEmpty and: [
			 self hasTrackedUpgradeState not and: [
				 autoCompilePragmas ~= true and: [
					 autoTierUp ~= true and: [
						 self pendingTierUpQueue isEmpty and: [
							 methodHeaderBcIndex isNil and: [
								 resolvedKeyCache isNil or: [ resolvedKeyCache isEmpty ] ] ] ] ] ] ]) ifTrue: [ ^ self ].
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
			self evictCompiledMethodFromLookupCaches: oldMethod.
			installedBySlot isEmpty ifFalse: [
				self retireMethodIfInstalled: oldMethod ] ].
		newMethod ifNotNil: [
			self indexCompiledMethodIntoHeaderBcIndex: newMethod.
			self forgetAdaptiveFailedKeyForMethod: newMethod ].
		(installedBySlot isEmpty not and: [
			 (self isUffiMarshallingSupportMethod: oldMethod) or: [
				 self isUffiMarshallingSupportMethod: newMethod ] ]) ifTrue: [
			self retireInstalledUffiMethods ].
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

{ #category : 'telemetry' }
LLVMOrcEngine >> hotMethodsTop: maxCount minScore: minScore [
	"Query Pass 2 hot-method telemetry from LLVMOrcPlugin, returning an Array of Dictionaries sorted descending by hotScore (or #() if telemetry is unsupported)."

	| limit raw out |
	(maxCount isNil or: [ maxCount <= 0 ]) ifTrue: [ ^ #(  ) ].
	self isTelemetrySupported ifFalse: [ ^ #(  ) ].
	limit := maxCount max: 1.
	raw := [ self primitiveHotMethods: limit minScore: ((minScore ifNil: [ 0 ]) max: 0) ]
		       on: LLVMOrcError
		       do: [ :ex |
			       (self isTelemetryUnsupportedError: ex) ifTrue: [
				       cachedTelemetrySupported := false.
				       cachedTelemetrySession := Smalltalk session.
				       ^ #(  ) ].
			       ex pass ].
	raw isArray ifFalse: [ ^ #(  ) ].
	out := OrderedCollection new: raw size.
	raw do: [ :tuple |
		(tuple isArray and: [ tuple size >= 8 ]) ifTrue: [
			out add: (Dictionary new
					 at: #headerOop put: (tuple at: 1);
					 at: #hash put: (tuple at: 2);
					 at: #bcLen put: (tuple at: 3);
					 at: #hotScore put: (tuple at: 4);
					 at: #osrCount put: (tuple at: 5);
					 at: #numPicSites put: (tuple at: 6);
					 at: #monoPicSites put: (tuple at: 7);
					 at: #polyPicSites put: (tuple at: 8);
					 at: #litHash put: (tuple size >= 9
							  ifTrue: [ (tuple at: 9) ifNil: [ 0 ] ]
							  ifFalse: [ 0 ]);
					 yourself) ] ].
	^ out asArray
]

{ #category : 'telemetry' }
LLVMOrcEngine >> picProfileFor: aCompiledMethod [
	"Query Pass 2 PIC site profile for aCompiledMethod, answering a Dictionary with #aotEpoch, #method, #sites (Array of call-site LLVMOrcPicSite), #entrySite (entry-signature LLVMOrcPicSite or nil), #monoCount, #polyCount, and #emptyCount."

	| raw epoch rawSites allSites entrySite sites monoCount polyCount emptyCount |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [
		^ self emptyPicProfileFor: aCompiledMethod ].
	self isTelemetrySupported ifFalse: [ ^ self emptyPicProfileFor: aCompiledMethod ].
	raw := [ self primitivePicProfileFor: aCompiledMethod ]
		       on: LLVMOrcError
		       do: [ :ex |
			       (self isTelemetryUnsupportedError: ex) ifTrue: [
				       cachedTelemetrySupported := false.
				       cachedTelemetrySession := Smalltalk session.
				       ^ self emptyPicProfileFor: aCompiledMethod ].
			       ex pass ].
	(raw isArray and: [ raw size >= 2 ]) ifFalse: [
		^ self emptyPicProfileFor: aCompiledMethod ].
	epoch := raw at: 1.
	rawSites := (raw at: 2) ifNil: [ #(  ) ].
	allSites := (rawSites collect: [ :tuple | LLVMOrcPicSite fromPrimitiveTuple: tuple ]) asArray.
	entrySite := allSites detect: [ :s | s isEntrySignatureSite ] ifNone: [ nil ].
	sites := (allSites reject: [ :s | s isEntrySignatureSite ]) asArray.
	monoCount := 0.
	polyCount := 0.
	emptyCount := 0.
	sites do: [ :site |
		site isMonomorphic
			ifTrue: [ monoCount := monoCount + 1 ]
			ifFalse: [
				site isPolymorphic
					ifTrue: [ polyCount := polyCount + 1 ]
					ifFalse: [ emptyCount := emptyCount + 1 ] ] ].
	^ Dictionary new
		  at: #aotEpoch put: epoch;
		  at: #method put: aCompiledMethod;
		  at: #sites put: sites;
		  at: #entrySite put: entrySite;
		  at: #monoCount put: monoCount;
		  at: #polyCount put: polyCount;
		  at: #emptyCount put: emptyCount;
		  yourself
]

{ #category : 'telemetry' }
LLVMOrcEngine >> resetTelemetry [
	"Clear Pass 2 hot-method & PIC telemetry in the VM (when supported) as well as local adaptive backoff and key-resolution caches. Answers true if VM telemetry was reset, false if unsupported."

	self lock critical: [
		self adaptiveFailedKeys removeAll.
		self upgradeFailedMethods removeAll.
		adaptivePromotedCount := 0.
		adaptiveUpgradedCount := 0.
		methodHeaderBcIndex := nil.
		resolvedKeyCache := nil.
		methodKeyIndexSession := nil.
		lastMethodIndexRebuildMs := nil.
		lastAdaptivePollMs := nil ].
	self isTelemetrySupported ifFalse: [ ^ false ].
	^ [ self primitiveResetTelemetry ]
		  on: LLVMOrcError
		  do: [ :ex |
			  (self isTelemetryUnsupportedError: ex) ifTrue: [
				  cachedTelemetrySupported := false.
				  cachedTelemetrySession := Smalltalk session.
				  ^ false ].
			  ex pass ]
]

{ #category : 'telemetry' }
LLVMOrcEngine >> resolveCompiledMethodForHeader: headerOop hash: hash bcLen: bcLen [
	"Fast lazy resolution from a VM Pass 2 / Pass 3 method key (headerOop, fnv1a64, bcLen) to the currently installed live CompiledMethod, or nil if absent/anonymous/obsolete."

	^ self
		  resolveCompiledMethodForHeader: headerOop
		  hash: hash
		  bcLen: bcLen
		  litHash: 0
]

{ #category : 'telemetry' }
LLVMOrcEngine >> resolveCompiledMethodForHeader: headerOop hash: hash bcLen: bcLen litHash: litHash [
	"Fast lazy resolution from a VM Pass 2 / Pass 3 method key (headerOop, fnv1a64, bcLen, litHash) to the exact currently installed live CompiledMethod, disambiguating twin-bytecode methods via literalHashFor: when litHash ~= 0."

	| normLit baseKey cacheKey cached found canRefresh |
	(headerOop isInteger and: [ hash isInteger and: [ bcLen isInteger and: [ bcLen > 0 ] ] ])
		ifFalse: [ ^ nil ].
	normLit := (litHash isInteger and: [ litHash ~= 0 ])
		           ifTrue: [ litHash ]
		           ifFalse: [ 0 ].
	baseKey := { headerOop. hash. bcLen }.
	cacheKey := { headerOop. hash. bcLen. normLit }.
	cached := self lock critical: [
		          resolvedKeyCache ifNotNil: [ :c | c at: cacheKey ifAbsent: [ nil ] ] ].
	cached ifNotNil: [
		(((self isMethodValidForTierUp: cached) or: [
			  self isRegisteredGenericTargetMethod: cached ])
			 and: [ (self methodKeyFor: cached) = baseKey
			 and: [ normLit = 0 or: [ (self literalHashFor: cached) = normLit ] ] ])
			ifTrue: [ ^ cached ]
			ifFalse: [
				self lock critical: [
					resolvedKeyCache ifNotNil: [ :c | c removeKey: cacheKey ifAbsent: [ ] ] ] ] ].

	self ensureMethodHeaderBcIndexInitialized.
	found := self
		         lookupMethodInHeaderBcIndexForKey: baseKey
		         cacheKey: cacheKey
		         header: headerOop
		         bcLen: bcLen
		         litHash: normLit.
	found ifNotNil: [ ^ found ].

	canRefresh := self lock critical: [ self canRefreshMethodHeaderBcIndexNow ].
	canRefresh ifTrue: [
		self rebuildMethodHeaderBcIndex.
		found := self
			         lookupMethodInHeaderBcIndexForKey: baseKey
			         cacheKey: cacheKey
			         header: headerOop
			         bcLen: bcLen
			         litHash: normLit.
		found ifNotNil: [ ^ found ] ].
	^ nil
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promoteAdaptiveHotMethods [
	"Query Pass 2 hot methods using default adaptiveBatchSize and adaptiveMinScore, resolve eligible unannotated methods, and promote them to Tier-3 ORC AOT."

	^ self
		  promoteAdaptiveHotMethodsTop: self adaptiveBatchSize
		  minScore: self adaptiveMinScore
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promoteAdaptiveHotMethodsTop: maxCount minScore: minScore [
	"Query up to maxCount Pass 2 hot methods with score >= minScore, filter out already-installed, backed-off, and ineligible/excluded methods, and promote eligible candidates via promoteMethods:optLevel:."

	| entries considered resolved promoted skippedIneligible failed candidates candidateKeys promoSummary |
	considered := 0.
	resolved := 0.
	promoted := 0.
	skippedIneligible := 0.
	failed := 0.
	(self isTelemetrySupported not or: [ maxCount isNil or: [ maxCount <= 0 ] ]) ifTrue: [
		^ Dictionary new
			  at: #considered put: 0;
			  at: #resolved put: 0;
			  at: #promoted put: 0;
			  at: #skippedIneligible put: 0;
			  at: #failed put: 0;
			  yourself ].

	self reapStaleEpochInstalledMethods.
	entries := self hotMethodsTop: maxCount minScore: minScore.
	considered := entries size.
	candidates := OrderedCollection new.
	candidateKeys := IdentityDictionary new.

	entries do: [ :entry |
		| headerOop hash bcLen litHash key |
		headerOop := entry at: #headerOop ifAbsent: [ 0 ].
		hash := entry at: #hash ifAbsent: [ 0 ].
		bcLen := entry at: #bcLen ifAbsent: [ 0 ].
		litHash := entry at: #litHash ifAbsent: [ 0 ].
		key := { headerOop. hash. bcLen. litHash }.
		(self isAdaptiveKeyFailed: key)
			ifTrue: [ skippedIneligible := skippedIneligible + 1 ]
			ifFalse: [
				| method |
				method := self
					          resolveCompiledMethodForHeader: headerOop
					          hash: hash
					          bcLen: bcLen
					          litHash: litHash.
				method ifNotNil: [
					resolved := resolved + 1.
					(self isMethodInstalled: method) ifFalse: [
						(self isMethodEligibleForAdaptivePromotion: method)
							ifTrue: [
								(candidateKeys includesKey: method) ifFalse: [
									candidates add: method.
									candidateKeys at: method put: key ] ]
							ifFalse: [
								skippedIneligible := skippedIneligible + 1.
								self recordAdaptiveFailedKey: key ] ] ] ] ].

	candidates isNotEmpty ifTrue: [
		| directHot warmInitial |
		directHot := OrderedCollection new.
		warmInitial := OrderedCollection new.
		self lock critical: [
			candidates do: [ :m |
				(self reprofilingHotMethods includes: m)
					ifTrue: [
						self reprofilingHotMethods remove: m ifAbsent: [ ].
						directHot add: m ]
					ifFalse: [ warmInitial add: m ] ] ].
		promoSummary := Dictionary new
			                at: #compiled put: 0;
			                at: #failed put: 0;
			                at: #failedDetails put: OrderedCollection new;
			                at: #skippedDetails put: OrderedCollection new;
			                yourself.
		warmInitial isNotEmpty ifTrue: [
			| ws |
			ws := self
				      promoteMethods: warmInitial
				      optLevel: self effectiveAdaptiveInitialOptLevel.
			promoSummary at: #compiled put: (promoSummary at: #compiled) + (ws at: #compiled ifAbsent: [ 0 ]).
			promoSummary at: #failed put: (promoSummary at: #failed) + (ws at: #failed ifAbsent: [ 0 ]).
			(promoSummary at: #failedDetails) addAll: (ws at: #failedDetails ifAbsent: [ #(  ) ]).
			(promoSummary at: #skippedDetails) addAll: (ws at: #skippedDetails ifAbsent: [ #(  ) ]) ].
		directHot isNotEmpty ifTrue: [
			| hs hotCompiled |
			hs := self
				      promoteMethods: directHot
				      optLevel: self adaptiveHotOptLevel.
			hotCompiled := hs at: #compiled ifAbsent: [ 0 ].
			hotCompiled > 0 ifTrue: [
				self lock critical: [
					adaptiveUpgradedCount := self adaptiveUpgradedCount + hotCompiled ] ].
			promoSummary at: #compiled put: (promoSummary at: #compiled) + hotCompiled.
			promoSummary at: #failed put: (promoSummary at: #failed) + (hs at: #failed ifAbsent: [ 0 ]).
			(promoSummary at: #failedDetails) addAll: (hs at: #failedDetails ifAbsent: [ #(  ) ]).
			(promoSummary at: #skippedDetails) addAll: (hs at: #skippedDetails ifAbsent: [ #(  ) ]) ].
		promoted := promoSummary at: #compiled ifAbsent: [ 0 ].
		failed := promoSummary at: #failed ifAbsent: [ 0 ].
		promoted > 0 ifTrue: [
			self lock critical: [
				adaptivePromotedCount := self adaptivePromotedCount + promoted ] ].
		(promoSummary at: #failedDetails ifAbsent: [ #(  ) ]) do: [ :assoc |
			(candidateKeys at: assoc key ifAbsent: [ nil ]) ifNotNil: [ :k |
				self recordAdaptiveFailedKey: k ] ].
		(promoSummary at: #skippedDetails ifAbsent: [ #(  ) ]) do: [ :assoc |
			| reason |
			reason := assoc value.
			(#( 'already installed' 'ORC engine is disabled' 'LLVMOrcPlugin is not available' 'modified or removed during async compilation' )
				 includes: reason) ifFalse: [
				skippedIneligible := skippedIneligible + 1.
				(candidateKeys at: assoc key ifAbsent: [ nil ]) ifNotNil: [ :k |
					self recordAdaptiveFailedKey: k ] ] ] ].

	^ Dictionary new
		  at: #considered put: considered;
		  at: #resolved put: resolved;
		  at: #promoted put: promoted;
		  at: #skippedIneligible put: skippedIneligible;
		  at: #failed put: failed;
		  yourself
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> canRefreshMethodHeaderBcIndexNow [

	| now |
	lastMethodIndexRebuildMs ifNil: [ ^ true ].
	now := Time millisecondClockValue.
	now < lastMethodIndexRebuildMs ifTrue: [ ^ true ].
	^ (now - lastMethodIndexRebuildMs) >= self methodIndexRefreshCooldownMs
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> emptyPicProfileFor: aCompiledMethod [

	^ Dictionary new
		  at: #aotEpoch put: 0;
		  at: #method put: aCompiledMethod;
		  at: #sites put: #(  );
		  at: #entrySite put: nil;
		  at: #monoCount put: 0;
		  at: #polyCount put: 0;
		  at: #emptyCount put: 0;
		  yourself
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> hasTrackedUpgradeState [

	^ (reprofilingHotMethods notNil and: [ reprofilingHotMethods isNotEmpty ])
		  or: [ (reprofiledOnceMethods notNil and: [ reprofiledOnceMethods isNotEmpty ])
		  or: [ upgradeFailedMethods notNil and: [ upgradeFailedMethods isNotEmpty ] ] ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> hasTrackedValidSlotForMethod: aCompiledMethod [

	^ installedBySlot values anySatisfy: [ :im |
		  im isValid and: [ im method == aCompiledMethod ] ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> reprofiledOnceMethods [

	^ reprofiledOnceMethods ifNil: [ reprofiledOnceMethods := IdentitySet new ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> reprofilingHotMethods [

	^ reprofilingHotMethods ifNil: [ reprofilingHotMethods := IdentitySet new ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> upgradeFailedMethods [

	^ upgradeFailedMethods ifNil: [ upgradeFailedMethods := IdentitySet new ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> methodCanBenefitFromPicReprofile: aCompiledMethod [
	"Answer true when `aCompiledMethod` has formal arguments (16rFFFF entry-signature specialization/vectorization) or any SistaV1 send/collection bytecode (`96..175`, `234`) that benefits from Pass 2 PIC telemetry."

	| start end bytes dec |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	aCompiledMethod numArgs > 0 ifTrue: [ ^ true ].
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	end >= start ifFalse: [ ^ false ].
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	dec := [ LLVMSistaDecoder decodeBytecodes: bytes ] on: Error do: [ ^ false ].
	^ dec reachableInstructions anySatisfy: [ :ins |
		  (ins opcode between: 96 and: 175) or: [ ins opcode = 234 ] ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> methodHasLiteralSendForPic: aCompiledMethod [

	^ self methodCanBenefitFromPicReprofile: aCompiledMethod
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> retireDeadVMExpiredSlotsForMethod: aCompiledMethod [
	"Retire any tracked slots for `aCompiledMethod` that are no longer live in the VM hash table (e.g., an `-O1` `LIT_KEYED` slot orphaned by `objectAt:put:` literal mutation)."

	| dead |
	self isAvailable ifFalse: [ ^ self ].
	dead := (installedBySlot values select: [ :im |
		         im isValid and: [
			         im method == aCompiledMethod and: [
				         (self isInstalledMethodLiveInVM: im) not ] ] ]) asArray.
	dead do: [ :im |
		im isValid ifTrue: [
			[ self retireInstalledMethod: im ]
				on: Error
				do: [ :ignore | ] ] ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> upgradingMethods [

	^ upgradingMethods ifNil: [ upgradingMethods := IdentitySet new ]
]

{ #category : 'tier-up' }
LLVMOrcEngine >> upgradeHotInstalledMethods [
	"Upgrade live warm (-O1/-O2) installed methods whose execution hit count has reached adaptiveHotHitsThreshold to adaptiveHotOptLevel (-O3 + multi-method PIC cluster inlining), atomically swapping their LLVMIRAotSlot and retiring the displaced code unit. The answer is that of upgradeHotInstalledMethodsBudget:minHits:, whose #retiredMethods have no ORC code any more."

	^ self
		  upgradeHotInstalledMethodsBudget: (self adaptiveBatchSize min: 4)
		  minHits: self adaptiveHotHitsThreshold
]

{ #category : 'tier-up' }
LLVMOrcEngine >> upgradeHotInstalledMethodsBudget: maxCountInteger minHits: minHitsInteger [
	"Scan live installed methods with unit optLevel < adaptiveHotOptLevel and hits >= minHitsInteger, sort descending by hits, and upgrade up to maxCountInteger methods to adaptiveHotOptLevel.
	Answer a Dictionary with #considered, #upgraded, #failed, #upgradedMethods and, for the methods whose code was retired and not replaced, #retired and #retiredMethods. A method compiled without a profile is retired so that Pass 2 records one: unless adaptive promotion compiles it again, it stays without ORC code until the caller sends compileAndInstall:optLevel:."

	| budget minHits hotOpt candidates upgraded failed upgradedMethods retiredMethods useAsync |
	budget := (maxCountInteger ifNil: [ 0 ]) max: 0.
	minHits := (minHitsInteger ifNil: [ 64 ]) max: 1.
	hotOpt := self adaptiveHotOptLevel.
	(budget > 0 and: [ self isAvailable and: [ self isEnabled ] ]) ifFalse: [
		^ Dictionary new
			  at: #considered put: 0;
			  at: #upgraded put: 0;
			  at: #failed put: 0;
			  at: #upgradedMethods put: OrderedCollection new;
			  at: #retired put: 0;
			  at: #retiredMethods put: OrderedCollection new;
			  yourself ].

	candidates := self lock critical: [
		              | pairs sorted |
		              pairs := OrderedCollection new.
		              installedBySlot values do: [ :im |
			              | unitOpt hits m |
			              m := im method.
			              unitOpt := im unit
				                         ifNil: [ hotOpt ]
				                         ifNotNil: [ :u | u optLevel ifNil: [ hotOpt ] ].
			              (im isValid
				               and: [ unitOpt < hotOpt
				               and: [ im isUffiStub not
				               and: [ (self isMethodValidForTierUp: m)
				               and: [ (self upgradingMethods includes: m) not
				               and: [ (self upgradeFailedMethods includes: m) not
				               and: [ self isInstalledMethodLiveInVM: im ] ] ] ] ] ]) ifTrue: [
				              hits := [ im hits ] on: Error do: [ 0 ].
				              hits >= minHits ifTrue: [ pairs add: m -> hits ] ] ].
		              sorted := pairs asArray sorted: [ :a :b | a value > b value ].
		              ((sorted copyFrom: 1 to: (budget min: sorted size)) collect: #key) asArray ].

	upgraded := 0.
	failed := 0.
	upgradedMethods := OrderedCollection new.
	retiredMethods := OrderedCollection new.
	useAsync := self shouldUseAsyncCompileForPromote.

	candidates do: [ :method |
		| claim |
		claim := self lock critical: [
			         (self upgradingMethods includes: method)
				         ifTrue: [ false ]
				         ifFalse: [
					         self upgradingMethods add: method.
					         true ] ].
		claim ifTrue: [
			[
				[
					| canReprofile picInputsBefore hadUsablePic epochBefore needsReprofile |
					canReprofile := self useSpeculativePicFeedback == true and: [
						                self isTelemetrySupported and: [
							                (self lock critical: [
								                 (self reprofiledOnceMethods includes: method) not ])
								                and: [ self methodCanBenefitFromPicReprofile: method ] ] ].
					picInputsBefore := canReprofile
						                   ifTrue: [ self speculativePicInputsFor: method ]
						                   ifFalse: [ nil ].
					hadUsablePic := picInputsBefore notNil.
					epochBefore := picInputsBefore ifNotNil: [ picInputsBefore second ].
					needsReprofile := canReprofile and: [
						                  hadUsablePic not and: [
							                  | prevIm prevEpoch prof curEpoch prevHadNoPic neverRanInCurEpoch |
							                  prevIm := self lock critical: [
								                            installedBySlot values
									                            detect: [ :im | im isValid and: [ im method == method ] ]
									                            ifNone: [ nil ] ].
							                  prevEpoch := (prevIm ifNotNil: [ prevIm installedAotEpoch ]) ifNil: [ 0 ].
							                  prof := [ self picProfileFor: method ]
								                          on: Error
								                          do: [ nil ].
							                  curEpoch := prof
								                              ifNil: [ 0 ]
								                              ifNotNil: [ prof at: #aotEpoch ifAbsent: [ 0 ] ].
							                  prevHadNoPic := prevIm notNil and: [
								                                  prevIm artifact isNil or: [
									                                  prevIm artifact speculativeEpoch isNil ] ].
							                  neverRanInCurEpoch := prof isNil or: [
								                                        (prof at: #sites ifAbsent: [ #(  ) ]) isEmpty
									                                        and: [
									                                        (prof at: #entrySite ifAbsent: [ nil ]) isNil ] ].
							                  prevIm notNil and: [
								                  (prevHadNoPic and: [ neverRanInCurEpoch ]) or: [
									                  prevEpoch > 0 and: [ curEpoch > prevEpoch ] ] ] ] ].
					needsReprofile
						ifTrue: [
							"Warm -O1 slot was installed without PICs or an intervening epoch bump cleared Pass 2 telemetry while warm -O1 was pinned:
							 retire once so Pass 2 refreshes current-epoch PICs + entry signatures and promotes straight to -O3."
							self lock critical: [
								self reprofiledOnceMethods add: method.
								self reprofilingHotMethods add: method ].
							[ self retireMethod: method ] on: Error do: [ :ignore | ] ]
						ifFalse: [
							| installed epochAfter racedStaleFallback |
							installed := useAsync
								             ifTrue: [ self compileAndInstallUpgradeAsync: method optLevel: hotOpt ]
								             ifFalse: [ self compileAndInstall: method optLevel: hotOpt ].
							epochAfter := [ self registryStats at: #aotEpoch ]
								              on: Error
								              do: [ epochBefore ifNil: [ 0 ] ].
							racedStaleFallback := hadUsablePic and: [
								                      epochBefore isInteger and: [
									                      epochAfter > epochBefore and: [
										                      installed notNil and: [
											                      installed artifact notNil and: [
												                      installed artifact speculativeEpoch isNil and: [
													                      self lock critical: [
														                      (self reprofiledOnceMethods includes: method) not ] ] ] ] ] ] ].
							racedStaleFallback
								ifTrue: [
									self lock critical: [
										self reprofiledOnceMethods add: method.
										self reprofilingHotMethods add: method ].
									[ self retireMethod: method ] on: Error do: [ :ignore | ] ]
								ifFalse: [
									installed ifNotNil: [
										upgraded := upgraded + 1.
										upgradedMethods add: installed.
										self lock critical: [
											self reprofilingHotMethods remove: method ifAbsent: [ ].
											adaptiveUpgradedCount := self adaptiveUpgradedCount + 1 ] ] ] ] ]
					on: Error
					do: [ :ex |
						failed := failed + 1.
						self lock critical: [
							self retireDeadVMExpiredSlotsForMethod: method.
							((self isStaleLiteralHashError: ex) not and: [
								 self isMethodValidForTierUp: method ]) ifTrue: [
								self upgradeFailedMethods add: method ] ] ] ]
				ensure: [
					self lock critical: [
						self upgradingMethods remove: method ifAbsent: [ ].
						self retireDeadVMExpiredSlotsForMethod: method.
						(self hasTrackedValidSlotForMethod: method) ifFalse: [
							retiredMethods add: method ] ] ] ].
		Processor yield ].

	^ Dictionary new
		  at: #considered put: candidates size;
		  at: #upgraded put: upgraded;
		  at: #failed put: failed;
		  at: #upgradedMethods put: upgradedMethods;
		  at: #retired put: retiredMethods size;
		  at: #retiredMethods put: retiredMethods;
		  yourself
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> ensureMethodHeaderBcIndexInitialized [

	| needsBuild |
	needsBuild := self lock critical: [
		              methodHeaderBcIndex isNil or: [
			              methodKeyIndexSession ~~ Smalltalk session ] ].
	needsBuild ifTrue: [ self rebuildMethodHeaderBcIndex ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> evictCompiledMethodFromLookupCaches: aCompiledMethod [
	"Remove aCompiledMethod from methodHeaderBcIndex and resolvedKeyCache (must be called under self lock)."

	| hbKey |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ self ].
	methodHeaderBcIndex ifNotNil: [ :idx |
		hbKey := self methodHeaderBcKeyFor: aCompiledMethod.
		hbKey ifNotNil: [
			(idx at: hbKey ifAbsent: [ nil ]) ifNotNil: [ :bucket |
				bucket remove: aCompiledMethod ifAbsent: [ ] ] ] ].
	resolvedKeyCache ifNotNil: [ :cache |
		| staleKeys |
		staleKeys := OrderedCollection new.
		cache keysAndValuesDo: [ :k :v |
			v == aCompiledMethod ifTrue: [ staleKeys add: k ] ].
		staleKeys do: [ :k | cache removeKey: k ifAbsent: [ ] ] ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> forgetAdaptiveFailedKeyForMethod: aCompiledMethod [
	"Remove aCompiledMethod's key from adaptiveFailedKeys and upgradeFailedMethods if present (must be called under self lock)."

	| key litHash |
	upgradeFailedMethods ifNotNil: [ :fset |
		fset remove: aCompiledMethod ifAbsent: [ ] ].
	(adaptiveFailedKeys isNil or: [ adaptiveFailedKeys isEmpty ]) ifTrue: [ ^ self ].
	key := self methodRegistryKeyFor: aCompiledMethod.
	key ifNil: [ ^ self ].
	litHash := self literalHashFor: aCompiledMethod.
	adaptiveFailedKeys remove: key ifAbsent: [ ].
	adaptiveFailedKeys remove: { (key at: 1). (key at: 2). (key at: 3). 0 } ifAbsent: [ ].
	adaptiveFailedKeys remove: { (key at: 1). (key at: 2). (key at: 3). litHash } ifAbsent: [ ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> hasAdaptiveExclusionPragma: aCompiledMethod [
	"Answer true if aCompiledMethod explicitly opts out of adaptive native Tier-3 promotion via <llvmJit: #never>, <llvmAotExclude>, or <llvmAot: #wasm>."

	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ true ].
	(self aotTargetForMethod: aCompiledMethod) == #wasm ifTrue: [ ^ true ].
	^ aCompiledMethod pragmas anySatisfy: [ :p |
		  p selector == #llvmAotExclude or: [
			  p selector == #llvmJit: and: [
				  p arguments isNotEmpty and: [ p arguments first == #never ] ] ] ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> indexCompiledMethodIntoHeaderBcIndex: aCompiledMethod [
	"Incrementally insert aCompiledMethod into methodHeaderBcIndex when already built (must be called under self lock)."

	| hbKey bucket |
	methodHeaderBcIndex ifNil: [ ^ self ].
	(self isMethodValidForTierUp: aCompiledMethod) ifFalse: [ ^ self ].
	hbKey := self methodHeaderBcKeyFor: aCompiledMethod.
	hbKey ifNil: [ ^ self ].
	bucket := methodHeaderBcIndex at: hbKey ifAbsentPut: [ OrderedCollection new: 2 ].
	(bucket identityIncludes: aCompiledMethod) ifFalse: [ bucket add: aCompiledMethod ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> isAdaptiveFailedMethod: aCompiledMethod [

	| key litKey |
	key := self methodRegistryKeyFor: aCompiledMethod.
	key ifNil: [ ^ false ].
	litKey := { (key at: 1). (key at: 2). (key at: 3). (self literalHashFor: aCompiledMethod) }.
	^ self lock critical: [
		  (self adaptiveFailedKeys includes: key) or: [
			  self adaptiveFailedKeys includes: litKey ] ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> isAdaptiveKeyFailed: aKeyArray [

	^ self lock critical: [ self adaptiveFailedKeys includes: aKeyArray ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> isMethodEligibleForAdaptivePromotion: aCompiledMethod [
	"Answer true iff aCompiledMethod is a live, non-anonymous, non-excluded, Pass-3-AOT-eligible CompiledMethod safe for zero-pragma adaptive Tier-3 promotion."

	| cls instSide sel eligClass |
	(self isMethodValidForTierUp: aCompiledMethod) ifFalse: [ ^ false ].
	cls := aCompiledMethod methodClass.
	instSide := (cls respondsTo: #instanceSide)
		            ifTrue: [ cls instanceSide ]
		            ifFalse: [ cls ].
	((instSide respondsTo: #isAnonymous) and: [ instSide isAnonymous ]) ifTrue: [ ^ false ].
	sel := aCompiledMethod selector.
	(#( #DoIt #DoItIn: ) includes: sel) ifTrue: [ ^ false ].
	(self hasAdaptiveExclusionPragma: aCompiledMethod) ifTrue: [ ^ false ].
	eligClass := Smalltalk globals at: #LLVMAOTEligibility ifAbsent: [ nil ].
	eligClass
		ifNotNil: [ ^ (eligClass check: aCompiledMethod) isEligible ]
		ifNil: [ ^ aCompiledMethod primitive = 0 ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> invalidateMethodHeaderIndex [

	self lock critical: [
		methodHeaderBcIndex := nil.
		resolvedKeyCache := nil ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> isRegisteredGenericTargetMethod: aCompiledMethod [

	| gdCls |
	gdCls := Smalltalk globals at: #LLVMGenericDispatch ifAbsent: [ nil ].
	gdCls ifNil: [ ^ false ].
	^ gdCls isActiveTargetMethod: aCompiledMethod
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> lookupMethodInHeaderBcIndexForKey: baseKey cacheKey: cacheKey header: headerOop bcLen: bcLen litHash: normLit [

	| bucket candidates |
	candidates := self lock critical: [
		              methodHeaderBcIndex
			              ifNil: [ #(  ) ]
			              ifNotNil: [ :idx |
				              bucket := idx at: { headerOop. bcLen } ifAbsent: [ nil ].
				              bucket ifNil: [ #(  ) ] ifNotNil: [ bucket asArray ] ] ].
	candidates do: [ :m |
		(((self isMethodValidForTierUp: m) or: [
			  self isRegisteredGenericTargetMethod: m ])
			 and: [ (self methodKeyFor: m) = baseKey
			 and: [ normLit = 0 or: [ (self literalHashFor: m) = normLit ] ] ]) ifTrue: [
			self lock critical: [
				resolvedKeyCache ifNil: [ resolvedKeyCache := Dictionary new ].
				resolvedKeyCache size >= self maxResolvedKeyCacheSize ifTrue: [
					resolvedKeyCache removeAll ].
				resolvedKeyCache at: cacheKey put: m ].
			^ m ] ].
	^ nil
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> maxAdaptiveFailedKeys [

	^ 2048
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> maxResolvedKeyCacheSize [

	^ 4096
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> methodHeaderBcKeyFor: aCompiledMethod [

	| headerOop bcLen |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	headerOop := LLVMAOTFrameModel headerOopForMethod: aCompiledMethod.
	bcLen := (aCompiledMethod endPC - aCompiledMethod initialPC + 1) max: 0.
	^ { headerOop. bcLen }
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> methodIndexRefreshCooldownMs [

	^ 2000
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> rebuildMethodHeaderBcIndex [
	"Build a fast (headerOop, bcLen) -> OrderedCollection(CompiledMethod) index across all installed classes and traits (both instance and class side) without computing FNV-1a over every method."

	| newIndex currentSession |
	currentSession := Smalltalk session.
	newIndex := Dictionary new: 8192.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior methodsDo: [ :method |
				| hbKey bucket |
				hbKey := self methodHeaderBcKeyFor: method.
				hbKey ifNotNil: [
					bucket := newIndex at: hbKey ifAbsentPut: [ OrderedCollection new: 2 ].
					bucket add: method ] ] ] ].
	(Smalltalk globals at: #LLVMGenericDispatch ifAbsent: [ nil ]) ifNotNil: [ :gdCls |
		gdCls allActiveTargetMethods do: [ :method |
			| hbKey bucket |
			hbKey := self methodHeaderBcKeyFor: method.
			hbKey ifNotNil: [
				bucket := newIndex at: hbKey ifAbsentPut: [ OrderedCollection new: 2 ].
				(bucket identityIncludes: method) ifFalse: [ bucket add: method ] ] ] ].
	self lock critical: [
		methodHeaderBcIndex := newIndex.
		methodKeyIndexSession := currentSession.
		lastMethodIndexRebuildMs := Time millisecondClockValue ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> recordAdaptiveFailedKey: aKeyArray [

	self lock critical: [
		| set |
		set := self adaptiveFailedKeys.
		set size >= self maxAdaptiveFailedKeys ifTrue: [ set removeAll ].
		set add: aKeyArray ]
]

{ #category : 'private - adaptive' }
LLVMOrcEngine >> recordAdaptiveFailedMethod: aCompiledMethod [

	| key litKey |
	key := self methodRegistryKeyFor: aCompiledMethod.
	key ifNil: [ ^ self ].
	litKey := { (key at: 1). (key at: 2). (key at: 3). (self literalHashFor: aCompiledMethod) }.
	self recordAdaptiveFailedKey: litKey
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

	| compiledCount skippedCount failedCount compiledMethods skippedDetails failedDetails pluginReady useAsync |
	compiledCount := 0.
	skippedCount := 0.
	failedCount := 0.
	compiledMethods := OrderedCollection new.
	skippedDetails := OrderedCollection new.
	failedDetails := OrderedCollection new.
	pluginReady := self isAvailable and: [ self isEnabled ].
	useAsync := self shouldUseAsyncCompileForPromote.

	aMethodCollection do: [ :method |
		useAsync
			ifTrue: [
				| skipReason |
				skipReason := self lock critical: [
					              (self isMethodValidForTierUp: method)
						              ifFalse: [ 'obsolete, uninstalled, or not a CompiledMethod' ]
						              ifTrue: [
							              (self isMethodAlreadyInstalled: method)
								              ifTrue: [ 'already installed' ]
								              ifFalse: [
									              pluginReady
										              ifFalse: [
											              self isAvailable
												              ifTrue: [ 'ORC engine is disabled' ]
												              ifFalse: [ 'LLVMOrcPlugin is not available' ] ]
										              ifTrue: [ nil ] ] ] ].
				skipReason
					ifNotNil: [
						skippedCount := skippedCount + 1.
						skippedDetails add: method -> skipReason ]
					ifNil: [
						[
							| installed |
							installed := self compileAndInstallAsync: method optLevel: optLevel.
							installed
								ifNil: [
									skippedCount := skippedCount + 1.
									skippedDetails add: method -> 'modified or removed during async compilation' ]
								ifNotNil: [
									compiledCount := compiledCount + 1.
									compiledMethods add: installed ] ]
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
										failedDetails add: method -> reason ] ] ] ]
			ifFalse: [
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
															failedDetails add: method -> reason ] ] ] ] ] ] ].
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

{ #category : 'private' }
LLVMOrcEngine >> isUffiMarshallingSupportMethod: aCompiledMethod [

	| sel pkg pkgName |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	sel := aCompiledMethod selector.
	(#( #tfPointerAddress #getHandle #pinInMemory #oopForObject: #oopForObjectForcePinInMemory: #invokeFunction:withArguments: #thunk #backendCallback #asInteger #asFloat )
		 includes: sel) ifTrue: [ ^ true ].
	pkg := [ aCompiledMethod package ] on: Error do: [ :ignore | nil ].
	pkg ifNil: [ ^ false ].
	pkgName := ([ pkg name ] on: Error do: [ :ignore | '' ]) asString.
	^ (pkgName beginsWith: 'ThreadedFFI')
		  or: [ (pkgName beginsWith: 'UnifiedFFI')
		  or: [ pkgName beginsWith: 'FFI-Kernel' ] ]
]

{ #category : 'private' }
LLVMOrcEngine >> retireInstalledUffiMethods [
	"Retire any installed uFFI C-ABI trampoline slots (`im isUffiStub`) when #tfPointerAddress or a UnifiedFFI marshalling hook is added, modified, or removed anywhere in the hierarchy, without disturbing non-uFFI literal-keyed methods."

	| uffiSlots |
	self isAvailable ifFalse: [ ^ self ].
	uffiSlots := (installedBySlot values select: [ :im |
		              im isValid and: [ im isUffiStub ] ]) asArray.
	uffiSlots do: [ :im |
		im isValid ifTrue: [
			[ self retireInstalledMethod: im ]
				on: LLVMOrcError
				do: [ :ignore | ] ] ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> discoveredCoreHotspotMethods [
	"Core Pharo hashed-collection probe & lookup hotspots eligible for non-invasive ORC compilation with branchless probe hints and Pass 2 PIC specialization."

	| specs seen out |
	specs := #(
		         #( #IdentityDictionary #scanFor: )
		         #( #IdentitySet #scanFor: )
		         #( #Dictionary #scanFor: )
		         #( #Set #scanFor: )
		         #( #HashedCollection #findElementOrNil: )
		         #( #Dictionary #at:ifAbsent: )
		         #( #Dictionary #at:put: )
		         #( #Dictionary #includesKey: )
		         #( #Set #includes: )
		         #( #Set #add: ) ).
	seen := IdentitySet new.
	out := OrderedCollection new.
	specs do: [ :pair |
		(Smalltalk globals at: pair first ifAbsent: [ nil ]) ifNotNil: [ :cls |
			(cls compiledMethodAt: pair second ifAbsent: [ nil ]) ifNotNil: [ :m |
				((seen includes: m) not and: [ self isMethodValidForTierUp: m ]) ifTrue: [
					seen add: m.
					out add: m ] ] ] ].
	^ out asArray
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> discoveredFFIMethods [
	"Discover all active, already-expanded UnifiedFFI same-thread callout methods registered in FFIMethodRegistry that are eligible for direct C-ABI ORC trampolines."

	| regCls rawSet methods |
	regCls := Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ ^ #(  ) ].
	rawSet := [ regCls uniqueInstance compiledMethods copy ]
		          on: Error
		          do: [ :ignore | ^ #(  ) ].
	methods := OrderedCollection new.
	rawSet do: [ :m |
		((self isMethodValidForTierUp: m)
			 and: [ (self hasAdaptiveExclusionPragma: m) not
			 and: [ LLVMUFFIStubCompiler canCompileMethod: m ] ]) ifTrue: [
			methods add: m ] ].
	^ methods sorted: [ :a :b |
		  (self methodSortKeyFor: a) <= (self methodSortKeyFor: b) ]
]

{ #category : 'tier-up' }
LLVMOrcEngine >> promotePendingFFIMethodsBudget: maxCountInteger [
	"Promote up to maxCountInteger active, not-yet-installed eligible UnifiedFFI callout methods from FFIMethodRegistry."

	| limit batch |
	limit := (maxCountInteger ifNil: [ 0 ]) max: 0.
	(limit > 0 and: [
		 self isAvailable and: [ self isEnabled and: [ self isUffiCalloutSupported ] ] ])
		ifFalse: [
			^ Dictionary new
				  at: #compiled put: 0;
				  at: #skipped put: 0;
				  at: #failed put: 0;
				  yourself ].
	self reapStaleEpochInstalledMethods.
	batch := OrderedCollection new.
	self discoveredFFIMethods do: [ :m |
		(batch size < limit and: [
			 (self isMethodInstalled: m) not and: [
				 (self isAdaptiveFailedMethod: m) not ] ]) ifTrue: [
			batch add: m ] ].
	batch isEmpty ifTrue: [
		^ Dictionary new
			  at: #compiled put: 0;
			  at: #skipped put: 0;
			  at: #failed put: 0;
			  yourself ].
	^ [
	  | res |
	  res := self promoteMethods: batch optLevel: self adaptiveOptLevel.
	  (res at: #failedDetails ifAbsent: [ #(  ) ]) do: [ :assoc |
		  self recordAdaptiveFailedMethod: assoc key ].
	  (res at: #skippedDetails ifAbsent: [ #(  ) ]) do: [ :assoc |
		  (#( 'already installed' 'modified or removed during async compilation' )
			   includes: assoc value) ifFalse: [
			  self recordAdaptiveFailedMethod: assoc key ] ].
	  res ] value
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> discoveredHotMethodsLimit: limitInteger [

	| limit seen out fastRoots |
	limit := (limitInteger ifNil: [ 0 ]) max: 0.
	limit = 0 ifTrue: [ ^ #(  ) ].
	seen := IdentitySet new.
	out := OrderedCollection new.
	fastRoots := {
		             (IdentityDictionary -> #scanFor:).
		             (IdentitySet -> #scanFor:).
		             (Dictionary -> #scanFor:).
		             (Set -> #scanFor:).
		             (HashedCollection -> #findElementOrNil:).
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
LLVMOrcEngine >> isInstalledMethodLiveInVM: anInstalledMethod [
	"Answer whether anInstalledMethod is still valid and active in the VM AOT hash table (detecting SPECULATIVE slots expired by g_aot_epoch and LIT_KEYED uFFI slots expired by g_become_epoch)."

	| currentRaw |
	anInstalledMethod isValid ifFalse: [ ^ false ].
	(anInstalledMethod isEpochBound and: [ self isAvailable ]) ifFalse: [ ^ true ].
	currentRaw := [ self primitiveSlotFor: anInstalledMethod method ]
		              on: LLVMOrcError
		              do: [ nil ].
	^ anInstalledMethod rawSlotIndex
		  ifNotNil: [ :expectedRaw | currentRaw == expectedRaw ]
		  ifNil: [ currentRaw notNil ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> isMethodAlreadyInstalled: aCompiledMethod [

	^ self lock critical: [
		  | foundLive stale |
		  foundLive := false.
		  stale := nil.
		  installedBySlot values do: [ :im |
			  (im isValid and: [ im method == aCompiledMethod ]) ifTrue: [
				  (self isInstalledMethodLiveInVM: im)
					  ifTrue: [ foundLive := true ]
					  ifFalse: [
						  stale ifNil: [ stale := OrderedCollection new ].
						  stale add: im ] ] ].
		  stale ifNotNil: [
			  stale do: [ :im |
				  im isValid ifTrue: [
					  [ self retireInstalledMethod: im ]
						  on: LLVMOrcError
						  do: [ :ignore | ] ] ] ].
		  foundLive ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> reapStaleEpochInstalledMethods [
	"Retire any tracked SPECULATIVE or LIT_KEYED slots whose epoch has expired in the VM so their code units are reclaimed and adaptive / uFFI promotion can re-install them cleanly."

	self isAvailable ifFalse: [ ^ 0 ].
	^ self lock critical: [
		  | stale reaped |
		  reaped := 0.
		  stale := (installedBySlot values select: [ :im |
			            im isValid and: [
				            im isEpochBound and: [ (self isInstalledMethodLiveInVM: im) not ] ] ])
			           asArray.
		  stale do: [ :im |
			  im isValid ifTrue: [
				  [
					  self retireInstalledMethod: im.
					  reaped := reaped + 1 ]
					  on: LLVMOrcError
					  do: [ :ignore | ] ] ].
		  reaped ]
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

	| shouldDrop queue set kept |
	shouldDrop := [ :m |
		              | cls |
		              cls := m methodClass.
		              (self isMethodValidForTierUp: m) not
			              or: [ (affectedBehaviors includes: cls)
			              or: [ pkgOrNil notNil and: [ (m respondsTo: #package) and: [ m package == pkgOrNil ] ] ] ] ].
	reprofilingHotMethods ifNotNil: [ :rset |
		(rset select: shouldDrop) do: [ :m | rset remove: m ifAbsent: [ ] ] ].
	reprofiledOnceMethods ifNotNil: [ :oset |
		(oset select: shouldDrop) do: [ :m | oset remove: m ifAbsent: [ ] ] ].
	upgradeFailedMethods ifNotNil: [ :fset |
		(fset select: shouldDrop) do: [ :m | fset remove: m ifAbsent: [ ] ] ].
	queue := self pendingTierUpQueue.
	queue isEmpty ifTrue: [ ^ self ].
	set := self pendingTierUpSet.
	kept := queue reject: [ :m |
		        | drop |
		        drop := shouldDrop value: m.
		        drop ifTrue: [ set remove: m ifAbsent: [ ] ].
		        drop ].
	pendingTierUpQueue := kept
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> removePendingMethod: aCompiledMethod [

	| queue set |
	reprofilingHotMethods ifNotNil: [ :rset |
		rset remove: aCompiledMethod ifAbsent: [ ] ].
	reprofiledOnceMethods ifNotNil: [ :oset |
		oset remove: aCompiledMethod ifAbsent: [ ] ].
	upgradeFailedMethods ifNotNil: [ :fset |
		fset remove: aCompiledMethod ifAbsent: [ ] ].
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
LLVMOrcEngine >> idleWorkerStep [
	"Execute a single idle-worker step: drain explicit queued methods first; once empty, run a throttled adaptive Tier-3 promotion poll when enabled and telemetry is supported."

	self pendingTierUpCount > 0 ifTrue: [
		1 to: self tierUpBudget do: [ :ignored |
			(autoCompileOnIdle == true and: [ self pendingTierUpCount > 0 ]) ifTrue: [
				[ self processPendingTierUps: 1 ]
					on: Error
					do: [ :ignore | ] ] ].
		^ self ].
	self maybeRunAdaptiveIdlePoll
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> maybeRunAdaptiveIdlePoll [
	"Run a throttled adaptive hot-method promotion poll when autoPromoteAdaptive is enabled, ORC is enabled, and telemetry is supported."

	| now interval |
	(self autoPromoteAdaptive and: [
		 self isAvailable and: [ self isEnabled and: [ self isTelemetrySupported ] ] ]) ifFalse: [
		^ nil ].
	now := Time millisecondClockValue.
	interval := self adaptivePollIntervalMs.
	(lastAdaptivePollMs notNil and: [
		 now >= lastAdaptivePollMs and: [ (now - lastAdaptivePollMs) < interval ] ]) ifTrue: [
		^ nil ].
	lastAdaptivePollMs := now.
	^ [
		  | summary |
		  summary := self
			             promoteAdaptiveHotMethodsTop: self adaptiveBatchSize
			             minScore: self adaptiveMinScore.
		  self twoTierPromotion ifTrue: [
			  [ self upgradeHotInstalledMethods ]
				  on: Error
				  do: [ :ignore | ] ].
		  self isUffiCalloutSupported ifTrue: [
			  [ self promotePendingFFIMethodsBudget: (self adaptiveBatchSize min: 4) ]
				  on: Error
				  do: [ :ignore | ] ].
		  summary ]
		  on: Error
		  do: [ :ignore | nil ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> tierUpWorkerLoop [

	| startSession stopSem wakeSem |
	startSession := Smalltalk session.
	self lock critical: [
		stopSem := tierUpStopSemaphore.
		wakeSem := tierUpWakeSemaphore ].
	[ autoCompileOnIdle == true and: [ Smalltalk session == startSession ] ] whileTrue: [
		self pendingTierUpCount > 0
			ifTrue: [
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
						ifNil: [ (Delay forMilliseconds: self tierUpIdleDelayMs) wait ] ] ]
			ifFalse: [
				self maybeRunAdaptiveIdlePoll.
				(autoCompileOnIdle == true and: [
					 Smalltalk session == startSession and: [ self pendingTierUpCount = 0 ] ]) ifTrue: [
					(self autoPromoteAdaptive and: [
						 self isAvailable and: [ self isTelemetrySupported ] ])
						ifTrue: [
							wakeSem
								ifNotNil: [ wakeSem waitTimeoutMilliseconds: self adaptivePollIntervalMs ]
								ifNil: [ (Delay forMilliseconds: self adaptivePollIntervalMs) wait ] ]
						ifFalse: [
							wakeSem
								ifNotNil: [ wakeSem wait ]
								ifNil: [ (Delay forMilliseconds: self tierUpIdleDelayMs) wait ] ] ] ] ].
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
LLVMOrcEngine >> primitiveCacheStats [

	<primitive: 'primitiveCacheStats' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCacheStats' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCancelAsync: jobHandle [

	<primitive: 'primitiveCancelAsync' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCancelAsync' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveClearCache [

	<primitive: 'primitiveClearCache' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveClearCache' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCompile: irString name: nameString opt: optLevel [

	<primitive: 'primitiveCompile' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompile' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCompileAsync: anIRString name: aNameString opt: optLevel semaphoreIndex: semaIndex [

	<primitive: 'primitiveCompileAsync' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompileAsync' errorCode: ec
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
LLVMOrcEngine >> primitiveGenericDispatchStats [

	<primitive: 'primitiveGenericDispatchStats' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveGenericDispatchStats' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveHotMethods: maxCount minScore: minScore [

	<primitive: 'primitiveHotMethods' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveHotMethods' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInfo [

	<primitive: 'primitiveInfo' module: 'LLVMOrcPlugin' error: ec>
	^ nil
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInstallGenericDispatcherId: dispatcherId epoch: descEpoch ir: irString symbol: symbolNameString opt: optLevel [

	<primitive: 'primitiveInstallGenericDispatcher' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveInstallGenericDispatcher' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveLastError [

	<primitive: 'primitiveLastError' module: 'LLVMOrcPlugin' error: ec>
	^ ''
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitivePicProfileFor: aCompiledMethod [

	<primitive: 'primitivePicProfileFor' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitivePicProfileFor' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitivePollAsync: jobHandle [

	<primitive: 'primitivePollAsync' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitivePollAsync' errorCode: ec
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
LLVMOrcEngine >> primitiveResetTelemetry [

	<primitive: 'primitiveResetTelemetry' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveResetTelemetry' errorCode: ec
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
LLVMOrcEngine >> primitiveSetOption: keyString value: aValue [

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
LLVMOrcEngine >> primitiveCompileObjectIR: irString triple: tripleStringOrNil opt: optLevel [

	<primitive: 'primitiveCompileObject' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompileObject' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveCompilePrimitive: irString symbol: symbolNameString name: unitNameString opt: optLevel [

	<primitive: 'primitiveCompilePrimitive' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveCompilePrimitive' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInvokePrimitiveUnit: unitHandle [

	<primitive: 'primitiveInvokePrimitiveUnit' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveInvokePrimitiveUnit' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInvokePrimitiveUnit: unitHandle with: arg1 [

	<primitive: 'primitiveInvokePrimitiveUnit' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveInvokePrimitiveUnit' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInvokePrimitiveUnit: unitHandle with: arg1 with: arg2 [

	<primitive: 'primitiveInvokePrimitiveUnit' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveInvokePrimitiveUnit' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveInvokePrimitiveUnit: unitHandle with: arg1 with: arg2 with: arg3 [

	<primitive: 'primitiveInvokePrimitiveUnit' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveInvokePrimitiveUnit' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveListPrimitiveOverrides [

	<primitive: 'primitiveListPrimitiveOverrides' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveListPrimitiveOverrides' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveLoadLibrary: pathStringOrNil [

	<primitive: 'primitiveLoadLibrary' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveLoadLibrary' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRegisterNamedPrimitive: unitHandle module: moduleNameString name: primNameString [

	<primitive: 'primitiveRegisterNamedPrimitive' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRegisterNamedPrimitive' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRegisterExternalSymbol: symNameString address: addressIntegerOrBytesOrNil [

	<primitive: 'primitiveRegisterExternalSymbol' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRegisterExternalSymbol' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveRegisterNumberedPrimitive: unitHandle index: primIndexInteger [

	<primitive: 'primitiveRegisterNumberedPrimitive' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveRegisterNumberedPrimitive' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveUninstallGenericDispatcher: dispatcherId [

	<primitive: 'primitiveUninstallGenericDispatcher' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveUninstallGenericDispatcher' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveUnregisterAllPrimitives [

	<primitive: 'primitiveUnregisterAllPrimitives' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveUnregisterAllPrimitives' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveUnregisterNamedPrimitive: moduleNameString name: primNameString [

	<primitive: 'primitiveUnregisterNamedPrimitive' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveUnregisterNamedPrimitive' errorCode: ec
]

{ #category : 'primitives' }
LLVMOrcEngine >> primitiveUnregisterNumberedPrimitive: primIndexInteger [

	<primitive: 'primitiveUnregisterNumberedPrimitive' module: 'LLVMOrcPlugin' error: ec>
	self signalPrimitiveFailure: 'primitiveUnregisterNumberedPrimitive' errorCode: ec
]

{ #category : 'live primitives' }
LLVMOrcEngine >> activePrimitiveOverrides [

	^ self lock critical: [
		  self primitiveOverrides values select: [ :each | each isValid ] ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> compilePrimitiveIR: anIRString symbol: symbolNameString name: unitNameString optLevel: optLevel [

	^ self lock critical: [
		  | handle unit |
		  handle := self
			            primitiveCompilePrimitive: anIRString
			            symbol: symbolNameString asString
			            name: (unitNameString ifNil: [ '' ]) asString
			            opt: optLevel.
		  unit := LLVMOrcCodeUnit
			          engine: self
			          handle: handle
			          name: ((unitNameString isNil or: [ unitNameString isEmpty ])
					           ifTrue: [ 'live_prim_' , symbolNameString asString ]
					           ifFalse: [ unitNameString asString ])
			          optLevel: optLevel.
		  activeUnits at: handle put: unit.
		  unit ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> installNamedPrimitive: primNameString module: moduleNameString ir: anIRString symbol: symbolNameString [

	^ self
		  installNamedPrimitive: primNameString
		  module: moduleNameString
		  ir: anIRString
		  symbol: symbolNameString
		  optLevel: 2
]

{ #category : 'live primitives' }
LLVMOrcEngine >> installNamedPrimitive: primNameString module: moduleNameString ir: anIRString symbol: symbolNameString optLevel: optLevel [
	"Compile a leaf/SIMD C-ABI primitive in LLVM IR via ORC and hot-swap the named primitive (moduleNameString, primNameString). Answers an LLVMOrcPrimitiveOverride supporting one-click #revert."

	^ self lock critical: [
		  | modStr primStr key unit override old |
		  modStr := moduleNameString asString.
		  primStr := primNameString asString.
		  key := { #named. modStr. primStr }.
		  unit := self
			          compilePrimitiveIR: anIRString
			          symbol: symbolNameString
			          name: 'prim_' , modStr , '_' , primStr
			          optLevel: optLevel.
		  [
			  self
				  primitiveRegisterNamedPrimitive: unit handle
				  module: modStr
				  name: primStr ]
			  on: Error
			  do: [ :ex |
				  [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
				  ex pass ].
		  old := self primitiveOverrides at: key ifAbsent: [ nil ].
		  old ifNotNil: [
			  old markReverted.
			  (old unit notNil and: [ old unit ~~ unit ]) ifTrue: [
				  [ self retireCodeUnit: old unit ] on: Error do: [ :ignore | ] ] ].
		  override := LLVMOrcPrimitiveOverride
			              engine: self
			              unit: unit
			              named: primStr
			              module: modStr
			              symbol: symbolNameString
			              ir: anIRString.
		  self primitiveOverrides at: key put: override.
		  override ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> installNumberedPrimitive: primIndexInteger ir: anIRString symbol: symbolNameString [

	^ self
		  installNumberedPrimitive: primIndexInteger
		  ir: anIRString
		  symbol: symbolNameString
		  optLevel: 2
]

{ #category : 'live primitives' }
LLVMOrcEngine >> installNumberedPrimitive: primIndexInteger ir: anIRString symbol: symbolNameString optLevel: optLevel [
	"Compile a leaf/SIMD C-ABI primitive in LLVM IR via ORC and hot-swap numbered VM primitive primIndexInteger. Answers an LLVMOrcPrimitiveOverride supporting one-click #revert."

	^ self lock critical: [
		  | key unit override old |
		  key := { #numbered. primIndexInteger }.
		  unit := self
			          compilePrimitiveIR: anIRString
			          symbol: symbolNameString
			          name: 'prim_num_' , primIndexInteger asString
			          optLevel: optLevel.
		  [ self primitiveRegisterNumberedPrimitive: unit handle index: primIndexInteger ]
			  on: Error
			  do: [ :ex |
				  [ self retireCodeUnit: unit ] on: Error do: [ :ignore | ].
				  ex pass ].
		  old := self primitiveOverrides at: key ifAbsent: [ nil ].
		  old ifNotNil: [
			  old markReverted.
			  (old unit notNil and: [ old unit ~~ unit ]) ifTrue: [
				  [ self retireCodeUnit: old unit ] on: Error do: [ :ignore | ] ] ].
		  override := LLVMOrcPrimitiveOverride
			              engine: self
			              unit: unit
			              numbered: primIndexInteger
			              symbol: symbolNameString
			              ir: anIRString.
		  self primitiveOverrides at: key put: override.
		  override ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> isMatrixIntrinsicsSupported [
	"Answer whether the loaded LLVMOrcPlugin explicitly reports @llvm.matrix.* security validation and LowerMatrixIntrinsicsPass support at index 10 of primitiveInfo."

	| info |
	self isAvailable ifFalse: [ ^ false ].
	info := [ self info ] on: Error do: [ :ignore | ^ false ].
	^ (info at: #abiVersion ifAbsent: [ 0 ]) >= 3 and: [
		  (info at: #matrixIntrinsicsSupported ifAbsent: [ false ]) == true ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> isPrimitiveOverrideSupported [

	| info |
	self isAvailable ifFalse: [ ^ false ].
	info := [ self info ] on: Error do: [ :ignore | ^ false ].
	^ (info at: #abiVersion ifAbsent: [ 0 ]) >= 3
]

{ #category : 'live primitives' }
LLVMOrcEngine >> isInvokePrimitiveUnitSupported [
	"Answer whether the loaded LLVMOrcPlugin supports zero-flush direct invocation of compiled primitive units via primitiveInvokePrimitiveUnit (cached per VM session)."

	| currentSession supported |
	self isPrimitiveOverrideSupported ifFalse: [ ^ false ].
	currentSession := Smalltalk session.
	(cachedInvokePrimitiveSupported notNil and: [
		 cachedInvokePrimitiveSession == currentSession ]) ifTrue: [
		^ cachedInvokePrimitiveSupported ].
	supported := true.
	[ self primitiveInvokePrimitiveUnit: -1 ]
		on: LLVMOrcError
		do: [ :ex |
			((self isPrimitiveNotFoundError: ex) or: [
				 ex errorCode == #'unsupported operation' ]) ifTrue: [
				supported := false ] ].
	cachedInvokePrimitiveSupported := supported.
	cachedInvokePrimitiveSession := currentSession.
	^ supported
]

{ #category : 'live primitives' }
LLVMOrcEngine >> invokePrimitiveUnit: aUnitOrHandle [

	^ self primitiveInvokePrimitiveUnit: (self unitHandleFor: aUnitOrHandle)
]

{ #category : 'live primitives' }
LLVMOrcEngine >> invokePrimitiveUnit: aUnitOrHandle with: arg1 [

	^ self
		  primitiveInvokePrimitiveUnit: (self unitHandleFor: aUnitOrHandle)
		  with: arg1
]

{ #category : 'live primitives' }
LLVMOrcEngine >> invokePrimitiveUnit: aUnitOrHandle with: arg1 with: arg2 [

	^ self
		  primitiveInvokePrimitiveUnit: (self unitHandleFor: aUnitOrHandle)
		  with: arg1
		  with: arg2
]

{ #category : 'live primitives' }
LLVMOrcEngine >> invokePrimitiveUnit: aUnitOrHandle with: arg1 with: arg2 with: arg3 [

	^ self
		  primitiveInvokePrimitiveUnit: (self unitHandleFor: aUnitOrHandle)
		  with: arg1
		  with: arg2
		  with: arg3
]

{ #category : 'object compilation' }
LLVMOrcEngine >> compileObjectIR: anIRString optLevel: optLevel [
	"Compile textual LLVM IR in-process via LLVMOrcPlugin into relocatable object file bytes (ELF64/Mach-O ByteArray) for the host target triple."

	^ self
		  compileObjectIR: anIRString
		  triple: nil
		  optLevel: optLevel
]

{ #category : 'object compilation' }
LLVMOrcEngine >> compileObjectIR: anIRString triple: tripleStringOrNil optLevel: optLevel [
	"Compile textual LLVM IR in-process via LLVMOrcPlugin into relocatable object file bytes (ByteArray) for tripleStringOrNil (nil or '' uses the host triple)."

	| normalizedTriple |
	normalizedTriple := tripleStringOrNil ifNotNil: [ :t |
		                    t isSymbol ifTrue: [ t asString ] ifFalse: [ t ] ].
	^ self lock critical: [
		  self
			  primitiveCompileObjectIR: anIRString
			  triple: normalizedTriple
			  opt: optLevel ]
]

{ #category : 'object compilation' }
LLVMOrcEngine >> isCompileObjectSupported [
	"Answer whether the loaded LLVMOrcPlugin supports in-process relocatable object emission via primitiveCompileObject (cached per VM session)."

	| currentSession supported |
	self isAvailable ifFalse: [ ^ false ].
	currentSession := Smalltalk session.
	(cachedCompileObjectSupported notNil and: [
		 cachedCompileObjectSession == currentSession ]) ifTrue: [
		^ cachedCompileObjectSupported ].
	supported := true.
	[ self primitiveCompileObjectIR: '' triple: nil opt: -1 ]
		on: LLVMOrcError
		do: [ :ex |
			(self isPrimitiveNotFoundError: ex) ifTrue: [
				supported := false ] ].
	cachedCompileObjectSupported := supported.
	cachedCompileObjectSession := currentSession.
	^ supported
]

{ #category : 'external symbols' }
LLVMOrcEngine >> loadLibrary: pathStringOrNil [
	"Load a shared library via dlopen(RTLD_NOW | RTLD_LOCAL) into an isolated newest-first ORC JITDylib for !llvmir.orc.extern_c primitive units (or validate host process lookup when nil/empty). The path is a String of characters, not of UTF-8 bytes."

	| normalizedPath |
	normalizedPath := pathStringOrNil ifNotNil: [ :p |
		                  p isSymbol
			                  ifTrue: [ p asString ]
			                  ifFalse: [
				                  (p isString not and: [ p respondsTo: #fullName ])
					                  ifTrue: [ p fullName ]
					                  ifFalse: [ p ] ] ].
	"dlopen() wants UTF-8 bytes; the plugin refuses what is not a String."
	normalizedPath isString ifTrue: [
		normalizedPath := normalizedPath utf8Encoded asString ].
	^ self lock critical: [ self primitiveLoadLibrary: normalizedPath ]
]

{ #category : 'external symbols' }
LLVMOrcEngine >> registerExternalSymbol: symNameString address: addressIntegerOrBytesOrNil [
	"Register or update (or remove when address is 0/nil) a custom external C symbol binding in LLVMOrcPlugin's isolated custom-extern JITDylib for !llvmir.orc.extern_c primitive units."

	| normalizedName |
	normalizedName := symNameString
		                  ifNil: [ '' ]
		                  ifNotNil: [ :s | s isSymbol ifTrue: [ s asString ] ifFalse: [ s ] ].
	^ self lock critical: [
		  self
			  primitiveRegisterExternalSymbol: normalizedName
			  address: addressIntegerOrBytesOrNil ]
]

{ #category : 'external symbols' }
LLVMOrcEngine >> unregisterExternalSymbol: symNameString [

	^ self registerExternalSymbol: symNameString address: 0
]

{ #category : 'private' }
LLVMOrcEngine >> unitHandleFor: aUnitOrHandle [

	aUnitOrHandle isInteger ifTrue: [ ^ aUnitOrHandle ].
	(aUnitOrHandle notNil and: [ aUnitOrHandle respondsTo: #handle ]) ifTrue: [
		^ aUnitOrHandle handle ].
	LLVMOrcError
		signalPrimitive: 'primitiveInvokePrimitiveUnit'
		errorCode: #'bad argument'
		pluginMessage: 'Expected an LLVMOrcCodeUnit or integer unitHandle'
]

{ #category : 'private' }
LLVMOrcEngine >> primitiveOverrides [

	^ primitiveOverrides ifNil: [ primitiveOverrides := Dictionary new ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> revertAllPrimitives [
	"One-click revert of every active live primitive override back to the VM's built-in implementations."

	^ self lock critical: [
		  | overrides count |
		  overrides := self primitiveOverrides values asArray.
		  count := overrides size.
		  self isPrimitiveOverrideSupported ifTrue: [
			  [ self primitiveUnregisterAllPrimitives ] on: Error do: [ :ignore | ] ].
		  overrides do: [ :po |
			  po markReverted.
			  po unit ifNotNil: [ :u |
				  [ self retireCodeUnit: u ] on: Error do: [ :ignore | ] ] ].
		  self primitiveOverrides removeAll.
		  count ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> revertNamedPrimitive: primNameString module: moduleNameString [

	^ self lock critical: [
		  | modStr primStr key po removed |
		  modStr := moduleNameString asString.
		  primStr := primNameString asString.
		  key := { #named. modStr. primStr }.
		  removed := self isPrimitiveOverrideSupported
			             ifTrue: [
				             self
					             primitiveUnregisterNamedPrimitive: modStr
					             name: primStr ]
			             ifFalse: [ false ].
		  po := self primitiveOverrides removeKey: key ifAbsent: [ nil ].
		  po ifNotNil: [
			  po markReverted.
			  po unit ifNotNil: [ :u |
				  [ self retireCodeUnit: u ] on: Error do: [ :ignore | ] ] ].
		  removed == true or: [ po notNil ] ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> revertNumberedPrimitive: primIndexInteger [

	^ self lock critical: [
		  | key po removed |
		  key := { #numbered. primIndexInteger }.
		  removed := self isPrimitiveOverrideSupported
			             ifTrue: [ self primitiveUnregisterNumberedPrimitive: primIndexInteger ]
			             ifFalse: [ false ].
		  po := self primitiveOverrides removeKey: key ifAbsent: [ nil ].
		  po ifNotNil: [
			  po markReverted.
			  po unit ifNotNil: [ :u |
				  [ self retireCodeUnit: u ] on: Error do: [ :ignore | ] ] ].
		  removed == true or: [ po notNil ] ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> revertPrimitiveOverride: anOverride [

	anOverride ifNil: [ ^ false ].
	anOverride isValid ifFalse: [ ^ false ].
	^ self lock critical: [
		  | cur |
		  cur := self primitiveOverrides at: anOverride key ifAbsent: [ nil ].
		  cur == anOverride ifFalse: [
			  anOverride markReverted.
			  ^ false ].
		  anOverride isNumbered
			  ifTrue: [ self revertNumberedPrimitive: anOverride primitiveNumber ]
			  ifFalse: [
				  self
					  revertNamedPrimitive: anOverride primitiveName
					  module: anOverride moduleName ] ]
]

{ #category : 'live primitives' }
LLVMOrcEngine >> vmPrimitiveOverrides [
	"Query the live VM ABI v3 override table directly and answer an Array of Dictionaries."

	| raw |
	self isPrimitiveOverrideSupported ifFalse: [ ^ #(  ) ].
	raw := self primitiveListPrimitiveOverrides.
	^ raw collect: [ :tuple |
		  | kindCode |
		  kindCode := tuple at: 1.
		  Dictionary new
			  at: #kind put: (kindCode = 1
					   ifTrue: [ #numbered ]
					   ifFalse: [ #named ]);
			  at: #primitiveNumber put: (tuple at: 2);
			  at: #unitId put: (tuple at: 3);
			  at: #moduleName put: (tuple at: 4);
			  at: #primitiveName put: (tuple at: 5);
			  yourself ]
]

{ #category : 'generic dispatch - abi v4' }
LLVMOrcEngine >> genericDispatchStats [
	"Query 9-element generic dispatch statistics via ORC ABI v4 (or fallback to GenericDispatchVM)."

	| arr |
	self isGenericDispatcherSupported ifTrue: [
		arr := [ self primitiveGenericDispatchStats ]
			       on: LLVMOrcError
			       do: [ :ignore | nil ].
		(arr isArray and: [ arr size >= 9 ]) ifTrue: [
			^ Dictionary new
				  at: #cacheHits put: (arr at: 1);
				  at: #cacheMisses put: (arr at: 2);
				  at: #resolves put: (arr at: 3);
				  at: #orcDirectHits put: (arr at: 4);
				  at: #orcIndexHits put: (arr at: 5);
				  at: #ambiguousCount put: (arr at: 6);
				  at: #notFoundCount put: (arr at: 7);
				  at: #activeCacheEntries put: (arr at: 8);
				  at: #cacheFlushes put: (arr at: 9);
				  yourself ] ].
	^ LLVMGenericDispatch stats
]

{ #category : 'private' }
LLVMOrcEngine >> genericDispatcherUnits [

	^ genericDispatcherUnits ifNil: [ genericDispatcherUnits := Dictionary new ]
]

{ #category : 'generic dispatch - abi v4' }
LLVMOrcEngine >> installGenericDispatcherId: dispatcherId epoch: descEpoch ir: anIRString symbol: symbolNameString optLevel: optLevel [
	"Compile and install a native LLVM IR generic decision-tree function (LLVMIRGenericOrcFn) via ORC ABI v4. Answers the tracked LLVMOrcCodeUnit."

	^ self lock critical: [
		  | unitHandle unit oldUnit |
		  unitHandle := self
			                primitiveInstallGenericDispatcherId: dispatcherId
			                epoch: descEpoch
			                ir: anIRString
			                symbol: symbolNameString asString
			                opt: optLevel.
		  unit := LLVMOrcCodeUnit
			          engine: self
			          handle: unitHandle
			          name: 'gd_' , dispatcherId asString , '_e' , descEpoch asString
			          optLevel: optLevel.
		  activeUnits at: unitHandle put: unit.
		  oldUnit := self genericDispatcherUnits at: dispatcherId ifAbsent: [ nil ].
		  (oldUnit notNil and: [ oldUnit isValid and: [ oldUnit handle ~= unitHandle ] ]) ifTrue: [
			  [ self retireCodeUnit: oldUnit ] on: Error do: [ :ignore | ] ].
		  self genericDispatcherUnits at: dispatcherId put: unit.
		  unit ]
]

{ #category : 'generic dispatch - abi v4' }
LLVMOrcEngine >> isGenericDispatcherSupported [

	| currentSession info |
	self isAvailable ifFalse: [ ^ false ].
	currentSession := Smalltalk session.
	(cachedGenericDispatcherSupported notNil and: [
		 cachedGenericDispatcherSession == currentSession ]) ifTrue: [
		^ cachedGenericDispatcherSupported ].
	info := [ self info ] on: Error do: [ :ignore | ^ false ].
	cachedGenericDispatcherSupported := (info at: #abiVersion ifAbsent: [ 0 ]) >= 4.
	cachedGenericDispatcherSession := currentSession.
	^ cachedGenericDispatcherSupported
]

{ #category : 'generic dispatch - abi v4' }
LLVMOrcEngine >> uninstallAllGenericDispatchers [

	^ self lock critical: [
		  | ids |
		  ids := self genericDispatcherUnits keys asArray.
		  ids do: [ :id |
			  [ self uninstallGenericDispatcherId: id ]
				  on: Error
				  do: [ :ignore | ] ].
		  ids size ]
]

{ #category : 'generic dispatch - abi v4' }
LLVMOrcEngine >> uninstallGenericDispatcherId: dispatcherId [
	"Unregister a native ORC generic decision tree for dispatcherId and retire its tracked code unit. Answers Boolean."

	^ self lock critical: [
		  | removed oldUnit |
		  removed := self isGenericDispatcherSupported
			             ifTrue: [ self primitiveUninstallGenericDispatcher: dispatcherId ]
			             ifFalse: [ false ].
		  oldUnit := self genericDispatcherUnits removeKey: dispatcherId ifAbsent: [ nil ].
		  (oldUnit notNil and: [ oldUnit isValid ]) ifTrue: [
			  [ self retireCodeUnit: oldUnit ] on: Error do: [ :ignore | ] ].
		  removed == true or: [ oldUnit notNil ] ]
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
	"Register entry `zeroBasedIdx` of `aCodeUnit` for `aCompiledMethod` with `flagsInt` and optional `anArtifactOrNil`.
	 When `anArtifactOrNil` has `usedLiteralKeying`, the literal-hash freshness check (`isArtifact:literalHashCurrentForMethod:`) and `primitiveRegister:` run atomically inside `[ ... ] valueUnpreemptively` so higher-priority Smalltalk processes cannot mutate literals via `objectAt:put:` between verification and VM registration.
	 If `expectedLiteralHash` mismatches `aCompiledMethod` at registration time, `aCodeUnit` is automatically retired if it has no valid installed entries yet (so multi-entry units should not mix folded stale entries before valid sibling entries are registered) and `LLVMOrcError` (`#'stale literal hash'`) is signaled."

	^ self lock critical: [
		  | hashCurrent calleesCurrent needsAtomicCheck slotHandle effFlags displaced installed |
		  installsInFlight := (installsInFlight ifNil: [ 0 ]) + 1.
		  [
			  hashCurrent := true.
			  calleesCurrent := true.
			  needsAtomicCheck := anArtifactOrNil notNil and: [
				                      anArtifactOrNil usedLiteralKeying or: [
					                      (anArtifactOrNil respondsTo: #hasInlinedCalleeSnapshots) and: [
						                      anArtifactOrNil hasInlinedCalleeSnapshots ] ] ].
			  slotHandle := needsAtomicCheck
				                ifTrue: [
					                [
						                (self
							                 isArtifact: anArtifactOrNil
							                 literalHashCurrentForMethod: aCompiledMethod)
							                ifFalse: [
								                hashCurrent := false.
								                nil ]
							                ifTrue: [
								                (self isArtifactInlinedCalleesCurrent: anArtifactOrNil)
									                ifFalse: [
										                calleesCurrent := false.
										                nil ]
									                ifTrue: [
										                self
											                primitiveRegister: aCodeUnit handle
											                entry: zeroBasedIdx
											                method: aCompiledMethod
											                flags: flagsInt ] ] ] valueUnpreemptively ]
				                ifFalse: [
					                self
						                primitiveRegister: aCodeUnit handle
						                entry: zeroBasedIdx
						                method: aCompiledMethod
						                flags: flagsInt ].
			  hashCurrent ifFalse: [
				  (aCodeUnit installedMethods noneSatisfy: [ :each | each isValid ]) ifTrue: [
					  [ self retireCodeUnit: aCodeUnit ]
						  on: Error
						  do: [ :ignore | ] ].
				  LLVMOrcError
					  signalPrimitive: 'primitiveRegister'
					  errorCode: #'stale literal hash'
					  pluginMessage:
						  'Method literal hash changed after lowering (stale folded immediate literal)' ].
			  calleesCurrent ifFalse: [
				  (aCodeUnit installedMethods noneSatisfy: [ :each | each isValid ]) ifTrue: [
					  [ self retireCodeUnit: aCodeUnit ]
						  on: Error
						  do: [ :ignore | ] ].
				  LLVMOrcError
					  signalPrimitive: 'primitiveRegister'
					  errorCode: #'stale inlined callee'
					  pluginMessage:
						  'Stale inlined callee mutated before registration' ].
			  effFlags := ([ (self slotStats: slotHandle) at: #flags ]
				               on: Error
				               do: [ nil ]) ifNil: [ flagsInt ifNil: [ 0 ] ].
			  displaced := self
				               displacedMethodsMatchingMethod: aCompiledMethod
				               effectiveFlags: effFlags.
			  installed := LLVMOrcInstalledMethod
				               engine: self
				               unit: aCodeUnit
				               slotHandle: slotHandle
				               method: aCompiledMethod
				               entryIndex: zeroBasedIdx
				               flags: effFlags
				               artifact: anArtifactOrNil.
			  (anArtifactOrNil isNil and: [
				   ((flagsInt ifNil: [ 0 ]) bitAnd: 32) = 0 and: [
					   ((effFlags ifNil: [ 0 ]) bitAnd: 32) ~= 0 ] ]) ifTrue: [
				  installed isUffiStub: true ].
			  aCodeUnit addInstalledMethod: installed.
			  installedBySlot at: slotHandle put: installed.
			  displaced do: [ :oldIm |
				  (oldIm ~~ installed and: [ oldIm isValid ]) ifTrue: [
					  [ self retireInstalledMethod: oldIm ]
						  on: LLVMOrcError
						  do: [ :ignore | ] ] ].
			  installed rawSlotIndex: ([ self primitiveSlotFor: aCompiledMethod ]
					   on: Error
					   do: [ nil ]).
			  installed installedAotEpoch: ([ (self registryStats at: #aotEpoch) ]
					   on: Error
					   do: [ 0 ]).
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
		  self upgradingMethods removeAll.
		  self reprofilingHotMethods removeAll.
		  self reprofiledOnceMethods removeAll.
		  self upgradeFailedMethods removeAll.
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
					  installedBySlot removeKey: m slotHandle ifAbsent: [ ] ].
				  (self primitiveOverrides keys select: [ :k |
					   (self primitiveOverrides at: k) unit == aCodeUnit ]) do: [ :k |
					  (self primitiveOverrides removeKey: k) markReverted ].
				  (self genericDispatcherUnits keys select: [ :k |
					   (self genericDispatcherUnits at: k) == aCodeUnit ]) do: [ :k |
					  self genericDispatcherUnits removeKey: k ifAbsent: [ ] ] ].
		  count ]
]

{ #category : 'private' }
LLVMOrcEngine >> displacedMethodsMatchingMethod: aCompiledMethod [

	^ self displacedMethodsMatchingMethod: aCompiledMethod effectiveFlags: 16
]

{ #category : 'private' }
LLVMOrcEngine >> displacedMethodsMatchingMethod: aCompiledMethod effectiveFlags: effFlagsInt [
	"Answer all tracked live slots displaced when registering `aCompiledMethod` with `effFlagsInt`:
	 - always displaces any slot installed for the exact `aCompiledMethod` object or matching `(headerOop, fnv1a64, bcLen, litHash)`;
	 - when the new slot is generic non-speculative/non-lit-keyed (`(effFlagsInt bitAnd: 48) = 0`), also matches any existing generic non-epoch-bound slot sharing `(headerOop, fnv1a64, bcLen)` (which C's `llvmir_aot_htab_find_pos` atomically displaces), while preserving distinct twin-bytecode speculative/lit-keyed slots."

	| targetKey targetLitHash newIsGeneric |
	targetKey := self methodRegistryKeyFor: aCompiledMethod.
	targetLitHash := self literalHashFor: aCompiledMethod.
	newIsGeneric := ((effFlagsInt ifNil: [ 0 ]) bitAnd: 48) = 0.
	^ (installedBySlot values select: [ :im |
		   im isValid and: [
			   im method == aCompiledMethod or: [
				   targetKey notNil
					   and: [ (self installedMethodRegistryKeyFor: im) = targetKey
					   and: [
						   im method isNil
							   or: [ (self literalHashFor: im method) = targetLitHash
							   or: [ newIsGeneric and: [ im isEpochBound not ] ] ] ] ] ] ] ])
		  asArray
]

{ #category : 'private' }
LLVMOrcEngine >> retireDisplacedMethodsMatchingMethod: aCompiledMethod [
	"Retire any tracked live slots whose (headerOop, fnv1a64, bcLen, litHash) key matches aCompiledMethod, preserving distinct twin-bytecode methods with different literal hashes."

	(self displacedMethodsMatchingMethod: aCompiledMethod) do: [ :im |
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
		  upgradeFailedMethods ifNotNil: [ :fset |
			  fset remove: aCompiledMethod ifAbsent: [ ] ].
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
LLVMOrcEngine >> setOption: keyString value: aValue [

	^ self primitiveSetOption: keyString value: aValue
]

{ #category : 'testing' }
LLVMOrcEngine >> shouldUseAsyncCompile [

	^ self useAsyncCompile and: [ self isAsyncCompileSupported ]
]

{ #category : 'private - tier-up' }
LLVMOrcEngine >> shouldUseAsyncCompileForPromote [
	"Overrideable hook determining whether #promoteMethods:optLevel: uses asynchronous off-thread compilation."

	^ self shouldUseAsyncCompile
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
	"Answer a concise multi-line String summarizing availability, enabled state, async compile, host CPU/triple, active units, slot counts, disk cache stats, total matches, and top installed methods by hits."

	| info stats cStats top |
	self isAvailable ifFalse: [
		^ String streamContents: [ :s |
			  s
				  nextPutAll: 'LLVMOrcEngine: unavailable (LLVMOrcPlugin not loaded)'; lf;
				  nextPutAll: '  enabled: false'; lf;
				  nextPutAll: '  autoCompilePragmas: '; print: self autoCompilePragmas;
				  nextPutAll: ', autoStartOnResume: '; print: self autoStartOnResume;
				  nextPutAll: ', autoStartIdleOnResume: '; print: self autoStartIdleOnResume;
				  nextPutAll: ', asyncCompile: '; print: self shouldUseAsyncCompile; lf;
				  nextPutAll: '  telemetrySupported: false';
				  nextPutAll: ', autoPromoteAdaptive: '; print: self autoPromoteAdaptive;
				  nextPutAll: ', adaptivePromotedCount: '; print: self adaptivePromotedCount;
				  nextPutAll: ', adaptiveFailedCount: '; print: self adaptiveFailedCount;
				  nextPutAll: ', twoTierPromotion: '; print: self twoTierPromotion;
				  nextPutAll: ', adaptiveUpgradedCount: '; print: self adaptiveUpgradedCount; lf;
				  nextPutAll: '  activeUnits: '; print: self activeUnits size;
				  nextPutAll: ', trackedSlots: '; print: self installedMethods size ] ].
	info := [ self info ] on: LLVMOrcError do: [ :ignore | nil ].
	stats := [ self registryStats ] on: LLVMOrcError do: [ :ignore | nil ].
	cStats := self cacheStats.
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
			  nextPutAll: ', autoStartIdleOnResume: '; print: self autoStartIdleOnResume;
			  nextPutAll: ', asyncCompile: '; print: self shouldUseAsyncCompile; lf;
			  nextPutAll: '  telemetrySupported: '; print: self isTelemetrySupported;
			  nextPutAll: ', autoPromoteAdaptive: '; print: self autoPromoteAdaptive;
			  nextPutAll: ', adaptivePromotedCount: '; print: self adaptivePromotedCount;
			  nextPutAll: ', adaptiveFailedCount: '; print: self adaptiveFailedCount;
			  nextPutAll: ', twoTierPromotion: '; print: self twoTierPromotion;
			  nextPutAll: ' (-O'; print: self adaptiveWarmOptLevel;
			  nextPutAll: '->-O'; print: self adaptiveHotOptLevel;
			  nextPutAll: '@'; print: self adaptiveHotHitsThreshold;
			  nextPutAll: '), adaptiveUpgradedCount: '; print: self adaptiveUpgradedCount; lf.
		  info ifNotNil: [
			  s
				  nextPutAll: '  host: ';
				  nextPutAll: (info at: #hostCpu ifAbsent: [ '?' ]) asString;
				  nextPutAll: ' (';
				  nextPutAll: (info at: #hostTriple ifAbsent: [ '?' ]) asString;
				  nextPut: $); lf.
			  (info includesKey: #pipeline) ifTrue: [
				  s
					  nextPutAll: '  pipeline: ';
					  nextPutAll: (info at: #pipeline ifAbsent: [ 'default' ]) asString;
					  nextPutAll: ', hotColdSplit: ';
					  print: (info at: #hotColdSplit ifAbsent: [ false ]);
					  nextPutAll: ', preserveMostColdHelpers: ';
					  print: (info at: #preserveMostColdHelpers ifAbsent: [ false ]);
					  lf ] ].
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
		  (cStats at: #enabled ifAbsent: [ false ]) ifTrue: [
			  s
				  nextPutAll: '  diskCache: enabled (dir=';
				  nextPutAll: (cStats at: #cacheDir ifAbsent: [ '' ]) asString;
				  nextPutAll: ', entries='; print: (cStats at: #entryCount ifAbsent: [ 0 ]);
				  nextPutAll: ', bytes='; print: (cStats at: #bytesOnDisk ifAbsent: [ 0 ]);
				  nextPutAll: ', hits='; print: (cStats at: #hits ifAbsent: [ 0 ]);
				  nextPutAll: ', misses='; print: (cStats at: #misses ifAbsent: [ 0 ]);
				  nextPutAll: ', stores='; print: (cStats at: #stores ifAbsent: [ 0 ]);
				  nextPut: $); lf ].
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

{ #category : 'accessing' }
LLVMOrcEngine >> useAsyncCompile [
	"Answer whether background/tier-up compilation prefers asynchronous off-thread compilation (defaults to true whenever the loaded LLVMOrcPlugin supports async compilation)."

	useAsyncCompile ifNotNil: [ ^ useAsyncCompile == true ].
	^ self isAsyncCompileSupported
]

{ #category : 'accessing' }
LLVMOrcEngine >> useAsyncCompile: aBooleanOrNil [

	useAsyncCompile := aBooleanOrNil ifNotNil: [ aBooleanOrNil == true ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> foldImmediateLiterals [
	"Answer whether live ORC method lowering folds Spur64 immediate literals (`SmallInteger`, `Character`, `SmallFloat64`) directly into inline 64-bit constants (opt-in, default false).
	Non-speculative folded methods carry `LLVMIR_AOT_FLAG_LIT_KEYED` (`32`), so an image-wide `become:` bumps `g_become_epoch` and deactivates the slot (`isMethodInstalled:` answers `false` while execution continues cleanly in Pass 1/Pass 2; calling `compileAndInstall:` again reinstalls it)."

	^ foldImmediateLiterals == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> foldImmediateLiterals: aBoolean [
	"Set whether live ORC method lowering folds Spur64 immediate literals directly into inline 64-bit constants (opt-in, default false).
	Non-speculative folded methods carry `LLVMIR_AOT_FLAG_LIT_KEYED` (`32`), so an image-wide `become:` bumps `g_become_epoch` and deactivates the slot (`isMethodInstalled:` answers `false` while execution continues cleanly in Pass 1/Pass 2; calling `compileAndInstall:` again reinstalls it)."

	foldImmediateLiterals := aBoolean == true
]

{ #category : 'accessing' }
LLVMOrcEngine >> useSpeculativePicFeedback [
	"Answer whether live ORC compilation queries Pass 2 PIC profiles for speculative monomorphic inlining & automatic unboxing (default true when telemetry is supported)."

	^ useSpeculativePicFeedback ifNil: [ true ]
]

{ #category : 'accessing' }
LLVMOrcEngine >> useSpeculativePicFeedback: aBoolean [

	useSpeculativePicFeedback := aBoolean == true
]

{ #category : 'querying' }
LLVMOrcEngine >> vmLayout [

	^ self lock critical: [
		  | layout info |
		  (cachedLayout notNil and: [ cachedLayoutSession == Smalltalk session ]) ifTrue: [
			  ^ cachedLayout ].
		  layout := LLVMTargetLayout fromPrimitiveResult: self primitiveVMLayout.
		  layout validateStrictLiveLayout.
		  info := [ self info ] on: Error do: [ :ignore | nil ].
		  info ifNotNil: [
			  (info at: #hostTriple ifAbsent: [ nil ]) ifNotNil: [ :tr |
				  tr isNotEmpty ifTrue: [ layout targetTriple: tr ] ].
			  layout preserveMostColdHelpers:
				  (info at: #preserveMostColdHelpers ifAbsent: [ false ]) == true ].
		  cachedLayout := layout.
		  cachedLayoutSession := Smalltalk session.
		  cachedLayout ]
]

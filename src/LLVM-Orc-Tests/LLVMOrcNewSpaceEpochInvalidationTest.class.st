"
I verify sound Spur64 NewSpace (`Eden` and `PastSpace`) `CompiledCode` write and flush `g_aot_epoch` invalidation across Tier-3 ORC speculative callers, Pass 2 PIC telemetry, pre-registration synthetic lowering (`M1`), byte-object `becomeForward:` with overflowed `g_jit_ns_seen` (`C1`), and scavenge-aware zero-bump `OpalCompiler` DoIt / compilation (`M2`).
"
Class {
	#name : 'LLVMOrcNewSpaceEpochInvalidationTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'installedUnits',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasAutoCompileOnIdle',
		'wasAutoStartOnResume',
		'wasAutoStartIdleOnResume',
		'wasUseSpeculative',
		'wasTwoTier',
		'wasAsync',
		'wasFoldImmediateLiterals',
		'wasCacheEnabled',
		'wasCacheDir'
	],
	#classVars : [
		'PinnedFrameworkSession'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'private' }
LLVMOrcNewSpaceEpochInvalidationTest class >> ensureFrameworkMethodsInOldSpace [
	"When `LLVM-IR` / `LLVM-AOT` / `LLVM-Orc` are freshly reloaded via TonelReader in an unsaved session,
	 evacuate their CompiledMethods and inner CompiledBlocks out of NewSpace into OldSpace once per VM session
	 so framework static-AOT methods behave identically to a saved image and do not perturb NewSpace tests."

	PinnedFrameworkSession == Smalltalk session ifTrue: [ ^ self ].
	#( 'LLVM-IR' 'LLVM-AOT' 'LLVM-Orc' ) do: [ :pkgName |
		(PackageOrganizer default packageNamed: pkgName ifAbsent: [ nil ]) ifNotNil: [ :pkg |
			pkg methods do: [ :cm |
				cm isPinnedInMemory ifFalse: [
					[ cm pinInMemory ] on: Error do: [ :ignore | ] ].
				1 to: cm numLiterals do: [ :li |
					| lit |
					lit := cm literalAt: li.
					(lit isCompiledBlock and: [ lit isPinnedInMemory not ]) ifTrue: [
						[ lit pinInMemory ] on: Error do: [ :ignore | ] ] ] ] ] ].
	3 timesRepeat: [ Smalltalk garbageCollect ].
	Object flushCache.
	PinnedFrameworkSession := Smalltalk session
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> currentAotEpoch [

	^ engine registryStats at: #aotEpoch
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> expectedMutatedResults [
	"Expected values of `(1 to: 5) collect: [ :x | (((x // 3) + (x \\ 3)) + (x max: 2)) + 777777 + 300000 ]`."

	^ #( 1077780 1077781 1077781 1077783 1077785 )
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> extractBytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod basicAt: i) ].
	^ bytes
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> findLiteralIndexOf: targetLiteral inMethod: aCompiledMethod [

	1 to: aCompiledMethod numLiterals do: [ :i |
		(aCompiledMethod literalAt: i) = targetLiteral ifTrue: [ ^ i ] ].
	self error: 'Could not locate literal ' , targetLiteral printString , ' in ' , aCompiledMethod printString
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> findSendPcOfSelector: aSelector inMethod: aCompiledMethod [

	| dec |
	dec := LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: aCompiledMethod).
	dec instructions do: [ :ins |
		| op |
		op := ins opcode.
		((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
			| lit |
			lit := aCompiledMethod literalAt: ins sendLiteralIndex + 1.
			lit == aSelector ifTrue: [ ^ ins pc ] ] ].
	self error: 'Could not locate literal send of #' , aSelector asString , ' in ' , aCompiledMethod printString
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> forceOneScavenge [
	"Trigger at least one Spur generation scavenge using small Eden allocations (< LargeObjectBytes so Spur does not bypass Eden into OldSpace), without tenuring young survivors via excessive aging."

	| scavBefore attempts sink |
	scavBefore := Smalltalk vm incrementalGCCount.
	attempts := 0.
	[ Smalltalk vm incrementalGCCount = scavBefore and: [ attempts < 256 ] ] whileTrue: [
		1 to: 200 do: [ :j | sink := Array new: 200 ].
		attempts := attempts + 1 ].
	sink := nil.
	self
		assert: Smalltalk vm incrementalGCCount > scavBefore
		description: 'Expected small-object Eden allocation churn to trigger at least one Spur scavenge'
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		[ old removeFromSystem ] on: Error do: [ :ignore | ] ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMOrcNewSpaceEpochInvalidationTest >> setUp [

	| cStats |
	super setUp.
	self class ensureFrameworkMethodsInOldSpace.
	temporaryClasses := OrderedCollection new.
	installedUnits := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasAutoStartOnResume := engine autoStartOnResume.
	wasAutoStartIdleOnResume := engine autoStartIdleOnResume.
	wasUseSpeculative := engine useSpeculativePicFeedback.
	wasTwoTier := engine twoTierPromotion.
	wasAsync := engine useAsyncCompile.
	wasFoldImmediateLiterals := (engine respondsTo: #foldImmediateLiterals)
		                            ifTrue: [ engine foldImmediateLiterals ]
		                            ifFalse: [ false ].
	cStats := [ engine cacheStats ] on: Error do: [ Dictionary new ].
	wasCacheEnabled := (cStats at: #enabled ifAbsent: [ false ]) == true.
	wasCacheDir := (cStats at: #cacheDir ifAbsent: [ '' ]) asString.

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine disableDiskCache ] on: Error do: [ :ignore | ] ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false.
	engine useSpeculativePicFeedback: true.
	engine twoTierPromotion: true.
	engine useAsyncCompile: false.
	(engine respondsTo: #foldImmediateLiterals:) ifTrue: [
		engine foldImmediateLiterals: false ].
	Object flushCache
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> skipUnlessLiveOrcAndTelemetry [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine isTelemetrySupported ifFalse: [
		self skip: 'Loaded LLVMOrcPlugin/VM does not support Pass 2 telemetry primitives' ]
]

{ #category : 'helpers' }
LLVMOrcNewSpaceEpochInvalidationTest >> skipUnlessSpeculativePicFeedbackFor: aWarmedCompiledMethod [

	(engine speculativePicInputsFor: aWarmedCompiledMethod) ifNil: [
		self skip: 'VM does not produce Pass 2 PIC feedback (e.g. AOT-only build without Pass 2 JIT)' ]
]

{ #category : 'running' }
LLVMOrcNewSpaceEpochInvalidationTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false.

	installedUnits ifNotNil: [
		installedUnits reverseDo: [ :u |
			[ u retire ] on: Error do: [ :ignore | ] ] ].

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].

	(LLVMOrcEngine isAvailable and: [ engine isAsyncCompileSupported ]) ifTrue: [
		wasCacheEnabled
			ifTrue: [ [ engine enableDiskCacheIn: wasCacheDir ] on: Error do: [ :ignore | ] ]
			ifFalse: [ [ engine disableDiskCache ] on: Error do: [ :ignore | ] ] ].

	engine useSpeculativePicFeedback: wasUseSpeculative == true.
	engine twoTierPromotion: (wasTwoTier ifNil: [ true ]).
	engine useAsyncCompile: wasAsync.
	(engine respondsTo: #foldImmediateLiterals:) ifTrue: [
		engine foldImmediateLiterals: wasFoldImmediateLiterals == true ].
	wasAutoStartOnResume == true
		ifTrue: [ engine enableAutoStartOnResumeWithIdle: wasAutoStartIdleOnResume == true ]
		ifFalse: [ engine disableAutoStartOnResume ].
	engine autoCompilePragmas: wasAutoCompile == true.
	engine autoTierUp: wasAutoTierUp == true.
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine enable: wasEnabled == true ] on: Error do: [ :ignore | ] ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	Object flushCache.
	super tearDown
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testC1GuardByteBecomeWithOverflowedNewSpaceSeenAndScavengeAwareZeroDoItBumps [

	| c cls h t templateSmall expectedYm overflowSelectors litIdx im partARes failures m2 im2 verifiedZeroScavengeBatch |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.
	failures := OrderedCollection new.

	"Part A (C1 regression guard): overflow g_jit_ns_seen (>192 young methods) in a freshly
	 scavenged Eden using a distinct bytecode body that does not collide with static AOT methods,
	 install speculative caller m inlining cal, run byte-only becomeForward: (postBecomeAction(0)
	 -> llvmir_aot_clear_ksel() without bumping g_aot_epoch), and mutate cal via objectAt:put:
	 without reading registryStats first."
	c := self newTempClassNamed: #ZzC1OverflowCallee slots: #(  ).
	cls := self newTempClassNamed: #ZzC1OverflowCaller slots: #(  ).
	h := c new.
	t := cls new.
	templateSmall := c compiler
		                 source: 'ym: x ^ (x bitXor: 918273) + 654321';
		                 compile.
	expectedYm := (1 bitXor: 918273) + 654321.
	overflowSelectors := (1 to: 220) collect: [ :k | ('zzNsSeen' , k printString , ':') asSymbol ].
	1 to: 6 do: [ :g | c methodDict grow ].

	engine retireAll.
	Object flushCache.
	self forceOneScavenge.

	overflowSelectors do: [ :sel |
		| ym |
		ym := templateSmall shallowCopy.
		ym selector: sel.
		c methodDict at: sel put: ym.
		self assert: (h perform: sel with: 1) equals: expectedYm ].

	c compile: 'cc: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000'.
	cls compile: 'go: h x: x ^ (h cc: x) + 300000'.
	1 to: 300 do: [ :i | t go: h x: i ].
	self skipUnlessSpeculativePicFeedbackFor: (cls >> #go:x:).
	im := engine compileAndInstall: (cls >> #go:x:) optLevel: 3.
	installedUnits add: im unit.
	self assert: im artifact usedSpeculation.

	(ByteArray new: 8) becomeForward: (ByteArray new: 8).
	litIdx := self findLiteralIndexOf: 100000 inMethod: (c >> #cc:).
	(c >> #cc:) objectAt: litIdx + 1 put: 777777.
	partARes := ((1 to: 5) collect: [ :i | t go: h x: i ]) asArray.
	partARes = self expectedMutatedResults ifFalse: [
		failures add: 'PartA1(C1 objectAt:put: after byte becomeForward: & ns_seen overflow) -> ' , partARes printString ].

	"Part A2 (C1 regression guard for bytecode write basicAt:put: with 0 scavenges after ns_seen overflow):
	 primitiveAtPut relies solely on llvmir_jit_flush_method_on_write where g_jit_seen_bloom was wiped by
	 register_entry while g_jit_ns_seen_overflow == 1."
	engine retireAll.
	Object flushCache.
	self forceOneScavenge.
	overflowSelectors do: [ :sel |
		| ym |
		ym := templateSmall shallowCopy.
		ym selector: sel.
		c methodDict at: sel put: ym.
		self assert: (h perform: sel with: 1) equals: expectedYm ].
	c compile: 'ccBc: x ^ x + 1'.
	cls compile: 'goBc: h x: x ^ (h ccBc: x) + 300000'.
	1 to: 300 do: [ :i | t goBc: h x: i ].
	im := engine compileAndInstall: (cls >> #goBc:x:) optLevel: 3.
	installedUnits add: im unit.
	self assert: im artifact usedSpeculation.
	(ByteArray new: 8) becomeForward: (ByteArray new: 8).
	[
		| calBc pushOnePc bcRes |
		calBc := c >> #ccBc:.
		pushOnePc := (calBc initialPC to: calBc endPC)
			             detect: [ :pc | (calBc basicAt: pc) = 81 ]
			             ifNone: [ self error: 'Expected SistaV1 pushConstant: 1 (81) in ccBc:' ].
		calBc basicAt: pushOnePc put: 80.
		bcRes := ((1 to: 5) collect: [ :i | t goBc: h x: i ]) asArray.
		bcRes = #( 300001 300002 300003 300004 300005 ) ifFalse: [
			failures add: 'PartA2(C1 basicAt:put: after byte becomeForward: & ns_seen overflow) -> ' , bcRes printString ] ] value.

	"Part B (M2 scavenge-aware zero-bump DoIt & OpalCompiler>>compile regression guard):
	 with a live speculative ORC caller installed and active, executing 30 OpalCompiler>>evaluate
	 DoIts (including propertyAt: #ast put:) and 20 OpalCompiler>>compile calls within a single
	 scavenge generation must produce 0 g_aot_epoch bumps and keep the speculative ORC slot live."
	self assert: (OpalCompiler new source: '1 + 2'; evaluate) equals: 3.
	self assert: (c compiler source: 'zzWarm: x ^ x + 42'; compile) isCompiledMethod.

	engine retireAll.
	Object flushCache.
	c compile: 'cc2: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000'.
	cls compile: 'go2: h x: x ^ (h cc2: x) + 300000'.
	m2 := cls >> #go2:x:.
	1 to: 300 do: [ :i | t go2: h x: i ].
	im2 := engine compileAndInstall: m2 optLevel: 3.
	installedUnits add: im2 unit.
	self assert: im2 artifact usedSpeculation.

	verifiedZeroScavengeBatch := false.
	1 to: 3 do: [ :attempt |
		verifiedZeroScavengeBatch ifFalse: [
			| ep0 scav0 fgc0 epAfter slotAfter |
			self forceOneScavenge.
			1 to: 5 do: [ :i | t go2: h x: i ].
			self
				assert: (engine slotFor: m2) notNil
				description: 'Expected speculative ORC slot for m2 to be active before DoIt batch'.
			ep0 := self currentAotEpoch.
			scav0 := Smalltalk vm incrementalGCCount.
			fgc0 := Smalltalk vm fullGCCount.
			1 to: 30 do: [ :k |
				self assert: (OpalCompiler new source: '1 + 2'; evaluate) equals: 3 ].
			1 to: 20 do: [ :k |
				self assert: (c compiler source: 'zzTmp: x ^ x + 42'; compile) isCompiledMethod ].
			(Smalltalk vm incrementalGCCount = scav0 and: [ Smalltalk vm fullGCCount = fgc0 ])
				ifTrue: [
					verifiedZeroScavengeBatch := true.
					epAfter := self currentAotEpoch.
					slotAfter := engine slotFor: m2.
					(epAfter = ep0 and: [ slotAfter notNil ]) ifFalse: [
						failures add:
							'PartB(M2 zero-GC 30 DoIts + 20 compiles) -> epoch '
							, ep0 printString , '->' , epAfter printString
							, ', slot=' , slotAfter printString ] ] ] ].
	verifiedZeroScavengeBatch ifFalse: [
		failures add: 'PartB(M2) failed to observe a 0-GC batch across 3 freshly scavenged attempts' ].

	self
		assert: failures isEmpty
		description: ('; ' join: failures)
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testExplicitFlushCacheByMethodOnUnseenPastSpaceMethodAdvancesEpoch [

	| c cal epBefore epAfter |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.
	Object flushCache.

	c := self newTempClassNamed: #ZzFlushCacheMethodCallee slots: #(  ).
	c compile: 'cc: x ^ x + 123'.
	cal := c >> #cc:.

	"Evacuate freshly compiled, never-executed cal into PastSpace so it is in NewSpace and unseen."
	self forceOneScavenge.
	epBefore := self currentAotEpoch.
	cal flushCache.
	epAfter := self currentAotEpoch.
	self
		assert: epAfter > epBefore
		description:
			'CompiledMethod>>flushCache (prim 116) on an unseen PastSpace method must advance g_aot_epoch (before='
			, epBefore printString , ', after=' , epAfter printString , ')'
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testInlinedNewSpaceCalleeBytecodeMutationViaBasicAtPut [

	| c cls h t expected failures |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.

	c := self newTempClassNamed: #ZzBcMutCallee slots: #(  ).
	cls := self newTempClassNamed: #ZzBcMutCaller slots: #(  ).
	h := c new.
	t := cls new.
	"Mutating pushConstant: 1 (0x51 = 81) -> pushConstant: 0 (0x50 = 80) turns `x + 1` into `x + 0`."
	expected := #( 300001 300002 300003 300004 300005 ).
	failures := OrderedCollection new.

	#( #basicAtPut #atPut ) do: [ :way |
		| m cal im pushOnePc res |
		engine retireAll.
		Object flushCache.
		c compile: 'cc: x ^ x + 1'.
		cls compile: 'go: h x: x ^ (h cc: x) + 300000'.
		m := cls >> #go:x:.
		cal := c >> #cc:.
		1 to: 300 do: [ :i | self assert: (t go: h x: i) equals: i + 300001 ].
		self skipUnlessSpeculativePicFeedbackFor: m.
		im := engine compileAndInstall: m optLevel: 3.
		installedUnits add: im unit.
		self assert: im artifact usedSpeculation.

		"Move cal to PastSpace and clear g_jit_ns_seen without calling registryStats before mutation."
		self forceOneScavenge.
		pushOnePc := (cal initialPC to: cal endPC)
			             detect: [ :pc | (cal basicAt: pc) = 81 ]
			             ifNone: [ self error: 'Expected SistaV1 pushConstant: 1 (81) in cc:' ].
		way == #basicAtPut
			ifTrue: [ cal basicAt: pushOnePc put: 80 ]
			ifFalse: [ cal at: pushOnePc put: 80 ].

		res := ((1 to: 5) collect: [ :i | t go: h x: i ]) asArray.
		res = expected ifFalse: [
			failures add: way asString , ' -> ' , res printString ] ].

	self
		assert: failures isEmpty
		description: 'Stale inlined NewSpace callee after in-place bytecode mutation: ' , (', ' join: failures)
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testInlinedNewSpaceCalleeMutationMatrixBeforeAndAfterFirstRun [

	| c cls h t failures |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.

	c := self newTempClassNamed: #ZzMatrixCallee slots: #(  ).
	cls := self newTempClassNamed: #ZzMatrixCaller slots: #(  ).
	cls compile: 'drv: h ^ (1 to: 5) collect: [ :i | self go: h x: i ]'.
	h := c new.
	t := cls new.
	failures := OrderedCollection new.

	#( #none #gc ) do: [ :gcMode |
		#( 0 5 ) do: [ :runsAfterInstall |
			#( #objectAtPut #literalAtPut #recompile ) do: [ :way |
				| m cal im litIdx res |
				engine retireAll.
				Object flushCache.
				c compile: 'cc: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000'.
				cls compile: 'go: h x: x ^ (h cc: x) + 300000'.
				m := cls >> #go:x:.
				cal := c >> #cc:.
				gcMode == #gc ifTrue: [ 3 timesRepeat: [ Smalltalk garbageCollect ] ].
				1 to: 300 do: [ :i | t go: h x: i ].
				self skipUnlessSpeculativePicFeedbackFor: m.
				im := engine compileAndInstall: m optLevel: 3.
				installedUnits add: im unit.
				self assert: im artifact usedSpeculation.
				runsAfterInstall timesRepeat: [ t drv: h ].

				"Do not call registryStats/currentAotEpoch between setup and mutation."
				way == #recompile
					ifTrue: [ c compile: 'cc: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 777777' ]
					ifFalse: [
						litIdx := self findLiteralIndexOf: 100000 inMethod: cal.
						way == #objectAtPut
							ifTrue: [ cal objectAt: litIdx + 1 put: 777777 ]
							ifFalse: [ cal literalAt: litIdx put: 777777 ] ].

				res := (t drv: h) asArray.
				res = self expectedMutatedResults ifFalse: [
					failures add:
						'(' , gcMode asString , ', runsAfterInstall=' , runsAfterInstall printString
						, ', ' , way asString , ' -> ' , res printString , ')' ] ] ] ].

	self
		assert: failures isEmpty
		description: 'Stale inlined callee results in 12-case matrix: ' , (', ' join: failures)
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testOldSpaceCallerWithScavengedPastSpaceInlinedCalleeMutation [

	| c cls h t m failures |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.

	c := self newTempClassNamed: #ZzOldCallerYoungCallee slots: #(  ).
	cls := self newTempClassNamed: #ZzOldCaller slots: #(  ).
	cls compile: 'drv: h ^ (1 to: 5) collect: [ :i | self go: h x: i ]'.
	cls compile: 'go: h x: x ^ (h cc: x) + 300000'.
	"Pinning in Spur immediately evacuates the CompiledMethod to an OldSpace pinned segment."
	(cls >> #drv:) pinInMemory.
	(cls >> #go:x:) pinInMemory.
	3 timesRepeat: [ Smalltalk garbageCollect ].
	m := cls >> #go:x:.
	self assert: m isPinnedInMemory.

	h := c new.
	t := cls new.
	failures := OrderedCollection new.

	#( #objectAtPut #literalAtPut ) do: [ :way |
		| cal im litIdx res |
		engine retireAll.
		Object flushCache.
		c compile: 'cc: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000'.
		cal := c >> #cc:.
		1 to: 300 do: [ :i | t go: h x: i ].
		self skipUnlessSpeculativePicFeedbackFor: m.
		im := engine compileAndInstall: m optLevel: 3.
		installedUnits add: im unit.
		self assert: im artifact usedSpeculation.

		"Execute the OldSpace caller 10 times post-install, then scavenge once so cal moves to PastSpace."
		10 timesRepeat: [ t drv: h ].
		self forceOneScavenge.

		"Do not call registryStats/currentAotEpoch between scavenge and mutation."
		litIdx := self findLiteralIndexOf: 100000 inMethod: cal.
		way == #objectAtPut
			ifTrue: [ cal objectAt: litIdx + 1 put: 777777 ]
			ifFalse: [ cal literalAt: litIdx put: 777777 ].

		res := (t drv: h) asArray.
		res = self expectedMutatedResults ifFalse: [
			failures add: way asString , ' -> ' , res printString ] ].

	self
		assert: failures isEmpty
		description:
			'OldSpace caller failed to invalidate after PastSpace inlined callee mutation (runsAfterInstall=10): '
			, (', ' join: failures)
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testPreRegistrationSyntheticLoweringDetectsUninstalledEdenCalleeMutation [

	| c cls h t layout failures |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.
	layout := engine vmLayout.

	c := self newTempClassNamed: #ZzM1SyntheticCallee slots: #(  ).
	cls := self newTempClassNamed: #ZzM1SyntheticCaller slots: #(  ).
	h := c new.
	t := cls new.
	failures := OrderedCollection new.

	#( #leaf #cluster #leafBytecode ) do: [ :mode |
		| calleeSrc m sendPc prof ep calUninstalled calBytes calHdr site picMap art unit litIdx pushOnePc caughtErr |
		engine retireAll.
		Object flushCache.
		calleeSrc := mode == #leafBytecode
			             ifTrue: [ 'cc: x ^ x + 1' ]
			             ifFalse: [
				             mode == #leaf
					             ifTrue: [ 'cc: x ^ x + 100000' ]
					             ifFalse: [ 'cc: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000' ] ].
		c compile: calleeSrc.
		cls compile: 'go: h x: x ^ (h cc: x) + 300000'.
		m := cls >> #go:x:.
		sendPc := self findSendPcOfSelector: #cc: inMethod: m.
		1 to: 300 do: [ :i | t go: h x: i ].
		prof := engine picProfileFor: m.
		ep := prof at: #aotEpoch.
		self assert: ep > 0.

		"Compile an uninstalled callee in Eden AFTER sampling ep, inline it synthetically, and mutate
		 its literal or bytecode in place in Eden BEFORE registerUnit:entry:method:flags:artifact:."
		calUninstalled := c compiler
			                  source: calleeSrc;
			                  compile.
		calBytes := self extractBytecodesOf: calUninstalled.
		calHdr := LLVMAOTFrameModel headerOopForMethod: calUninstalled.
		site := LLVMOrcPicSite fromPrimitiveTuple: {
				        sendPc.
				        1.
				        1.
				        c basicIdentityHash.
				        calHdr.
				        (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: calHdr bytecodes: calBytes).
				        calBytes size.
				        0.
				        (LLVMAOTRuntimeABI literalHashForMethod: calUninstalled) }.
		site resolvedCalleeMethod: calUninstalled.
		picMap := Dictionary new
			          at: sendPc put: site;
			          yourself.

		art := (LLVMAOTSliceLowering new
			        targetLayout: layout;
			        enableClusterInlining: mode == #cluster;
			        picFeedback: picMap;
			        speculativeEpoch: ep;
			        yourself) lowerMethod: m.
		self assert: art usedSpeculation.
		unit := engine compileIR: art irString name: art functionName optLevel: 3.
		installedUnits add: unit.

		mode == #leafBytecode
			ifTrue: [
				pushOnePc := (calUninstalled initialPC to: calUninstalled endPC)
					             detect: [ :pc | (calUninstalled basicAt: pc) = 81 ]
					             ifNone: [ self error: 'Expected pushConstant: 1 (81)' ].
				calUninstalled basicAt: pushOnePc put: 80 ]
			ifFalse: [
				litIdx := self findLiteralIndexOf: 100000 inMethod: calUninstalled.
				calUninstalled literalAt: litIdx put: 777777 ].

		caughtErr := nil.
		[
			engine
				registerUnit: unit
				entry: 0
				method: m
				flags: art flags
				artifact: art ]
			on: LLVMOrcError
			do: [ :ex | caughtErr := ex ].
		caughtErr
			ifNil: [ failures add: mode asString ]
			ifNotNil: [
				self assert: (engine isStaleSpeculativeEpochError: caughtErr) ] ].

	"Also verify depth-2 nested cluster callee snapshot tracking (`caller -> mid -> nestedCalUninstalled`)."
	[
		| mid m sendPc midSendPc prof ep nestedUninstalled midBytes midHdr nestedBytes nestedHdr topSite nestedSite topPicMap nestedPicMap art unit litIdx caughtNested |
		engine retireAll.
		Object flushCache.
		c compile: 'leaf2: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000'.
		c compile: 'mid: x ^ (self leaf2: x) + (x max: 1)'.
		cls compile: 'goNested: h x: x ^ (h mid: x) + 300000'.
		mid := c >> #mid:.
		m := cls >> #goNested:x:.
		sendPc := self findSendPcOfSelector: #mid: inMethod: m.
		midSendPc := self findSendPcOfSelector: #leaf2: inMethod: mid.
		1 to: 300 do: [ :i | t goNested: h x: i ].
		prof := engine picProfileFor: m.
		ep := prof at: #aotEpoch.

		nestedUninstalled := c compiler
			                     source: 'leaf2: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000';
			                     compile.
		midBytes := self extractBytecodesOf: mid.
		midHdr := LLVMAOTFrameModel headerOopForMethod: mid.
		topSite := LLVMOrcPicSite fromPrimitiveTuple: {
				           sendPc. 1. 1. c basicIdentityHash. midHdr.
				           (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: midHdr bytecodes: midBytes).
				           midBytes size. 0.
				           (LLVMAOTRuntimeABI literalHashForMethod: mid) }.
		topSite resolvedCalleeMethod: mid.
		topPicMap := Dictionary new at: sendPc put: topSite; yourself.

		nestedBytes := self extractBytecodesOf: nestedUninstalled.
		nestedHdr := LLVMAOTFrameModel headerOopForMethod: nestedUninstalled.
		nestedSite := LLVMOrcPicSite fromPrimitiveTuple: {
				              midSendPc. 1. 1. c basicIdentityHash. nestedHdr.
				              (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: nestedHdr bytecodes: nestedBytes).
				              nestedBytes size. 0.
				              (LLVMAOTRuntimeABI literalHashForMethod: nestedUninstalled) }.
		nestedSite resolvedCalleeMethod: nestedUninstalled.
		nestedPicMap := Dictionary new at: midSendPc put: nestedSite; yourself.

		art := (LLVMAOTSliceLowering new
			        targetLayout: layout;
			        enableClusterInlining: true;
			        picFeedback: topPicMap;
			        picResolverBlock: [ :cm | cm == mid ifTrue: [ nestedPicMap ] ifFalse: [ nil ] ];
			        speculativeEpoch: ep;
			        yourself) lowerMethod: m.
		self assert: art usedSpeculation.
		unit := engine compileIR: art irString name: art functionName optLevel: 3.
		installedUnits add: unit.

		litIdx := self findLiteralIndexOf: 100000 inMethod: nestedUninstalled.
		nestedUninstalled literalAt: litIdx put: 777777.
		caughtNested := nil.
		[
			engine
				registerUnit: unit
				entry: 0
				method: m
				flags: art flags
				artifact: art ]
			on: LLVMOrcError
			do: [ :ex | caughtNested := ex ].
		caughtNested ifNil: [ failures add: 'nestedClusterDepth2' ] ] value.

	self
		assert: failures isEmpty
		description:
			'registerUnit:entry:method:flags:artifact: failed to reject mutated uninstalled Eden callee in modes: '
			, (', ' join: failures)
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testStalePass2QuickPrimitivePicTelemetryInvalidatedOnPastSpaceMutation [

	| c cls h t template cal caller im res |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.

	c := self newTempClassNamed: #ZzQuickPicCallee slots: #( #a #b ).
	c compile: 'a: v a := v'.
	c compile: 'b: v b := v'.
	template := c compiler
		            source: 'getVal ^ b';
		            compile.
	self assert: template primitive equals: 265.

	c compile: 'getVal ^ a'.
	cal := c >> #getVal.
	self assert: cal primitive equals: 264.
	self assert: cal header equals: template header.
	self assert: cal basicSize equals: template basicSize.

	cls := self newTempClassNamed: #ZzQuickPicCaller slots: #(  ).
	cls compile: 'go: h ^ h getVal + 1000'.
	caller := cls >> #go:.

	h := c new.
	h a: 111; b: 777.
	t := cls new.

	engine retireAll.
	Object flushCache.

	"Warm caller 300 times so Pass 2 records MONO_QUICK (prim 264 -> ivar a = 111) PIC telemetry."
	1 to: 300 do: [ :i | self assert: (t go: h) equals: 1111 ].
	self skipUnlessSpeculativePicFeedbackFor: caller.

	"Move cal to PastSpace and clear methodCache / g_jit_ns_seen without touching MethodDictionary or Symbol>>flushCache."
	self forceOneScavenge.

	"Mutate cal in place from quick ivar 0 (`^ a`, prim 264) to quick ivar 1 (`^ b`, prim 265) before compileAndInstall:."
	cal objectAt: 1 put: template header.
	template initialPC to: template endPC do: [ :pc |
		cal basicAt: pc put: (template basicAt: pc) ].
	self assert: cal primitive equals: 265.

	im := engine compileAndInstall: caller optLevel: 3.
	installedUnits add: im unit.
	res := ((1 to: 5) collect: [ :i | t go: h ]) asArray.
	self
		assert: res
		equals: #( 1777 1777 1777 1777 1777 ).

	"Also verify post-install in-place quick-getter callPrimitive: bytecode mutation AND becomeForward:
	 while cal IS live in GIV(methodCache) (verifying MethodCachePrimFunction eviction & refill)."
	#( #inPlaceCallPrim #becomeForward ) do: [ :postWay |
		| liveCal postIm repl |
		engine retireAll.
		Object flushCache.
		c compile: 'getVal ^ a'.
		liveCal := c >> #getVal.
		1 to: 300 do: [ :i | self assert: (t go: h) equals: 1111 ].
		postIm := engine compileAndInstall: caller optLevel: 3.
		installedUnits add: postIm unit.
		self assert: postIm artifact usedSpeculation.
		self assert: h getVal equals: 111.
		self assert: (t go: h) equals: 1111.

		postWay == #inPlaceCallPrim
			ifTrue: [
				liveCal objectAt: 1 put: template header.
				template initialPC to: template endPC do: [ :pc |
					liveCal basicAt: pc put: (template basicAt: pc) ] ]
			ifFalse: [
				repl := c compiler source: 'getVal ^ b'; compile.
				liveCal becomeForward: repl ].

		self
			assert: (((1 to: 5) collect: [ :i | t go: h ]) asArray)
			equals: #( 1777 1777 1777 1777 1777 ) ]
]

{ #category : 'tests' }
LLVMOrcNewSpaceEpochInvalidationTest >> testSyntheticMonoQuickMultiEntrySiblingPreservationWeakRetentionAndConcurrentPreemption [

	| layout qCls qCallerCls qH qT templateQuickB failures |
	self skipUnlessLiveOrcAndTelemetry.
	engine enable.
	layout := engine vmLayout.
	failures := OrderedCollection new.

	"1. Synthetic MONO_QUICK Eden quick-ivar getter mutation before registerUnit:...
	    Verify (a) explicit resolvedCalleeMethod, (b) nil resolvedCalleeMethod resolved via live lookupSelector:,
	    and (c) nested MONO_QUICK inside a cluster callee."
	qCls := self newTempClassNamed: #ZzM1QuickCallee slots: #( #a #b ).
	qCls compile: 'a: v a := v'.
	qCls compile: 'b: v b := v'.
	qCls compile: 'getVal ^ a'.
	templateQuickB := qCls compiler
		                  source: 'getVal ^ b';
		                  compile.
	self assert: templateQuickB primitive equals: 265.

	qCallerCls := self newTempClassNamed: #ZzM1QuickCaller slots: #(  ).
	qCallerCls compile: 'goQuick: h ^ h getVal + 1000'.
	qH := qCls new.
	qH a: 111; b: 777.
	qT := qCallerCls new.

	#( #explicitQuick #lookupQuick #clusterNestedQuick ) do: [ :qMode |
		| callerM sendPc prof ep freshQuick site picMap art unit caught |
		engine retireAll.
		Object flushCache.
		qCls compile: 'getVal ^ a'.
		qMode == #clusterNestedQuick ifTrue: [
			qCls compile: 'midQuick: x ^ self getVal + ((x // 3) + (x max: 2))'.
			qCallerCls compile: 'goClusterQuick: h x: x ^ (h midQuick: x) + 1000' ].
		callerM := qMode == #clusterNestedQuick
			           ifTrue: [ qCallerCls >> #goClusterQuick:x: ]
			           ifFalse: [ qCallerCls >> #goQuick: ].
		1 to: 200 do: [ :i |
			qMode == #clusterNestedQuick
				ifTrue: [ qT goClusterQuick: qH x: i ]
				ifFalse: [ qT goQuick: qH ] ].
		prof := engine picProfileFor: callerM.
		ep := prof at: #aotEpoch.

		"Compile freshQuick in Eden AFTER sampling ep (so freshQuick >= g_aot_eden_watermark)."
		freshQuick := qCls compiler
			              source: 'getVal ^ a';
			              compile.
		self assert: freshQuick primitive equals: 264.

		qMode == #lookupQuick ifTrue: [
			"Install freshQuick into qCls methodDict array directly without Symbol>>flushCache so resolvedCalleeMethod can stay nil."
			| md idx |
			md := qCls methodDict.
			idx := md scanFor: #getVal.
			md array at: idx put: freshQuick ].

		qMode == #clusterNestedQuick
			ifTrue: [
				| midCm topSendPc midSendPc midBytes midHdr topSite nestedQuickSite nestedMap |
				midCm := qCls >> #midQuick:.
				topSendPc := self findSendPcOfSelector: #midQuick: inMethod: callerM.
				midSendPc := self findSendPcOfSelector: #getVal inMethod: midCm.
				midBytes := self extractBytecodesOf: midCm.
				midHdr := LLVMAOTFrameModel headerOopForMethod: midCm.
				topSite := LLVMOrcPicSite fromPrimitiveTuple: {
						           topSendPc. 1. 1. qCls basicIdentityHash. midHdr.
						           (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: midHdr bytecodes: midBytes).
						           midBytes size. 0.
						           (LLVMAOTRuntimeABI literalHashForMethod: midCm) }.
				topSite resolvedCalleeMethod: midCm.
				nestedQuickSite := LLVMOrcPicSite fromPrimitiveTuple: {
						                   midSendPc. 0. 2. qCls basicIdentityHash. 0. 0. 0. 264. 0 }.
				nestedQuickSite resolvedCalleeMethod: freshQuick.
				picMap := Dictionary new at: topSendPc put: topSite; yourself.
				nestedMap := Dictionary new at: midSendPc put: nestedQuickSite; yourself.
				art := (LLVMAOTSliceLowering new
					        targetLayout: layout;
					        enableClusterInlining: true;
					        picFeedback: picMap;
					        picResolverBlock: [ :cm | cm == midCm ifTrue: [ nestedMap ] ifFalse: [ nil ] ];
					        speculativeEpoch: ep;
					        yourself) lowerMethod: callerM ]
			ifFalse: [
				sendPc := self findSendPcOfSelector: #getVal inMethod: callerM.
				site := LLVMOrcPicSite fromPrimitiveTuple: {
						        sendPc. 0. 2. qCls basicIdentityHash. 0. 0. 0. 264. 0 }.
				qMode == #explicitQuick ifTrue: [ site resolvedCalleeMethod: freshQuick ].
				picMap := Dictionary new at: sendPc put: site; yourself.
				art := (LLVMAOTSliceLowering new
					        targetLayout: layout;
					        enableClusterInlining: false;
					        picFeedback: picMap;
					        speculativeEpoch: ep;
					        yourself) lowerMethod: callerM ].

		self assert: art usedSpeculation.
		unit := engine compileIR: art irString name: art functionName optLevel: 3.
		installedUnits add: unit.

		"Mutate freshQuick in Eden from `^ a` (prim 264) to `^ b` (prim 265) BEFORE registerUnit:..."
		freshQuick objectAt: 1 put: templateQuickB header.
		templateQuickB initialPC to: templateQuickB endPC do: [ :pc |
			freshQuick basicAt: pc put: (templateQuickB basicAt: pc) ].
		self assert: freshQuick primitive equals: 265.

		caught := nil.
		[
			engine
				registerUnit: unit
				entry: 0
				method: callerM
				flags: art flags
				artifact: art ]
			on: LLVMOrcError
			do: [ :ex | caught := ex ].
		caught
			ifNil: [ failures add: qMode asString ]
			ifNotNil: [ self assert: (engine isStaleSpeculativeEpochError: caught) ] ].

	"1b. L2 guard: when live lookupSelector: primitive mismatches synthetic MONO_QUICK calleePrimIdx
	     (nil snapshot), both leaf inliner and cluster compiler must decline the stale MONO_QUICK site."
	[
		| callerM sendPc ep md idx badSite badMap artLeaf artCluster |
		engine retireAll.
		Object flushCache.
		qCallerCls compile: 'goQuickMismatch: h ^ h getVal + 1000'.
		callerM := qCallerCls >> #goQuickMismatch:.
		sendPc := self findSendPcOfSelector: #getVal inMethod: callerM.
		ep := self currentAotEpoch.
		md := qCls methodDict.
		idx := md scanFor: #getVal.
		md array at: idx put: templateQuickB.
		badSite := LLVMOrcPicSite fromPrimitiveTuple: {
				           sendPc. 0. 2. qCls basicIdentityHash. 0. 0. 0. 264. 0 }.
		badMap := Dictionary new at: sendPc put: badSite; yourself.
		artLeaf := (LLVMAOTSliceLowering new
			            targetLayout: layout;
			            enableClusterInlining: false;
			            picFeedback: badMap;
			            speculativeEpoch: ep;
			            yourself) lowerMethod: callerM.
		artCluster := (LLVMAOTSliceLowering new
			               targetLayout: layout;
			               enableClusterInlining: true;
			               picFeedback: badMap;
			               speculativeEpoch: ep;
			               yourself) lowerMethod: callerM.
		(artLeaf usedSpeculation or: [ artCluster usedSpeculation ]) ifTrue: [
			failures add: 'mismatchedQuickSiteEmittedWithoutSnapshot' ].
		qCls compile: 'getVal ^ a' ] value.

	"2. Multi-entry LLVMOrcCodeUnit: rejecting stale entry 1 MUST NOT retire valid sibling entry 0."
	[
		| m0 m1 sendPc1 ep cal0 cal1 cal1Bytes cal1Hdr site1 art0 art1 fn1 multiMod multiUnit im0 litIdx caught1 |
		engine retireAll.
		Object flushCache.
		qCallerCls compile: 'siblingOk: x ^ x + 5000'.
		qCls compile: 'ccMulti: x ^ x + 100000'.
		qCallerCls compile: 'siblingStale: h x: x ^ (h ccMulti: x) + 300000'.
		m0 := qCallerCls >> #siblingOk:.
		m1 := qCallerCls >> #siblingStale:x:.
		1 to: 200 do: [ :i | qT siblingStale: qH x: i ].
		ep := (engine picProfileFor: m1) at: #aotEpoch.
		cal0 := qCls >> #ccMulti:.
		cal1 := qCls compiler
			        source: 'ccMulti: x ^ x + 100000';
			        compile.
		self deny: cal1 == cal0.
		sendPc1 := self findSendPcOfSelector: #ccMulti: inMethod: m1.
		cal1Bytes := self extractBytecodesOf: cal1.
		cal1Hdr := LLVMAOTFrameModel headerOopForMethod: cal1.
		site1 := LLVMOrcPicSite fromPrimitiveTuple: {
				         sendPc1. 1. 1. qCls basicIdentityHash. cal1Hdr.
				         (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: cal1Hdr bytecodes: cal1Bytes).
				         cal1Bytes size. 0.
				         (LLVMAOTRuntimeABI literalHashForMethod: cal1) }.
		site1 resolvedCalleeMethod: cal1.

		art0 := (LLVMAOTSliceLowering new
			         targetLayout: layout;
			         functionNameOverride: 'orc_multi_e0';
			         speculativeEpoch: ep;
			         yourself) lowerMethod: m0.
		art1 := (LLVMAOTSliceLowering new
			         targetLayout: layout;
			         functionNameOverride: 'orc_multi_e1';
			         picFeedback: (Dictionary new at: sendPc1 put: site1; yourself);
			         speculativeEpoch: ep;
			         yourself) lowerMethod: m1.
		multiMod := art0 module.
		fn1 := multiMod
			       defineFunction: art1 functionName
			       returnType: LLVMType i64
			       paramTypes: {
					       LLVMType ptr.
					       LLVMType ptr.
					       LLVMType ptr.
					       LLVMType i64.
					       LLVMType i32 }
			       paramNames: #( 'vm' 'sp' 'fp' 'method' 'dpc' )
			       attributes: 'nounwind'.
		(LLVMIRBuilder new
			 positionAtEnd: (fn1 appendBlock: 'entry');
			 yourself) ret: (LLVMValue i64: layout aotBailoutSentinel).
		multiMod
			addAotEntryNamed: art1 functionName
			headerOopHex: art1 headerOopHex
			fnv1a64Hex: art1 fnv1a64Hex
			bcLen: art1 bytecodeSize.

		multiUnit := engine compileIR: multiMod printIR name: 'orc_multi_unit' optLevel: 2.
		installedUnits add: multiUnit.
		im0 := engine
			       registerUnit: multiUnit
			       entry: 0
			       method: m0
			       flags: art0 flags
			       artifact: art0.
		self assert: im0 isValid.
		self assert: (qT siblingOk: 7) equals: 5007.

		litIdx := self findLiteralIndexOf: 100000 inMethod: cal1.
		cal1 literalAt: litIdx put: 777777.
		caught1 := nil.
		[
			engine
				registerUnit: multiUnit
				entry: 1
				method: m1
				flags: art1 flags
				artifact: art1 ]
			on: LLVMOrcError
			do: [ :ex | caught1 := ex ].
		(caught1 notNil and: [ multiUnit isValid and: [ im0 isValid and: [ (qT siblingOk: 9) = 5009 ] ] ])
			ifFalse: [
				failures add:
					'multiEntrySiblingPreservation(caught=' , caught1 printString
					, ', unitValid=' , multiUnit isValid printString
					, ', im0Valid=' , im0 isValid printString , ')' ] ] value.

	"3. Weak-reference non-retention: artifact inlinedCalleeSnapshots must not strongly pin inlined callee CompiledMethods."
	[
		| imWeak snapWeakRef |
		engine retireAll.
		Object flushCache.
		qCallerCls compile: 'goWeak: h x: x ^ (h ccWeak: x) + 10'.
		imWeak := [
			          | callerWeak sendWeak epWeak ephBytes ephHdr ephCallee siteWeak artWeak unitWeak |
			          callerWeak := qCallerCls >> #goWeak:x:.
			          sendWeak := self findSendPcOfSelector: #ccWeak: inMethod: callerWeak.
			          epWeak := self currentAotEpoch.
			          ephCallee := qCls compiler
				                       source: 'ccWeak: x ^ x + 12345';
				                       compile.
			          ephBytes := self extractBytecodesOf: ephCallee.
			          ephHdr := LLVMAOTFrameModel headerOopForMethod: ephCallee.
			          siteWeak := LLVMOrcPicSite fromPrimitiveTuple: {
					                      sendWeak. 1. 1. qCls basicIdentityHash. ephHdr.
					                      (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: ephHdr bytecodes: ephBytes).
					                      ephBytes size. 0.
					                      (LLVMAOTRuntimeABI literalHashForMethod: ephCallee) }.
			          siteWeak resolvedCalleeMethod: ephCallee.
			          artWeak := (LLVMAOTSliceLowering new
				                      targetLayout: layout;
				                      picFeedback: (Dictionary new at: sendWeak put: siteWeak; yourself);
				                      speculativeEpoch: epWeak;
				                      yourself) lowerMethod: callerWeak.
			          self assert: artWeak hasInlinedCalleeSnapshots.
			          unitWeak := engine compileIR: artWeak irString name: artWeak functionName optLevel: 2.
			          installedUnits add: unitWeak.
			          engine
				          registerUnit: unitWeak
				          entry: 0
				          method: callerWeak
				          flags: artWeak flags
				          artifact: artWeak ] value.
		snapWeakRef := imWeak artifact inlinedCalleeSnapshots first at: 1.
		self assert: snapWeakRef class equals: WeakArray.
		3 timesRepeat: [ Smalltalk garbageCollect ].
		(snapWeakRef at: 1) ifNotNil: [
			failures add: 'weakCalleeSnapshotRetainedUnreferencedCalleeMethod' ] ] value.

	"4. Concurrent higher-priority Smalltalk preemption TOCTOU & ABA stress (with one timed mutation
	    per freshly-warmed speculative compile so speculative installs are genuinely exercised)."
	[
		| mutCal callerConc litIdx specInstalls |
		qCls compile: 'ccConc: x ^ (((x // 3) + (x \\ 3)) + (x max: 2)) + 100000'.
		qCallerCls compile: 'goConc: h x: x ^ (h ccConc: x) + 300000'.
		mutCal := qCls >> #ccConc:.
		callerConc := qCallerCls >> #goConc:x:.
		litIdx := self findLiteralIndexOf: 100000 inMethod: mutCal.
		specInstalls := 0.
		#( -1 0 1 2 4 8 15 30 -1 0 1 3 6 12 25 ) do: [ :delayMs |
			| doneSem mutProc imConc postRes |
			engine retireAll.
			Object flushCache.
			mutCal objectAt: litIdx + 1 put: 100000.
			1 to: 300 do: [ :i | qT goConc: qH x: i ].
			doneSem := Semaphore new.
			mutProc := nil.
			delayMs >= 0 ifTrue: [
				mutProc := [
					           delayMs = 0
						           ifTrue: [ Processor yield ]
						           ifFalse: [ (Delay forMilliseconds: delayMs) wait ].
					           mutCal objectAt: litIdx + 1 put: 777777.
					           doneSem signal ] newProcess.
				mutProc priority: (Processor activePriority + 1 min: Processor highestPriority - 1).
				mutProc name: 'ZzM1PreemptionMutator' ].
			[
				mutProc ifNotNil: [ mutProc resume ].
				imConc := engine compileAndInstall: callerConc optLevel: 3.
				installedUnits add: imConc unit.
				imConc artifact usedSpeculation ifTrue: [ specInstalls := specInstalls + 1 ].
				mutProc ifNotNil: [ doneSem waitTimeoutMilliseconds: 500 ] ]
				ensure: [
					(mutProc notNil and: [ mutProc isTerminated not ]) ifTrue: [
						[ mutProc terminate ] on: Error do: [ :ignore | ] ] ].
			delayMs >= 0 ifTrue: [
				mutCal objectAt: litIdx + 1 put: 777777.
				postRes := ((1 to: 5) collect: [ :i | qT goConc: qH x: i ]) asArray.
				postRes = self expectedMutatedResults ifFalse: [
					failures add: 'concurrentPreemptionStale(delayMs=' , delayMs printString , ')->' , postRes printString ] ] ].
		((engine speculativePicInputsFor: callerConc) notNil and: [ specInstalls < 1 ]) ifTrue: [
			failures add: 'concurrentPreemptionExercisedZeroSpeculativeInstalls' ] ] value.

	self
		assert: failures isEmpty
		description: 'Adversarial M1 / multi-entry / weak-retention / concurrency failures: ' , (', ' join: failures)
]

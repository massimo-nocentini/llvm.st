"
I verify live in-image LLVM 23 ORC JIT compilation, execution, OSR, overflow bailout, frame marriage, moving GC / `becomeForward:`, process preemption, active retirement + reclaim, install/retire churn, per-PC bailout parity, and robustness against malformed IR / stale handles.

When `LLVMOrcPlugin` is not present in the running VM (e.g. stock Pharo or WebAssembly), every test skips cleanly via `#skip`.
"
Class {
	#name : 'LLVMOrcLiveTest',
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
		'wasAutoStartIdleOnResume'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMOrcLiveTest >> assertOrcError: aBlock includesAny: substrings [

	| caught msg lower |
	caught := nil.
	[ aBlock value ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil description: 'Expected LLVMOrcError to be signaled'.
	msg := caught messageText ifNil: [ '' ].
	lower := msg asLowercase.
	self
		assert: (substrings anySatisfy: [ :sub | lower includesSubstring: sub asLowercase ])
		description:
			'Expected LLVMOrcError message matching one of ' , substrings printString
			, ' but got: ' , msg
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> installMethod: aCompiledMethod [

	| installed |
	installed := engine compileAndInstall: aCompiledMethod.
	installedUnits add: installed unit.
	^ installed
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> invokeIncClassOn: aClass with: anInteger [

	^ aClass incClass: anInteger
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	^ self
		  newTempSubclassOf: Object
		  named: aSymbol
		  slots: aSlotNamesArray
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> newTempSubclassOf: aSuperclass named: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyClosuresRemoteContextAndSuperOn: obj superCls: superCls instList: instList [

	"4. 249 pushFullClosure with outer temps, copied values, receiver capture, value & value:"
	self assert: (obj closureCaptured: 4 arg: 5) equals: 117.
	self assert: (obj closureZeroArg: 7) equals: 112.

	"5. 251..253 remoteTemp read/store/popInto mutated inside block"
	self assert: (obj remoteMutate: 4) equals: 20.
	self assert: (instList at: 9) hits >= 1.

	"6. 82 thisContext (repeated calls exercise both unmarried bail->marry and married fast path)"
	3 timesRepeat: [
		self assert: (obj ctxSelector: 21) equals: 42 ].
	self assert: (instList at: 10) hits >= 1.

	"7. 235 sendSuper against interpreted superclass, then ORC-compiled superclass"
	self assert: (obj computeBase: 5) equals: 106.
	self installMethod: (superCls >> #computeBase:).
	self assert: (obj computeBase: 12) equals: 113.
	self assert: (instList at: 11) hits >= 1.
	self assert: (instList allSatisfy: [ :im | im hits >= 1 ])
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyIvarGCAndNewArrayOn: obj [

	"1. Ivar stores 200..207 / 240 / 243 and reads 0..15 / 226"
	self assert: (obj storeIvars: 3 and: 7) equals: 40.
	self assert: obj readIvarPair equals: #( 3 7 ).

	"2. Old-space (tenured) receiver storing newly allocated young arrays across Smalltalk garbageCollectMost"
	Smalltalk garbageCollect.
	obj storeYoungArray: 10.
	Smalltalk garbageCollectMost.
	self assert: obj readIvarPair equals: #( #( 10 11 ) #( 12 13 ) ).
	"Second store into now-remembered tenured receiver + another scavenge"
	obj storeYoungArray: 20.
	Smalltalk garbageCollectMost.
	self assert: obj readIvarPair equals: #( #( 20 21 ) #( 22 23 ) ).

	"3. 231 pushNewArray dynamic and empty 5-slot forms"
	self assert: (obj dynArray: 4 with: 9 with: #tag) equals: #( 4 10 #tag ).
	self assert: obj emptyDynArray equals: #(  ).
	self assert: (obj emptyNewArrayFive: 1) equals: 20
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyLayerBCollectionsOn: obj [

	| arr ba bs wa |
	arr := Array with: 100 with: 200 with: 300.
	ba := ByteArray with: 10 with: 20 with: 255.
	bs := String withAll: 'abc'.
	wa := WordArray withAll: #( 1 16rCAFEBABE ).

	"0: byteAt:"
	self assert: (obj ksByteAt: ba idx: 3) equals: 255.
	self assert: (obj ksByteAt: bs idx: 2) equals: $b asciiValue.

	"1: basicAt:"
	self assert: (obj ksBasicAt: arr idx: 2) equals: 200.
	self assert: (obj ksBasicAt: ba idx: 1) equals: 10.
	self assert: (obj ksBasicAt: bs idx: 3) equals: $c asciiValue.
	self assert: (obj ksBasicAt: wa idx: 2) equals: 16rCAFEBABE.

	"2: basicAt:put:"
	self assert: (obj ksBasicAt: arr idx: 2 put: #updated) equals: #updated.
	self assert: (arr at: 2) equals: #updated.
	self assert: (obj ksBasicAt: ba idx: 1 put: 99) equals: 99.
	self assert: (ba at: 1) equals: 99.
	self assert: (obj ksBasicAt: bs idx: 1 put: $Q asciiValue) equals: $Q asciiValue.
	self assert: bs first equals: $Q.
	self assert: (obj ksBasicAt: wa idx: 1 put: 16r12345678) equals: 16r12345678.
	self assert: (wa at: 1) equals: 16r12345678.

	"3: byteAt:put:"
	self assert: (obj ksByteAt: ba idx: 2 put: 123) equals: 123.
	self assert: (ba at: 2) equals: 123.
	self assert: (obj ksByteAt: bs idx: 2 put: $Z asciiValue) equals: $Z asciiValue.
	self assert: (bs at: 2) equals: $Z
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyLayerBMathOn: obj [

	"4: bitXor:"
	self assert: (obj ksBitXor: 16rFF00 with: 16r0FF0) equals: 16rF0F0.
	self assert: (obj ksBitXor: -5 with: 3) equals: -8.

	"5: min:"
	self assert: (obj ksMin: 17 with: 9) equals: 9.
	self assert: (obj ksMin: 3.5 with: 2.25) equals: 2.25.

	"6: max:"
	self assert: (obj ksMax: 17 with: 9) equals: 17.
	self assert: (obj ksMax: 3.5 with: 2.25) equals: 3.5.

	"7: between:and:"
	self assert: (obj ksBetween: 5 lo: 1 hi: 10).
	self assert: (obj ksBetween: 1 lo: 1 hi: 10).
	self assert: (obj ksBetween: 10 lo: 1 hi: 10).
	self deny: (obj ksBetween: 0 lo: 1 hi: 10).
	self deny: (obj ksBetween: 11 lo: 1 hi: 10).

	"8: sqrt (+ negative fallback + integer fallback)"
	self assert: (obj ksSqrt: 9.0) equals: 3.0.
	self assert: (obj ksSqrt: 0.0) equals: 0.0.
	self assert: (obj ksSqrt: 4) equals: 2.0.
	self should: [ obj ksSqrt: -1.0 ] raise: DomainError.

	"9: squared (+ SmallInteger overflow fallback)"
	self assert: (obj ksSquared: 7) equals: 49.
	self assert: (obj ksSquared: -11) equals: 121.
	self assert: (obj ksSquared: 2.5) equals: 6.25.
	self
		assert: (obj ksSquared: SmallInteger maxVal)
		equals: SmallInteger maxVal * SmallInteger maxVal.

	"10: asFloat (verify both same-frame and nested-block invocation)"
	self assert: (obj ksAsFloat: 42) equals: 42.0.
	self assert: [ obj ksAsFloat: -7 ] value equals: -7.0
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyLayerBMinPatchOn: obj patchCls: patchCls [

	| origMin |
	"Custom receiver #min: falls back cleanly, and live monkey-patching SmallInteger>>#min: invalidates llvmir_aot_verify_ksel"
	self assert: (obj ksMin: patchCls new with: 3) equals: 777.
	origMin := SmallInteger compiledMethodAt: #min: ifAbsent: [ nil ].
	[
		self assert: (obj ksMin: 10 with: -987654321) equals: -987654321.
		SmallInteger compile: 'min: aNumber
	aNumber == -987654321 ifTrue: [ ^ 123456 ].
	^ self < aNumber ifTrue: [ self ] ifFalse: [ aNumber ]'.
		self assert: (obj ksMin: 10 with: -987654321) equals: 123456.
		self assert: (obj ksMin: 17 with: 9) equals: 9 ]
		ensure: [
			origMin
				ifNil: [ SmallInteger removeSelector: #min: ]
				ifNotNil: [
					SmallInteger methodDict at: #min: put: origMin.
					SmallInteger flushCache ] ].
	self assert: (obj ksMin: 10 with: -987654321) equals: -987654321
]

{ #category : 'running' }
LLVMOrcLiveTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	installedUnits := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasAutoStartOnResume := engine autoStartOnResume.
	wasAutoStartIdleOnResume := engine autoStartIdleOnResume.
	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> skipUnlessPluginAvailable [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ]
]

{ #category : 'running' }
LLVMOrcLiveTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine setOption: 'forceBailEveryPc' value: false ] on: Error do: [ :ignore | ].
		installedUnits ifNotNil: [
			installedUnits reverseDo: [ :u |
				u isValid ifTrue: [
					[ u retire ] on: Error do: [ :ignore | ] ] ] ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		wasEnabled ifNotNil: [
			[ engine enable: wasEnabled ] on: Error do: [ :ignore | ] ] ].
	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	[
		wasAutoStartOnResume == true
			ifTrue: [ engine enableAutoStartOnResumeWithIdle: wasAutoStartIdleOnResume == true ]
			ifFalse: [ engine disableAutoStartOnResume ] ]
		on: Error
		do: [ :ignore | ].
	[
		wasAutoCompile ifNotNil: [
			engine autoCompilePragmas: wasAutoCompile == true ] ]
		on: Error
		do: [ :ignore | ].
	[
		wasAutoTierUp ifNotNil: [
			engine autoTierUp: wasAutoTierUp == true ] ]
		on: Error
		do: [ :ignore | ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	installedUnits := nil.
	temporaryClasses := nil.
	wasEnabled := nil.
	wasAutoCompile := nil.
	wasAutoTierUp := nil.
	wasAutoCompileOnIdle := nil.
	wasAutoStartOnResume := nil.
	wasAutoStartIdleOnResume := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testAutoRetireOnMethodModifiedRemovedAndClassRemoved [

	| beforeStats beforeActive beforeLive cls cm1 inst1 cm2 inst2 cm3 inst3 cm3c inst3c |
	self skipUnlessPluginAvailable.
	engine enable.
	engine reclaim.
	beforeStats := engine registryStats.
	beforeActive := beforeStats at: #activeUnits.
	beforeLive := beforeStats at: #liveCount.

	cls := self newTempClassNamed: #LLVMOrcAutoRetireFixture slots: #(  ).
	cls compile: 'inc: x ^ x + 1'.

	"1. MethodModified -> auto-retired + reclaimed"
	cm1 := cls >> #inc:.
	inst1 := self installMethod: cm1.
	self assert: (cls new inc: 41) equals: 42.
	self assert: inst1 hits >= 1.

	cls compile: 'inc: x ^ x + 2'.
	self assert: inst1 isRetired.
	self assert: inst1 unit isRetired.
	self assert: (engine slotFor: cm1) isNil.
	self deny: (engine installedMethods includes: inst1).
	self assert: (cls new inc: 40) equals: 42.
	engine reclaim.
	self assert: (engine registryStats at: #activeUnits) equals: beforeActive.
	self assert: (engine registryStats at: #liveCount) equals: beforeLive.
	self assert: (engine registryStats at: #retiredPendingUnits) equals: 0.

	"2. MethodRemoved -> auto-retired"
	cm2 := cls >> #inc:.
	inst2 := self installMethod: cm2.
	self assert: (cls new inc: 40) equals: 42.
	self assert: inst2 hits >= 1.

	cls removeSelector: #inc:.
	self assert: inst2 isRetired.
	self assert: inst2 unit isRetired.
	self assert: (engine slotFor: cm2) isNil.
	self deny: (engine installedMethods includes: inst2).
	engine reclaim.
	self assert: (engine registryStats at: #activeUnits) equals: beforeActive.
	self assert: (engine registryStats at: #liveCount) equals: beforeLive.
	self assert: (engine registryStats at: #retiredPendingUnits) equals: 0.

	"3. ClassRemoved -> auto-retired (both instance-side and class-side)"
	cls compile: 'inc: x ^ x + 3'.
	cls class compile: 'incClass: x ^ (x * 2) - 34'.
	cm3 := cls >> #inc:.
	cm3c := cls class >> #incClass:.
	inst3 := self installMethod: cm3.
	inst3c := self installMethod: cm3c.
	self assert: (cls new inc: 39) equals: 42.
	self assert: (self invokeIncClassOn: cls with: 38) equals: 42.
	self assert: inst3 hits >= 1.
	self assert: inst3c hits >= 1.

	cls removeFromSystem.
	self assert: inst3 isRetired.
	self assert: inst3 unit isRetired.
	self assert: (engine slotFor: cm3) isNil.
	self assert: inst3c isRetired.
	self assert: inst3c unit isRetired.
	self assert: (engine slotFor: cm3c) isNil.
	engine reclaim.
	self assert: (engine registryStats at: #activeUnits) equals: beforeActive.
	self assert: (engine registryStats at: #liveCount) equals: beforeLive.
	self assert: (engine registryStats at: #retiredPendingUnits) equals: 0
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testCompileBitcodeRoundTrip [

	self skipUnlessPluginAvailable.
	engine enable.

	"Empty bitcode buffer must be rejected cleanly with LLVMOrcError."
	self
		assertOrcError: [ engine compileBitcode: #[  ] name: 'empty_bc' optLevel: 0 ]
		includesAny: #( 'bitcode' 'invalid' 'parse' ).

	"Corrupt / non-bitcode bytes must be rejected cleanly."
	self
		assertOrcError: [
			engine
				compileBitcode: #[ 16rDE 16rAD 16rBE 16rEF 1 2 3 4 ]
				name: 'bad_bc'
				optLevel: 0 ]
		includesAny: #( 'bitcode' 'invalid' 'parse' ).

	"Invalid optLevel on bitcode path must be rejected cleanly."
	self
		assertOrcError: [
			engine
				compileBitcode: #[ 16r42 16r43 16rC0 16rDE ]
				name: 'bad_opt_bc'
				optLevel: 99 ]
		includesAny: #( 'optlevel' 'range' ).

	"Non-byte source argument on bitcode path must be rejected cleanly."
	self
		assertOrcError: [ engine compileBitcode: 42 name: 'non_bytes_bc' optLevel: 0 ]
		includesAny: #( 'byte' 'argument' )
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testForceBailEveryPcParity [

	| cls obj sumCm diffCm expectedSum expectedDiff sumArt diffArt |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcForceBailFixture slots: #(  ).
	cls compile: 'sumTo: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s'.
	cls compile: 'absDiff: a and: b
	a < b ifTrue: [ ^ b - a ].
	^ a - b'.
	obj := cls new.
	sumCm := cls >> #sumTo:.
	diffCm := cls >> #absDiff:and:.

	expectedSum := obj sumTo: 50.
	expectedDiff := (obj absDiff: 12 and: 37) + (obj absDiff: 90 and: 15).
	self assert: expectedSum equals: 1275.
	self assert: expectedDiff equals: 100.

	"1. Per-PC bailout parity across EVERY reachable PC in both fixtures"
	sumArt := LLVMAOTSliceLowering lowerMethod: sumCm layout: engine vmLayout.
	sumArt reachablePCs do: [ :pc |
		| inst |
		inst := engine compileAndInstall: sumCm optLevel: 2 forceBailAtPC: pc.
		[ self assert: (obj sumTo: 50) equals: expectedSum ]
			ensure: [
				inst unit retire.
				engine reclaim ] ].

	diffArt := LLVMAOTSliceLowering lowerMethod: diffCm layout: engine vmLayout.
	diffArt reachablePCs do: [ :pc |
		| inst |
		inst := engine compileAndInstall: diffCm optLevel: 2 forceBailAtPC: pc.
		[
			self
				assert: (obj absDiff: 12 and: 37) + (obj absDiff: 90 and: 15)
				equals: expectedDiff ]
			ensure: [
				inst unit retire.
				engine reclaim ] ].

	"2. Global @llvmir_aot_force_bail parity if exported by the VM"
	(engine vmLayout hasSymbol: 'llvmir_aot_force_bail') ifTrue: [
		| inst |
		inst := engine compileAndInstall: sumCm optLevel: 2 forceBailSupport: true.
		installedUnits add: inst unit.
		[
			engine setOption: 'forceBailEveryPc' value: true.
			self assert: (obj sumTo: 50) equals: expectedSum ]
			ensure: [ engine setOption: 'forceBailEveryPc' value: false ] ]
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testGCScavengeFullGCAndBecome [

	| cls obj cm installed a b res |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcGCFixture slots: #(  ).
	cls compile: 'gcStep: box oldObj: oldObj newObj: newObj
	box == oldObj ifTrue: [
		Smalltalk garbageCollectMost.
		Smalltalk garbageCollect.
		oldObj becomeForward: newObj.
		^ 10 ].
	Smalltalk garbageCollectMost.
	^ 10'.
	cls compile: 'loopWithGC: n box: box oldObj: oldObj newObj: newObj
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (self gcStep: box oldObj: oldObj newObj: newObj).
		i := i + 1 ].
	^ box == newObj
		ifTrue: [ s ]
		ifFalse: [ -1 ]'.
	obj := cls new.
	cm := cls >> #loopWithGC:box:oldObj:newObj:.
	installed := self installMethod: cm.
	a := Array with: 1 with: 2.
	b := Array with: 3 with: 4.
	res := obj loopWithGC: 10 box: a oldObj: a newObj: b.
	self assert: res equals: 100.
	self assert: a == b.
	self assert: installed hits >= 1
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testInfoAndLayout [

	| info layout |
	self skipUnlessPluginAvailable.
	info := engine info.
	self assert: (info at: #abiVersion) >= 1.
	self assert: ((info at: #llvmVersion) includesSubstring: '23').
	self assert: (info at: #hostTriple) isNotEmpty.
	self assert: ((info at: #enabled) == true or: [ (info at: #enabled) == false ]).

	layout := engine vmLayout.
	self assert: layout abiVersion >= 1.
	self assert: layout ptrSize equals: 8.
	self assert: layout hasAot.
	self assert: layout layoutHash ~= 0.
	self assert: layout hasExactLayoutHash.
	self assert: layout aotBailoutSentinel equals: 7.
	self assert: layout aotMaxDepth >= 16.
	self assert: (layout hasSymbol: 'llvmir_rt_aot_events').
	self assert: (layout hasSymbol: 'llvmir_rt_aot_send_miss').
	self assert: (layout hasSymbol: 'llvmir_rt_return')
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testInstallRetireChurn [

	| cls obj beforeStats afterStats |
	self skipUnlessPluginAvailable.
	"500 compilations in full, as the cache of objects is off: 50 s on Linux x86_64"
	self timeLimit: 300 seconds.
	engine enable.
	engine reclaim.
	beforeStats := engine registryStats.

	cls := self newTempClassNamed: #LLVMOrcChurnFixture slots: #(  ).
	cls compile: 'compute: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s'.
	obj := cls new.

	1 to: 500 do: [ :iter |
		| cm installed expected |
		cm := cls >> #compute:.
		installed := engine compileAndInstall: cm.
		[
			expected := iter * (iter + 1) // 2.
			self assert: (obj compute: iter) equals: expected.
			self assert: installed hits >= 1 ]
			ensure: [
				installed isValid ifTrue: [ installed unit retire ] ].
		(iter \\ 25 = 0) ifTrue: [ engine reclaim ] ].
	engine reclaim.

	afterStats := engine registryStats.
	self assert: (afterStats at: #liveCount) equals: (beforeStats at: #liveCount).
	self assert: (afterStats at: #activeUnits) equals: (beforeStats at: #activeUnits).
	self assert: (afterStats at: #retiredPendingUnits) equals: 0
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testOSREntryIntoRunningLoop [

	| cls obj cm installedBox res |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcOSRFixture slots: #( 'targetMethod' 'installedSlot' ).
	cls compile: 'targetMethod: aMethod targetMethod := aMethod'.
	cls compile: 'installedSlot ^ installedSlot'.
	cls compile: 'installTargetNow
	installedSlot ifNil: [
		installedSlot := LLVMOrcEngine default compileAndInstall: targetMethod.
		[ (Delay forMilliseconds: 2) wait ] forkAt: Processor activePriority + 1 ].
	^ 0'.
	cls compile: 'osrSum: n
	<llvmJit: #never>
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		i = 2 ifTrue: [ self installTargetNow ].
		s := s + i.
		i := i + 1 ].
	^ s'.
	obj := cls new.
	cm := cls >> #osrSum:.
	obj targetMethod: cm.
	"Start executing osrSum: in Pass 1 BEFORE it is installed; iteration 2 installs it live!"
	res := obj osrSum: 5000000.
	installedBox := obj installedSlot.
	self assert: installedBox notNil.
	installedUnits add: installedBox unit.
	self assert: res equals: 5000000 * 5000001 // 2.
	self assert: (installedBox flags bitAnd: 1) equals: 1.
	self assert: installedBox hits >= 1
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testProcessPreemptionWithDelay [

	| cls obj cm installed preempted hiProc iters |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcPreemptFixture slots: #( 'stopFlag' ).
	cls compile: 'initialize super initialize. stopFlag := false'.
	cls compile: 'stopNow stopFlag := true'.
	cls compile: 'isStopped ^ stopFlag'.
	cls compile: 'spinUntilStopped: maxIters
	| i |
	i := 0.
	[ i < maxIters and: [ stopFlag == false ] ] whileTrue: [
		i := i + 1 ].
	^ i'.
	obj := cls new.
	cm := cls >> #spinUntilStopped:.
	installed := self installMethod: cm.

	preempted := false.
	hiProc := [
	          (Delay forMilliseconds: 10) wait.
	          preempted := true.
	          obj stopNow ] forkAt: Processor activePriority + 1.

	[
		iters := obj spinUntilStopped: 500000000.
		self assert: preempted.
		self assert: obj isStopped.
		self assert: iters < 500000000.
		self assert: installed hits >= 1 ]
		ensure: [
			hiProc ifNotNil: [
				hiProc isTerminated ifFalse: [ hiProc terminate ] ] ]
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testRetireWhileActive [

	| cls obj cm installed rawSlot unitHandle res reclaimed statsBefore statsAfter |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcActiveRetireFixture slots: #( 'orcEngine' 'unitHandle' ).
	cls compile: 'orcEngine: anEngine unitHandle: anInteger
	orcEngine := anEngine.
	unitHandle := anInteger'.
	"Send the named primitive #primitiveRetireUnit: directly so llvmir_rt_aot_send_miss
	 executes it synchronously on the C stack while runAndRetire: has active == 1!
	 Reclamation must defer until the ORC wrapper unwinds, then reclaim >= 1."
	cls compile: 'runAndRetire: n
	<llvmJit: #never>
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		i = 3 ifTrue: [ s := s + (orcEngine primitiveRetireUnit: unitHandle) ].
		s := s + i.
		i := i + 1 ].
	^ s'.
	obj := cls new.
	cm := cls >> #runAndRetire:.
	installed := self installMethod: cm.
	rawSlot := engine slotFor: cm.
	self assert: rawSlot notNil.
	unitHandle := installed unit handle.
	obj orcEngine: engine unitHandle: unitHandle.

	res := obj runAndRetire: 10.
	"1..10 sum = 55, plus 1 slot retired returned by primitiveRetireUnit: = 56"
	self assert: res equals: 56.

	"Because active == 1 during the primitive call, reclamation was deferred until return."
	self assert: (engine registryStats at: #retiredPendingUnits) >= 1.
	self assert: ((engine slotStats: rawSlot) at: #state) equals: 3.
	reclaimed := engine reclaim.
	self assert: reclaimed >= 1.
	self assert: (engine registryStats at: #retiredPendingUnits) equals: 0.

	"Keep Smalltalk engine bookkeeping clean even though retirement happened via raw primitive."
	[ engine retireCodeUnit: installed unit ] on: LLVMOrcError do: [ :ignore | ].
	self assert: installed unit isRetired.
	self assert: installed isRetired.
	self deny: (engine activeUnits includes: installed unit).
	self deny: (engine installedMethods includes: installed).

	"After reclaim, the retired slot is recycled back to EMPTY (state 0)."
	statsBefore := engine slotStats: rawSlot.
	self assert: (statsBefore at: #state) equals: 0.
	self assert: (engine slotFor: cm) isNil.

	"Next call must run in interpreter (not hitting the retired slot)."
	obj orcEngine: nil unitHandle: nil.
	self assert: (obj runAndRetire: 2) equals: 3.
	statsAfter := engine slotStats: rawSlot.
	self assert: (statsAfter at: #hits) equals: (statsBefore at: #hits)
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testRobustnessBadIRAndStaleHandles [

	| cls cm badSyntaxIR badVerifyIR forbiddenDeclIR forbiddenCtorIR forbiddenIntrinsicIR moduleAsmIR ifuncIR tlsIR badI7IR wideVecIR wrongSigIR badCcIR badPrologueIR badCallSiteIR badIndirectIR emptyMetaIR wrongMetaIR unit unitHandle sessionBits badGenUnitHandle oobUnitHandle oobSlotHandle wrongKindHandle |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcRobustFixture slots: #(  ).
	cls compile: 'simpleAdd: x ^ x + 1'.
	cm := cls >> #simpleAdd:.

	"1. Bad IR syntax"
	badSyntaxIR := 'this is not valid llvm ir {{{{'.
	self
		assertOrcError: [ engine compileIR: badSyntaxIR name: 'bad_syntax' optLevel: 0 ]
		includesAny: #( 'expected' 'error' 'parse' 'syntax' ).

	"2. Real LLVM verifier failure (valid syntax that passes parser but fails LLVMVerifyModule)"
	badVerifyIR := 'define i64 @bad_verify(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  %x = phi i64 [ 0, %entry ]
  ret i64 %x
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_verify", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: badVerifyIR name: 'bad_verify' optLevel: 0 ]
		includesAny: #( 'verification' 'verifier' 'entry' 'predecessor' 'dominance' ).

	"3. Forbidden extern declaration"
	forbiddenDeclIR := 'declare i32 @system(ptr)
define i64 @bad_extern(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  %r = call i32 @system(ptr null)
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_extern", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: forbiddenDeclIR name: 'bad_extern' optLevel: 0 ]
		includesAny: #( 'forbidden external symbol' 'system' ).

	"4. Forbidden llvm.global_ctors"
	forbiddenCtorIR := '@llvm.global_ctors = appending global [1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @ctor_fn, ptr null }]
define void @ctor_fn() {
entry:
  ret void
}
define i64 @bad_ctor(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_ctor", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: forbiddenCtorIR name: 'bad_ctor' optLevel: 0 ]
		includesAny: #( 'forbidden global' 'global_ctors' ).

	"5. Forbidden intrinsic (@llvm.trap)"
	forbiddenIntrinsicIR := 'declare void @llvm.trap()
define i64 @bad_intrinsic(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  call void @llvm.trap()
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_intrinsic", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: forbiddenIntrinsicIR name: 'bad_intrinsic' optLevel: 0 ]
		includesAny: #( 'forbidden intrinsic' 'llvm.trap' ).

	"6. Module inline asm"
	moduleAsmIR := 'module asm "nop"
define i64 @bad_asm(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_asm", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: moduleAsmIR name: 'bad_asm' optLevel: 0 ]
		includesAny: #( 'inline assembly' 'inline asm' ).

	"7. GlobalIFunc"
	ifuncIR := 'define ptr @ifunc_resolver() {
entry:
  ret ptr null
}
@bad_ifunc = ifunc i64 (), ptr @ifunc_resolver
define i64 @bad_ifunc_entry(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_ifunc_entry", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: ifuncIR name: 'bad_ifunc' optLevel: 0 ]
		includesAny: #( 'ifunc' ).

	"8. Thread-local global"
	tlsIR := '@bad_tls = thread_local global i64 0
define i64 @bad_tls_entry(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_tls_entry", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: tlsIR name: 'bad_tls' optLevel: 0 ]
		includesAny: #( 'thread-local' 'thread_local' 'tls' ).

	"9. Unsupported i7 integer type"
	badI7IR := 'define i64 @bad_i7(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  %x = trunc i64 %method to i7
  %y = zext i7 %x to i64
  ret i64 %y
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_i7", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: badI7IR name: 'bad_i7' optLevel: 0 ]
		includesAny: #( 'unsupported integer' 'i7' 'bit width' ).

	"10. Wide vector <16 x i64> (> 512 bits)"
	wideVecIR := 'define i64 @bad_vec(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  %v = insertelement <16 x i64> zeroinitializer, i64 %method, i32 0
  %x = extractelement <16 x i64> %v, i32 0
  ret i64 %x
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_vec", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: wideVecIR name: 'bad_vec' optLevel: 0 ]
		includesAny: #( 'vector' '512' ).

	"11. Wrong entry signature"
	wrongSigIR := 'define i32 @bad_sig(i64 %x) nounwind {
entry:
  ret i32 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_sig", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: wrongSigIR name: 'bad_sig' optLevel: 0 ]
		includesAny: #( 'signature' 'bad_sig' ).

	"12. Non-C calling convention"
	badCcIR := 'define fastcc i64 @bad_cc(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_cc", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: badCcIR name: 'bad_cc' optLevel: 0 ]
		includesAny: #( 'calling convention' 'callingconv' 'fastcc' 'ccc' ).

	"13. Prologue data"
	badPrologueIR := 'define i64 @bad_prologue(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind prologue ptr null {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_prologue", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: badPrologueIR name: 'bad_prologue' optLevel: 0 ]
		includesAny: #( 'prologue' 'prefix' ).

	"13b. Call-site function type mismatch on allowed helper under opaque pointers"
	badCallSiteIR := 'declare i32 @llvmir_rt_aot_events(ptr, ptr, ptr, ptr, i64, i32)
define i64 @bad_callsite(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  %r = call i32 (ptr, ptr, ptr, ptr, i64) @llvmir_rt_aot_events(ptr %vm, ptr %sp, ptr %fp, ptr null, i64 %method)
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_callsite", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: badCallSiteIR name: 'bad_callsite' optLevel: 0 ]
		includesAny: #( 'mismatched function type' 'call site' 'llvmir_rt_aot_events' ).

	"13c. Indirect call with arbitrary non-AOT signature"
	badIndirectIR := 'define i64 @bad_indirect(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  %r = call i32 %fp(i32 1)
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"bad_indirect", !"0x8000000000000001", !"0x0000000000000001", i32 4}
'.
	self
		assertOrcError: [ engine compileIR: badIndirectIR name: 'bad_indirect' optLevel: 0 ]
		includesAny: #( 'indirect call' 'unsupported signature' ).

	"14. Empty metadata key"
	emptyMetaIR := 'define i64 @empty_meta(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{}
'.
	self
		assertOrcError: [ engine compileIR: emptyMetaIR name: 'empty_meta' optLevel: 0 ]
		includesAny: #( 'empty' 'llvmir.aot' 'metadata' ).

	"15. Mismatched key metadata on registration"
	wrongMetaIR := 'define i64 @wrong_meta(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind {
entry:
  ret i64 7
}
!llvmir.aot.entries = !{!0}
!0 = !{!"wrong_meta", !"0x8000000000000001", !"0xdeadbeefcafebabe", i32 999}
'.
	unit := engine compileIR: wrongMetaIR name: 'wrong_meta' optLevel: 0.
	installedUnits add: unit.
	unitHandle := unit handle.
	self
		assertOrcError: [ unit registerEntry: 0 method: cm flags: 4 ]
		includesAny: #( 'mismatch' 'wrong_meta' ).

	"16. Real generation mismatch, out-of-range index, wrong kind, and stale handles using current session bits"
	sessionBits := unitHandle bitAnd: (16r3FFF bitShift: 44).
	badGenUnitHandle := unitHandle bitXor: (1 bitShift: 28).
	oobUnitHandle := sessionBits bitOr: ((1 bitShift: 28) bitOr: ((65000 bitShift: 4) bitOr: 1)).
	oobSlotHandle := sessionBits bitOr: ((1 bitShift: 28) bitOr: ((65000 bitShift: 4) bitOr: 2)).
	wrongKindHandle := (unitHandle bitAnd: (16rF bitInvert)) bitOr: 2.

	self
		assertOrcError: [ engine retireUnit: badGenUnitHandle ]
		includesAny: #( 'invalid' 'retired' 'generation' 'stale' ).
	self
		assertOrcError: [ engine retireUnit: oobUnitHandle ]
		includesAny: #( 'invalid' 'retired' 'out of range' 'index' ).
	self
		assertOrcError: [ engine retireSlot: oobSlotHandle ]
		includesAny: #( 'invalid' 'retired' 'out of range' 'index' ).
	self
		assertOrcError: [ engine retireUnit: wrongKindHandle ]
		includesAny: #( 'kind mismatch' 'kind' ).

	"17. Double-retire unit, negative handle, and wrong-session handle"
	unit retire.
	self
		assertOrcError: [ engine retireUnit: unitHandle ]
		includesAny: #( 'already retired' 'retired' 'invalid' ).
	self
		assertOrcError: [ engine retireSlot: -1 ]
		includesAny: #( 'negative' 'invalid' ).
	self
		assertOrcError: [ engine retireSlot: 999999 ]
		includesAny: #( 'session mismatch' 'stale' ).
	self
		assertOrcError: [ engine retireUnit: 999999 ]
		includesAny: #( 'session mismatch' 'stale' )
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testSingleMethodRetireFreesUnitAndDuplicateInstall [

	| cls obj beforeStats beforeActive beforeLive inst1 pendingBefore reclaimed afterStats dup1 dup2 inst2 |
	self skipUnlessPluginAvailable.
	engine enable.
	engine reclaim.
	beforeStats := engine registryStats.
	beforeActive := beforeStats at: #activeUnits.
	beforeLive := beforeStats at: #liveCount.

	cls := self newTempClassNamed: #LLVMOrcSingleRetireFixture slots: #(  ).
	cls compile: 'addOne: x ^ x + 1'.
	cls compile: 'addTwo: x ^ x + 2'.
	obj := cls new.

	"1. Single-method LLVMOrcInstalledMethod>>#retire must also retire and free its owning unit"
	inst1 := engine compileAndInstall: (cls >> #addOne:).
	installedUnits add: inst1 unit.
	self assert: (obj addOne: 9) equals: 10.
	self assert: inst1 hits >= 1.
	self assert: (engine registryStats at: #activeUnits) equals: beforeActive + 1.
	self assert: (engine registryStats at: #liveCount) equals: beforeLive + 1.

	self assert: inst1 retire.
	self assert: inst1 isRetired.
	self assert: inst1 unit isRetired.
	self deny: (engine activeUnits includes: inst1 unit).
	self deny: (engine installedMethods includes: inst1).
	pendingBefore := engine registryStats at: #retiredPendingUnits.
	reclaimed := engine reclaim.
	self assert: reclaimed >= pendingBefore.
	afterStats := engine registryStats.
	self assert: (afterStats at: #activeUnits) equals: beforeActive.
	self assert: (afterStats at: #liveCount) equals: beforeLive.
	self assert: (afterStats at: #retiredPendingUnits) equals: 0.

	"2. Duplicate compileAndInstall: on the same method cleanly replaces without leaking units"
	dup1 := engine compileAndInstall: (cls >> #addOne:).
	installedUnits add: dup1 unit.
	dup2 := engine compileAndInstall: (cls >> #addOne:).
	installedUnits add: dup2 unit.
	self assert: dup1 isRetired.
	self assert: dup1 unit isRetired.
	self assert: dup2 isValid.
	self assert: dup2 unit isValid.
	self assert: (obj addOne: 10) equals: 11.
	self assert: dup2 hits >= 1.
	engine reclaim.
	self assert: (engine registryStats at: #activeUnits) equals: beforeActive + 1.
	self assert: (engine registryStats at: #liveCount) equals: beforeLive + 1.

	"3. retireAll cleans up all tracked units and slots"
	inst2 := engine compileAndInstall: (cls >> #addTwo:).
	installedUnits add: inst2 unit.
	self assert: (obj addTwo: 10) equals: 12.
	self assert: (engine registryStats at: #activeUnits) equals: beforeActive + 2.

	engine retireAll.
	self assert: dup2 isRetired.
	self assert: dup2 unit isRetired.
	self assert: inst2 isRetired.
	self assert: inst2 unit isRetired.
	self assert: engine activeUnits isEmpty.
	self assert: engine installedMethods isEmpty.
	engine reclaim.
	afterStats := engine registryStats.
	self assert: (afterStats at: #activeUnits) equals: beforeActive.
	self assert: (afterStats at: #liveCount) equals: beforeLive.
	self assert: (afterStats at: #retiredPendingUnits) equals: 0
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testSendStayAndFrameMarriage [

	| cls obj instHelper instCaller instMarry |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcSendFixture slots: #(  ).
	cls compile: 'doubleIt: x ^ x + x'.
	cls compile: 'sumDoubled: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (self doubleIt: i).
		i := i + 1 ].
	^ s'.
	cls compile: 'marryCaller ^ thisContext sender method selector'.
	cls compile: 'callAndMarry: n
	| s i sel |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		sel := self marryCaller.
		s := s + i.
		i := i + 1 ].
	^ sel == #callAndMarry:
		ifTrue: [ s ]
		ifFalse: [ -1 ]'.
	obj := cls new.

	"Part A: ORC caller -> ORC helper (stay path)"
	instHelper := self installMethod: (cls >> #doubleIt:).
	instCaller := self installMethod: (cls >> #sumDoubled:).
	self assert: (obj sumDoubled: 200) equals: 200 * 201.
	self assert: instCaller hits >= 1.
	self assert: instHelper hits >= 1.

	"Part B: ORC caller -> interpreted helper marrying caller frame"
	instMarry := self installMethod: (cls >> #callAndMarry:).
	self assert: (obj callAndMarry: 20) equals: 210.
	self assert: instMarry hits >= 1
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testSmallIntegerOverflowBail [

	| cls obj cm installed start expected actual |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcOverflowFixture slots: #(  ).
	cls compile: 'addLoopFrom: start count: n
	| s i |
	s := start.
	i := 0.
	[ i < n ] whileTrue: [
		s := s + 1.
		i := i + 1 ].
	^ s'.
	obj := cls new.
	cm := cls >> #addLoopFrom:count:.
	start := SmallInteger maxVal - 3.
	expected := start + 10.
	self assert: expected isLarge.

	installed := self installMethod: cm.
	actual := obj addLoopFrom: start count: 10.
	self assert: actual equals: expected.
	self assert: actual isLarge.
	self assert: installed hits >= 1
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testBatchInstallAutoCompileAndStatusReport [

	| cls obj batchRes imA imB imAuto1 imAuto2 cm1 cm2 top report |
	self skipUnlessPluginAvailable.
	engine enable.
	engine disableAutoCompilePragmas.
	self deny: engine autoCompilePragmas.

	cls := self newTempClassNamed: #LLVMOrcBatchAutoFixture slots: #(  ).
	cls compile: 'pureA: x ^ x + 1'.
	cls compile: 'pureB: x ^ x * 2'.
	obj := cls new.

	"1. Mixed batch compileAndInstallMethods: (eligible + primitive)"
	batchRes := engine compileAndInstallMethods: {
			            (cls >> #pureA:).
			            (cls >> #pureB:).
			            (SmallInteger >> #+) }.
	(batchRes at: #installed) do: [ :im | installedUnits add: im unit ].
	self assert: (batchRes at: #installed) size equals: 2.
	self assert: (batchRes at: #skipped) size equals: 1.
	self assert: (batchRes at: #skipped) first key identicalTo: (SmallInteger >> #+).
	imA := (batchRes at: #installed) detect: [ :im | im selector == #pureA: ].
	imB := (batchRes at: #installed) detect: [ :im | im selector == #pureB: ].

	10 timesRepeat: [ self assert: (obj pureA: 9) equals: 10 ].
	5 timesRepeat: [ self assert: (obj pureB: 6) equals: 12 ].
	self assert: imA hits >= 10.
	self assert: imB hits >= 5.

	"2. Opt-in enableAutoCompilePragmas: add -> modify -> disable"
	[
		engine enableAutoCompilePragmas.
		self assert: engine autoCompilePragmas.

		cls compile: 'autoHot: x
	<llvmAot>
	^ x + 100'.
		cm1 := cls >> #autoHot:.
		self assert: (engine slotFor: cm1) notNil.
		imAuto1 := engine installedMethods detect: [ :im | im method == cm1 ].
		installedUnits add: imAuto1 unit.
		2 timesRepeat: [ self assert: (obj autoHot: 5) equals: 105 ].
		self assert: imAuto1 hits >= 2.

		"Modify <llvmAot> method (distinct bytecode) -> old slot retired, new slot installed"
		cls compile: 'autoHot: x
	<llvmAot>
	^ (x * 2) + 200'.
		cm2 := cls >> #autoHot:.
		self assert: imAuto1 isRetired.
		self assert: imAuto1 unit isRetired.
		self assert: (engine slotFor: cm1) isNil.
		self assert: (engine slotFor: cm2) notNil.
		imAuto2 := engine installedMethods detect: [ :im | im method == cm2 ].
		installedUnits add: imAuto2 unit.
		self assert: imAuto2 isValid.
		self assert: (obj autoHot: 5) equals: 210.
		self assert: imAuto2 hits >= 1.

		engine disableAutoCompilePragmas.
		self deny: engine autoCompilePragmas.
		cls compile: 'coldAfterDisable: x
	<llvmAot>
	^ x + 300'.
		self assert: (engine slotFor: (cls >> #coldAfterDisable:)) isNil.
		self assert: (obj coldAfterDisable: 5) equals: 305 ]
		ensure: [ engine disableAutoCompilePragmas ].
	self deny: engine autoCompilePragmas.

	"3. statusReport & topInstalledMethods:"
	top := engine topInstalledMethods: 3.
	self assert: (top isCollection and: [ top size between: 1 and: 3 ]).
	1 to: top size - 1 do: [ :i |
		self assert: (top at: i) hits >= (top at: i + 1) hits ].
	self assert: (engine topInstalledMethods: 0) isEmpty.

	report := engine statusReport.
	self assert: report isString.
	self assert: (report includesSubstring: 'LLVMOrcEngine: available').
	self assert: (report includesSubstring: 'enabled: true').
	self assert: (report includesSubstring: 'autoCompilePragmas: false').
	self assert: (report includesSubstring: 'topInstalledMethods:').
	self assert: (report includesSubstring: 'hits=')
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testIvarStoresClosuresNewArrayRemoteTempsAndSuper [

	| superCls subCls obj slots ivarCm readCm youngCm dynCm emptyDynCm empty5Cm fcCm fc0Cm remCm ctxCm subSuperCm instList fiveDec remDec |
	self skipUnlessPluginAvailable.
	engine enable.

	superCls := self newTempClassNamed: #LLVMOrcSuperBaseFixture slots: #( 'baseSlot' ).
	superCls compile: 'computeBase: x ^ x + 100'.

	slots := (0 to: 17) collect: [ :i | 's' , i asString ] as: Array.
	subCls := self newTempSubclassOf: superCls named: #LLVMOrcIvarClosureSuperFixture slots: slots.

	ivarCm := subCls compile: 'storeIvars: a and: b
	s0 := a.
	s16 := b.
	^ (s1 := s17 := a + b) + s0 + s16 + s1 + s17'.
	readCm := subCls compile: 'readIvarPair ^ { s0. s16 }'.
	youngCm := subCls compile: 'storeYoungArray: x
	s0 := { x. x + 1 }.
	s16 := { x + 2. x + 3 }.
	^ s0'.
	dynCm := subCls compile: 'dynArray: a with: b with: c ^ { a. b + 1. c }'.
	emptyDynCm := subCls compile: 'emptyDynArray ^ {}'.
	empty5Cm := subCls compile: 'emptyNewArrayFive: x
	| t1 t2 t3 t4 t5 blk |
	t1 := x.
	t2 := x + 1.
	t3 := x + 2.
	t4 := x + 3.
	t5 := x + 4.
	blk := [
		t1 := t1 + 1.
		t2 := t2 + 1.
		t3 := t3 + 1.
		t4 := t4 + 1.
		t5 := t5 + 1 ].
	blk value.
	^ t1 + t2 + t3 + t4 + t5'.
	fcCm := subCls compile: 'closureCaptured: x arg: y
	| outer |
	outer := x * 3.
	s0 := 100.
	^ [ :z | outer + z + s0 ] value: y'.
	fc0Cm := subCls compile: 'closureZeroArg: x
	| outer |
	outer := x + 5.
	^ [ outer + s0 ] value'.
	remCm := subCls compile: 'remoteMutate: n
	| acc inc |
	acc := 10.
	inc := [ :d | acc := acc + d ].
	inc value: 5.
	acc := acc + 1.
	^ (acc := acc + n)'.
	ctxCm := subCls compile: 'ctxSelector: n
	| c |
	c := thisContext.
	^ c selector == #ctxSelector:
		ifTrue: [ n * 2 ]
		ifFalse: [ -1 ]'.
	subSuperCm := subCls compile: 'computeBase: x ^ (super computeBase: x) + 1'.

	"Verify bytecodes cover 231 (empty 5), 249, 251, 252, 253, 82, 235"
	fiveDec := LLVMSistaDecoder decodeMethod: (subCls >> empty5Cm).
	self assert: (fiveDec instructions anySatisfy: [ :ins |
			 ins opcode = 231 and: [ ins pushNewArrayPopValues not and: [ ins pushNewArrayCount = 5 ] ] ]).
	remDec := LLVMSistaDecoder decodeMethod: (subCls >> remCm).
	self assert: (remDec instructions anySatisfy: [ :ins | ins opcode = 251 ]).
	self assert: (remDec instructions anySatisfy: [ :ins | ins opcode = 252 ]).
	self assert: (remDec instructions anySatisfy: [ :ins | ins opcode = 253 ]).

	instList := {
		            ivarCm.
		            readCm.
		            youngCm.
		            dynCm.
		            emptyDynCm.
		            empty5Cm.
		            fcCm.
		            fc0Cm.
		            remCm.
		            ctxCm.
		            subSuperCm } collect: [ :sel | self installMethod: (subCls >> sel) ].

	obj := subCls new.
	self verifyIvarGCAndNewArrayOn: obj.
	self assert: (instList at: 6) hits >= 1.
	self
		verifyClosuresRemoteContextAndSuperOn: obj
		superCls: superCls
		instList: instList
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testLayerACollectionsAndPoint [

	| cls obj arr oldArr youngElem ba bs f32 f64 wa immArr immStr pt fpt mpt lastPt oldBox youngPt |
	self skipUnlessPluginAvailable.
	engine enable.

	cls := self newTempClassNamed: #LLVMOrcLayerAFixture slots: #(  ).
	#(
		'colSize: c ^ c size'
		'colAt: c index: i ^ c at: i'
		'colAt: c index: i put: v ^ c at: i put: v'
		'makePt: x y: y ^ x @ y'
		'ptX: p ^ p x'
		'ptY: p ^ p y'
	) do: [ :src | self installMethod: (cls >> (cls compile: src)) ].
	obj := cls new.

	"1. Array (+ old-space write barrier)"
	arr := Array with: 10 with: #ok with: 'hi'.
	self assert: (obj colSize: arr) equals: 3.
	self assert: (obj colAt: arr index: 2) equals: #ok.
	self assert: (obj colAt: arr index: 3 put: #new) equals: #new.
	self assert: (arr at: 3) equals: #new.

	oldArr := Array with: nil.
	Smalltalk garbageCollect.
	youngElem := Array with: 77.
	obj colAt: oldArr index: 1 put: youngElem.
	Smalltalk garbageCollectMost.
	self assert: (oldArr at: 1) identicalTo: youngElem.
	self assert: (oldArr at: 1) first equals: 77.

	"2. ByteArray"
	ba := ByteArray with: 0 with: 42 with: 255.
	self assert: (obj colSize: ba) equals: 3.
	self assert: (obj colAt: ba index: 2) equals: 42.
	self assert: (obj colAt: ba index: 3 put: 200) equals: 200.
	self assert: (ba at: 3) equals: 200.
	self should: [ obj colAt: ba index: 1 put: 256 ] raise: Error.

	"3. ByteString"
	bs := String withAll: 'abc'.
	self assert: (obj colSize: bs) equals: 3.
	self assert: (obj colAt: bs index: 2) equals: $b.
	self assert: (obj colAt: bs index: 2 put: $Z) equals: $Z.
	self assert: bs equals: 'aZc'.

	"4. Float32Array"
	f32 := Float32Array withAll: #( 1.5 -2.25 0.0 ).
	self assert: (obj colSize: f32) equals: 3.
	self assert: (obj colAt: f32 index: 1) equals: 1.5.
	self assert: (obj colAt: f32 index: 2) equals: -2.25.
	obj colAt: f32 index: 3 put: 3.5.
	self assert: (obj colAt: f32 index: 3) equals: 3.5.
	obj colAt: f32 index: 3 put: 4.
	self assert: (obj colAt: f32 index: 3) equals: 4.0.

	"5. Float64Array"
	f64 := Float64Array withAll: #( 1.25 -0.0 1.0e20 ).
	self assert: (obj colSize: f64) equals: 3.
	self assert: (obj colAt: f64 index: 1) equals: 1.25.
	self assert: (obj colAt: f64 index: 3) equals: 1.0e20.
	obj colAt: f64 index: 2 put: 7.5.
	self assert: (obj colAt: f64 index: 2) equals: 7.5.

	"6. WordArray (including unsigned 32-bit boundary and lazy WordArray class-index adoption)"
	wa := WordArray withAll: #( 1 16r7FFFFFFF 16rFFFFFFFF ).
	self assert: (obj colSize: wa) equals: 3.
	self assert: (obj colAt: wa index: 2) equals: 16r7FFFFFFF.
	self assert: (obj colAt: wa index: 3) equals: 16rFFFFFFFF.
	obj colAt: wa index: 1 put: 16rDEADBEEF.
	self assert: (obj colAt: wa index: 1) equals: 16rDEADBEEF.

	"7. Out-of-bounds fallbacks"
	self should: [ obj colAt: arr index: 0 ] raise: SubscriptOutOfBounds.
	self should: [ obj colAt: arr index: 99 ] raise: SubscriptOutOfBounds.
	self should: [ obj colAt: ba index: 99 put: 1 ] raise: SubscriptOutOfBounds.
	self should: [ obj colAt: bs index: 0 ] raise: SubscriptOutOfBounds.
	self should: [ obj colAt: f32 index: 99 put: 1.0 ] raise: SubscriptOutOfBounds.
	self should: [ obj colAt: f64 index: 99 ] raise: SubscriptOutOfBounds.
	self should: [ obj colAt: wa index: 0 put: 1 ] raise: SubscriptOutOfBounds.

	"8. Immutable Array and ByteString fallbacks"
	immArr := (Array with: 1 with: 2 with: 3) beReadOnlyObject; yourself.
	immStr := (String withAll: 'abc') beReadOnlyObject; yourself.
	self should: [ obj colAt: immArr index: 1 put: 9 ] raise: ModificationForbidden.
	self should: [ obj colAt: immStr index: 1 put: $z ] raise: ModificationForbidden.
	self should: [ obj colAt: #( 1 2 3 ) index: 1 put: 9 ] raise: ModificationForbidden.
	self should: [ obj colAt: 'abc' index: 1 put: $z ] raise: ModificationForbidden.

	"9. Point (@, x, y, FloatPoint, integer, mixed, Eden loop, old-space GC write barrier)"
	pt := obj makePt: 10 y: 20.
	self assert: (obj ptX: pt) equals: 10.
	self assert: (obj ptY: pt) equals: 20.

	fpt := obj makePt: 1.5 y: -2.5.
	self assert: (obj ptX: fpt) equals: 1.5.
	self assert: (obj ptY: fpt) equals: -2.5.

	mpt := obj makePt: 3 y: 4.5.
	self assert: (obj ptX: mpt) equals: 3.
	self assert: (obj ptY: mpt) equals: 4.5.

	1 to: 2000 do: [ :i | lastPt := obj makePt: i y: i + 1 ].
	self assert: (obj ptX: lastPt) equals: 2000.
	self assert: (obj ptY: lastPt) equals: 2001.

	oldBox := Array with: nil.
	Smalltalk garbageCollect.
	youngPt := obj makePt: 111 y: 222.5.
	obj colAt: oldBox index: 1 put: youngPt.
	Smalltalk garbageCollectMost.
	self assert: (obj ptX: (oldBox at: 1)) equals: 111.
	self assert: (obj ptY: (oldBox at: 1)) equals: 222.5
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testLayerBAll11KnownSendKinds [

	| cls patchCls obj insts |
	self skipUnlessPluginAvailable.
	engine enable.

	cls := self newTempClassNamed: #LLVMOrcLayerBFixture slots: #(  ).
	patchCls := self newTempClassNamed: #LLVMOrcPatchMinFixture slots: #(  ).
	patchCls compile: 'min: other ^ 777'.

	insts := #(
		'ksByteAt: c idx: i | r1 r2 | r1 := c byteAt: i. r2 := r1. ^ r2'
		'ksBasicAt: c idx: i | t | t := c basicAt: i. ^ t'
		'ksBasicAt: c idx: i put: v ^ c basicAt: i put: v'
		'ksByteAt: c idx: i put: v | t | t := c byteAt: i put: v. ^ t'
		'ksBitXor: a with: b ^ (a bitXor: b) + 0'
		'ksMin: a with: b | u v | u := a. v := b. ^ u min: v'
		'ksMax: a with: b ^ 0 + (a max: b)'
		'ksBetween: x lo: lo hi: hi | r1 r2 | r1 := x between: lo and: hi. r2 := r1. ^ r2'
		'ksSqrt: x ^ x sqrt'
		'ksSquared: x | r | r := x squared. ^ r'
		'ksAsFloat: x | r1 r2 | r1 := x asFloat. r2 := r1. ^ r2'
	) collect: [ :src | self installMethod: (cls >> (cls compile: src)) ].
	insts do: [ :im |
		self assert: im isValid.
		self assert: (im artifact irString includesSubstring: '@llvmir_aot_verify_ksel') ].
	obj := cls new.
	self verifyLayerBCollectionsOn: obj.
	self verifyLayerBMathOn: obj.
	self verifyLayerBMinPatchOn: obj patchCls: patchCls.
	insts do: [ :im | self assert: im hits >= 1 ]
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyM4SumF32On: obj inst: sumInst [

	| sumIr |
	self assert: sumInst flags equals: 15.
	sumIr := sumInst artifact irString.
	self assert: (sumIr includesSubstring: 'v1_pc_0_entry').
	self assert: (sumIr includesSubstring: '"llvm.loop.unroll.count", i32 4').
	self
		assert: (obj sumF32: (Float32Array withAll: #( 1.5 2.0 3.5 4.0 )) count: 4)
		equals: 11.0.
	self
		assert: (obj sumF32: (Array with: 1.5 with: 2.0 with: 3.5 with: 4.0) count: 4)
		equals: 11.0.
	self assert: (obj sumF32: #( 1 2 3 ) count: 3) equals: 6.0.
	self assert: sumInst hits >= 3
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyM5ScaleF32On: obj inst: scaleInst [

	| scaleIr arrOut buf smallOut |
	self assert: scaleInst flags equals: 15.
	scaleIr := scaleInst artifact irString.
	self assert: (scaleIr includesSubstring: '!llvm.loop').
	self assert: (scaleIr includesSubstring: '"llvm.loop.vectorize.enable"}').

	#( 0 1 4 17 300 ) do: [ :n |
		| xs out exp |
		xs := Float32Array new: n.
		out := Float32Array new: n.
		exp := Float32Array new: n.
		1 to: n do: [ :i |
			| v |
			v := (i - 10) asFloat * 0.25.
			xs at: i put: v.
			exp at: i put: (xs at: i) * 2.5 ].
		obj scaleF32: xs by: 2.5 into: out.
		1 to: n do: [ :i |
			self assert: ((out at: i) - (exp at: i)) abs < 1.0e-5.
			self assert: (out basicAt: i) equals: (exp basicAt: i) ] ].

	"Float32Array preheader/entry fallbacks: non-matching class, Smi scalar, aliased array, mismatched bounds"
	arrOut := Array new: 3.
	obj scaleF32: #( 1.0 2.0 3.0 ) by: 2.5 into: arrOut.
	self assert: arrOut equals: #( 2.5 5.0 7.5 ).

	buf := Float32Array withAll: #( 1.0 2.0 3.0 4.0 5.0 ).
	obj scaleF32: buf by: 2 into: buf.
	self assert: buf equals: (Float32Array withAll: #( 2.0 4.0 6.0 8.0 10.0 )).

	buf := Float32Array withAll: #( 1.0 2.0 3.0 4.0 5.0 ).
	obj scaleF32: buf by: 2.0 into: buf.
	self assert: buf equals: (Float32Array withAll: #( 2.0 4.0 6.0 8.0 10.0 )).

	smallOut := Float32Array new: 3.
	self should: [ obj scaleF32: buf by: 2.0 into: smallOut ] raise: SubscriptOutOfBounds.
	self assert: scaleInst hits >= 5
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyM5SumBytesOn: obj inst: bytesInst [

	| bytesIr |
	self assert: bytesInst flags equals: 15.
	bytesIr := bytesInst artifact irString.
	self assert: (bytesIr includesSubstring: '!llvm.loop').
	self assert: (bytesIr includesSubstring: '"llvm.loop.vectorize.enable"}').

	#( 0 1 3 16 17 256 300 ) do: [ :n |
		| ba refSum |
		ba := ByteArray new: n.
		refSum := 0.
		1 to: n do: [ :i |
			| byte |
			byte := (i * 37) bitAnd: 255.
			ba at: i put: byte.
			refSum := refSum + byte ].
		self assert: (obj sumBytes: ba) equals: refSum ].

	self assert: (obj sumBytes: #( 10 20 30 )) equals: 60.
	"Verify bit 3 (8) keeps this M5 kernel pinned in ORC beyond Pass 2 JIT tier-up threshold (32 calls)."
	1 to: 40 do: [ :ignored |
		self assert: (obj sumBytes: #[ 1 2 3 4 ]) equals: 10 ].
	self assert: bytesInst hits >= 48
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testM4SpecializationUnrollAndM5VectorizationLive [

	| cls obj sumInst scaleInst bytesInst |
	self skipUnlessPluginAvailable.
	engine enable.

	cls := self newTempClassNamed: #LLVMOrcM4M5Fixture slots: #(  ).
	cls compile: 'sumF32: xs count: n
	<llvmAot>
	<llvmAotType: #xs as: #Float32Array>
	<llvmAotType: #n as: #SmallInteger>
	<llvmAotUnroll: 4>
	| s i |
	s := 0.0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (xs at: i).
		i := i + 1 ].
	^ s'.
	cls compile: 'scaleF32: xs by: k into: out
	<llvmAot>
	<llvmAotType: #xs as: #Float32Array>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotType: #out as: #Float32Array>
	<llvmAotVectorize>
	1 to: xs size do: [ :i | out at: i put: (xs at: i) * k ].
	^ out'.
	cls compile: 'sumBytes: ba
	<llvmAot>
	<llvmAotType: #ba as: #ByteArray>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: ba size do: [ :i | s := s + (ba at: i) ].
	^ s'.

	sumInst := self installMethod: (cls >> #sumF32:count:).
	scaleInst := self installMethod: (cls >> #scaleF32:by:into:).
	bytesInst := self installMethod: (cls >> #sumBytes:).
	obj := cls new.

	self verifyM4SumF32On: obj inst: sumInst.
	self verifyM5ScaleF32On: obj inst: scaleInst.
	self verifyM5SumBytesOn: obj inst: bytesInst
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testSmallFloat64ArithmeticAndComparisons [

	| cls obj insts negZero bigA bigB |
	self skipUnlessPluginAvailable.
	engine enable.

	cls := self newTempClassNamed: #LLVMOrcSmallFloatFixture slots: #(  ).
	insts := #(
		'fAdd: a with: b ^ a + b'
		'fSub: a with: b ^ a - b'
		'fMul: a with: b ^ a * b'
		'fDiv: a with: b ^ a / b'
		'fLt: a with: b ^ a < b'
		'fLe: a with: b ^ a <= b'
		'fGt: a with: b ^ a > b'
		'fGe: a with: b ^ a >= b'
		'fEq: a with: b ^ a = b'
		'fNe: a with: b ^ a ~= b'
	) collect: [ :src | self installMethod: (cls >> (cls compile: src)) ].
	obj := cls new.

	"1. SmallFloat64 arithmetic"
	self assert: (obj fAdd: 1.5 with: 2.25) equals: 3.75.
	self assert: (obj fSub: 1.5 with: 2.25) equals: -0.75.
	self assert: (obj fMul: -3.5 with: 2.0) equals: -7.0.
	self assert: (obj fDiv: 9.0 with: 4.0) equals: 2.25.

	"2. SmallFloat64 comparisons"
	self assert: (obj fLt: 1.5 with: 2.5).
	self deny: (obj fLt: 2.5 with: 1.5).
	self assert: (obj fLe: 1.5 with: 1.5).
	self assert: (obj fLe: 1.5 with: 2.5).
	self deny: (obj fLe: 2.5 with: 1.5).
	self assert: (obj fGt: 2.5 with: 1.5).
	self deny: (obj fGt: 1.5 with: 2.5).
	self assert: (obj fGe: 1.5 with: 1.5).
	self assert: (obj fGe: 2.5 with: 1.5).
	self deny: (obj fGe: 1.5 with: 2.5).
	self assert: (obj fEq: 2.5 with: 2.5).
	self deny: (obj fEq: 2.5 with: 1.5).
	self assert: (obj fNe: 2.5 with: 1.5).
	self deny: (obj fNe: 2.5 with: 2.5).

	"3. Exact Smi + Float mixing (including > 2^52 Smi boundary)"
	self assert: (obj fAdd: 1.5 with: 2) equals: 3.5.
	self assert: (obj fAdd: 2 with: 1.5) equals: 3.5.
	self assert: (obj fDiv: 10 with: 4.0) equals: 2.5.
	self assert: (obj fAdd: (1 << 55) asFloat with: 1.0) equals: (1 << 55) asFloat + 1.0.
	self assert: (obj fAdd: (1 << 55) with: 1.0) equals: (1 << 55) + 1.0.
	self assert: (obj fEq: 2.0 with: 2).
	self assert: (obj fEq: 2 with: 2.0).
	self assert: (obj fLt: 1 with: 1.5).
	self assert: (obj fGt: 2.5 with: 2).
	self assert: (obj fNe: 2.0 with: 3).

	"4. -0.0 sign preservation and IEEE-754 comparisons"
	negZero := obj fMul: -1.0 with: 0.0.
	self assert: negZero equals: 0.0.
	self assert: negZero signBit equals: 1.
	self assert: (obj fSub: -0.0 with: 0.0) signBit equals: 1.
	self assert: (obj fEq: -0.0 with: 0.0).
	self assert: (obj fEq: -0.0 with: 0).
	self deny: (obj fLt: -0.0 with: 0.0).
	self assert: (obj fLe: -0.0 with: 0.0).
	self deny: (obj fGt: -0.0 with: 0.0).
	self assert: (obj fGe: -0.0 with: 0.0).
	self deny: (obj fNe: -0.0 with: 0.0).

	"5. Division by zero fallback -> interpreter raises ZeroDivide"
	self should: [ obj fDiv: 1.0 with: 0.0 ] raise: ZeroDivide.
	self should: [ obj fDiv: 1.0 with: 0 ] raise: ZeroDivide.
	self should: [ obj fDiv: 1 with: 0.0 ] raise: ZeroDivide.
	self should: [ obj fDiv: 1.0 with: -0.0 ] raise: ZeroDivide.

	"6. Large finite BoxedFloat64 fallback"
	bigA := 1.0e200.
	bigB := 2.0e200.
	self assert: (obj fAdd: bigA with: bigB) equals: 3.0e200.
	self assert: (obj fSub: bigB with: bigA) equals: 1.0e200.
	self assert: (obj fLt: bigA with: bigB).
	self assert: (obj fMul: bigA with: bigA) equals: Float infinity.
	self assert: (obj fDiv: 1.0e-200 with: 1.0e200) equals: 0.0.

	insts do: [ :im | self assert: im hits >= 1 ]
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testSumToLiveExecution [

	| cls obj cm installed res stats |
	self skipUnlessPluginAvailable.
	engine enable.
	cls := self newTempClassNamed: #LLVMOrcSumFixture slots: #(  ).
	cls compile: 'sumTo: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s'.
	obj := cls new.
	cm := cls >> #sumTo:.
	installed := self installMethod: cm.

	res := obj sumTo: 1000.
	self assert: res equals: 500500.
	stats := installed stats.
	self assert: (stats at: #state) equals: 2.
	self assert: (stats at: #hits) >= 1.
	self assert: (engine slotFor: cm) notNil
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyM5SwapAndPinExclusionOn: cls obj: obj [

	| swapInst sendInst selfArr expSelf |
	cls compile: 'swapF64: a with: b
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotVectorize>
	1 to: a size do: [ :i |
		| t |
		t := a at: i.
		a at: i put: (b at: i).
		b at: i put: t ].
	^ a'.
	cls compile: 'sendHelper: x ^ x + 10'.
	cls compile: 'sendHeavyLoop: n
	<llvmAot>
	<llvmAotType: #n as: #SmallInteger>
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (self sendHelper: i).
		i := i + 1 ].
	^ s'.

	swapInst := self installMethod: (cls >> #swapF64:with:).
	sendInst := self installMethod: (cls >> #sendHeavyLoop:).
	self assert: swapInst flags equals: 15.
	self assert: (swapInst artifact irString includesSubstring: '"llvm.loop.vectorize.enable"}').
	self assert: (swapInst artifact irString includesSubstring: '_olatch').
	self assert: (sendInst flags bitAnd: 8) equals: 0.

	#( 0 1 4 17 260 ) do: [ :n |
		| a b expA expB |
		a := Float64Array new: n.
		b := Float64Array new: n.
		1 to: n do: [ :i |
			a at: i put: i asFloat * 1.25.
			b at: i put: (i * -2) asFloat + 0.5 ].
		expA := b copy.
		expB := a copy.
		obj swapF64: a with: b.
		1 to: n do: [ :i |
			self assert: (a at: i) equals: (expA at: i).
			self assert: (b at: i) equals: (expB at: i) ] ].

	"Aliased self-swap hits preheader identity guard -> scalar fallback"
	selfArr := Float64Array withAll: #( 1.5 2.5 3.5 ).
	expSelf := selfArr copy.
	obj swapF64: selfArr with: selfArr.
	1 to: 3 do: [ :i | self assert: (selfArr at: i) equals: (expSelf at: i) ].
	self assert: swapInst hits >= 6.
	self assert: (obj sendHeavyLoop: 4) equals: 50.
	self assert: sendInst hits >= 1
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> verifyGenericSlowPathOn: obj customCls: customCls [

	| big boxedRes |
	big := 100 factorial.
	self assert: (obj maxMinusOne: 2) equals: 2.
	self assert: (obj maxMinusOne: 10) equals: 9.
	self assert: (obj maxMinusOne: big) equals: big - 1.

	self assert: (obj bitXorChain: 5 with: 3 with: 1) equals: 7.
	self assert: (obj bitXorChain: (1 << 80) + 5 with: 3 with: 1) equals: ((1 << 80) + 7).

	self assert: (obj sqrtValue: 4) equals: 2.0.
	self should: [ obj sqrtValue: -1 ] raise: DomainError.

	self assert: (obj sqrtPlusOne: 4.0) equals: 3.0.
	boxedRes := customCls new val: Float nan; yourself.
	self assert: (obj sqrtPlusOne: boxedRes) isNaN.
	boxedRes := customCls new val: 1.0e200; yourself.
	self assert: (obj sqrtPlusOne: boxedRes) equals: 1.0e200
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testGenericSlowPathDoesNotTrustInferredTypes [

	| cls customCls obj insts |
	self skipUnlessPluginAvailable.
	engine enable.

	customCls := self newTempClassNamed: #LLVMOrcFakeFloatFixture slots: #( 'val' ).
	customCls compile: 'val: v val := v'.
	customCls compile: 'sqrt ^ val'.

	cls := self newTempClassNamed: #LLVMOrcGenericSlowPathFixture slots: #(  ).
	insts := #(
		'maxMinusOne: y ^ (3 max: y) - 1'
		'bitXorChain: x with: y with: z ^ (x bitXor: y) bitXor: z'
		'sqrtValue: x ^ x sqrt'
		'sqrtPlusOne: x ^ x sqrt + 1.0'
	) collect: [ :src |
		| cm |
		cm := cls compile: src.
		self installMethod: (cls >> cm) ].
	obj := cls new.

	self verifyGenericSlowPathOn: obj customCls: customCls.
	insts do: [ :im | self assert: im hits >= 1 ]
]

{ #category : 'tests' }
LLVMOrcLiveTest >> testVectorSwapPinPolicyAndSuperAtCacheSafety [

	| cls obj varCls arrHelper arrObj atInst putInst readInst |
	self skipUnlessPluginAvailable.
	engine enable.

	cls := self newTempClassNamed: #LLVMOrcVecSwapFixture slots: #(  ).
	obj := cls new.
	self verifyM5SwapAndPinExclusionOn: cls obj: obj.

	varCls := self newTempSubclassOf: Array named: #LLVMOrcSuperAtFixture slots: #(  ).
	varCls compile: 'at: index ^ (super at: index) * 10'.
	varCls compile: 'at: index put: value ^ super at: index put: value + 1'.
	atInst := self installMethod: (varCls >> #at:).
	putInst := self installMethod: (varCls >> #at:put:).

	arrHelper := self newTempClassNamed: #LLVMOrcSuperAtCallerFixture slots: #(  ).
	arrHelper compile: 'readFirst: a ^ a at: 1'.
	arrHelper compile: 'writeFirst: a val: v ^ a at: 1 put: v'.
	readInst := self installMethod: (arrHelper >> #readFirst:).

	arrObj := varCls new: 3.
	arrObj at: 1 put: 7.
	self assert: (arrObj at: 1) equals: 80.
	1 to: 5 do: [ :ignored |
		self assert: (arrHelper new readFirst: arrObj) equals: 80 ].
	arrHelper new writeFirst: arrObj val: 11.
	self assert: (arrHelper new readFirst: arrObj) equals: 120.
	self assert: atInst hits >= 1.
	self assert: putInst hits >= 1.
	self assert: readInst hits >= 5
]

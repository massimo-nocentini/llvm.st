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
		'wasEnabled'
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

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMOrcLiveTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	installedUnits := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled
]

{ #category : 'helpers' }
LLVMOrcLiveTest >> skipUnlessPluginAvailable [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ]
]

{ #category : 'running' }
LLVMOrcLiveTest >> tearDown [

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
	installedUnits := nil.
	temporaryClasses := nil.
	wasEnabled := nil.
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
		expected := iter * (iter + 1) // 2.
		self assert: (obj compute: iter) equals: expected.
		self assert: installed hits >= 1.
		installed unit retire.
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

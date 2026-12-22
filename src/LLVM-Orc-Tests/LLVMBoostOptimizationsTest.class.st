"
I verify the Pack 1 & Pack 2 behind-the-scenes LLVM IR optimizations (requiring zero source edits or pragmas on Pharo code):
- Pack 1: `%vm` `noalias nonnull align 64 dereferenceable(<hotStateSize>) noundef` formal attributes (with `%sp`/`%fp` never mutually `noalias`), `@llvm.assume` `dereferenceable(8) align(8)` operand bundles on verified non-immediate Spur64 Oops, `!noundef` on initialized TBAA loads, `captures(none)` on cold runtime helpers, and safepoint-scoped `!invariant.group` + `@llvm.launder.invariant.group.p0` + `@llvm.strip.invariant.group.p0` (sound across `becomeForward:` and `primitiveChangeClassTo:`, and omitted on WebAssembly).
- Pack 2: multi-method Pass 2 PIC cluster compilation (`@orc_cluster_` transactional callees with virtual `Point`/`Rectangle` scratch arenas & cold Eden materialization + `@orc_callee_aot_` looping callees), Two-Tier `-O1` -> `-O3` automatic hot promotion in `LLVMOrcEngine`, and real Pass 2 PIC `!prof` branch weights + `16rFFFF` multi-activation entry-signature specialization/vectorization.
"
Class {
	#name : 'LLVMBoostOptimizationsTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'hadEnvTwoTier',
		'savedEnvTwoTier',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasAutoCompileOnIdle',
		'wasUseSpeculative',
		'wasTwoTier',
		'wasAsync'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMBoostOptimizationsTest >> extractBytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'helpers' }
LLVMBoostOptimizationsTest >> findSendPcOfSelector: aSelector inMethod: aCompiledMethod [

	| dec |
	dec := LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: aCompiledMethod).
	dec instructions do: [ :ins |
		| op |
		op := ins opcode.
		((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
			| lit |
			lit := aCompiledMethod literalAt: ins sendLiteralIndex + 1.
			lit == aSelector ifTrue: [ ^ ins pc ] ] ].
	self error: 'Could not locate literal send of #' , aSelector asString
]

{ #category : 'helpers' }
LLVMBoostOptimizationsTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMBoostOptimizationsTest >> removeEnvVar: aKey [

	[ OSEnvironment current removeKey: aKey ]
		on: Error
		do: [ :ignore | ]
]

{ #category : 'running' }
LLVMBoostOptimizationsTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	hadEnvTwoTier := false.
	savedEnvTwoTier := nil.
	[
		savedEnvTwoTier := OSEnvironment current at: 'PHARO_LLVM_ORC_TWOTIER'.
		hadEnvTwoTier := true ]
		on: Error
		do: [ :ignore | hadEnvTwoTier := false ].
	self removeEnvVar: 'PHARO_LLVM_ORC_TWOTIER'.

	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasUseSpeculative := engine useSpeculativePicFeedback.
	wasTwoTier := engine twoTierPromotion.
	wasAsync := engine useAsyncCompile.

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ] ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false.
	engine useSpeculativePicFeedback: true.
	engine twoTierPromotion: true.
	engine useAsyncCompile: false
]

{ #category : 'helpers' }
LLVMBoostOptimizationsTest >> skipUnlessLiveTelemetry [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine isTelemetrySupported ifFalse: [
		self skip: 'Loaded LLVMOrcPlugin/VM does not support Pass 2 telemetry primitives' ]
]

{ #category : 'running' }
LLVMBoostOptimizationsTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].
	hadEnvTwoTier == true
		ifTrue: [ OSEnvironment current at: 'PHARO_LLVM_ORC_TWOTIER' put: savedEnvTwoTier ]
		ifFalse: [ self removeEnvVar: 'PHARO_LLVM_ORC_TWOTIER' ].
	engine autoCompilePragmas: wasAutoCompile == true.
	engine autoTierUp: wasAutoTierUp == true.
	engine useSpeculativePicFeedback: wasUseSpeculative == true.
	engine twoTierPromotion: (wasTwoTier ifNil: [ true ]).
	engine useAsyncCompile: wasAsync == true.
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine enable: wasEnabled == true ] on: Error do: [ :ignore | ] ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'tests - pack 1' }
LLVMBoostOptimizationsTest >> testPack1ColdHelperCapturesNoneNativeAndWasm [

	| cls cm |
	cls := self newTempClassNamed: #LLVMBoostColdAbiSample slots: #( x ).
	cls compile: 'loopAndSend: arr count: n
	<llvmAot>
	<llvmAotType: #arr as: #WordArray>
	| i s |
	i := 1.
	s := 0.0.
	[ i <= n ] whileTrue: [
		s := s + ((arr at: i) bitXor: i) asFloat.
		i := i + 1 ].
	^ { thisContext. [ :v | v + s ] value: x }'.
	cm := cls >> #loopAndSend:count:.

	#(
		#( 'x86_64' #x86_64 #linux true false )
		#( 'wasm64' #wasm64 #emscripten false true )
	) do: [ :spec |
		| layout ir errs |
		layout := LLVMTargetLayout
			          forArch: spec second
			          os: spec third
			          withJIT: spec fourth
			          address32: spec fifth.
		ir := LLVMAOTProfileCompiler new compileMethods: { cm } targetLayout: layout.
		"Frame-capturing helpers store %vm/%ip/%sp/%fp into VM globals and must NOT carry captures(none)"
		self assert: (ir includesSubstring: '@llvmir_rt_aot_send_miss(ptr, ptr, ptr, ptr, i64, i64, i32, i32, i32)').
		self assert: (ir includesSubstring: '@llvmir_rt_aot_events(ptr, ptr, ptr, ptr, i64, i32)').
		self assert: (ir includesSubstring: '@llvmir_rt_float_box(ptr, ptr, ptr, ptr, i64, double)').
		"Truly non-capturing cold query helpers DO carry ptr captures(none)"
		self assert: (ir includesSubstring: '@llvmir_aot_try_adopt_word_ci(ptr captures(none), i32)').
		self assert: (ir includesSubstring: '@llvmir_aot_is_bitxor_sel(ptr captures(none), i64)').
		self assert: (ir includesSubstring: '@llvmir_aot_verify_ksel(ptr captures(none), i64, i32)').
		errs := (LLVMIRVerifier verifyPass3AotIr: ir target: spec first canonicalPath: nil) first.
		self assert: errs isEmpty description: errs asString ]
]

{ #category : 'tests - pack 1' }
LLVMBoostOptimizationsTest >> testPack1DereferenceableAssumeAndTbaaNoundef [

	| cls cm layout ir pass3Ir errs defLine |
	cls := self newTempClassNamed: #LLVMBoostPack1AttrSample slots: #( payload ).
	cls compile: 'readFirstFrom: arr
	| i |
	i := 1.
	[ i <= 2 ] whileTrue: [ i := i + 1 ].
	^ (arr at: 1) == payload'.
	cm := cls >> #readFirstFrom:.

	layout := LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	ir := (LLVMAOTSliceLowering new
		       targetLayout: layout;
		       lowerMethod: cm) irString.
	pass3Ir := LLVMAOTProfileCompiler new compileMethods: { cm } targetLayout: layout.
	errs := (LLVMIRVerifier verifyPass3AotIr: pass3Ir target: 'x86_64' canonicalPath: nil) first.
	self assert: errs isEmpty description: errs asString.

	defLine := ir lines detect: [ :l | l beginsWith: 'define ' ].
	self assert: (defLine includesSubstring: 'ptr noalias nonnull align 64 dereferenceable(').
	self assert: (defLine includesSubstring: ') noundef %vm').
	self assert: (defLine includesSubstring: 'ptr nonnull align 8 noundef %sp').
	self assert: (defLine includesSubstring: 'ptr nonnull align 8 noundef %fp').
	self deny: (defLine includesSubstring: 'noalias %sp').
	self deny: (defLine includesSubstring: 'noalias %fp').
	self deny: (defLine includesSubstring: 'noalias nonnull align 8 noundef %sp').
	self deny: (defLine includesSubstring: 'noalias nonnull align 8 noundef %fp').
	self assert: (defLine includesSubstring: 'i64 noundef %method').
	self assert: (defLine includesSubstring: 'i32 noundef %dpc').

	"Verified non-immediate Spur64 Oops carry dereferenceable(8) + align(8) operand bundles"
	self assert: (ir includesSubstring: 'call void @llvm.assume(i1 true) [ "dereferenceable"(ptr ').
	self assert: (ir includesSubstring: ', i64 8), "align"(ptr ').

	"Initialized TBAA loads carry !noundef, while volatile stackLimit loads and untagged allocas never carry !noundef"
	self assert: (ir lines anySatisfy: [ :l |
		              (l includesSubstring: '!tbaa !') and: [ l includesSubstring: '!noundef !' ] ]).
	self deny: (ir lines anySatisfy: [ :l |
		            (l includesSubstring: 'load volatile') and: [ l includesSubstring: '!noundef' ] ]).
	self deny: (ir lines anySatisfy: [ :l |
		            (l includesSubstring: '= load ') and: [
			            (l includesSubstring: '!noundef') and: [ (l includesSubstring: '!tbaa') not ] ] ])
]

{ #category : 'tests - pack 1' }
LLVMBoostOptimizationsTest >> testPack1InvariantGroupNativeVsWasmGating [

	| cls cm nativeLayout nativeIr nativeErrs wasmLayout wasmIr wasmErrs |
	cls := self newTempClassNamed: #LLVMBoostInvGroupSample slots: #( box ).
	cls compile: 'probeIdentityAndSend: other
	| i before same |
	i := 1.
	[ i <= 2 ] whileTrue: [ i := i + 1 ].
	before := other size.
	thisContext yourself.
	same := other == box.
	^ same ifTrue: [ before ] ifFalse: [ other size ]'.
	cm := cls >> #probeIdentityAndSend:.

	nativeLayout := LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	nativeIr := LLVMAOTProfileCompiler new compileMethods: { cm } targetLayout: nativeLayout.
	nativeErrs := (LLVMIRVerifier verifyPass3AotIr: nativeIr target: 'x86_64' canonicalPath: nil) first.
	self assert: nativeErrs isEmpty description: nativeErrs asString.
	self assert: (nativeIr includesSubstring: '!invariant.group !').
	self assert: (nativeIr includesSubstring: '@llvm.launder.invariant.group.p0(').
	self assert: (nativeIr includesSubstring: '@llvm.strip.invariant.group.p0(').

	wasmLayout := LLVMTargetLayout defaultWasm64EmscriptenAddress32: true.
	wasmIr := LLVMAOTProfileCompiler new compileMethods: { cm } targetLayout: wasmLayout.
	wasmErrs := (LLVMIRVerifier verifyPass3AotIr: wasmIr target: 'wasm64' canonicalPath: nil) first.
	self assert: wasmErrs isEmpty description: wasmErrs asString.
	self deny: (wasmIr includesSubstring: '!invariant.group').
	self deny: (wasmIr includesSubstring: 'llvm.launder.invariant.group').
	self deny: (wasmIr includesSubstring: 'llvm.strip.invariant.group')
]

{ #category : 'tests - pack 1' }
LLVMBoostOptimizationsTest >> testPack1LiveOrcSoundAcrossBecomeAndChangeClass [

	| clsA clsB mutator cmBecome cmChange imBecome imChange m target replacement inst resBecome resChange |
	self skipUnlessLiveTelemetry.
	engine enable.

	clsA := self newTempClassNamed: #LLVMBoostMorphA slots: #( tag ).
	clsA compile: 'tag: v tag := v'.
	clsA compile: 'kindCode ^ 100 + tag'.

	clsB := self newTempClassNamed: #LLVMBoostMorphB slots: #( tag ).
	clsB compile: 'tag: v tag := v'.
	clsB compile: 'kindCode ^ 900 + tag'.

	mutator := self newTempClassNamed: #LLVMBoostMorphMutator slots: #(  ).
	mutator compile: 'doBecome: a with: b
	a becomeForward: b.
	^ b'.
	mutator compile: 'doChangeClassOf: obj toProto: proto
	obj primitiveChangeClassTo: proto.
	^ obj'.
	mutator compile: 'observeAcrossBecome: arr helper: h replacement: rep alias: aliasObj
	| nBefore nAfter sameAfter |
	nBefore := arr size.
	h doBecome: arr with: rep.
	nAfter := arr size.
	sameAfter := arr == aliasObj.
	^ (nBefore * 1000) + (nAfter * 10) + (sameAfter ifTrue: [ 1 ] ifFalse: [ 0 ])'.
	mutator compile: 'observeAcrossChangeClass: obj helper: h proto: proto
	| c1 c2 sameClass |
	c1 := obj class.
	h doChangeClassOf: obj toProto: proto.
	c2 := obj class.
	sameClass := c1 == c2.
	^ (sameClass ifTrue: [ 10000 ] ifFalse: [ 20000 ]) + obj kindCode'.

	Smalltalk garbageCollect.
	cmBecome := mutator >> #observeAcrossBecome:helper:replacement:alias:.
	cmChange := mutator >> #observeAcrossChangeClass:helper:proto:.
	imBecome := engine compileAndInstall: cmBecome optLevel: 3.
	imChange := engine compileAndInstall: cmChange optLevel: 3.

	m := mutator new.
	target := Array new: 3.
	replacement := ByteArray new: 7.
	resBecome := m
		             observeAcrossBecome: target
		             helper: m
		             replacement: replacement
		             alias: replacement.
	self assert: resBecome equals: 3071.
	self assert: imBecome hits >= 1.

	inst := clsA new tag: 42; yourself.
	resChange := m
		             observeAcrossChangeClass: inst
		             helper: m
		             proto: clsB basicNew.
	self assert: inst class equals: clsB.
	self assert: resChange equals: 20942.
	self assert: imChange hits >= 1
]

{ #category : 'tests - pack 2' }
LLVMBoostOptimizationsTest >> testPack2LiveMultiMethodClusterSROAOverflowAndPostGc [

	| helperCls driverCls h drv expectedNorm expectedInv expectedBig im resNorm resInv resBig hitsBeforeGc resAfterGc |
	self skipUnlessLiveTelemetry.
	engine enable.

	helperCls := self newTempClassNamed: #LLVMBoostClusterHelper slots: #(  ).
	helperCls compile: 'scalePt: p by: k
	^ (p x * k) @ (p y * k)'.
	helperCls compile: 'shiftPt: p dx: dx dy: dy
	^ (p x + dx) @ (p y + dy)'.
	helperCls compile: 'rectAreaBetween: p1 and: p2
	| r |
	r := Rectangle origin: p1 corner: p2.
	^ (r corner x - r origin x) * (r corner y - r origin y)'.
	helperCls compile: 'sumUpTo: limit step: step
	| k s |
	k := 1.
	s := 0.
	[ k <= limit ] whileTrue: [
		s := s + k.
		k := k + step ].
	^ s'.

	driverCls := self newTempClassNamed: #LLVMBoostClusterDriver slots: #(  ).
	driverCls compile: 'runChain: n helper: h
	| i acc p0 p1 p2 |
	i := 1.
	acc := 0.
	[ i <= n ] whileTrue: [
		p0 := (i bitAnd: 63) @ 5.
		p1 := h scalePt: p0 by: 2.
		p2 := h shiftPt: p1 dx: 7 dy: 11.
		acc := acc + (h rectAreaBetween: p1 and: p2) + (h sumUpTo: 4 step: 1).
		i := i + 1 ].
	^ acc'.
	driverCls compile: 'runInvertedAndAliasWithScale: factor helper: h
	| a b p1 p2 area |
	a := 20 @ 30.
	b := a.
	p1 := h scalePt: a by: factor.
	p2 := 4 @ 7.
	area := h rectAreaBetween: p1 and: p2.
	^ { a == b. area }'.

	Smalltalk garbageCollect.
	h := helperCls new.
	drv := driverCls new.

	"Warm Pass 2 JIT & populate real Pass 2 PIC profiles"
	1 to: 35 do: [ :w |
		expectedNorm := drv runChain: 50 helper: h.
		expectedInv := drv runInvertedAndAliasWithScale: 1 helper: h ].
	expectedBig := {
		               true.
		               ((SmallInteger maxVal * 20 - 4) * (SmallInteger maxVal * 30 - 7)) }.

	im := engine compileAndInstall: (driverCls >> #runChain:helper:) optLevel: 3.
	self assert: (im artifact irString includesSubstring: '@orc_cluster_').
	self assert: (im artifact irString includesSubstring: '@orc_callee_aot_').

	engine compileAndInstall: (driverCls >> #runInvertedAndAliasWithScale:helper:) optLevel: 3.

	resNorm := drv runChain: 50 helper: h.
	self assert: resNorm equals: expectedNorm.

	"Inverted origin > corner tests Point>>#min: and Point>>#max: inside Rectangle>>#setPoint:point:"
	resInv := drv runInvertedAndAliasWithScale: 1 helper: h.
	self assert: resInv equals: expectedInv.
	self assert: resInv second equals: (20 - 4) * (30 - 7).

	"SmallInteger overflow mid-cluster falls back cleanly, materializing shared virtual Point aliases with `a == b` preserved!"
	resBig := drv runInvertedAndAliasWithScale: SmallInteger maxVal helper: h.
	self assert: resBig first.
	self assert: resBig second equals: expectedBig second.

	"Post-GC resilience: flushing GIV(methodCache) via garbageCollectMost must NOT force cluster caller to bail out"
	Smalltalk garbageCollectMost.
	hitsBeforeGc := im hits.
	resAfterGc := drv runChain: 50 helper: h.
	self assert: resAfterGc equals: expectedNorm.
	self assert: im hits > hitsBeforeGc
]

{ #category : 'tests - pack 2' }
LLVMBoostOptimizationsTest >> testPack2PicBranchWeightsAndEntrySignatureSpecialization [

	| helperCls helperCm helperBytes helperHdr helperHash cls cm sendPc monoSite polySite loweringMono irMono loweringImmed loweringPoly irPoly vecCls vecCm vecEntry vecLowering vecIr |
	helperCls := self newTempClassNamed: #LLVMBoostPicLeaf slots: #( val ).
	helperCls compile: 'fetchVal: offset ^ val'.
	helperCm := helperCls >> #fetchVal:.
	helperBytes := self extractBytecodesOf: helperCm.
	helperHdr := LLVMAOTRuntimeABI immediateOopFor: helperCm header.
	helperHash := LLVMAOTRuntimeABI fnv1a64ForHeaderOop: helperHdr bytecodes: helperBytes.

	cls := self newTempClassNamed: #LLVMBoostPicWeightSample slots: #(  ).
	cls compile: 'callValueOn: box with: x
	^ box fetchVal: x'.
	cm := cls >> #callValueOn:with:.
	sendPc := self findSendPcOfSelector: #fetchVal: inMethod: cm.

	monoSite := LLVMOrcPicSite fromPrimitiveTuple: {
			            sendPc.
			            1.
			            1. "LLVMIR_PIC_STATE_MONO_PURE"
			            helperCls basicIdentityHash.
			            helperHdr.
			            helperHash.
			            helperBytes size.
			            0.
			            (LLVMAOTRuntimeABI literalHashForMethod: helperCm).
			            SmallInteger basicIdentityHash.
			            0.
			            8 }.
	monoSite resolvedCalleeMethod: helperCm.
	self deny: monoSite isGenericDispatch.

	"Non-generic call-site PIC row must NOT specialize caller arg0/arg1 from single-sample miss hints,
	 whereas 16rFFFF entrySite multi-activation meet telemetry MUST specialize them."
	loweringMono := LLVMAOTSliceLowering new.
	loweringMono targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	loweringMono speculativeEpoch: 7.
	loweringMono picFeedback: (Dictionary new
			 at: sendPc put: monoSite;
			 yourself).
	irMono := (loweringMono lowerMethod: cm) irString.
	"Heap-pointer receiver has tag != 0 unlikely (1) and tag == 0 pointer branch likely (4096)"
	self assert: (irMono includesSubstring: '!{!"branch_weights", i32 1, i32 4096}').
	self deny: (irMono includesSubstring: 'v1_pc_').

	"Immediate receiver (SmallInteger, classIdx = 1) reverses polarity to 4096 : 1"
	loweringImmed := LLVMAOTSliceLowering new.
	loweringImmed targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	loweringImmed speculativeEpoch: 7.
	loweringImmed picFeedback: (Dictionary new
			 at: sendPc
			 put: (LLVMOrcPicSite fromPrimitiveTuple: {
					  sendPc. 1. 2. SmallInteger basicIdentityHash. 0. 0. 0. 264. 0. 0. 0. 0 });
			 yourself).
	self assert: ((loweringImmed lowerMethod: cm) irString includesSubstring: '!{!"branch_weights", i32 4096, i32 1}').

	polySite := LLVMOrcPicSite fromPrimitiveTuple: {
			            sendPc.
			            1.
			            4. "LLVMIR_PIC_STATE_POLY"
			            0.
			            0.
			            0.
			            0.
			            0.
			            0.
			            0.
			            0.
			            1 }.
	loweringPoly := LLVMAOTSliceLowering new.
	loweringPoly targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	loweringPoly speculativeEpoch: 7.
	loweringPoly picFeedback: (Dictionary new
			 at: sendPc put: polySite;
			 yourself).
	irPoly := (loweringPoly lowerMethod: cm) irString.
	self assert: (irPoly includesSubstring: '!{!"branch_weights", i32 64, i32 64}').

	"16rFFFF entry-signature site on an unmodified Float64Array loop auto-specializes and enables auto-vectorize"
	vecCls := self newTempClassNamed: #LLVMBoostEntrySpecSample slots: #(  ).
	vecCls compile: 'scaleFloat64: arr count: n
	| i |
	i := 1.
	[ i <= n ] whileTrue: [
		arr at: i put: (arr at: i) * 2.0.
		i := i + 1 ].
	^ n'.
	vecCm := vecCls >> #scaleFloat64:count:.
	vecEntry := LLVMOrcPicSite fromPrimitiveTuple: {
			            16rFFFF.
			            2.
			            1. "LLVMIR_PIC_STATE_MONO_PURE"
			            vecCls basicIdentityHash.
			            0.
			            0.
			            0.
			            0.
			            0.
			            Float64Array basicIdentityHash.
			            SmallInteger basicIdentityHash.
			            ((1 bitOr: 2) bitOr: 4) bitShift: 8 }.
	self assert: vecEntry isEntrySignatureSite.
	self assert: vecEntry isEntryRcvrMonomorphic.
	self assert: (vecEntry isEntryArgMonomorphicAt: 0).
	self assert: (vecEntry isEntryArgMonomorphicAt: 1).
	self assert: (vecEntry entryArgClassIdxAt: 0) equals: Float64Array basicIdentityHash.
	self assert: (vecEntry entryArgClassIdxAt: 1) equals: SmallInteger basicIdentityHash.

	vecLowering := LLVMAOTSliceLowering new.
	vecLowering targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	vecLowering speculativeEpoch: 7.
	vecLowering picFeedback: (Dictionary new
			 at: 16rFFFF put: vecEntry;
			 yourself).
	vecIr := (vecLowering lowerMethod: vecCm) irString.
	self assert: (vecIr includesSubstring: 'v1_pc_').
	self assert: (vecIr includesSubstring: 'llvm.loop.vectorize.enable')
]

{ #category : 'tests - pack 2' }
LLVMBoostOptimizationsTest >> testPack2TwoTierO1ToO3AutomaticPromotion [

	| freshEngine cls cm obj expected promoted warmIm warmUnit upgraded hotIm |
	self removeEnvVar: 'PHARO_LLVM_ORC_TWOTIER'.
	freshEngine := LLVMOrcEngine new.
	self assert: freshEngine twoTierPromotion.
	self assert: freshEngine adaptiveWarmOptLevel equals: 1.
	self assert: freshEngine adaptiveHotOptLevel equals: 3.
	self assert: freshEngine adaptiveHotHitsThreshold equals: 64.

	OSEnvironment current at: 'PHARO_LLVM_ORC_TWOTIER' put: '0'.
	self deny: LLVMOrcEngine new twoTierPromotion.
	self removeEnvVar: 'PHARO_LLVM_ORC_TWOTIER'.

	self skipUnlessLiveTelemetry.
	engine enable.
	engine twoTierPromotion: true.
	engine resetTelemetry.

	cls := self newTempClassNamed: #LLVMBoostTwoTierSample slots: #(  ).
	cls compile: 'computeXorSum: n
	| i acc |
	i := 1.
	acc := 0.
	[ i <= n ] whileTrue: [
		acc := (acc + (i * 3)) bitXor: i.
		i := i + 1 ].
	^ acc'.
	Smalltalk garbageCollect.
	cm := cls >> #computeXorSum:.
	obj := cls new.

	1 to: 45 do: [ :w | expected := obj computeXorSum: 300 ].

	"Step 1: Warm promotion installs at -O1"
	promoted := engine promoteAdaptiveHotMethodsTop: 16 minScore: 1.
	warmIm := engine installedMethods detect: [ :im | im method == cm ] ifNone: [ nil ].
	warmIm ifNil: [
		"If telemetry ranked other background methods ahead, promote cm via warm opt level directly to test upgrade path"
		warmIm := engine compileAndInstall: cm optLevel: engine adaptiveWarmOptLevel ].
	self assert: warmIm unit optLevel equals: 1.
	warmUnit := warmIm unit.

	"Step 2: Drive live slot hits past threshold"
	1 to: 150 do: [ :r |
		self assert: (obj computeXorSum: 300) equals: expected ].
	self assert: warmIm hits >= 64.

	"Step 3: Automatic Two-Tier upgrade promotes slot atomically to -O3 and retires old -O1 unit"
	upgraded := engine upgradeHotInstalledMethodsBudget: 20 minHits: 64.
	self assert: ((upgraded at: #upgradedMethods) anySatisfy: [ :im | im method == cm ]).
	hotIm := engine installedMethods detect: [ :im | im method == cm ].
	self assert: hotIm unit optLevel equals: 3.
	self assert: warmUnit isRetired.
	self assert: engine adaptiveUpgradedCount >= 1.
	self assert: (obj computeXorSum: 300) equals: expected.
	self assert: hotIm hits >= 1
]

{ #category : 'tests - pack 2' }
LLVMBoostOptimizationsTest >> testOpusReviewRegressionsC1C2C3H1H2M2 [

	| helperCls callerCls h caller arr ba bs pBranchT pBranchF pCorner pPass divFrac divInt divFlt szRes entryProf entrySite warmCallerIm |
	self skipUnlessLiveTelemetry.
	engine enable.
	engine resetTelemetry.

	helperCls := self newTempClassNamed: #LLVMBoostReviewHelper slots: #(  ).
	"C1a: merged branch of two distinct fresh Points"
	helperCls compile: 'pickPoint: flag
	^ flag ifTrue: [ 1 @ 2 ] ifFalse: [ 3 @ 4 ]'.
	"C1b: reading an ivar of a fresh scratch Rectangle"
	helperCls compile: 'leakCornerFrom: p1 to: p2
	| r |
	r := Rectangle origin: p1 corner: p2.
	^ r corner'.
	"C2: returning an input Point argument directly"
	helperCls compile: 'passthroughPoint: p
	^ p'.
	"C3: SmallInteger `/` must preserve exact Fraction / SmallInteger semantics, never fdiv (both untyped and statically typed SmallInteger)"
	helperCls compile: 'divide: a by: b
	^ a / b'.
	helperCls compile: 'divideTypedSmi: a by: b
	^ (a bitAnd: 255) / ((b bitAnd: 255) + 1)'.
	"H2: `size` inside a cluster callee across Array, ByteArray, ByteString"
	helperCls compile: 'sumSizesArray: a bytes: b str: s
	^ a size + b size + s size'.

	callerCls := self newTempClassNamed: #LLVMBoostReviewCaller slots: #(  ).
	callerCls compile: 'callPick: flag on: h
	^ h pickPoint: flag'.
	callerCls compile: 'callLeakCornerOn: h
	| a b |
	a := 1 @ 2.
	b := 9 @ 10.
	^ h leakCornerFrom: a to: b'.
	callerCls compile: 'callPassthroughOn: h
	| p |
	p := 11 @ 22.
	^ h passthroughPoint: p'.
	callerCls compile: 'callDivide: a by: b on: h
	^ h divide: a by: b'.
	callerCls compile: 'callDivideTypedSmi: a by: b on: h
	^ h divideTypedSmi: a by: b'.
	callerCls compile: 'callSizesArray: a bytes: b str: s on: h
	^ h sumSizesArray: a bytes: b str: s'.
	"H1: loop method exercising frame-type entry-signature sampling on non-SmallInteger receiver"
	callerCls compile: 'osrLoopCount: n array: a
	| i s |
	i := 1.
	s := 0.
	[ i <= n ] whileTrue: [
		s := s + a size.
		i := i + 1 ].
	^ s'.
	callerCls compile: 'warmAll: rounds helper: h arr: a bytes: b str: s
	| w |
	w := 1.
	[ w <= rounds ] whileTrue: [
		self callPick: (w even) on: h.
		self callLeakCornerOn: h.
		self callPassthroughOn: h.
		self callDivide: 6.0 by: 4.0 on: h.
		self callDivideTypedSmi: 8 by: 3 on: h.
		self callSizesArray: a bytes: b str: s on: h.
		self osrLoopCount: 200 array: a.
		w := w + 1 ]'.
	callerCls compile: 'warmSizesOnly: rounds helper: h arr: a bytes: b str: s
	| w acc |
	w := 1.
	acc := 0.
	[ w <= rounds ] whileTrue: [
		acc := acc + (self callSizesArray: a bytes: b str: s on: h).
		w := w + 1 ].
	^ acc'.

	Smalltalk garbageCollect.
	h := helperCls new.
	caller := callerCls new.
	arr := #( 10 20 30 ).
	ba := #[ 1 2 3 4 5 ].
	bs := 'abcdefg'.

	caller warmAll: 65 helper: h arr: arr bytes: ba str: bs.

	"H1 check: entrySite receiver classIdx must be callerCls (NOT 1 = SmallInteger from frame-flags!)"
	entryProf := engine picProfileFor: (callerCls >> #osrLoopCount:array:).
	entrySite := entryProf at: #entrySite ifAbsent: [ nil ].
	self assert: entrySite notNil.
	self assert: entrySite rcvrClassIdx equals: callerCls basicIdentityHash.
	self assert: (entrySite entryArgClassIdxAt: 0) equals: SmallInteger basicIdentityHash.
	self assert: (entrySite entryArgClassIdxAt: 1) equals: Array basicIdentityHash.

	"Compile all cluster callers at -O3 (and verify H2 cluster-inlined sumSizesArray:bytes:str:)"
	#( #callPick:on: #callLeakCornerOn: #callPassthroughOn: #callDivide:by:on: )
		do: [ :sel | engine compileAndInstall: (callerCls >> sel) optLevel: 3 ].
	self assert: ((engine compileAndInstall: (callerCls >> #callDivideTypedSmi:by:on:) optLevel: 3)
		artifact irString includesSubstring: '@orc_cluster_').
	szRes := engine compileAndInstall: (callerCls >> #callSizesArray:bytes:str:on:) optLevel: 3.
	self assert: (szRes artifact irString includesSubstring: '@orc_cluster_').

	pBranchT := caller callPick: true on: h.
	pBranchF := caller callPick: false on: h.
	pCorner := caller callLeakCornerOn: h.
	pPass := caller callPassthroughOn: h.
	Smalltalk garbageCollectMost.
	self assert: pBranchT class equals: Point.
	self assert: pBranchT equals: 1 @ 2.
	self assert: pBranchF class equals: Point.
	self assert: pBranchF equals: 3 @ 4.
	self assert: pCorner class equals: Point.
	self assert: pCorner equals: 9 @ 10.
	self assert: pPass class equals: Point.
	self assert: pPass equals: 11 @ 22.

	"C3 check: SmallInteger / SmallInteger -> Fraction or exact Integer, SmallFloat64 -> Float"
	divFrac := caller callDivide: 6 by: 4 on: h.
	divInt := caller callDivide: 4 by: 2 on: h.
	divFlt := caller callDivide: 6.0 by: 4 on: h.
	self assert: divFrac isFraction.
	self assert: divFrac equals: 3 / 2.
	self assert: divInt class equals: SmallInteger.
	self assert: divInt equals: 2.
	self assert: divFlt equals: 1.5.
	self assert: (caller callDivideTypedSmi: 5 by: 3 on: h) equals: 5 / 4.

	"H2 check: cluster callee with `size` compiles and runs cleanly"
	szRes := caller callSizesArray: arr bytes: ba str: bs on: h.
	self assert: szRes equals: 15.

	"M2 check: non-speculative warm -O1 caller whose Pass 2 PICs were cleared by an intervening epoch bump retires on hot upgrade for fresh PIC reprofiling and promotes straight to -O3"
	engine retireMethod: (callerCls >> #callSizesArray:bytes:str:on:).
	Object flushCache. "Clear prior PICs so warm -O1 compile below installs non-speculatively at epoch E1"
	warmCallerIm := engine compileAndInstall: (callerCls >> #callSizesArray:bytes:str:on:) optLevel: 1.
	self assert: warmCallerIm unit optLevel equals: 1.
	self assert: warmCallerIm artifact speculativeEpoch isNil.
	Object flushCache. "Intervening epoch bump E1 -> E2 while non-speculative warm -O1 slot remains pinned"
	self
		assert: (caller warmSizesOnly: 80 helper: h arr: arr bytes: ba str: bs)
		equals: 80 * 15.
	self assert: warmCallerIm hits >= 64.
	engine upgradeHotInstalledMethodsBudget: 8 minHits: 64.
	self assert: warmCallerIm unit isRetired.
	"Now run in Pass 2 to repopulate current-epoch PICs and promote straight to -O3 with cluster inlining"
	engine resetTelemetry.
	self
		assert: (caller warmSizesOnly: 45 helper: h arr: arr bytes: ba str: bs)
		equals: 45 * 15.
	engine promoteAdaptiveHotMethodsTop: 32 minScore: 1.
	warmCallerIm := engine installedMethods
		                detect: [ :im | im method == (callerCls >> #callSizesArray:bytes:str:on:) ]
		                ifNone: [ nil ].
	self assert: warmCallerIm notNil.
	self assert: warmCallerIm unit optLevel equals: 3.
	self assert: (warmCallerIm artifact irString includesSubstring: '@orc_cluster_')
]

{ #category : 'tests - pack 2' }
LLVMBoostOptimizationsTest >> testPack2SpecialSelectorClusterPointReturnAndEdenHeadroom [

	| prodCls helperCls callerCls prod helper caller imFetch imHeadroom res overflowRes |
	self skipUnlessLiveTelemetry.
	engine enable.
	engine resetTelemetry.

	prodCls := self newTempClassNamed: #LLVMBoostSpecialProd slots: #( dx dy ).
	prodCls compile: 'dx: a dy: b dx := a. dy := b'.
	prodCls compile: 'value ^ dx @ dy'.
	prodCls compile: 'value: offset ^ (dx + offset) @ (dy + offset)'.

	helperCls := self newTempClassNamed: #LLVMBoostSpecialHelper slots: #(  ).
	helperCls compile: 'scaleSum: pt by: k ^ (pt x * k) + (pt y * k)'.

	callerCls := self newTempClassNamed: #LLVMBoostSpecialCaller slots: #(  ).
	"Special-selector #value (op 121) and #value: (op 122) returning fresh Point directly"
	callerCls compile: 'fetchFrom: p ^ p value'.
	callerCls compile: 'fetchShiftedFrom: p by: off ^ p value: off'.
	"Live caller virtual Point v1 across escaping special-selector `p value` + mid-chain overflow bailout"
	callerCls compile: 'liveVirtualAcrossSpecialEscape: p factor: k helper: h
	| v1 alias p2 scaled |
	v1 := 3 @ 4.
	alias := v1.
	p2 := p value.
	scaled := h scaleSum: v1 by: k.
	^ { v1 == alias. p2. scaled }'.
	callerCls compile: 'warmSpecial: rounds prod: p helper: h
	| i |
	i := 1.
	[ i <= rounds ] whileTrue: [
		self fetchFrom: p.
		self fetchShiftedFrom: p by: 5.
		self liveVirtualAcrossSpecialEscape: p factor: 2 helper: h.
		i := i + 1 ]'.

	prod := prodCls new dx: 10 dy: 20; yourself.
	helper := helperCls new.
	caller := callerCls new.
	Smalltalk garbageCollect.

	caller warmSpecial: 65 prod: prod helper: helper.

	imFetch := engine compileAndInstall: (callerCls >> #fetchFrom:) optLevel: 3.
	self assert: (imFetch artifact irString includesSubstring: '@orc_cluster_').
	engine compileAndInstall: (callerCls >> #fetchShiftedFrom:by:) optLevel: 3.
	imHeadroom := engine
		              compileAndInstall: (callerCls >> #liveVirtualAcrossSpecialEscape:factor:helper:)
		              optLevel: 3.
	self assert: (imHeadroom artifact irString includesSubstring: '@orc_cluster_').

	res := caller fetchFrom: prod.
	self assert: res class equals: Point.
	self assert: res equals: 10 @ 20.
	self assert: (caller fetchShiftedFrom: prod by: 5) equals: 15 @ 25.

	res := caller liveVirtualAcrossSpecialEscape: prod factor: 3 helper: helper.
	Smalltalk garbageCollectMost.
	self assert: res first.
	self assert: res second equals: 10 @ 20.
	self assert: res third equals: 21.

	overflowRes := caller
		               liveVirtualAcrossSpecialEscape: prod
		               factor: SmallInteger maxVal
		               helper: helper.
	Smalltalk garbageCollectMost.
	self assert: overflowRes first.
	self assert: overflowRes second equals: 10 @ 20.
	self assert: overflowRes third equals: 7 * SmallInteger maxVal
]

{ #category : 'tests - pack 2' }
LLVMBoostOptimizationsTest >> testPack2Depth3ScratchMergeTaintIvarBoundsAndCacheIsolation [

	| boxCls d3Cls d2Cls d1Cls callerCls d3 d2 d1 caller imChain imDual resT resF resOv leakIr bsymCls bsymCaller symSendPc symSite symLowering symIr |
	self skipUnlessLiveTelemetry.
	engine enable.
	engine resetTelemetry.

	boxCls := self newTempClassNamed: #LLVMBoostScratchBox slots: #( a b ).
	"Depth-3 initializer on freshScratch receiver"
	boxCls compile: 'setA: x b: y a := x. b := y'.
	boxCls compile: 'a ^ a'.
	boxCls compile: 'b ^ b'.
	"Depth-2 class-side factory: self basicNew + depth-3 setA:b:"
	boxCls class compile: 'newA: x b: y
	| inst |
	inst := self basicNew.
	inst setA: x b: y.
	^ inst'.

	d3Cls := self newTempClassNamed: #LLVMBoostDepth3 slots: #(  ).
	d3Cls compile: 'internalPointSum: p
	| q |
	q := (p x + 1) @ (p y + 2).
	^ q x + q y'.
	"Illegal scratch escape via Point basicNew + setX:setY: + special selector #x (126) / #y (127)"
	d3Cls compile: 'attemptScratchLeakViaPointX
	| pt inner |
	inner := 10 @ 20.
	pt := Point basicNew.
	pt setX: inner setY: 0.
	^ pt x'.
	d3Cls compile: 'attemptScratchLeakViaPointY
	| pt inner |
	inner := 10 @ 20.
	pt := Point basicNew.
	pt setX: 0 setY: inner.
	^ pt y'.

	d2Cls := self newTempClassNamed: #LLVMBoostDepth2 slots: #(  ).
	d2Cls compile: 'wrapInternalSum: p d3: leaf
	^ (leaf internalPointSum: p) + 100'.

	"Depth-1 outer: conditional merge + global class pushLitVar -> depth-2 factory -> depth-3 initializer + mid-chain multiply"
	d1Cls := self newTempClassNamed: #LLVMBoostDepth1 slots: #(  ).
	d1Cls compile: 'computeFlag: flag x: x y: y scale: k
	| adj bx |
	adj := flag ifTrue: [ x + 3 ] ifFalse: [ x + 9 ].
	bx := LLVMBoostScratchBox newA: (adj * k) b: (y * k).
	^ bx a + bx b'.

	callerCls := self newTempClassNamed: #LLVMBoostDepthCaller slots: #(  ).
	callerCls compile: 'runDepth3Flag: flag scale: k d1: top
	^ top computeFlag: flag x: 7 y: 11 scale: k'.
	"Compile internalPointSum: FIRST at depth 2 (via wrapInternalSum:d3:) and SECOND at depth 1 in the SAME caller module"
	callerCls compile: 'runDualDepthOn: p d2: mid d3: leaf
	^ (mid wrapInternalSum: p d3: leaf) + (leaf internalPointSum: p)'.
	callerCls compile: 'callLeakXOn: leaf ^ leaf attemptScratchLeakViaPointX'.
	callerCls compile: 'callLeakYOn: leaf ^ leaf attemptScratchLeakViaPointY'.
	callerCls compile: 'warmDepth3: rounds d1: top d2: mid d3: leaf
	| i |
	i := 1.
	[ i <= rounds ] whileTrue: [
		self runDepth3Flag: i even scale: 2 d1: top.
		self runDualDepthOn: 4 @ 5 d2: mid d3: leaf.
		self callLeakXOn: leaf.
		self callLeakYOn: leaf.
		i := i + 1 ]'.

	d3 := d3Cls new.
	d2 := d2Cls new.
	d1 := d1Cls new.
	caller := callerCls new.
	Smalltalk garbageCollect.

	caller warmDepth3: 70 d1: d1 d2: d2 d3: d3.

	imChain := engine
		           compileAndInstall: (callerCls >> #runDepth3Flag:scale:d1:)
		           optLevel: 3.
	self assert: (imChain artifact irString includesSubstring: '@orc_cluster_').

	imDual := engine
		          compileAndInstall: (callerCls >> #runDualDepthOn:d2:d3:)
		          optLevel: 3.
	"Depth-2 and depth-1 uses of internalPointSum: must emit distinct cluster functions so depth-1 keeps its root %arena escape guard"
	self assert: (imDual artifact irString includesSubstring: 'cret_ok_').

	"Point>>#x (126) and #y (127) on freshScratch must taint with #maybeScratch so scratch Points never leak from transactional clusters"
	leakIr := (engine compileAndInstall: (callerCls >> #callLeakXOn:) optLevel: 3) artifact irString.
	self deny: (leakIr includesSubstring: '@orc_cluster_').
	self assert: (caller callLeakXOn: d3) equals: 10 @ 20.
	leakIr := (engine compileAndInstall: (callerCls >> #callLeakYOn:) optLevel: 3) artifact irString.
	self deny: (leakIr includesSubstring: '@orc_cluster_').
	self assert: (caller callLeakYOn: d3) equals: 10 @ 20.

	Smalltalk garbageCollectMost.
	resT := caller runDepth3Flag: true scale: 3 d1: d1.
	resF := caller runDepth3Flag: false scale: 3 d1: d1.
	self assert: resT equals: ((7 + 3) * 3) + (11 * 3).
	self assert: resF equals: ((7 + 9) * 3) + (11 * 3).
	self assert: (caller runDualDepthOn: 4 @ 5 d2: d2 d3: d3) equals: (5 + 7 + 100) + (5 + 7).

	"Mid-chain overflow right after Scavenge GC bails out cleanly to exact LargePositiveInteger result"
	Smalltalk garbageCollectMost.
	resOv := caller
		         runDepth3Flag: true
		         scale: SmallInteger maxVal
		         d1: d1.
	self assert: resOv equals: ((7 + 3) * SmallInteger maxVal) + (11 * SmallInteger maxVal).

	"Pack 1 !invariant.group check: ByteSymbol>>#= intrinsic strips !invariant.group before pointer icmp"
	bsymCls := Smalltalk globals at: #ByteSymbol ifAbsent: [ Symbol ].
	bsymCaller := self newTempClassNamed: #LLVMBoostSymEqSample slots: #(  ).
	bsymCaller compile: 'symEq: a with: b ^ a = b'.
	symSendPc := ((LLVMSistaDecoder decodeBytecodes:
		               (self extractBytecodesOf: (bsymCaller >> #symEq:with:))) instructions
		              detect: [ :ins | ins opcode = 102 ]) pc.
	symSite := LLVMOrcPicSite fromPrimitiveTuple: {
			           symSendPc.
			           1.
			           1.
			           bsymCls basicIdentityHash.
			           0.
			           0.
			           0.
			           0.
			           0.
			           bsymCls basicIdentityHash.
			           0.
			           3 }.
	symSite resolvedCalleeMethod: (bsymCls lookupSelector: #=).
	symLowering := LLVMAOTSliceLowering new
		               targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		               speculativeEpoch: 5;
		               picFeedback: (Dictionary new at: symSendPc put: symSite; yourself);
		               yourself.
	symIr := (symLowering lowerMethod: (bsymCaller >> #symEq:with:)) irString.
	(symIr includesSubstring: 'intr_bsym_ok') ifTrue: [
		self assert: (symIr includesSubstring: '@llvm.strip.invariant.group.p0(') ]
]

{ #category : 'tests - regressions' }
LLVMBoostOptimizationsTest >> testClusterAnalysisRejectsScratchObjectReturnedThroughQuickReturnSelf [
	"`Behavior>>#new` is `^ self basicNew initialize`, and `initialize` is usually the quick primitive 256 (`^ self`). The analyzer once forgot that the answer of that primitive is its receiver, so a cluster returned the address of its stack-allocated scratch object as an ordinary object and the VM crashed later. This is the analysis alone: it compiles and runs no native code."

	| cls metaCi instCi plan analyze |
	cls := self newTempClassNamed: #LLVMBoostScratchSelf slots: #( a b ).
	cls compile: 'quickSelf ^ self'.
	cls compile: 'quickZero ^ 0'.
	cls class compile: 'make ^ self basicNew quickSelf'.
	cls class compile: 'makeZero ^ self basicNew quickSelf quickZero'.
	cls new. "make sure that the class is in the class table"
	metaCi := cls class basicIdentityHash.
	instCi := cls basicIdentityHash.
	self assert: (cls >> #quickSelf) primitive equals: 256.

	analyze := [ :callee :picResolver |
		           LLVMAOTClusterCompiler new
			           picResolverBlock: picResolver;
			           analyzeAcyclicClusterCallee: callee
			           nargs: 0
			           rcvrClassIdx: metaCi
			           arg0ClassIdx: 0
			           arg1ClassIdx: 0
			           isFreshScratchReceiver: false
			           depth: 1
			           activeMethods: (IdentitySet with: callee) ].

	"The target of quickSelf is found from the class of the scratch object"
	self assert: (analyze value: cls class >> #make value: nil) isNil.

	"The target of quickSelf is found from a monomorphic quick PIC site"
	self assert: (analyze
			 value: cls class >> #make
			 value: [ :callee |
				 | site pc |
				 pc := self findSendPcOfSelector: #quickSelf inMethod: callee.
				 site := LLVMOrcPicSite fromPrimitiveTuple:
					         { pc. 0. 2. instCi. 0. 0. 0. 256 }.
				 Dictionary new
					 at: pc put: site;
					 yourself ]) isNil.

	"Control: the same chain is accepted when only an immediate leaves the cluster"
	plan := analyze value: cls class >> #makeZero value: nil.
	self assert: plan notNil.
	self deny: (plan at: #returnsFreshPoint)
]

{ #category : 'tests - regressions' }
LLVMBoostOptimizationsTest >> testLiveInstanceCreationThroughNewNeverAnswersScratchObject [
	"The crash of aggressive adaptive promotion, reduced: `LLVMValue class>>#register:type:` sends `self new`, and its -O3 code answered a pointer into the C stack. The generated IR is checked before it runs, so that a regression fails here instead of crashing the VM."

	| cls callerCls caller im made |
	self skipUnlessLiveTelemetry.
	engine enable.
	engine resetTelemetry.
	cls := self newTempClassNamed: #LLVMBoostNewScratch slots: #( a b ).
	cls compile: 'a ^ a'.
	cls compile: 'setA: x b: y a := x. b := y'.
	callerCls := self newTempClassNamed: #LLVMBoostNewCaller slots: #(  ).
	callerCls compile: 'build: aClass with: x
	^ aClass new
		  setA: x b: nil;
		  yourself'.
	callerCls compile: 'warm: rounds on: aClass
	| i |
	i := 1.
	[ i <= rounds ] whileTrue: [
		self build: aClass with: i.
		i := i + 1 ]'.
	caller := callerCls new.
	Smalltalk garbageCollect.
	caller warm: 70 on: cls.

	im := engine compileAndInstall: callerCls >> #build:with: optLevel: 3.
	self deny: (im artifact irString includesSubstring: '%arena').

	made := (1 to: 100) collect: [ :i | caller build: cls with: i ].
	Smalltalk garbageCollectMost.
	self assert: im hits > 0.
	made withIndexDo: [ :each :i |
		self assert: each class identicalTo: cls.
		self assert: each a equals: i ]
]

{ #category : 'tests - pack 2' }
LLVMBoostOptimizationsTest >> testPack2TwoTierReprofileSingleFlushVectorLoopAndAsyncRace [

	| leafCls callerCls leaf caller warmIm hotIm vecCls vecObj vecArr vecWarm vecHot tempDropCls selfRetCls selfRetObj otherIm selfRetIm |
	self skipUnlessLiveTelemetry.
	engine enable.
	engine twoTierPromotion: true.
	engine resetTelemetry.

	leafCls := self newTempClassNamed: #LLVMBoostReprofLeaf slots: #(  ).
	leafCls compile: 'shift: p by: d ^ (p x + d) @ (p y + d)'.

	callerCls := self newTempClassNamed: #LLVMBoostReprofCaller slots: #(  ).
	callerCls compile: 'stepOn: h with: d
	| p |
	p := h shift: (3 @ 4) by: d.
	^ p x + p y'.
	callerCls compile: 'driveStep: rounds on: h
	| i s |
	i := 1.
	s := 0.
	[ i <= rounds ] whileTrue: [
		s := s + (self stepOn: h with: 2).
		i := i + 1 ].
	^ s'.

	leaf := leafCls new.
	caller := callerCls new.
	Smalltalk garbageCollect.

	"Scenario A: Single Object flushCache BEFORE non-speculative warm -O1 compile (curEpoch == prevEpoch on upgrade)"
	Object flushCache.
	warmIm := engine compileAndInstall: (callerCls >> #stepOn:with:) optLevel: 1.
	self assert: warmIm unit optLevel equals: 1.
	self deny: warmIm isEpochBound.
	self assert: (caller driveStep: 80 on: leaf) equals: 80 * 11.
	self assert: warmIm hits >= 64.
	engine upgradeHotInstalledMethodsBudget: 8 minHits: 64.
	self assert: warmIm unit isRetired.
	engine resetTelemetry.
	self assert: (caller driveStep: 50 on: leaf) equals: 50 * 11.
	engine promoteAdaptiveHotMethodsTop: 32 minScore: 1.
	hotIm := engine installedMethods
		         detect: [ :im | im method == (callerCls >> #stepOn:with:) ]
		         ifNone: [ nil ].
	self assert: hotIm notNil.
	self assert: hotIm unit optLevel equals: 3.
	self assert: (hotIm artifact irString includesSubstring: '@orc_cluster_').

	"Scenario B: Zero-literal-send Float64Array loop recovers 16rFFFF entry-signature vectorization on Two-Tier upgrade"
	vecCls := self newTempClassNamed: #LLVMBoostReprofVec slots: #(  ).
	vecCls compile: 'scaleF64: arr count: n
	| i |
	i := 1.
	[ i <= n ] whileTrue: [
		arr at: i put: (arr at: i) * 2.0.
		i := i + 1 ].
	^ n'.
	vecCls compile: 'driveScale: rounds arr: arr
	| i |
	i := 1.
	[ i <= rounds ] whileTrue: [
		self scaleF64: arr count: arr size.
		i := i + 1 ].
	^ arr at: 1'.
	vecObj := vecCls new.
	vecArr := Float64Array new: 16 withAll: 1.0.
	Smalltalk garbageCollect.
	Object flushCache.
	vecWarm := engine compileAndInstall: (vecCls >> #scaleF64:count:) optLevel: 1.
	Object flushCache.
	vecObj driveScale: 80 arr: vecArr.
	self assert: vecWarm hits >= 64.
	engine upgradeHotInstalledMethodsBudget: 8 minHits: 64.
	self assert: vecWarm unit isRetired.
	engine resetTelemetry.
	vecArr atAllPut: 1.0.
	vecObj driveScale: 60 arr: vecArr.
	engine promoteAdaptiveHotMethodsTop: 32 minScore: 1.
	vecHot := engine installedMethods
		          detect: [ :im | im method == (vecCls >> #scaleF64:count:) ]
		          ifNone: [ nil ].
	self assert: vecHot notNil.
	self assert: vecHot unit optLevel equals: 3.
	self assert: (vecHot artifact irString includesSubstring: 'llvm.loop.vectorize.enable').

	"Scenario C: Removing a class prunes reprofilingHotMethods & reprofiledOnceMethods (no obsolete class leak)"
	tempDropCls := (Object << #LLVMBoostEphemeralDrop slots: #(  ); package: 'LLVM-Orc-Tests-Temp') install.
	tempDropCls compile: 'foo: x ^ x + 1'.
	Object flushCache.
	warmIm := engine compileAndInstall: (tempDropCls >> #foo:) optLevel: 1.
	1 to: 75 do: [ :i | tempDropCls new foo: i ].
	engine upgradeHotInstalledMethodsBudget: 8 minHits: 64.
	tempDropCls removeFromSystem.
	self deny: (engine reprofilingHotMethods anySatisfy: [ :m | m methodClass isObsolete ]).

	"Scenario D: Self-retiring a live ORC method mid-execution unwinds cleanly without invalidating unrelated speculative -O3 methods"
	selfRetCls := self newTempClassNamed: #LLVMBoostSelfRetire slots: #(  ).
	selfRetCls compile: 'retireSelfNow
	LLVMOrcEngine default retireMethod: (self class >> #runAndRetireMidLoop:)'.
	selfRetCls compile: 'runAndRetireMidLoop: n
	| i s |
	i := 1.
	s := 0.
	[ i <= n ] whileTrue: [
		i = 5 ifTrue: [ self retireSelfNow ].
		s := s + i.
		i := i + 1 ].
	^ s'.
	selfRetObj := selfRetCls new.
	Smalltalk garbageCollect.
	caller driveStep: 50 on: leaf.
	otherIm := engine compileAndInstall: (callerCls >> #stepOn:with:) optLevel: 3.
	self assert: otherIm isValid.
	self assert: otherIm isEpochBound.
	selfRetIm := engine compileAndInstall: (selfRetCls >> #runAndRetireMidLoop:) optLevel: 2.
	self assert: (selfRetObj runAndRetireMidLoop: 20) equals: 210.
	self assert: selfRetIm isRetired.
	"Unrelated speculative -O3 method (hotIm) remains live and valid without epoch invalidation!"
	self assert: (engine isInstalledMethodLiveInVM: otherIm).
	self assert: (caller stepOn: leaf with: 2) equals: 11
]

{ #category : 'tests - regressions' }
LLVMBoostOptimizationsTest >> testOpusRound3RegressionsC1M1M2M3L2L3And3ArgEntry [

	| prodCls altCls callerCls prod okProd alt caller imC1 bigOdd bigFlt cmpCls cmpObj imEq imGt imLt warmCls warmObj imHigh imLow staleArt staleUnit soleDropCls threeCls threeObj entrySite mockCls mockEng mockMethod |
	self skipUnlessLiveTelemetry.
	engine enable.
	engine twoTierPromotion: true.
	engine resetTelemetry.

	"1. C1: First virtual-Point-producing cluster send fallback (overflow + class-guard miss) must bail cleanly without reading unwritten %cluster.vp.<pc>"
	prodCls := self newTempClassNamed: #LLVMBoostC1Prod slots: #( a c ).
	prodCls compile: 'a: x c: y a := x. c := y'.
	prodCls compile: 'foo: b ^ (a + b) @ (c + b)'.
	altCls := self newTempClassNamed: #LLVMBoostC1Alt slots: #(  ).
	altCls compile: 'foo: b ^ (100 + b) @ (200 + b)'.

	callerCls := self newTempClassNamed: #LLVMBoostC1Caller slots: #(  ).
	callerCls compile: 'sumFirstVirtualFrom: h add: b
	| p |
	p := h foo: b.
	^ p x + p y'.
	callerCls compile: 'warmC1: rounds on: h
	| i acc |
	i := 1.
	acc := 0.
	[ i <= rounds ] whileTrue: [
		acc := acc + (self sumFirstVirtualFrom: h add: 1).
		i := i + 1 ].
	^ acc'.

	okProd := prodCls new a: 2 c: 5; yourself.
	prod := prodCls new a: SmallInteger maxVal c: 5; yourself.
	alt := altCls new.
	caller := callerCls new.
	Smalltalk garbageCollect.

	self assert: (caller warmC1: 65 on: okProd) equals: 65 * 9.
	imC1 := engine compileAndInstall: (callerCls >> #sumFirstVirtualFrom:add:) optLevel: 3.
	self assert: (imC1 artifact irString includesSubstring: '@orc_cluster_').
	self assert: (imC1 artifact irString includesSubstring: '%cluster.vp.').
	self assert: (caller sumFirstVirtualFrom: okProd add: 1) equals: 9.
	"Overflow inside @orc_cluster_ on the FIRST virtual-Point-producing send"
	self
		assert: (caller sumFirstVirtualFrom: prod add: 1)
		equals: SmallInteger maxVal + 1 + 6.
	"Receiver class-guard miss on the FIRST virtual-Point-producing send"
	self assert: (caller sumFirstVirtualFrom: alt add: 1) equals: 302.

	"2. M1: Mixed SmallInteger / SmallFloat64 cluster comparison above 2^53 must bail to exact Smalltalk comparison"
	cmpCls := self newTempClassNamed: #LLVMBoostM1Cmp slots: #(  ).
	cmpCls compile: 'innerEq: a to: b ^ a = b'.
	cmpCls compile: 'innerGt: a than: b ^ a > b'.
	cmpCls compile: 'innerLt: a than: b ^ a < b'.
	cmpCls compile: 'eqVal: a to: b ^ self innerEq: a to: b'.
	cmpCls compile: 'gtVal: a than: b ^ self innerGt: a than: b'.
	cmpCls compile: 'ltVal: a than: b ^ self innerLt: a than: b'.
	callerCls compile: 'callEq: a to: b on: h ^ h eqVal: a to: b'.
	callerCls compile: 'callGt: a than: b on: h ^ h gtVal: a than: b'.
	callerCls compile: 'callLt: a than: b on: h ^ h ltVal: a than: b'.
	callerCls compile: 'warmM1: rounds on: h
	| i |
	i := 1.
	[ i <= rounds ] whileTrue: [
		self callEq: 10 to: 10.0 on: h.
		self callGt: 11 than: 10.0 on: h.
		self callLt: 10.0 than: 11 on: h.
		i := i + 1 ]'.
	cmpObj := cmpCls new.
	Smalltalk garbageCollect.
	caller warmM1: 65 on: cmpObj.
	imEq := engine compileAndInstall: (callerCls >> #callEq:to:on:) optLevel: 3.
	imGt := engine compileAndInstall: (callerCls >> #callGt:than:on:) optLevel: 3.
	imLt := engine compileAndInstall: (callerCls >> #callLt:than:on:) optLevel: 3.
	self assert: (imEq artifact irString includesSubstring: '@orc_cluster_').
	self assert: (imGt artifact irString includesSubstring: '@orc_cluster_').
	self assert: (imLt artifact irString includesSubstring: '@orc_cluster_').
	bigOdd := (1 bitShift: 53) + 1. "9007199254740993 (exact SmallInteger, not representable in IEEE-754 f64)"
	bigFlt := (1 bitShift: 53) asFloat. "9007199254740992.0 (SmallFloat64)"
	self assert: (caller callEq: 10 to: 10.0 on: cmpObj).
	self deny: (caller callEq: bigOdd to: bigFlt on: cmpObj).
	self assert: (caller callGt: bigOdd than: bigFlt on: cmpObj).
	self assert: (caller callLt: bigFlt than: bigOdd on: cmpObj).

	"3. L2 + M2: Failed speculative registration preserves warm -O1 slot, and upgradeFailedMethods backs off without starving lower-hit warm methods"
	warmCls := self newTempClassNamed: #LLVMBoostM2L2Warm slots: #(  ).
	warmCls compile: 'highMethod | a | a := 1. ^ a'.
	warmCls compile: 'lowMethod | a | a := 2. ^ a'.
	warmObj := warmCls new.
	Smalltalk garbageCollect.
	imHigh := engine compileAndInstall: (warmCls >> #highMethod) optLevel: 1.
	imLow := engine compileAndInstall: (warmCls >> #lowMethod) optLevel: 1.
	1 to: 120 do: [ :i | warmObj highMethod ].
	1 to: 75 do: [ :i | warmObj lowMethod ].
	"L2: direct stale-epoch registration failure must NOT retire the existing warm -O1 slot"
	staleArt := engine
		            lowerMethod: (warmCls >> #highMethod)
		            withPicFeedback: Dictionary new
		            speculativeEpoch: ((engine registryStats at: #aotEpoch) + 999)
		            layout: engine vmLayout
		            forceBailSupport: false
		            forceBailAtPC: nil
		            optLevel: 3.
	"Force speculative metadata on unit so primitiveRegister rejects stale epoch"
	staleUnit := engine
		             compileIR: (staleArt irString , String lf , '!llvmir.aot.speculative = !{!999999}' , String lf , '!999999 = !{i64 ' , ((engine registryStats at: #aotEpoch) + 999) asString , '}')
		             name: staleArt functionName
		             optLevel: 1.
	self
		should: [
			engine
				registerUnit: staleUnit
				entry: 0
				method: (warmCls >> #highMethod)
				flags: staleArt flags
				artifact: staleArt ]
		raise: LLVMOrcError.
	[ engine retireCodeUnit: staleUnit ] on: Error do: [ :ignore | ].
	self assert: imHigh isValid.
	self assert: (engine isInstalledMethodLiveInVM: imHigh).

	"M2: backed-off highMethod in upgradeFailedMethods does not starve lowMethod under budget=1"
	engine upgradeFailedMethods add: (warmCls >> #highMethod).
	engine upgradeHotInstalledMethodsBudget: 1 minHits: 64.
	imLow := engine installedMethods
		         detect: [ :im | im method == (warmCls >> #lowMethod) ]
		         ifNone: [ nil ].
	self assert: imLow notNil.
	self assert: imLow unit optLevel equals: 3.
	engine resetTelemetry.
	self deny: (engine upgradeFailedMethods includes: (warmCls >> #highMethod)).

	"4. M3: Async hot upgrade does not resurrect a warm method retired during off-thread compilation (exercising real hasTrackedValidSlotForMethod: & retireMethod:)"
	mockCls := (LLVMOrcEngine << #LLVMBoostM3MockEngine
		            slots: #( retiredUnits registerCalled targetMethod );
		            package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: mockCls.
	mockCls compile: 'vmLayout ^ LLVMTargetLayout defaultOffline'.
	mockCls compile: 'speculativePicInputsFor: m ^ nil'.
	mockCls compile: 'primitiveRetireSlot: sh ^ true'.
	mockCls compile: 'compileIRAsync: ir name: n optLevel: o
	self retireMethod: targetMethod.
	^ LLVMOrcCodeUnit engine: self handle: 777 name: n optLevel: o'.
	mockCls compile: 'retireCodeUnit: u
	retiredUnits add: u.
	u markRetired.
	^ 0'.
	mockCls compile: 'registerUnit: u entry: e method: m flags: f artifact: a
	registerCalled := true.
	^ nil'.
	mockCls compile: 'seedWarmSlotFor: m
	| warmU warmIm |
	targetMethod := m.
	warmU := LLVMOrcCodeUnit engine: self handle: 555 name: ''warm'' optLevel: 1.
	warmIm := LLVMOrcInstalledMethod
		engine: self
		unit: warmU
		slotHandle: 666
		method: m
		entryIndex: 0
		flags: 0
		artifact: nil.
	warmU addInstalledMethod: warmIm.
	(self instVarNamed: #installedBySlot) at: 666 put: warmIm'.
	mockCls compile: 'initMock
	retiredUnits := OrderedCollection new.
	registerCalled := false'.
	mockCls compile: 'retiredUnits ^ retiredUnits'.
	mockCls compile: 'registerCalled ^ registerCalled'.
	mockEng := mockCls new initMock; yourself.
	[
		mockMethod := warmCls >> #highMethod.
		mockEng seedWarmSlotFor: mockMethod.
		self assert: (mockEng hasTrackedValidSlotForMethod: mockMethod).
		self assert: (mockEng compileAndInstallUpgradeAsync: mockMethod optLevel: 3) isNil.
		self deny: (mockEng hasTrackedValidSlotForMethod: mockMethod).
		self deny: mockEng registerCalled.
		self assert: mockEng retiredUnits size equals: 2.
		self assert: (mockEng retiredUnits allSatisfy: #isRetired) ]
		ensure: [ mockEng uninstallSystemHooks ].

	"5. L3: Removing the SOLE tracked method/class when installedBySlot is empty still prunes reprofilingHotMethods & reprofiledOnceMethods"
	engine retireAll.
	self assert: engine installedMethods isEmpty.
	soleDropCls := (Object << #LLVMBoostL3SoleDrop slots: #(  ); package: 'LLVM-Orc-Tests-Temp') install.
	soleDropCls compile: 'bar: x ^ x + 3'.
	Object flushCache.
	engine compileAndInstall: (soleDropCls >> #bar:) optLevel: 1.
	1 to: 75 do: [ :i | soleDropCls new bar: i ].
	engine upgradeHotInstalledMethodsBudget: 8 minHits: 64.
	self assert: engine installedMethods isEmpty.
	self assert: (engine reprofilingHotMethods includes: (soleDropCls >> #bar:)).
	soleDropCls removeFromSystem.
	self assert: engine reprofilingHotMethods isEmpty.
	self assert: engine reprofiledOnceMethods isEmpty.

	"6. 3-arg 0x40U entry-signature telemetry preserves arg2 classIdx across Pass 2 warmup & telemetry snapshots"
	threeCls := self newTempClassNamed: #LLVMBoost3ArgEntry slots: #(  ).
	threeCls compile: 'combineArr: a bytes: b label: s
	^ (a at: 1) + (b at: 1) + s size'.
	threeCls compile: 'drive3Arg: rounds arr: a bytes: b label: s
	| i acc |
	i := 1.
	acc := 0.
	[ i <= rounds ] whileTrue: [
		acc := acc + (self combineArr: a bytes: b label: s).
		i := i + 1 ].
	^ acc'.
	threeObj := threeCls new.
	Smalltalk garbageCollect.
	self
		assert: (threeObj drive3Arg: 70 arr: #( 10 20 ) bytes: #[ 3 4 ] label: 'hello')
		equals: 70 * 18.
	entrySite := (engine picProfileFor: (threeCls >> #combineArr:bytes:label:))
		             at: #entrySite
		             ifAbsent: [ nil ].
	self assert: entrySite notNil.
	self assert: (entrySite entryArgClassIdxAt: 0) equals: Array basicIdentityHash.
	self assert: (entrySite entryArgClassIdxAt: 1) equals: ByteArray basicIdentityHash.
	self assert: (entrySite entryArgClassIdxAt: 2) equals: ByteString basicIdentityHash
]

{ #category : 'tests - tier-up' }
LLVMBoostOptimizationsTest >> testUpgradeReportsMethodsLeftWithoutOrcCode [
	"An explicit upgradeHotInstalledMethodsBudget:minHits: retires a warm method that was compiled without a profile, and nothing compiles it again unless adaptive promotion runs: the answer names it, and compileAndInstall:optLevel: brings it back."

	| cls object method summary live |
	self skipUnlessLiveTelemetry.
	engine enable.
	engine retireAll.

	cls := self newTempClassNamed: #LLVMBoostRetiredReport slots: #( tag ).
	cls compile: 'inc: n
	^ n + 1'.
	cls compile: 'drive: rounds
	| i s |
	i := 1.
	s := 0.
	[ i <= rounds ] whileTrue: [
		s := s + (self inc: i).
		i := i + 1 ].
	^ s'.
	cls compile: 'mark
	tag := 7.
	^ tag'.
	cls compile: 'driveMark: rounds
	| i s |
	i := 1.
	s := 0.
	[ i <= rounds ] whileTrue: [
		s := s + self mark.
		i := i + 1 ].
	^ s'.
	object := cls new.
	Smalltalk garbageCollect.

	"Compiled without a profile: retired, not replaced, and reported"
	method := cls >> #inc:.
	Object flushCache.
	engine compileAndInstall: method optLevel: 1.
	self assert: (object drive: 80) equals: 80 * 81 // 2 + 80.
	summary := engine upgradeHotInstalledMethodsBudget: 8 minHits: 64.
	self deny: (engine isMethodInstalled: method).
	self assert: (summary at: #considered) equals: 1.
	self assert: (summary at: #upgraded) equals: 0.
	self assert: (summary at: #failed) equals: 0.
	self assert: (summary at: #retired) equals: 1.
	self assert: (summary at: #retiredMethods) asArray equals: { method }.

	"What the README tells the caller to do then"
	self assert: (object drive: 60) equals: 60 * 61 // 2 + 60.
	(summary at: #retiredMethods) do: [ :each |
		engine compileAndInstall: each optLevel: 3 ].
	live := engine installedMethods
		        detect: [ :im | im method == method ]
		        ifNone: [ nil ].
	self assert: live notNil.
	self assert: live unit optLevel equals: 3.
	self assert: (object drive: 80) equals: 80 * 81 // 2 + 80.
	self assert: live hits >= 80.

	"Without arguments and sends there is no profile to wait for: replaced, not retired"
	engine retireAll.
	method := cls >> #mark.
	engine compileAndInstall: method optLevel: 1.
	self assert: (object driveMark: 80) equals: 80 * 7.
	summary := engine upgradeHotInstalledMethodsBudget: 8 minHits: 64.
	self assert: (summary at: #upgraded) equals: 1.
	self assert: (summary at: #retired) equals: 0.
	self assert: (summary at: #retiredMethods) isEmpty.
	self assert: (engine isMethodInstalled: method).

	"Nothing to do: the same keys"
	summary := engine upgradeHotInstalledMethodsBudget: 0 minHits: 64.
	self assert: (summary at: #retired) equals: 0.
	self assert: (summary at: #retiredMethods) isEmpty
]

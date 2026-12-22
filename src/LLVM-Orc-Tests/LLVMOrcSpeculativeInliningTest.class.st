"
I verify Milestone 2 Stage 1B speculative monomorphic PIC lowering (`MONO_QUICK` and pure-leaf `MONO_PURE`), GC-invariant `literalHashFor:` twin-bytecode disambiguation, automatic PIC receiver/arg unboxing, `!llvmir.aot.speculative` metadata gating, ABI v1/v2 layout validation, and live ORC correctness/invalidation/overflow fallback.
"
Class {
	#name : 'LLVMOrcSpeculativeInliningTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasAutoCompileOnIdle',
		'wasUseSpeculative'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMOrcSpeculativeInliningTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

	| envVal pathEnv homeDir fallbackCandidate |
	envVal := OSEnvironment current at: envVarName ifAbsent: [ nil ].
	(envVal notNil and: [ envVal isNotEmpty and: [ envVal asFileReference isFile ] ]) ifTrue: [
		^ envVal ].
	pathEnv := OSEnvironment current at: 'PATH' ifAbsent: [ '' ].
	(pathEnv splitOn: $:) do: [ :dir |
		dir isNotEmpty ifTrue: [
			| candidate |
			candidate := dir asFileReference / toolName.
			candidate isFile ifTrue: [ ^ candidate fullName ] ] ].
	homeDir := OSEnvironment current at: 'HOME' ifAbsent: [ nil ].
	(homeDir notNil and: [ homeDir isNotEmpty ]) ifTrue: [
		fallbackCandidate := homeDir asFileReference / '.local' / 'opt' / 'llvm-23.1.7' / 'bin'
		                     / toolName.
		fallbackCandidate isFile ifTrue: [ ^ fallbackCandidate fullName ] ].
	^ nil
]

{ #category : 'helpers' }
LLVMOrcSpeculativeInliningTest >> extractBytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'helpers' }
LLVMOrcSpeculativeInliningTest >> findSendPcOfSelector: aSelector inMethod: aCompiledMethod [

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
LLVMOrcSpeculativeInliningTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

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
LLVMOrcSpeculativeInliningTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'running' }
LLVMOrcSpeculativeInliningTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasUseSpeculative := engine useSpeculativePicFeedback.
	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false.
	engine useSpeculativePicFeedback: true
]

{ #category : 'helpers' }
LLVMOrcSpeculativeInliningTest >> skipUnlessLiveTelemetry [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine isTelemetrySupported ifFalse: [
		self skip: 'Loaded LLVMOrcPlugin/VM does not support Pass 2 telemetry primitives' ]
]

{ #category : 'running' }
LLVMOrcSpeculativeInliningTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].
	engine autoCompilePragmas: wasAutoCompile == true.
	engine autoTierUp: wasAutoTierUp == true.
	engine useSpeculativePicFeedback: wasUseSpeculative == true.
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine enable: wasEnabled == true ] on: Error do: [ :ignore | ] ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'helpers' }
LLVMOrcSpeculativeInliningTest >> verifyIRWithOptAndLlcIfAvailable: irString triples: triplesArray label: labelString [
	"When opt/llc are on PATH (or $HOME/.local/opt/llvm-23.1.7/bin), verify irString with opt -passes=verify, opt -O3, and llc."

	| optBin llcBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	optBin ifNil: [ ^ nil ].

	tmpDir := FileLocator temp / ('llvm_spec_test_' , labelString , '_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		llFile := tmpDir / 'input.ll'.
		optFile := tmpDir / 'opt.ll'.
		errFile := tmpDir / 'stderr.txt'.
		llFile writeStreamDo: [ :s | s nextPutAll: irString ].

		rc := self runShellCommand:
			      '"' , optBin , '" -passes=verify -disable-output "' , llFile fullName
			      , '" 2>"' , errFile fullName , '"'.
		rc ifNil: [ ^ nil ].
		self
			assert: rc = 0
			description: 'opt -passes=verify failed for ' , labelString , ': '
				, (errFile exists ifTrue: [ errFile contents ] ifFalse: [ '' ]).

		rc := self runShellCommand:
			      '"' , optBin , '" -passes=''default<O3>'' -S "' , llFile fullName
			      , '" -o "' , optFile fullName , '" 2>"' , errFile fullName , '"'.
		self
			assert: rc = 0
			description: 'opt -O3 failed for ' , labelString , ': '
				, (errFile exists ifTrue: [ errFile contents ] ifFalse: [ '' ]).

		(llcBin notNil and: [ triplesArray isNotEmpty ]) ifTrue: [
			triplesArray do: [ :triple |
				| objFile llcCmd |
				objFile := tmpDir / ('out_' , (triple copyReplaceAll: '-' with: '_') , '.o').
				llcCmd := '"' , llcBin , '" -mtriple=' , triple , ' -O2 -filetype=obj "'
				          , optFile fullName , '" -o "' , objFile fullName , '" 2>"'
				          , errFile fullName , '"'.
				rc := self runShellCommand: llcCmd.
				self
					assert: rc = 0
					description: 'llc failed for ' , labelString , ' (' , triple , '): '
						, (errFile exists ifTrue: [ errFile contents ] ifFalse: [ '' ]) ] ].
		^ optFile contents ]
		ensure: [
			[ tmpDir ensureDeleteAll ] on: Error do: [ :ignore | ] ]
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testLiteralHashDistinguishesTwinBytecodeMethods [

	| clsA clsB mTwinA mTwinB mTwinOtherCls mPragmaA mPragmaB mImms keyA keyB hA hB hOther hPA hPB hImm resolvedA resolvedB resolvedOther site9 site8 layoutV2 intsV2 intsV3 |
	clsA := self newTempClassNamed: #LLVMSpecTwinFixtureA slots: #().
	clsB := self newTempClassNamed: #LLVMSpecTwinFixtureB slots: #().
	clsA compile: 'helperA ^ 111'.
	clsA compile: 'helperB ^ 222'.
	clsA compile: 'twinA ^ self helperA'.
	clsA compile: 'twinB ^ self helperB'.
	clsB compile: 'helperA ^ 333'.
	clsB compile: 'twinA ^ self helperA'.
	clsA compile: 'pragmaTwinA
	<llvmAot>
	^ self helperA'.
	clsA compile: 'pragmaTwinB
	<llvmAot>
	^ self helperB'.
	clsA compile: 'immLiterals
	^ { -1. 42. $Z. 0.0. -0.0. 1.5. -2.25 }'.

	mTwinA := clsA >> #twinA.
	mTwinB := clsA >> #twinB.
	mTwinOtherCls := clsB >> #twinA.
	mPragmaA := clsA >> #pragmaTwinA.
	mPragmaB := clsA >> #pragmaTwinB.
	mImms := clsA >> #immLiterals.

	"Twin methods share the exact 3-tuple (headerOop, fnv1a64, bcLen) key!"
	keyA := engine methodKeyFor: mTwinA.
	keyB := engine methodKeyFor: mTwinB.
	self assert: keyA equals: keyB.
	self assert: (engine methodKeyFor: mTwinOtherCls) equals: keyA.

	"GC-invariant literalHashFor: cleanly distinguishes all of them!"
	hA := engine literalHashFor: mTwinA.
	hB := engine literalHashFor: mTwinB.
	hOther := engine literalHashFor: mTwinOtherCls.
	hPA := engine literalHashFor: mPragmaA.
	hPB := engine literalHashFor: mPragmaB.
	hImm := engine literalHashFor: mImms.

	self assert: hA > 0.
	self assert: hB > 0.
	self assert: hOther > 0.
	self assert: hPA > 0.
	self assert: hPB > 0.
	self assert: hImm > 0.
	self deny: hA = hB.
	self deny: hA = hOther.
	self deny: hB = hOther.
	self deny: hPA = hPB.

	"Deterministic across garbage collection"
	Smalltalk garbageCollect.
	self assert: (engine literalHashFor: mTwinA) equals: hA.
	self assert: (engine literalHashFor: mTwinB) equals: hB.
	self assert: (engine literalHashFor: mTwinOtherCls) equals: hOther.
	self assert: (engine literalHashFor: mImms) equals: hImm.

	"resolveCompiledMethodForHeader:hash:bcLen:litHash: disambiguates exact CompiledMethod with zero collisions"
	resolvedA := engine
		             resolveCompiledMethodForHeader: (keyA at: 1)
		             hash: (keyA at: 2)
		             bcLen: (keyA at: 3)
		             litHash: hA.
	resolvedB := engine
		             resolveCompiledMethodForHeader: (keyB at: 1)
		             hash: (keyB at: 2)
		             bcLen: (keyB at: 3)
		             litHash: hB.
	resolvedOther := engine
		                 resolveCompiledMethodForHeader: (keyA at: 1)
		                 hash: (keyA at: 2)
		                 bcLen: (keyA at: 3)
		                 litHash: hOther.
	self assert: resolvedA identicalTo: mTwinA.
	self assert: resolvedB identicalTo: mTwinB.
	self assert: resolvedOther identicalTo: mTwinOtherCls.

	"LLVMOrcPicSite supports 9-element tuples (calleeLitHash) and backward-compatible 8-element tuples (default 0)"
	site9 := LLVMOrcPicSite fromPrimitiveTuple: { 4. 0. 1. clsA basicIdentityHash. (keyB at: 1). (keyB at: 2). (keyB at: 3). 0. hB }.
	self assert: site9 calleeLitHash equals: hB.
	self assert: (site9 resolveCalleeUsing: engine) identicalTo: mTwinB.
	site8 := LLVMOrcPicSite fromPrimitiveTuple: { 4. 0. 1. clsA basicIdentityHash. (keyA at: 1). (keyA at: 2). (keyA at: 3). 0 }.
	self assert: site8 calleeLitHash equals: 0.

	"SmallFloat64 immediate Oop encoding sanity check (+0.0 -> 4, -0.0 -> 12, 1.0 -> 16r7F00000000000004)"
	self assert: (LLVMAOTRuntimeABI smallFloat64OopFor: 0.0) equals: 4.
	self assert: (LLVMAOTRuntimeABI smallFloat64OopFor: -0.0) equals: 12.
	self assert: (LLVMAOTRuntimeABI smallFloat64OopFor: 1.0) equals: 16r7F00000000000004.

	"Bug #1 regression check: LLVMTargetLayout accepts ABI v1 and v2 with exact FNV-1a hash, rejects ABI v3"
	self assert: LLVMTargetLayout supportedAbiVersions equals: #( 1 2 ).
	intsV2 := #( 2 8 1 1 0 520 48 64
		40 0 16 8 24 48
		192 200 208 216 224
		416 424 432
		440 444 448 456 460 464
		280 468 16rFFFFFFFF
		7 64 ) copy.
	layoutV2 := LLVMTargetLayout fromPrimitiveResult: { intsV2. #( 'llvmir_rt_aot_events' ) }.
	self assert: layoutV2 abiVersion equals: 2.
	intsV2 at: 5 put: layoutV2 computedLayoutHash.
	layoutV2 := LLVMTargetLayout fromPrimitiveResult: { intsV2. #( 'llvmir_rt_aot_events' ) }.
	layoutV2 validateStrictLiveLayout.
	intsV3 := intsV2 copy.
	intsV3 at: 1 put: 3.
	self should: [ LLVMTargetLayout fromPrimitiveResult: { intsV3. #( 'llvmir_rt_aot_events' ) } ] raise: LLVMOrcError
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testSpeculativeMonoQuickIvarEmitsEpochAndClassGuardAndInlinesLoad [

	| cls callerCm sendPc rcvrCi picSite picMap lowering artifact ir ctxSite immSite |
	cls := self newTempClassNamed: #LLVMSpecMonoQuickFixture slots: #( #val #other ).
	cls compile: 'val ^ val'.
	cls compile: 'other ^ other'.
	cls compile: 'sumTwice: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + self val + self other.
		i := i + 1 ].
	^ acc'.

	self assert: (cls >> #val) primitive equals: 264.
	self assert: (cls >> #other) primitive equals: 265.

	callerCm := cls >> #sumTwice:.
	sendPc := self findSendPcOfSelector: #val inMethod: callerCm.
	rcvrCi := cls basicIdentityHash.

	picSite := LLVMOrcPicSite fromPrimitiveTuple: { sendPc. 0. 2. rcvrCi. 0. 0. 0. 264. 0 }.
	picMap := Dictionary new
		          at: sendPc put: picSite;
		          yourself.

	lowering := LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: picMap;
		            speculativeEpoch: 42;
		            yourself.
	artifact := lowering lowerMethod: callerCm.
	ir := artifact irString.

	self assert: artifact usedSpeculation.
	self assert: artifact speculativeEpoch equals: 42.
	self assert: (ir includesSubstring: '!llvmir.aot.speculative = !{!').
	self assert: (ir includesSubstring: '!{i64 42}').
	self assert: (ir includesSubstring: 'icmp eq i64 ').
	self assert: (ir includesSubstring: ', 42').
	self assert: (ir includesSubstring: 'icmp eq i32 ').
	self assert: (ir includesSubstring: ', ' , rcvrCi asString).
	self assert: (ir includesSubstring: 'spec_qk').
	self assert: (ir includesSubstring: 'spec_fb').
	self assert: (ir includesSubstring: '@orc_send_probe').

	"Context married slots (264..266 on classIndex 36) and immediate receivers on ivar loads MUST be rejected"
	ctxSite := LLVMOrcPicSite fromPrimitiveTuple: #( 0 0 2 36 0 0 0 264 0 ).
	self deny: (LLVMAOTSpeculativeInliner isEligibleQuickSite: ctxSite nargs: 0).
	immSite := LLVMOrcPicSite fromPrimitiveTuple: #( 0 0 2 1 0 0 0 264 0 ).
	self deny: (LLVMAOTSpeculativeInliner isEligibleQuickSite: immSite nargs: 0).

	"Verify IR passes opt -passes=verify, opt -O3, and llc (x86_64 + aarch64)"
	self
		verifyIRWithOptAndLlcIfAvailable: ir
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'mono_quick_ivar'
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testSpeculativeMonoPureLeafCalleeInlinesAndFallsBackOnOverflow [

	| cls calleeAdd calleeBranch callerCm pcAdd pcBranch rcvrCi siteAdd siteBranch picMap lowering artifact ir unboxCm unboxPc unboxSite unboxArt unboxIr |
	cls := self newTempClassNamed: #LLVMSpecMonoPureFixture slots: #( #bias ).
	cls compile: 'addWithBias: x
	^ x + bias + 3'.
	cls compile: 'clampedDouble: x
	^ x < 10
		ifTrue: [ x * 2 ]
		ifFalse: [ x - 1 ]'.
	cls compile: 'runLeafs: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := self addWithBias: acc.
		acc := self clampedDouble: acc.
		i := i + 1 ].
	^ acc'.
	cls compile: 'unboxCandidate: x
	| acc i |
	acc := 0.
	i := 1.
	[ i <= x ] whileTrue: [
		acc := acc + (x min: 50).
		i := i + 1 ].
	^ acc'.

	calleeAdd := cls >> #addWithBias:.
	calleeBranch := cls >> #clampedDouble:.
	callerCm := cls >> #runLeafs:.
	rcvrCi := cls basicIdentityHash.

	self assert: (LLVMAOTSpeculativeInliner
			 isEligibleForSpeculativeLeafInline: calleeAdd
			 nargs: 1
			 rcvrClassIdx: rcvrCi).
	self assert: (LLVMAOTSpeculativeInliner
			 isEligibleForSpeculativeLeafInline: calleeBranch
			 nargs: 1
			 rcvrClassIdx: rcvrCi).

	pcAdd := self findSendPcOfSelector: #addWithBias: inMethod: callerCm.
	pcBranch := self findSendPcOfSelector: #clampedDouble: inMethod: callerCm.
	siteAdd := LLVMOrcPicSite fromPrimitiveTuple: {
			           pcAdd.
			           1.
			           1.
			           rcvrCi.
			           0.
			           0.
			           0.
			           0.
			           (LLVMAOTRuntimeABI literalHashForMethod: calleeAdd) }.
	siteAdd resolvedCalleeMethod: calleeAdd.
	siteBranch := LLVMOrcPicSite fromPrimitiveTuple: {
			              pcBranch.
			              1.
			              1.
			              rcvrCi.
			              0.
			              0.
			              0.
			              0.
			              (LLVMAOTRuntimeABI literalHashForMethod: calleeBranch) }.
	siteBranch resolvedCalleeMethod: calleeBranch.

	picMap := Dictionary new
		          at: pcAdd put: siteAdd;
		          at: pcBranch put: siteBranch;
		          yourself.

	lowering := LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: picMap;
		            speculativeEpoch: 99;
		            yourself.
	artifact := lowering lowerMethod: callerCm.
	ir := artifact irString.

	self assert: artifact usedSpeculation.
	self assert: artifact speculativeEpoch equals: 99.
	self assert: (ir includesSubstring: '!llvmir.aot.speculative = !{!').
	self assert: (ir includesSubstring: '!{i64 99}').
	self assert: (ir includesSubstring: 'spec_inl').
	self assert: (ir includesSubstring: 'spec_fb').
	self assert: (ir includesSubstring: '@llvm.sadd.with.overflow.i64').
	self assert: (ir includesSubstring: '@llvm.smul.with.overflow.i64').
	self assert: (ir includesSubstring: '@llvm.ssub.with.overflow.i64').
	self assert: (ir includesSubstring: '@orc_send_probe').

	"Verify IR passes opt -passes=verify, opt -O3, and llc (x86_64 + aarch64)"
	self
		verifyIRWithOptAndLlcIfAvailable: ir
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'mono_pure_leaf'.

	"Also verify automatic SmallInteger argument unboxing from monomorphic PIC feedback (zero pragma!)"
	unboxCm := cls >> #unboxCandidate:.
	unboxPc := self findSendPcOfSelector: #min: inMethod: unboxCm.
	unboxSite := LLVMOrcPicSite fromPrimitiveTuple: { unboxPc. 1. 1. 1. 0. 0. 0. 0. 0 }.
	unboxArt := (LLVMAOTSliceLowering new
		             targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		             picFeedback: (Dictionary new at: unboxPc put: unboxSite; yourself);
		             speculativeEpoch: 5;
		             yourself) lowerMethod: unboxCm.
	unboxIr := unboxArt irString.
	self assert: (unboxIr includesSubstring: 'v1_pc_0_entry').
	self
		verifyIRWithOptAndLlcIfAvailable: unboxIr
		triples: #( 'x86_64-unknown-linux-gnu' )
		label: 'pic_auto_unbox'
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testSpeculativeRejectsSideEffectingOrPointerLiteralCallees [

	| cls rcvrCi callerCm sendPc site lowering artifact |
	cls := self newTempClassNamed: #LLVMSpecRejectFixture slots: #( #val ).
	cls compile: 'writeIvar: x
	val := x.
	^ x'.
	cls compile: 'pointerString: x
	^ ''hello'''.
	cls compile: 'boxedFloatLit: x
	^ 1.0e100'.
	cls compile: 'nestedSend: x
	^ self helper: x'.
	cls compile: 'helper: x ^ x + 1'.
	cls compile: 'withLoop: n
	| i |
	i := 0.
	[ i < n ] whileTrue: [ i := i + 1 ].
	^ i'.
	cls compile: 'allocArray: x
	^ { x }'.
	cls compile: 'readContext: x
	^ thisContext'.
	cls compile: 'readIvar: x
	^ val + x'.
	cls compile: 'tooLong: x
	| a b c d |
	a := x + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8.
	b := a + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8.
	c := b + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8.
	d := c + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8.
	^ a + b + c + d'.
	cls compile: 'callBad: x
	^ self writeIvar: x'.

	rcvrCi := cls basicIdentityHash.

	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #writeIvar:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #pointerString:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #boxedFloatLit:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #nestedSend:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #withLoop:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #allocArray:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #readContext:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #tooLong:) nargs: 1 rcvrClassIdx: rcvrCi).

	"Ivar-reading leaf is eligible on normal class, but MUST be rejected on Context (classIndex 36) or immediate (classIndex 1)"
	self assert: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #readIvar:) nargs: 1 rcvrClassIdx: rcvrCi).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #readIvar:) nargs: 1 rcvrClassIdx: 36).
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeLeafInline: (cls >> #readIvar:) nargs: 1 rcvrClassIdx: 1).

	"Lowering with an ineligible callee produces zero speculation metadata"
	callerCm := cls >> #callBad:.
	sendPc := self findSendPcOfSelector: #writeIvar: inMethod: callerCm.
	site := LLVMOrcPicSite fromPrimitiveTuple: {
			        sendPc.
			        1.
			        1.
			        rcvrCi.
			        0.
			        0.
			        0.
			        0.
			        (LLVMAOTRuntimeABI literalHashForMethod: (cls >> #writeIvar:)) }.
	site resolvedCalleeMethod: (cls >> #writeIvar:).
	lowering := LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: (Dictionary new at: sendPc put: site; yourself);
		            speculativeEpoch: 11;
		            yourself.
	artifact := lowering lowerMethod: callerCm.
	self deny: artifact usedSpeculation.
	self assert: artifact speculativeEpoch isNil.
	self deny: (artifact irString includesSubstring: '!llvmir.aot.speculative')
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testSpeculativeEmitsMetadataOnlyWhenUsed [

	| cls cm sendPc artPlain polySite emptySite artPoly offlineIr |
	cls := self newTempClassNamed: #LLVMSpecMetaGateFixture slots: #().
	cls compile: 'leaf: x ^ x + 2'.
	cls compile: 'caller: x ^ self leaf: x'.
	cm := cls >> #caller:.
	sendPc := self findSendPcOfSelector: #leaf: inMethod: cm.

	"1. No picFeedback -> no !llvmir.aot.speculative"
	artPlain := (LLVMAOTSliceLowering new
		             targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		             yourself) lowerMethod: cm.
	self deny: artPlain usedSpeculation.
	self assert: artPlain speculativeEpoch isNil.
	self deny: (artPlain irString includesSubstring: '!llvmir.aot.speculative').

	"2. Polymorphic / empty PIC sites -> no !llvmir.aot.speculative"
	polySite := LLVMOrcPicSite fromPrimitiveTuple: { sendPc. 1. 4. 0. 0. 0. 0. 0. 0 }.
	emptySite := LLVMOrcPicSite fromPrimitiveTuple: { sendPc + 1. 1. 0. 0. 0. 0. 0. 0. 0 }.
	artPoly := (LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: (Dictionary new
				             at: sendPc put: polySite;
				             at: sendPc + 1 put: emptySite;
				             yourself);
		            speculativeEpoch: 7;
		            yourself) lowerMethod: cm.
	self deny: artPoly usedSpeculation.
	self assert: artPoly speculativeEpoch isNil.
	self deny: (artPoly irString includesSubstring: '!llvmir.aot.speculative').

	"3. Offline static AOT batch compiler never emits !llvmir.aot.speculative"
	offlineIr := LLVMAOTProfileCompiler
		             compileMethods: { cm }
		             targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self deny: (offlineIr includesSubstring: '!llvmir.aot.speculative')
]

{ #category : 'tests - live' }
LLVMOrcSpeculativeInliningTest >> testLiveSpeculativeQuickAndPureInlineCorrectnessPolymorphicFallbackAndOverflow [

	| clsA clsB clsDriver objA objB driver callerCm installed overflowStart expectedOverflow |
	self skipUnlessLiveTelemetry.
	engine enable.

	clsA := self newTempClassNamed: #LLVMSpecLiveTargetA slots: #( #step ).
	clsA compile: 'step ^ step'.
	clsA compile: 'step: v step := v'.
	clsA compile: 'addStep: x ^ x + step'.

	clsB := self newTempClassNamed: #LLVMSpecLiveTargetB slots: #( #step ).
	clsB compile: 'step ^ step'.
	clsB compile: 'step: v step := v'.
	clsB compile: 'addStep: x ^ x + (step * 10)'.

	clsDriver := self newTempClassNamed: #LLVMSpecLiveDriver slots: #().
	clsDriver compile: 'runTarget: target start: s count: n
	| acc i |
	acc := s.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := (target addStep: acc) + target step.
		i := i + 1 ].
	^ acc'.

	objA := clsA new step: 3; yourself.
	objB := clsB new step: 3; yourself.
	driver := clsDriver new.
	callerCm := clsDriver >> #runTarget:start:count:.

	"Reset telemetry AFTER compiling fixtures, then warm up monomorphically with objA in Pass 2"
	engine resetTelemetry.
	1 to: 50 do: [ :k |
		self assert: (driver runTarget: objA start: 0 count: 100) equals: 600 ].

	installed := engine compileAndInstall: callerCm.
	self assert: installed notNil.
	self assert: (engine isMethodInstalled: callerCm).

	"1. Monomorphic fast path (ClassA): each iter adds 3 + 3 = 6"
	self assert: (driver runTarget: objA start: 10 count: 50) equals: 310.

	"2. Polymorphic fallback (ClassB): each iter adds (3*10) + 3 = 33"
	self assert: (driver runTarget: objB start: 10 count: 5) equals: 175.

	"3. SmallInteger maxVal overflow inside inlined addStep: falls back cleanly to exact LargePositiveInteger!"
	overflowStart := SmallInteger maxVal.
	expectedOverflow := overflowStart + 12.
	self assert: (driver runTarget: objA start: overflowStart count: 2) equals: expectedOverflow.
	self assert: expectedOverflow isLarge
]

{ #category : 'tests - live' }
LLVMOrcSpeculativeInliningTest >> testLiveSpeculativeInvalidatedOnCalleeEditAndTwinBytecodeIsolation [

	| cls obj twinACm twinBCm callerCm |
	self skipUnlessLiveTelemetry.
	engine enable.

	cls := self newTempClassNamed: #LLVMSpecLiveEditTwinFixture slots: #().
	cls compile: 'valA ^ 111'.
	cls compile: 'valB ^ 222'.
	cls compile: 'twinA ^ self valA'.
	cls compile: 'twinB ^ self valB'.
	cls compile: 'leafStep: x ^ x + 3'.
	cls compile: 'callerLoop: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := self leafStep: acc.
		i := i + 1 ].
	^ acc'.

	obj := cls new.
	twinACm := cls >> #twinA.
	twinBCm := cls >> #twinB.
	callerCm := cls >> #callerLoop:.

	"1. Twin-bytecode isolation: identical (headerOop, fnv1a64, bcLen) but distinct litHash must NEVER collide"
	self assert: (engine methodKeyFor: twinACm) equals: (engine methodKeyFor: twinBCm).
	self deny: (engine literalHashFor: twinACm) = (engine literalHashFor: twinBCm).
	engine compileAndInstall: twinACm.
	engine compileAndInstall: twinBCm.
	self assert: (engine isMethodInstalled: twinACm).
	self assert: (engine isMethodInstalled: twinBCm).
	self assert: obj twinA equals: 111.
	self assert: obj twinB equals: 222.

	"2. Speculative callee invalidation on live method edit"
	engine resetTelemetry.
	1 to: 50 do: [ :k |
		self assert: (obj callerLoop: 100) equals: 300 ].

	engine compileAndInstall: callerCm.
	self assert: (engine isMethodInstalled: callerCm).
	self assert: (obj callerLoop: 100) equals: 300.

	"Edit the inlined callee: VM bumps aotEpoch -> speculative guard immediately takes fallback path with new result!"
	cls compile: 'leafStep: x ^ x + 10'.
	self assert: (obj callerLoop: 100) equals: 1000
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testSpeculativeQuickAsFloatInSpecializedVariantRevalidatesType [

	| mapperCls callerCls callerCm dec asFloatIns sendPc nextPc rcvrCi picSite picMap lowering artifact ir lines rechkLabel qkBranchTargets |
	mapperCls := self newTempClassNamed: #LLVMSpecC2MapperFixture slots: #( #amount ).
	mapperCls compile: 'amount: v amount := v'.
	mapperCls compile: 'asFloat ^ amount'.
	self assert: (mapperCls >> #asFloat) primitive equals: 264.

	callerCls := self newTempClassNamed: #LLVMSpecC2CallerFixture slots: #().
	callerCls compile: 'computeWith: n mapper: m
	<llvmAot>
	<llvmAotType: #n as: #SmallInteger>
	| acc i |
	acc := 0.0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + m asFloat.
		i := i + 1 ].
	^ acc'.

	callerCm := callerCls >> #computeWith:mapper:.
	dec := LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: callerCm).
	asFloatIns := dec instructions detect: [ :ins |
		              ((ins opcode between: 128 and: 175) or: [ ins opcode = 234 ]) and: [
			              (callerCm literalAt: ins sendLiteralIndex + 1) == #asFloat ] ].
	sendPc := asFloatIns pc.
	nextPc := asFloatIns nextPc.
	rcvrCi := mapperCls basicIdentityHash.

	picSite := LLVMOrcPicSite fromPrimitiveTuple: { sendPc. 0. 2. rcvrCi. 0. 0. 0. 264. 0 }.
	picMap := Dictionary new
		          at: sendPc put: picSite;
		          yourself.

	lowering := LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: picMap;
		            speculativeEpoch: 77;
		            yourself.
	artifact := lowering lowerMethod: callerCm.
	ir := artifact irString.

	self assert: artifact usedSpeculation.
	self assert: (ir includesSubstring: 'v1_pc_0_entry:').
	rechkLabel := 'v1_rechk_' , nextPc asString.
	self assert: (ir includesSubstring: rechkLabel , ':').

	"Generic variant spec_qk branches directly to pc_<nextPc>_entry; specialized variant spec_qk MUST branch to v1_rechk_<nextPc>, NEVER raw v1_pc_<nextPc>_entry!"
	lines := ir lines.
	qkBranchTargets := OrderedCollection new.
	1 to: lines size do: [ :idx |
		| ln |
		ln := lines at: idx.
		(ln beginsWith: 'spec_qk') ifTrue: [
			| j |
			j := idx + 1.
			[ j <= lines size and: [ ((lines at: j) includesSubstring: 'br label %') not ] ]
				whileTrue: [ j := j + 1 ].
			j <= lines size ifTrue: [ qkBranchTargets add: (lines at: j) trimBoth ] ] ].
	self assert: qkBranchTargets size equals: 2.
	self assert: (qkBranchTargets anySatisfy: [ :brLine |
			 brLine includesSubstring: 'br label %pc_' , nextPc asString , '_entry' ]).
	self assert: (qkBranchTargets anySatisfy: [ :brLine |
			 brLine includesSubstring: 'br label %' , rechkLabel ]).
	self deny: (qkBranchTargets anySatisfy: [ :brLine |
			 brLine includesSubstring: 'br label %v1_pc_' , nextPc asString , '_entry' ]).

	self
		verifyIRWithOptAndLlcIfAvailable: ir
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'c2_spec_asfloat_rechk'
]

{ #category : 'tests - live' }
LLVMOrcSpeculativeInliningTest >> testLiveSpeculativeQuickAsFloatInSpecializedVariantRevalidatesType [

	| mapperCls callerCls mapperSmi mapperBoxed mapperSf caller callerCm installed |
	self skipUnlessLiveTelemetry.
	engine enable.

	mapperCls := self newTempClassNamed: #LLVMSpecC2LiveMapper slots: #( #amount ).
	mapperCls compile: 'amount: v amount := v'.
	mapperCls compile: 'asFloat ^ amount'.
	self assert: (mapperCls >> #asFloat) primitive equals: 264.

	callerCls := self newTempClassNamed: #LLVMSpecC2LiveCaller slots: #().
	callerCls compile: 'computeWith: n mapper: m
	<llvmAot>
	<llvmAotType: #n as: #SmallInteger>
	| acc i |
	acc := 0.0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + m asFloat.
		i := i + 1 ].
	^ acc'.

	mapperSmi := mapperCls new amount: 42; yourself.
	mapperBoxed := mapperCls new amount: 1.5e300; yourself.
	mapperSf := mapperCls new amount: 2.5; yourself.
	caller := callerCls new.
	callerCm := callerCls >> #computeWith:mapper:.

	engine resetTelemetry.
	1 to: 50 do: [ :k |
		self assert: (caller computeWith: 10 mapper: mapperSf) equals: 25.0 ].

	installed := engine compileAndInstall: callerCm.
	self assert: installed notNil.
	self assert: (engine isMethodInstalled: callerCm).

	"SmallFloat64 stays on fast path"
	self assert: (caller computeWith: 10 mapper: mapperSf) equals: 25.0.
	"SmallInteger (42) and BoxedFloat64 (1.5e300) MUST trigger post-send re-check and produce exact values!"
	self assert: (caller computeWith: 10 mapper: mapperSmi) equals: 420.0.
	self assert: (caller computeWith: 4 mapper: mapperBoxed) equals: 6.0e300
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testLiteralHashDistinguishesLongByteSymbolsAndWideSymbols [

	| cls prefix longSelA longSelB longPragmaSelA longPragmaSelB wideAlpha wideBeta widePragmaAlpha widePragmaBeta mLongA mLongB mLongPA mLongPB mWideA mWideB mWidePA mWidePB mWordA mWordB mBoxedA mBoxedB hLongA hLongB hLongPA hLongPB hWideA hWideB hWidePA hWidePB hWordA hWordB hBoxedA hBoxedB |
	cls := self newTempClassNamed: #LLVMSpecLitHashM1Fixture slots: #().

	"1. >135-byte ByteSymbol selectors differing ONLY at byte 135 (both direct literal and AdditionalMethodState pragma)"
	prefix := String new: 134 withAll: $a.
	longSelA := (prefix , 'A') asSymbol.
	longSelB := (prefix , 'B') asSymbol.
	longPragmaSelA := ('p' , prefix , 'A') asSymbol.
	longPragmaSelB := ('p' , prefix , 'B') asSymbol.
	self assert: longSelA size equals: 135.
	self assert: longSelB size equals: 135.
	cls compile: longSelA asString , ' ^ 1'.
	cls compile: longSelB asString , ' ^ 1'.
	cls compile: longPragmaSelA asString , String cr , '	<llvmAot>' , String cr , '	^ 1'.
	cls compile: longPragmaSelB asString , String cr , '	<llvmAot>' , String cr , '	^ 1'.

	"2. WideSymbol selectors of identical length (Unicode alpha vs beta, both direct and AdditionalMethodState pragma)"
	wideAlpha := (String with: (Character value: 16r03B1)) asSymbol.
	wideBeta := (String with: (Character value: 16r03B2)) asSymbol.
	widePragmaAlpha := (String with: $p with: (Character value: 16r03B1)) asSymbol.
	widePragmaBeta := (String with: $p with: (Character value: 16r03B2)) asSymbol.
	self assert: (wideAlpha class instSpec between: 10 and: 11).
	self assert: (wideBeta class instSpec between: 10 and: 11).
	self assert: wideAlpha basicSize equals: wideBeta basicSize.
	cls compile: wideAlpha asString , ' ^ 1'.
	cls compile: wideBeta asString , ' ^ 1'.
	cls compile: widePragmaAlpha asString , String cr , '	<llvmAot>' , String cr , '	^ 1'.
	cls compile: widePragmaBeta asString , String cr , '	<llvmAot>' , String cr , '	^ 1'.

	"3. WideString & BoxedFloat64 (instSpec 10) content hashing"
	cls compile: 'wordLitA ^ ''' , (String with: (Character value: 16r03B1) with: (Character value: 16r03B2)) , ''''.
	cls compile: 'wordLitB ^ ''' , (String with: (Character value: 16r03B1) with: (Character value: 16r03B3)) , ''''.
	cls compile: 'boxedLitA ^ 1.0e100'.
	cls compile: 'boxedLitB ^ 2.0e100'.

	mLongA := cls >> longSelA.
	mLongB := cls >> longSelB.
	mLongPA := cls >> longPragmaSelA.
	mLongPB := cls >> longPragmaSelB.
	mWideA := cls >> wideAlpha.
	mWideB := cls >> wideBeta.
	mWidePA := cls >> widePragmaAlpha.
	mWidePB := cls >> widePragmaBeta.
	mWordA := cls >> #wordLitA.
	mWordB := cls >> #wordLitB.
	mBoxedA := cls >> #boxedLitA.
	mBoxedB := cls >> #boxedLitB.

	"Twin bytecodes share the exact 3-tuple methodKey"
	self assert: (engine methodKeyFor: mLongA) equals: (engine methodKeyFor: mLongB).
	self assert: (engine methodKeyFor: mLongPA) equals: (engine methodKeyFor: mLongPB).
	self assert: (engine methodKeyFor: mWideA) equals: (engine methodKeyFor: mWideB).
	self assert: (engine methodKeyFor: mWidePA) equals: (engine methodKeyFor: mWidePB).
	self assert: (engine methodKeyFor: mWordA) equals: (engine methodKeyFor: mWordB).
	self assert: (engine methodKeyFor: mBoxedA) equals: (engine methodKeyFor: mBoxedB).

	hLongA := LLVMAOTRuntimeABI literalHashForMethod: mLongA.
	hLongB := LLVMAOTRuntimeABI literalHashForMethod: mLongB.
	hLongPA := LLVMAOTRuntimeABI literalHashForMethod: mLongPA.
	hLongPB := LLVMAOTRuntimeABI literalHashForMethod: mLongPB.
	hWideA := LLVMAOTRuntimeABI literalHashForMethod: mWideA.
	hWideB := LLVMAOTRuntimeABI literalHashForMethod: mWideB.
	hWidePA := LLVMAOTRuntimeABI literalHashForMethod: mWidePA.
	hWidePB := LLVMAOTRuntimeABI literalHashForMethod: mWidePB.
	hWordA := LLVMAOTRuntimeABI literalHashForMethod: mWordA.
	hWordB := LLVMAOTRuntimeABI literalHashForMethod: mWordB.
	hBoxedA := LLVMAOTRuntimeABI literalHashForMethod: mBoxedA.
	hBoxedB := LLVMAOTRuntimeABI literalHashForMethod: mBoxedB.

	self deny: hLongA = hLongB.
	self deny: hLongPA = hLongPB.
	self deny: hWideA = hWideB.
	self deny: hWidePA = hWidePB.
	self deny: hWordA = hWordB.
	self deny: hBoxedA = hBoxedB
]

{ #category : 'tests - unit' }
LLVMOrcSpeculativeInliningTest >> testSpeculativeMonoPureRejectsZeroOrMismatchedCalleeLitHash [

	| cls callee callerCm sendPc rcvrCi realHash siteZero siteWrong siteRight artZero artWrong artRight |
	cls := self newTempClassNamed: #LLVMSpecLitHashGuardFixture slots: #().
	cls compile: 'pureLeaf: x ^ x + 7'.
	cls compile: 'callLeaf: x ^ self pureLeaf: x'.

	callee := cls >> #pureLeaf:.
	callerCm := cls >> #callLeaf:.
	sendPc := self findSendPcOfSelector: #pureLeaf: inMethod: callerCm.
	rcvrCi := cls basicIdentityHash.
	realHash := LLVMAOTRuntimeABI literalHashForMethod: callee.
	self assert: realHash > 0.

	"1. calleeLitHash = 0 MUST refuse MONO_PURE inlining and fall back cleanly"
	siteZero := LLVMOrcPicSite fromPrimitiveTuple: { sendPc. 1. 1. rcvrCi. 0. 0. 0. 0. 0 }.
	siteZero resolvedCalleeMethod: callee.
	artZero := (LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: (Dictionary new at: sendPc put: siteZero; yourself);
		            speculativeEpoch: 15;
		            yourself) lowerMethod: callerCm.
	self deny: artZero usedSpeculation.
	self deny: (artZero irString includesSubstring: 'spec_inl').
	self deny: (artZero irString includesSubstring: '!llvmir.aot.speculative').

	"2. Mismatched calleeLitHash MUST refuse MONO_PURE inlining and fall back cleanly"
	siteWrong := LLVMOrcPicSite fromPrimitiveTuple: {
			             sendPc.
			             1.
			             1.
			             rcvrCi.
			             0.
			             0.
			             0.
			             0.
			             (realHash bitXor: 16rFF) }.
	siteWrong resolvedCalleeMethod: callee.
	artWrong := (LLVMAOTSliceLowering new
		             targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		             picFeedback: (Dictionary new at: sendPc put: siteWrong; yourself);
		             speculativeEpoch: 15;
		             yourself) lowerMethod: callerCm.
	self deny: artWrong usedSpeculation.
	self deny: (artWrong irString includesSubstring: 'spec_inl').
	self deny: (artWrong irString includesSubstring: '!llvmir.aot.speculative').

	"3. Exact matching calleeLitHash MUST inline cleanly"
	siteRight := LLVMOrcPicSite fromPrimitiveTuple: { sendPc. 1. 1. rcvrCi. 0. 0. 0. 0. realHash }.
	siteRight resolvedCalleeMethod: callee.
	artRight := (LLVMAOTSliceLowering new
		             targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		             picFeedback: (Dictionary new at: sendPc put: siteRight; yourself);
		             speculativeEpoch: 15;
		             yourself) lowerMethod: callerCm.
	self assert: artRight usedSpeculation.
	self assert: (artRight irString includesSubstring: 'spec_inl').
	self assert: (artRight irString includesSubstring: '!llvmir.aot.speculative')
]

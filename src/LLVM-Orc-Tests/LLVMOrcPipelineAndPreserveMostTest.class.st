"
I verify Wave 2B Lane A invariants:
- `preserve_mostcc` emitted ONLY on the 7 AOT-only cold runtime helpers on native x86-64 / AArch64 (`llvmir_rt_aot_events`, `llvmir_rt_aot_prim`, `llvmir_rt_aot_send_miss`, `llvmir_rt_aot_tierup_jit`, `llvmir_aot_verify_ksel`, `llvmir_aot_try_adopt_word_ci`, `llvmir_aot_is_bitxor_sel`), NEVER on helpers shared with Pass 1/Pass 2 stencils, and ZERO `preserve_mostcc` on WebAssembly (`wasm64`);
- `LLVMModule >> callingConvForDeclaredFunction:` registration and `LLVMAOTProfileCompiler` batch prelude parity;
- `LLVMIRVerifier` (`pass3-aot`), `opt -passes=verify`, `opt -passes='default<O3>'`, and `llc` (`x86_64`, `aarch64`, `wasm64`);
- Live `LLVMOrcPlugin` `'spur64'` vs `'default'` pipeline selection, `hotColdSplit` toggle, `preserveMostColdHelpers` capability reporting, calling-convention mismatch rejection, and live execution (skipped cleanly when `LLVMOrcPlugin` is unavailable).
"
Class {
	#name : 'LLVMOrcPipelineAndPreserveMostTest',
	#superclass : 'TestCase',
	#instVars : [
		'temporaryClasses'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMOrcPipelineAndPreserveMostTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMOrcPipelineAndPreserveMostTest >> tearDown [

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryClasses := nil.
	super tearDown
]

{ #category : 'helpers' }
LLVMOrcPipelineAndPreserveMostTest >> aotOnlyColdHelperNames [

	^ LLVMAOTRuntimeABI aotColdHelperNames
]

{ #category : 'helpers' }
LLVMOrcPipelineAndPreserveMostTest >> sharedPass1Pass2HelperNames [

	^ #(
		'llvmir_rt_generic'
		'llvmir_rt_overflow'
		'llvmir_rt_return'
		'llvmir_rt_arith_mixed'
		'llvmir_rt_float_box'
		'llvmir_rt_exec_method'
		'llvmir_rt_marry_this_context'
		'llvmir_rt_marry_for_closure'
		'llvmir_rt_context_ivar' )
]

{ #category : 'helpers' }
LLVMOrcPipelineAndPreserveMostTest >> declareAllRuntimeHelpersOn: anLLVMModule [

	LLVMAOTRuntimeABI declareAotEventsOn: anLLVMModule.
	LLVMAOTRuntimeABI declareAotPrimOn: anLLVMModule.
	LLVMAOTRuntimeABI declareAotSendMissOn: anLLVMModule.
	LLVMAOTRuntimeABI declareAotTierupJitOn: anLLVMModule.
	LLVMAOTRuntimeABI declareVerifyKselOn: anLLVMModule.
	LLVMAOTRuntimeABI declareTryAdoptWordCiOn: anLLVMModule.
	LLVMAOTRuntimeABI declareIsBitXorSelOn: anLLVMModule.
	LLVMAOTRuntimeABI declareGenericOn: anLLVMModule.
	LLVMAOTRuntimeABI declareOverflowOn: anLLVMModule.
	LLVMAOTRuntimeABI declareReturnOn: anLLVMModule.
	LLVMAOTRuntimeABI declareArithMixedOn: anLLVMModule.
	LLVMAOTRuntimeABI declareFloatBoxOn: anLLVMModule.
	LLVMAOTRuntimeABI declareExecMethodOn: anLLVMModule.
	LLVMAOTRuntimeABI declareMarryThisContextOn: anLLVMModule.
	LLVMAOTRuntimeABI declareMarryForClosureOn: anLLVMModule.
	LLVMAOTRuntimeABI declareContextIvarOn: anLLVMModule
]

{ #category : 'helpers' }
LLVMOrcPipelineAndPreserveMostTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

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
LLVMOrcPipelineAndPreserveMostTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMOrcPipelineAndPreserveMostTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'helpers' }
LLVMOrcPipelineAndPreserveMostTest >> verifyIRWithOptAndLlc: irString triples: triplesArray label: labelString [

	| optBin llcBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	(optBin isNil or: [ triplesArray isNotEmpty and: [ llcBin isNil ] ]) ifTrue: [
		self skip: 'opt/llc not available on PATH' ].

	tmpDir := FileLocator temp / ('llvm_pm_test_' , labelString , '_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		llFile := tmpDir / 'input.ll'.
		optFile := tmpDir / 'opt.ll'.
		errFile := tmpDir / 'stderr.txt'.
		llFile writeStreamDo: [ :s | s nextPutAll: irString ].

		rc := self runShellCommand:
			      '"' , optBin , '" -passes=verify -disable-output "' , llFile fullName
			      , '" 2>"' , errFile fullName , '"'.
		rc ifNil: [ self skip: 'LibC system: not available to run opt/llc' ].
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
						, (errFile exists ifTrue: [ errFile contents ] ifFalse: [ '' ]).
				self assert: (objFile exists and: [ objFile size > 0 ]) ] ] ]
		ensure: [
			[ tmpDir ensureDeleteAll ] on: Error do: [ :ignore | ] ]
]

{ #category : 'tests' }
LLVMOrcPipelineAndPreserveMostTest >> testPreserveMostOnExactSevenNativeAotColdHelpersOnly [

	| bareLayout |
	"0. Fail-closed defaults on bare LLVMTargetLayout (nil targetTriple) and fresh LLVMModule."
	bareLayout := LLVMTargetLayout new.
	self deny: bareLayout preserveMostColdHelpers.
	self assert: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT preserveMostColdHelpers.
	self assert: LLVMTargetLayout defaultNativeAArch64LinuxWithJIT preserveMostColdHelpers.
	self deny: (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false) preserveMostColdHelpers.

	#( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ) do: [ :triple |
		| isWasm defaultMod mod ir |
		isWasm := triple includesSubstring: 'wasm'.

		"Default LLVMModule must fail closed (preserveMostColdHelpers = false -> ZERO preserve_mostcc)."
		defaultMod := LLVMModule named: 'preserve_most_fail_closed_' , triple.
		defaultMod targetTriple: triple.
		self deny: defaultMod preserveMostColdHelpers.
		self declareAllRuntimeHelpersOn: defaultMod.
		self
			deny: (defaultMod printIR includesSubstring: 'preserve_mostcc')
			description: 'Default LLVMModule must fail closed with ZERO preserve_mostcc on ' , triple.

		"Explicit opt-in: preserve_mostcc ONLY on the 7 native AOT-only cold helpers; Wasm ignores opt-in."
		mod := LLVMModule named: 'preserve_most_abi_' , triple.
		mod targetTriple: triple.
		mod preserveMostColdHelpers: true.
		self declareAllRuntimeHelpersOn: mod.
		ir := mod printIR.

		self aotOnlyColdHelperNames do: [ :name |
			| declLine cc |
			declLine := mod declarations
				            detect: [ :ln | ln includesSubstring: '@' , name , '(' ]
				            ifNone: [ nil ].
			self assert: declLine notNil description: 'Missing declaration for ' , name.
			cc := mod callingConvForDeclaredFunction: name.
			isWasm
				ifTrue: [
					self assert: cc isNil description: 'Wasm helper must not record preserve_mostcc: ' , name.
					self
						deny: (declLine includesSubstring: 'preserve_mostcc')
						description: 'Wasm declaration must not emit preserve_mostcc: ' , declLine ]
				ifFalse: [
					self assert: cc equals: 'preserve_mostcc'.
					self
						assert: (declLine beginsWith: 'declare preserve_mostcc i32 @' , name , '(')
						description: 'Native AOT-only cold helper must emit preserve_mostcc: ' , declLine ] ].

		self sharedPass1Pass2HelperNames do: [ :name |
			| declLine |
			declLine := mod declarations
				            detect: [ :ln | ln includesSubstring: '@' , name , '(' ]
				            ifNone: [ nil ].
			self assert: declLine notNil description: 'Missing shared helper declaration for ' , name.
			self
				assert: (mod callingConvForDeclaredFunction: name) isNil
				description: 'Shared Pass 1/2 helper must stay ccc: ' , name.
			self
				deny: (declLine includesSubstring: 'preserve_mostcc')
				description: 'Shared Pass 1/2 helper must NEVER use preserve_mostcc: ' , declLine ].

		isWasm ifTrue: [
			self
				deny: (ir includesSubstring: 'preserve_mostcc')
				description: 'Wasm64 IR must contain ZERO preserve_mostcc' ] ]
]

{ #category : 'tests' }
LLVMOrcPipelineAndPreserveMostTest >> testOfflineBatchSendProbePreserveMostAbiHandshakeAndDisableToggle [
	"Wave 2B C1 + C3 + H2 + H3: offline batch with a real non-inlined send (@orc_send_probe) and fast-loop method must emit preserve_mostcc on ALL 7 AOT-only cold helper call sites + link-time ABI handshake on native when enabled, and ZERO preserve_mostcc + ZERO handshake on Wasm64 and when preserveMostColdHelpers = false."

	| cls sendCm loopCm toDoCm methods nativeCases offLayout offIr offOptIr errs |
	cls := self newTempClassNamed: #LLVMSendProbeBatchFixture slots: #(  ).
	cls compile: 'helperValue: x ^ x + 7'.
	cls compile: 'callNonInlined: a
		| acc i |
		acc := 0.
		i := 1.
		[ i <= 4 ] whileTrue: [
			acc := acc + (self helperValue: a + i).
			i := i + 1 ].
		^ acc'.
	cls compile: 'sumTo: n
		| i s |
		i := 1.
		s := 0.
		[ i <= n ] whileTrue: [
			s := s + i.
			i := i + 1 ].
		^ s'.
	sendCm := cls >> #callNonInlined:.
	loopCm := cls >> #sumTo:.
	toDoCm := Number >> #to:do:.
	methods := { sendCm. loopCm. toDoCm }.

	nativeCases := {
		               { 'x86_64'. LLVMTargetLayout defaultNativeX86_64LinuxWithJIT. 'x86_64-unknown-linux-gnu' }.
		               { 'aarch64'. LLVMTargetLayout defaultNativeAArch64LinuxWithJIT. 'aarch64-unknown-linux-gnu' } }.

	nativeCases do: [ :spec |
		| targetName layout triple ir |
		targetName := spec first.
		layout := spec second.
		triple := spec third.
		ir := LLVMAOTProfileCompiler compileMethods: methods targetLayout: layout.

		self assert: (ir includesSubstring: '@orc_send_probe(').
		#( 'llvmir_rt_aot_events' 'llvmir_rt_aot_send_miss' 'llvmir_rt_aot_prim' 'llvmir_rt_aot_tierup_jit' )
			do: [ :hName |
				self
					assert: (ir includesSubstring: 'call preserve_mostcc i32 @' , hName , '(')
					description: targetName , ' missing preserve_mostcc call to @' , hName.
				self
					deny: (ir includesSubstring: 'call i32 @' , hName , '(')
					description: targetName , ' emitted raw ccc call to @' , hName ].

		"Link-time ABI handshake symbols (C3)"
		self assert: (ir includesSubstring: '@llvmir_aot_abi_preserve_most_v1 = external constant i32').
		self assert: (ir includesSubstring: '@llvmir_aot_abi_preserve_most_ref = internal constant ptr @llvmir_aot_abi_preserve_most_v1').
		self assert: (ir includesSubstring: '@llvm.used = appending global [1 x ptr] [ptr @llvmir_aot_abi_preserve_most_ref], section "llvm.metadata"').

		errs := (LLVMIRVerifier verifyPass3AotIr: ir target: targetName canonicalPath: nil) first.
		self
			assert: errs isEmpty
			description: 'Pass 3 AOT verifier errors on ' , targetName , ': ' , errs printString.
		self
			verifyIRWithOptAndLlc: ir
			triples: { triple }
			label: 'pm_sendprobe_' , targetName ].

	"WebAssembly64: ZERO preserve_mostcc and ZERO native ABI handshake."
	offIr := LLVMAOTProfileCompiler
		         compileMethods: methods
		         targetLayout: (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false).
	self deny: (offIr includesSubstring: 'preserve_mostcc').
	self deny: (offIr includesSubstring: 'llvmir_aot_abi_preserve_most_v1').
	self assert: (offIr includesSubstring: 'call i32 @llvmir_rt_aot_send_miss(').
	self assert: (offIr includesSubstring: 'call i32 @llvmir_rt_aot_events(').
	errs := (LLVMIRVerifier verifyPass3AotIr: offIr target: 'wasm64' canonicalPath: nil) first.
	self assert: errs isEmpty description: 'Wasm64 verifier errors: ' , errs printString.
	self
		verifyIRWithOptAndLlc: offIr
		triples: #( 'wasm64-unknown-emscripten' )
		label: 'pm_sendprobe_wasm64'.

	"Native with preserveMostColdHelpers = false (GCC / fallback mode): ZERO preserve_mostcc and ZERO handshake."
	offLayout := LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		             preserveMostColdHelpers: false;
		             yourself.
	offIr := LLVMAOTProfileCompiler compileMethods: methods targetLayout: offLayout.
	self deny: (offIr includesSubstring: 'preserve_mostcc').
	self deny: (offIr includesSubstring: 'llvmir_aot_abi_preserve_most_v1').
	self assert: (offIr includesSubstring: 'declare i32 @llvmir_rt_aot_send_miss(').
	self assert: (offIr includesSubstring: 'call i32 @llvmir_rt_aot_send_miss(').
	self assert: (offIr includesSubstring: 'call i32 @llvmir_rt_aot_events(').
	errs := (LLVMIRVerifier verifyPass3AotIr: offIr target: 'x86_64' canonicalPath: nil) first.
	self assert: errs isEmpty description: 'Native preserveMost=false verifier errors: ' , errs printString.
	self
		verifyIRWithOptAndLlc: offIr
		triples: #( 'x86_64-unknown-linux-gnu' )
		label: 'pm_sendprobe_x64_disabled'.

	"Explicit options #preserveMostColdHelpers -> false overrides native layout default."
	offOptIr := LLVMAOTProfileCompiler
		            compileMethods: methods
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		            options: (Dictionary new at: #preserveMostColdHelpers put: false; yourself).
	self deny: (offOptIr includesSubstring: 'preserve_mostcc').
	self deny: (offOptIr includesSubstring: 'llvmir_aot_abi_preserve_most_v1').
	errs := (LLVMIRVerifier verifyPass3AotIr: offOptIr target: 'x86_64' canonicalPath: nil) first.
	self assert: errs isEmpty
]

{ #category : 'tests' }
LLVMOrcPipelineAndPreserveMostTest >> testPrinterEmitsDefineCallingConvAndPoisonSafeSpeculativeGuard [
	"Wave 2B L2 + L3: LLVMIRPrinter emits function callingConv on define lines, and LLVMAOTSpeculativeInliner emits poison-safe `select i1` for `%spec_ok`."

	| mod fn b caller ir cls cm picFeedback art specIr |
	mod := LLVMModule named: 'define_cc_printer_test'.
	mod targetTriple: 'x86_64-unknown-linux-gnu'.
	fn := mod
		      defineFunction: 'cold_def'
		      returnType: LLVMType i64
		      paramTypes: { LLVMType i64 }
		      paramNames: #( 'x' ).
	fn callingConv: 'preserve_mostcc'.
	b := LLVMIRBuilder new.
	b positionAtEnd: (fn appendBlock: 'entry').
	b ret: (fn argumentAt: 1).
	caller := mod
		          defineFunction: 'caller_def'
		          returnType: LLVMType i64
		          paramTypes: { LLVMType i64 }
		          paramNames: #( 'y' ).
	b positionAtEnd: (caller appendBlock: 'entry').
	b ret: (b call: fn returnType: LLVMType i64 args: { caller argumentAt: 1 } name: 'r').
	ir := mod printIR.
	self assert: (ir includesSubstring: 'define preserve_mostcc i64 @cold_def(i64 %x) nounwind').
	self assert: (ir includesSubstring: '= call preserve_mostcc i64 @cold_def(i64 %y)').
	self verifyIRWithOptAndLlc: ir triples: #( 'x86_64-unknown-linux-gnu' ) label: 'define_cc_l2'.

	cls := self newTempClassNamed: #LLVML3PoisonSafeFixture slots: #( 'val' ).
	cls compile: 'val ^ val'.
	cls compile: 'readVal: x ^ x val'.
	cm := cls >> #readVal:.
	picFeedback := Dictionary new.
	(LLVMSistaDecoder decodeMethod: cm) reachableInstructions do: [ :ins |
		((ins opcode between: 128 and: 175) or: [ ins opcode = 234 ]) ifTrue: [
			| site |
			site := LLVMOrcPicSite fromPrimitiveTuple: {
				        ins pc.
				        0.
				        2.
				        (cls basicIdentityHash bitAnd: 16r3FFFFF).
				        0.
				        0.
				        0.
				        264.
				        0 }.
			picFeedback at: ins pc put: site ] ].
	art := LLVMAOTSliceLowering new
		       targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		       picFeedback: picFeedback;
		       speculativeEpoch: 42;
		       lowerMethod: cm.
	specIr := art irString.
	self
		assert: (specIr lines anySatisfy: [ :ln |
				 (ln includesSubstring: '%spec_ok.') and: [
					 (ln includesSubstring: ' = select i1 ') and: [ ln includesSubstring: ', i1 false' ] ] ])
		description: 'Expected poison-safe `select i1 ..., i1 false` for %spec_ok in native widenable guard'.
	self
		deny: (specIr lines anySatisfy: [ :ln |
				 (ln trimBoth beginsWith: '%spec_ok.') and: [ ln includesSubstring: ' = and i1 ' ] ])
		description: 'Native widenable guard must not use poison-propagating `and i1` for %spec_ok'
]

{ #category : 'tests' }
LLVMOrcPipelineAndPreserveMostTest >> testProfileCompilerBatchPreserveMostAndVerifierParity [

	| cls loopCm sendCm cases |
	cls := self newTempClassNamed: #LLVMPreserveMostFixture slots: #(  ).
	cls compile: 'sumTo: n
		| i s |
		i := 1.
		s := 0.
		[ i <= n ] whileTrue: [
			s := s + i.
			i := i + 1 ].
		^ s'.
	cls compile: 'callHelper: a
		^ a negated + 1'.
	loopCm := cls >> #sumTo:.
	sendCm := cls >> #callHelper:.

	cases := {
		         { 'x86_64'. LLVMTargetLayout defaultNativeX86_64LinuxWithJIT. 'x86_64-unknown-linux-gnu' }.
		         { 'aarch64'. LLVMTargetLayout defaultNativeAArch64LinuxWithJIT. 'aarch64-unknown-linux-gnu' }.
		         { 'wasm64'. (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false). 'wasm64-unknown-emscripten' } }.

	cases do: [ :spec |
		| targetName layout triple isWasm ir res errors |
		targetName := spec first.
		layout := spec second.
		triple := spec third.
		isWasm := targetName = 'wasm64'.

		ir := LLVMAOTProfileCompiler
			      compileMethods: { loopCm. sendCm }
			      targetLayout: layout.

		isWasm
			ifTrue: [
				self deny: (ir includesSubstring: 'preserve_mostcc').
				self assert: (ir includesSubstring: 'declare i32 @llvmir_rt_aot_events(').
				self assert: (ir includesSubstring: 'call i32 @llvmir_rt_aot_events(') ]
			ifFalse: [
				self aotOnlyColdHelperNames do: [ :hName |
					self
						assert: (ir includesSubstring: 'declare preserve_mostcc i32 @' , hName , '(')
						description: 'Batch native prelude missing preserve_mostcc on ' , hName ].
				self sharedPass1Pass2HelperNames do: [ :hName |
					self
						deny: (ir includesSubstring: 'preserve_mostcc void @' , hName , '(')
						description: 'Shared helper must not use preserve_mostcc: ' , hName.
					self
						deny: (ir includesSubstring: 'preserve_mostcc i32 @' , hName , '(')
						description: 'Shared helper must not use preserve_mostcc: ' , hName ].
				self assert: (ir includesSubstring: 'call preserve_mostcc i32 @llvmir_rt_aot_events(').
				self deny: (ir includesSubstring: 'call i32 @llvmir_rt_aot_events(') ].

		res := LLVMIRVerifier
			       verifyPass3AotIr: ir
			       target: targetName
			       canonicalPath: nil.
		errors := res first.
		self
			assert: errors isEmpty
			description: 'Pass 3 AOT verifier errors on ' , targetName , ': ' , errors printString.

		self
			verifyIRWithOptAndLlc: ir
			triples: { triple }
			label: 'pm_batch_' , targetName ]
]

{ #category : 'tests' }
LLVMOrcPipelineAndPreserveMostTest >> testVerifierAcceptsBothPreserveMostAndCccAotEventsCalls [

	self
		assert: (LLVMIRVerifierPass3AndSimd matchAotEventsCallIn:
				 '%evrc = call preserve_mostcc i32 @llvmir_rt_aot_events(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %m, i32 24)')
		equals: '%evrc'.
	self
		assert: (LLVMIRVerifierPass3AndSimd matchAotEventsCallIn:
				 '%evrc2 = call i32 @llvmir_rt_aot_events(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %m, i32 24)')
		equals: '%evrc2'.
	self
		assert: (LLVMIRVerifierPass3AndSimd matchAotEventsCallIn:
				 '%other = call i32 @llvmir_rt_arith_mixed(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %m)')
		isNil
]

{ #category : 'tests' }
LLVMOrcPipelineAndPreserveMostTest >> testLiveOrcPipelineModesHotColdSplitAndPreserveMost [

	| engine origPipe origHcs wasEnabled cls cm obj spurMs defMs badIr badRejected |
	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	engine := LLVMOrcEngine new.
	wasEnabled := engine isEnabled.
	origPipe := engine pipelineMode.
	origHcs := engine hotColdSplitEnabled.

	cls := self newTempClassNamed: #LLVMLiveOrcPipelineFixture slots: #(  ).
	cls compile: 'sumTo: n
		| i s |
		i := 1.
		s := 0.
		[ i <= n ] whileTrue: [
			s := s + i.
			i := i + 1 ].
		^ s'.
	cm := cls >> #sumTo:.
	obj := cls new.

	[
		| info instSpur instNoHcs instDef |
		engine enable.
		info := engine info.
		self assert: (info includesKey: #pipeline).
		self assert: (info includesKey: #hotColdSplit).
		self assert: (info includesKey: #preserveMostColdHelpers).

		"Invalid pipeline mode must fail cleanly with LLVMOrcError."
		self should: [ engine pipelineMode: 'invalid_pipeline_name' ] raise: LLVMOrcError.

		"1. Compile & run with trimmed spur64 pipeline + HotColdSplitting ON."
		engine pipelineMode: 'spur64'.
		engine hotColdSplitEnabled: true.
		self assert: engine pipelineMode equals: 'spur64'.
		self assert: engine hotColdSplitEnabled.
		spurMs := Time millisecondsToRun: [
			          instSpur := engine compileAndInstall: cm optLevel: 3 ].
		[
			self assert: (obj sumTo: 1000) equals: 500500.
			self assert: instSpur hits >= 1 ]
			ensure: [ [ instSpur unit retire ] on: Error do: [ :ignore | ] ].

		"2. Compile & run with trimmed spur64 pipeline + HotColdSplitting OFF."
		engine hotColdSplitEnabled: false.
		self deny: engine hotColdSplitEnabled.
		instNoHcs := engine compileAndInstall: cm optLevel: 2.
		[
			self assert: (obj sumTo: 500) equals: 125250.
			self assert: instNoHcs hits >= 1 ]
			ensure: [ [ instNoHcs unit retire ] on: Error do: [ :ignore | ] ].

		"3. Compile & run with stock LLVM default pipeline."
		engine pipelineMode: 'default'.
		self assert: engine pipelineMode equals: 'default'.
		defMs := Time millisecondsToRun: [
			         instDef := engine compileAndInstall: cm optLevel: 3 ].
		[
			self assert: (obj sumTo: 1000) equals: 500500.
			self assert: instDef hits >= 1 ]
			ensure: [ [ instDef unit retire ] on: Error do: [ :ignore | ] ].
		self assert: spurMs >= 0.
		self assert: defMs >= 0.

		"4. Verify calling-convention ABI mismatch on @llvmir_rt_aot_events is rejected at validation time."
		badIr := (LLVMAOTSliceLowering lowerMethod: cm layout: engine vmLayout) irString.
		engine preserveMostColdHelpers
			ifTrue: [ badIr := badIr copyReplaceAll: 'preserve_mostcc ' with: '' ]
			ifFalse: [
				badIr := badIr
					         copyReplaceAll: 'declare i32 @llvmir_rt_aot_events('
					         with: 'declare preserve_mostcc i32 @llvmir_rt_aot_events(' ].
		badRejected := false.
		[
			| u |
			u := engine compileIR: badIr name: 'bad_cc_test' optLevel: 2.
			[ u retire ] on: Error do: [ :ignore | ] ]
			on: LLVMOrcError
			do: [ :ex | badRejected := true ].
		self assert: badRejected description: 'Expected LLVMOrcPlugin to reject calling-convention mismatch' ]
		ensure: [
			[ engine pipelineMode: origPipe ] on: Error do: [ :ignore | ].
			[ engine hotColdSplitEnabled: origHcs ] on: Error do: [ :ignore | ].
			[ engine enable: wasEnabled ] on: Error do: [ :ignore | ].
			engine uninstallSystemHooks ]
]

{ #category : 'tests' }
LLVMOrcPipelineAndPreserveMostTest >> testLiveOrcSendProbeAndConstantTripLoopUnderSpur64O3 [
	"Wave 2B C1 + C2 live integration regression test: compile and execute BOTH a real non-inlined sending method (@orc_send_probe / @llvmir_rt_aot_send_miss) AND a constant-trip `1 to: 4 do:` loop under the `'spur64'` -O3 pipeline."

	| engine wasEnabled origPipe origHcs cls sendCm loopCm obj instSend instLoop |
	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	engine := LLVMOrcEngine new.
	wasEnabled := engine isEnabled.
	origPipe := engine pipelineMode.
	origHcs := engine hotColdSplitEnabled.

	cls := self newTempClassNamed: #LLVMLiveOrcC1C2Fixture slots: #(  ).
	cls compile: 'bump: x ^ x * 3 + 1'.
	cls compile: 'sendSum: n
		| i acc |
		i := 1.
		acc := 0.
		[ i <= n ] whileTrue: [
			acc := acc + (self bump: i).
			i := i + 1 ].
		^ acc'.
	cls compile: 'constTripLoop: base
		| s |
		s := base.
		1 to: 4 do: [ :i | s := s + (i * 2) ].
		^ s'.
	sendCm := cls >> #sendSum:.
	loopCm := cls >> #constTripLoop:.
	obj := cls new.
	instSend := nil.
	instLoop := nil.

	[
		engine enable.
		engine pipelineMode: 'spur64'.
		engine hotColdSplitEnabled: true.
		self assert: engine vmLayout preserveMostColdHelpers equals: engine preserveMostColdHelpers.

		instSend := engine compileAndInstall: sendCm optLevel: 3.
		instLoop := engine compileAndInstall: loopCm optLevel: 3.

		self assert: (obj sendSum: 5) equals: 50.
		self assert: (obj constTripLoop: 100) equals: 120.
		self assert: instSend hits >= 1.
		self assert: instLoop hits >= 1 ]
		ensure: [
			instSend ifNotNil: [ [ instSend unit retire ] on: Error do: [ :ignore | ] ].
			instLoop ifNotNil: [ [ instLoop unit retire ] on: Error do: [ :ignore | ] ].
			[ engine pipelineMode: origPipe ] on: Error do: [ :ignore | ].
			[ engine hotColdSplitEnabled: origHcs ] on: Error do: [ :ignore | ].
			[ engine enable: wasEnabled ] on: Error do: [ :ignore | ].
			engine uninstallSystemHooks ]
]

"
SUnit verification suite for `LLVMDiffFuzzTargetedCorpus`,
`LLVMDiffFuzzRandomASTGenerator`, and `LLVMDiffFuzzHarness`.

Verifies all 81 targeted Spur64 SistaV1 edge cases, deterministic seeded random
AST generation and OpalCompiler compilation, `--vm` spec parsing for native and
WebAssembly/Node formats, self-contained batch `.st` script emission, telemetry
and crash-recovery output parsing, cross-VM mismatch and intra-VM tier-drift
detection, and 1-minimal delta-debugging statement shrinking.
"
Class {
	#name : 'LLVMDiffFuzzHarnessTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers' }
LLVMDiffFuzzHarnessTest >> makeVmResultFor: vmConfig outcomes: outcomeDict jit: jitInt aotMatches: matchesInt aotCalls: callsInt [

	| res |
	res := LLVMDiffFuzzHarness new newVmRunResultFor: vmConfig.
	res at: #outcomes put: outcomeDict.
	res at: #jitCompiled put: jitInt.
	res at: #aotMatches put: matchesInt.
	res at: #aotFirstCalls put: callsInt.
	^ res
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testBatchOutputTelemetryAssertionAndCrashRecovery [

	| harness vm cases callCount result outcomes |
	harness := LLVMDiffFuzzHarness new.
	vm := LLVMDiffFuzzHarness parseVmSpec: 'hybrid=vm/pharo:jit,aot'.
	cases := {
		         (LLVMDiffFuzzTargetedCorpus
			          caseWithId: 'c1'
			          category: 'unit'
			          body: '^ 1').
		         (LLVMDiffFuzzTargetedCorpus
			          caseWithId: 'c2'
			          category: 'unit'
			          body: '^ 2').
		         (LLVMDiffFuzzTargetedCorpus
			          caseWithId: 'c3'
			          category: 'unit'
			          body: '^ 3') }.
	callCount := 0.
	result := harness
		          runVmBatchFor: vm
		          cases: cases
		          defaultIters: 10
		          timeoutSeconds: 30
		          runner: [ :cfg :script :timeout |
			          callCount := callCount + 1.
			          callCount = 1
				          ifTrue: [
					          {
						          139.
						          (String lf join: #(
								           '[LLVM-IR Pass 2 JIT] compiled=42'
								           '[LLVM-IR Pass 3 AOT] table=134 matches=17 first_calls=910'
								           'BEGIN c1'
								           'CASE c1 OK DEADBEEF SmallInteger(1)'
								           'BEGIN c2'
								           'segfault in c2' )) } ]
				          ifFalse: [
					          {
						          0.
						          (String lf join: #(
								           'BEGIN c3'
								           'Assertion hot_tos != 0 failed'
								           'CASE c3 OK CAFEBABE SmallInteger(3)'
								           'DONE' )) } ] ].
	self assert: callCount equals: 2.
	self assert: (result at: #jitCompiled) equals: 42.
	self assert: (result at: #aotMatches) equals: 17.
	self assert: (result at: #aotFirstCalls) equals: 910.
	self assert: (result at: #crashedCases) asArray equals: #( 'c2' ).
	outcomes := result at: #outcomes.
	self assert: ((outcomes at: 'c1') at: #status) equals: 'OK'.
	self assert: ((outcomes at: 'c2') at: #status) equals: 'CRASH(rc=139)'.
	self assert: ((outcomes at: 'c3') at: #status) equals: 'ASSERT_FAIL'.
	self assert: (((outcomes at: 'c3') at: #repr) includesSubstring: 'Assertion hot_tos != 0 failed')
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testBatchScriptEmission [

	| c1 c2 script ast |
	c1 := LLVMDiffFuzzTargetedCorpus
		      caseWithId: 't_quote_check'
		      category: 'unit'
		      body: '^ ''hello'''
		      iters: 12
		      stackOracleOnly: false.
	c2 := (LLVMDiffFuzzRandomASTGenerator seed: 1337) generateCaseAt: 0.
	script := LLVMDiffFuzzHarness
		          buildBatchScriptForCases: { c1. c2 }
		          defaultIters: 25.
	self assert: (script includesSubstring: '#DiffFuzzCase').
	self assert: (script includesSubstring: 'fuzzRepr: obj depth: d').
	self assert: (script includesSubstring: 'methodDigest: aMethod').
	self assert: (script includesSubstring: 'TIER_MISMATCH').
	self assert: (script includesSubstring: 'runOne value: ''t_quote_check'' value: ''^ ''''hello'''''' value: 12.').
	self assert: (script includesSubstring: 'runOne value: ''r000'' value: ').
	self assert: (script includesSubstring: ' value: 25.').
	self assert: (script endsWith: 'out nextPutAll: ''DONE''; lf; flush.' , String lf).
	ast := RBParser parseExpression: script.
	self assert: ast isSequence
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testCrossVmMismatchTierDriftAndStackOracleComparison [

	| harness refVm stockVm jitVm c1 c2 results report mismatches |
	harness := LLVMDiffFuzzHarness new.
	refVm := LLVMDiffFuzzHarness parseVmSpec: 'cogit=vm/cogit:ref'.
	stockVm := LLVMDiffFuzzHarness parseVmSpec: 'stack-stock=vm/stock:ref'.
	jitVm := LLVMDiffFuzzHarness parseVmSpec: 'hybrid=vm/hybrid:jit,aot'.
	c1 := LLVMDiffFuzzTargetedCorpus
		      caseWithId: 'c_normal'
		      category: 'unit'
		      body: '^ 42'.
	c2 := LLVMDiffFuzzTargetedCorpus
		      caseWithId: 'c_stack_only'
		      category: 'dynamic_code'
		      body: '^ 99'
		      iters: 5
		      stackOracleOnly: true.
	"1. Clean agreement with stackOracleOnly routed to stack-stock"
	results := Dictionary new.
	results at: 'cogit' put: (self
			 makeVmResultFor: refVm
			 outcomes: (Dictionary newFrom: {
						  ('c_normal' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'AA11' repr: 'SmallInteger(42)')).
						  ('c_stack_only' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'BB22' repr: 'SmallInteger(0)')) })
			 jit: 0
			 aotMatches: 0
			 aotCalls: 0).
	results at: 'stack-stock' put: (self
			 makeVmResultFor: stockVm
			 outcomes: (Dictionary newFrom: {
						  ('c_normal' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'AA11' repr: 'SmallInteger(42)')).
						  ('c_stack_only' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'BB22' repr: 'SmallInteger(99)')) })
			 jit: 0
			 aotMatches: 0
			 aotCalls: 0).
	results at: 'hybrid' put: (self
			 makeVmResultFor: jitVm
			 outcomes: (Dictionary newFrom: {
						  ('c_normal' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'AA11' repr: 'SmallInteger(42)')).
						  ('c_stack_only' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'BB22' repr: 'SmallInteger(99)')) })
			 jit: 15
			 aotMatches: 8
			 aotCalls: 200).
	report := harness
		          compareResults: results
		          vms: { refVm. stockVm. jitVm }
		          allCases: { c1. c2 }
		          refVm: refVm
		          stockVm: stockVm
		          debugCases: 90.
	self assert: (report at: #passed).
	self assert: (report at: #mismatches) isEmpty.
	self assert: (report at: #tierErrors) isEmpty.

	"2. Inject intra-VM TIER_MISMATCH, value/digest mismatch, and zero JIT telemetry"
	results at: 'hybrid' put: (self
			 makeVmResultFor: jitVm
			 outcomes: (Dictionary newFrom: {
						  ('c_normal' -> (LLVMDiffFuzzHarness
								   outcomeStatus: 'TIER_MISMATCH'
								   digest: 'AA11'
								   repr: 'iter1=SmallInteger(42) iter9=SmallInteger(43)')).
						  ('c_stack_only' -> (LLVMDiffFuzzHarness
								   outcomeStatus: 'OK'
								   digest: 'FFFF'
								   repr: 'SmallInteger(99)')) })
			 jit: 0
			 aotMatches: 8
			 aotCalls: 200).
	report := harness
		          compareResults: results
		          vms: { refVm. stockVm. jitVm }
		          allCases: { c1. c2 }
		          refVm: refVm
		          stockVm: stockVm
		          debugCases: 90.
	self deny: (report at: #passed).
	mismatches := report at: #mismatches.
	self assert: mismatches size equals: 2.
	self assert: (((mismatches first) at: #badOutcome) at: #status) equals: 'TIER_MISMATCH'.
	self assert: ((mismatches second) at: #oracleName) equals: 'stack-stock'.
	self assert: (report at: #tierErrors) size equals: 1.

	"3. Without stack-stock, stackOracleOnly case is cleanly skipped when Cogit is sole oracle"
	report := harness
		          compareResults: (Dictionary newFrom: {
					           ('cogit' -> (results at: 'cogit')).
					           ('hybrid' -> (self
							             makeVmResultFor: jitVm
							             outcomes: (Dictionary newFrom: {
										              ('c_normal' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'AA11' repr: 'SmallInteger(42)')).
										              ('c_stack_only' -> (LLVMDiffFuzzHarness outcomeStatus: 'OK' digest: 'BB22' repr: 'SmallInteger(99)')) })
							             jit: 12
							             aotMatches: 5
							             aotCalls: 50)) })
		          vms: { refVm. jitVm }
		          allCases: { c1. c2 }
		          refVm: refVm
		          stockVm: nil
		          debugCases: 90.
	self assert: (report at: #passed).
	self assert: (report at: #skippedCount) equals: 1.
	self assert: (report at: #comparedCount) equals: 1
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testDeterministicSeededRandomASTGeneration [

	| runA runB runDifferent runZero combined anonCls |
	runA := LLVMDiffFuzzRandomASTGenerator generateCases: 40 seed: 1337.
	runB := LLVMDiffFuzzRandomASTGenerator generateCases: 40 seed: 1337.
	runDifferent := LLVMDiffFuzzRandomASTGenerator generateCases: 40 seed: 2026.
	runZero := LLVMDiffFuzzRandomASTGenerator generateCases: 5 seed: 0.
	self assert: runZero size equals: 5.
	self deny: (runZero first at: #body) equals: (runZero second at: #body).
	self assert: runA size equals: 40.
	self assert: (runA first at: #caseId) equals: 'r000'.
	self assert: (runA last at: #caseId) equals: 'r039'.
	1 to: 40 do: [ :i |
		self assert: ((runA at: i) at: #caseId) equals: ((runB at: i) at: #caseId).
		self assert: ((runA at: i) at: #body) equals: ((runB at: i) at: #body).
		self assert: ((runA at: i) at: #stmts) equals: ((runB at: i) at: #stmts).
		self assert: ((runA at: i) at: #temps) equals: ((runB at: i) at: #temps) ].
	self deny: (runA collect: [ :c | c at: #body ]) = (runDifferent collect: [ :c | c at: #body ]).

	"Every generated random AST case must compile cleanly with permitUndeclared: false"
	anonCls := Object newAnonymousSubclass.
	runA do: [ :c |
		| cm |
		cm := anonCls compiler
			      source: 'runCase' , String lf , (c at: #body);
			      permitUndeclared: false;
			      compile.
		self assert: cm selector equals: #runCase ].

	combined := LLVMDiffFuzzHarness buildCorpusWithSeed: 1337 randomCases: 40.
	self assert: combined size equals: 121
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testOracleResolutionAndFiltering [

	| cogit stock jit custom oracles filtered |
	cogit := LLVMDiffFuzzHarness parseVmSpec: 'cogit=vm/cogit'.
	stock := LLVMDiffFuzzHarness parseVmSpec: 'stack-stock=vm/stock'.
	jit := LLVMDiffFuzzHarness parseVmSpec: 'pass2-jit=vm/jit:jit'.
	custom := LLVMDiffFuzzHarness parseVmSpec: 'baseline=vm/base:ref'.

	oracles := LLVMDiffFuzzHarness
		           resolveOraclesFromVms: { jit. stock. cogit }
		           explicitRefName: nil.
	self assert: (oracles first at: #name) equals: 'cogit'.
	self assert: (oracles second at: #name) equals: 'stack-stock'.

	oracles := LLVMDiffFuzzHarness
		           resolveOraclesFromVms: { jit. custom }
		           explicitRefName: nil.
	self assert: (oracles first at: #name) equals: 'baseline'.
	self assert: oracles second isNil.

	oracles := LLVMDiffFuzzHarness
		           resolveOraclesFromVms: { cogit. stock. jit }
		           explicitRefName: 'stack-stock'.
	self assert: (oracles first at: #name) equals: 'stack-stock'.

	filtered := LLVMDiffFuzzHarness
		            filterVms: { cogit. stock. jit }
		            byCommaList: 'stack-stock, pass2-jit'.
	self assert: (filtered collect: [ :v | v at: #name ]) equals: #( 'stack-stock' 'pass2-jit' ).

	self
		should: [
			LLVMDiffFuzzHarness
				filterVms: { cogit. jit }
				byCommaList: 'cogit,missing-lane' ]
		raise: Error.
	self
		should: [
			LLVMDiffFuzzHarness
				resolveOraclesFromVms: { jit }
				explicitRefName: nil ]
		raise: Error
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testOwnedClassesRespectOpalFrameLimit [

	{
		LLVMDiffFuzzTargetedCorpus.
		LLVMDiffFuzzRandomASTGenerator.
		LLVMDiffFuzzHarness.
		LLVMDiffFuzzHarnessTest } do: [ :cls |
		{
			cls.
			cls class } do: [ :beh |
			beh methods do: [ :m |
				self
					assert: m numTemps <= 24
					description: beh name , '>>#' , m selector , ' numTemps=' , m numTemps printString.
				self
					assert: m frameSize <= 56
					description: beh name , '>>#' , m selector , ' frameSize=' , m frameSize printString.
				self
					assert: (m literals noneSatisfy: [ :lit |
							 lit class name = #UndeclaredVariable ])
					description: beh name , '>>#' , m selector , ' references an UndeclaredVariable' ] ] ]
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testStatementShrinkingIsolatesMinimalFailingRandomCase [

	| harness baseCase stmts failingCase oracleVm badVm shrunkPair shrunk nonReproPair |
	harness := LLVMDiffFuzzHarness new.
	baseCase := (LLVMDiffFuzzRandomASTGenerator seed: 99) generateCaseAt: 0.
	stmts := ((baseCase at: #stmts) copyFrom: 1 to: 8) , #(
		         't1 := t1 + 3.'
		         't2 := t2 - 1.'
		         'acc := acc + 777777.'
		         't3 := t3 + 5.'
		         'arr at: 1 put: 42.' ).
	failingCase := harness candidateCaseFrom: baseCase statements: stmts.
	oracleVm := LLVMDiffFuzzHarness parseVmSpec: 'stack-stock=vm/stock:ref'.
	badVm := LLVMDiffFuzzHarness parseVmSpec: 'pass2-jit=vm/jit:jit'.
	shrunkPair := harness
		              shrinkRandomCase: failingCase
		              oracleVm: oracleVm
		              badVm: badVm
		              origBadStatus: 'OK'
		              defaultIters: 25
		              soloRunner: [ :vm :cand |
			              ((vm at: #name) = 'pass2-jit' and: [
				               (cand at: #body) includesSubstring: 'acc := acc + 777777.' ])
				              ifTrue: [
					              LLVMDiffFuzzHarness
						              outcomeStatus: 'OK'
						              digest: '1234'
						              repr: 'SmallInteger(0)' ]
				              ifFalse: [
					              LLVMDiffFuzzHarness
						              outcomeStatus: 'OK'
						              digest: '1234'
						              repr: 'SmallInteger(777777)' ] ].
	self assert: shrunkPair second.
	shrunk := shrunkPair first.
	self assert: (shrunk at: #stmts) size equals: 9.
	self assert: (shrunk at: #stmts) last equals: 'acc := acc + 777777.'.
	self deny: ((shrunk at: #body) includesSubstring: 'arr at: 1 put: 42.').

	"History-dependent mismatch that does not reproduce solo leaves original body intact"
	nonReproPair := harness
		                shrinkRandomCase: failingCase
		                oracleVm: oracleVm
		                badVm: badVm
		                origBadStatus: 'OK'
		                defaultIters: 25
		                soloRunner: [ :vm :cand |
			                LLVMDiffFuzzHarness
				                outcomeStatus: 'OK'
				                digest: '1234'
				                repr: 'SmallInteger(777777)' ].
	self deny: nonReproPair second.
	self assert: (nonReproPair first at: #stmts) size equals: stmts size
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testTargetedCorpusHasAll81UniqueCases [

	| cases ids stackOnlyIds |
	cases := LLVMDiffFuzzTargetedCorpus buildTargetedCases.
	self assert: cases size equals: 81.
	ids := cases collect: [ :c | c at: #caseId ].
	self assert: ids asSet size equals: 81.
	#(
		't01_immutable_literal_array'
		't06b_subclass_array_super_at_and_atput'
		't18b_mixed_smi_float_all_compare_shapes'
		't34_extA_over_256_literals'
		't34b_extA_over_256_literals_full_closure'
		't35_long_forward_backward_jumps'
		't37_dynamic_literal_at_put_epoch'
		't37b_dynamic_bytecode_at_put_epoch'
		't54_stage3_simd_string_compare_and_collation'
		't61_m1_newspace_aot_method_mutate_and_scavenge'
		't71_item4_young_old_wb_and_fused_ord_cmp'
		't72_sends_with_7_to_15_arguments'
		't73_sends_with_7_to_15_arguments_literal_index_above_31'
		't74_bits_formats_at_atput'
		't75_bits_formats_wide_readonly_forwarded'
		't76_int32_class_learned_and_redefined'
	) do: [ :expectedId |
		self assert: (ids includes: expectedId) ].
	stackOnlyIds := (cases select: [ :c | c at: #stackOracleOnly ]) collect: [ :c |
		                c at: #caseId ].
	self assert: stackOnlyIds asArray equals: #(
			't18c_mixed_compare_beyond_exact_doubles'
			't37_dynamic_literal_at_put_epoch'
			't37b_dynamic_bytecode_at_put_epoch'
			't61_m1_newspace_aot_method_mutate_and_scavenge'
			't62_m1_mixed_arith_eq_and_non_numeric_edges' ).
	cases do: [ :c |
		| ast |
		self deny: (c at: #category) isEmpty.
		self deny: (c at: #body) isEmpty.
		ast := RBParser parseMethod: 'runCase' , String lf , (c at: #body).
		self assert: ast selector equals: #runCase ]
]

{ #category : 'tests' }
LLVMDiffFuzzHarnessTest >> testVmSpecParsingNativeAndWasmFormats [

	| stock hybrid wasmWrap wasmPrefix nodeJs |
	stock := LLVMDiffFuzzHarness parseVmSpec: 'stack-stock=build-stock/vm/pharo:ref'.
	self assert: (stock at: #name) equals: 'stack-stock'.
	self assert: (stock at: #path) equals: 'build-stock/vm/pharo'.
	self assert: (stock at: #isRef).
	self deny: (stock at: #isWasm).
	self deny: (stock at: #expectJit).
	self deny: (stock at: #expectAot).

	hybrid := LLVMDiffFuzzHarness parseVmSpec: 'hybrid-jit-aot=build-hybrid/vm/pharo:jit,aot,debug'.
	self assert: (hybrid at: #expectJit).
	self assert: (hybrid at: #expectAot).
	self assert: (hybrid at: #isDebug).

	wasmWrap := LLVMDiffFuzzHarness parseVmSpec: 'pass3-wasm-aot=build-wasm-aot/node/pharo:wasm,aot'.
	self assert: (wasmWrap at: #isWasm).
	self assert: (wasmWrap at: #expectAot).
	self deny: (wasmWrap at: #expectJit).

	wasmPrefix := LLVMDiffFuzzHarness parseVmSpec: 'wlane=wasm:build-wasm/node/pharo.js:aot'.
	self assert: (wasmPrefix at: #isWasm).
	self assert: (wasmPrefix at: #expectAot).
	self assert: (wasmPrefix at: #path) equals: 'build-wasm/node/pharo.js'.

	nodeJs := LLVMDiffFuzzHarness parseVmSpec: 'nlane=node:build-wasm/node/pharo.js'.
	self assert: (nodeJs at: #isWasm).
	self assert: (nodeJs at: #path) equals: 'build-wasm/node/pharo.js'.

	self should: [ LLVMDiffFuzzHarness parseVmSpec: 'missing_equals' ] raise: Error.
	self should: [ LLVMDiffFuzzHarness parseVmSpec: '=vm/pharo' ] raise: Error.
	self should: [ LLVMDiffFuzzHarness parseVmSpec: 'bad=vm/pharo:unknownflag' ] raise: Error
]

"
SUnit verification suite for `LLVMRuntimeStressSuite` (all 16 adversarial
runtime hardening stress cases, filtering, env & sentinel validation, run
directory verification) and `LLVMM6BenchmarkSuite` (all 25 M6 app/kernel/edge
specs, SHA-256 parity enforcement & mismatch rejection, telemetry parsing, and
Markdown/JSON report generation).
"
Class {
	#name : 'LLVMRuntimeStressAndM6SuiteTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers' }
LLVMRuntimeStressAndM6SuiteTest >> sampleCellStdoutScale: scaleFloat [

	| suite |
	suite := LLVMM6BenchmarkSuite new.
	^ String streamContents: [ :ws |
		  ws nextPut: $'.
		  (suite expectedAppKeys , suite expectedKernelKeys) doWithIndex: [ :k :idx |
			  | b1 b2 b3 |
			  b1 := (10.0 + idx) * scaleFloat.
			  b2 := (12.0 + idx) * scaleFloat.
			  b3 := (14.0 + idx) * scaleFloat.
			  ws
				  nextPutAll: 'RESULT|';
				  nextPutAll: k;
				  nextPut: $|;
				  nextPutAll: (b1 printShowingDecimalPlaces: 3);
				  nextPut: $,;
				  nextPutAll: (b2 printShowingDecimalPlaces: 3);
				  nextPut: $,;
				  nextPutAll: (b3 printShowingDecimalPlaces: 3);
				  nextPutAll: '|digest_';
				  nextPutAll: k;
				  nextPut: $:;
				  nextPutAll: (idx * 101) printString;
				  lf ].
		  suite expectedEdgeKeys doWithIndex: [ :ek :eidx |
			  ws
				  nextPutAll: 'EDGE|';
				  nextPutAll: ek;
				  nextPutAll: '|payload_';
				  nextPutAll: ek;
				  nextPut: $|;
				  nextPutAll: (eidx * 77) printString;
				  lf ].
		  ws nextPut: $' ]
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testM6CellSpecParsing [

	| suite c1 c2 c3 |
	suite := LLVMM6BenchmarkSuite new.
	c1 := suite parseCellSpec:
		      'native_m8=build/vm/pharo::images/Pharo.image::env=LLVMIR_AOT_PIN=auto,LLVMIR_AOT_STATS=1'.
	self assert: (c1 at: 'name') equals: 'native_m8'.
	self assert: (c1 at: 'vm') equals: 'build/vm/pharo'.
	self assert: (c1 at: 'image') equals: 'images/Pharo.image'.
	self deny: (c1 at: 'is_wasm').
	self assert: ((c1 at: 'env') at: 'LLVMIR_AOT_PIN') equals: 'auto'.
	self assert: ((c1 at: 'env') at: 'LLVMIR_AOT_STATS') equals: '1'.

	c2 := suite parseCellSpec: 'wasm_baseline=build-wasm/node/pharo::images/Pharo.image'.
	self assert: (c2 at: 'is_wasm').

	c3 := suite parseCellSpec: 'custom_cell=build-wasm/node/pharo::images/Pharo.image::wasm'.
	self assert: (c3 at: 'is_wasm').

	self should: [ suite parseCellSpec: 'missing_equals' ] raise: Error.
	self should: [ suite parseCellSpec: 'bad=only_vm_no_image' ] raise: Error.
	self should: [ suite parseCellSpec: 'bad=vm::img::unknown_flag' ] raise: Error.
	self should: [ suite parseCellSpec: 'bad=vm::img::env=MALFORMED' ] raise: Error
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testM6DriverEmitAndFinalizeRoundTrip [

	| suite tmpDir jsonFile mdFile report |
	suite := LLVMM6BenchmarkSuite new.
	tmpDir := FileLocator temp / ('llvm-m6-driver-test-' , UUID new asString).
	[
		jsonFile := tmpDir / 'out.json'.
		mdFile := tmpDir / 'out.md'.
		suite
			emitDriverFilesInto: tmpDir pathString
			cellSpecs: #(
				'native_baseline=build/vm/pharo::images/base.image'
				'native_m8=build/vm-m8/pharo::images/m8.image::env=LLVMIR_AOT_PIN=auto'
			)
			corpusPath: (tmpDir / 'symbols_33k.txt') pathString
			corpusSize: 33000
			warmup: 1
			iterations: 3
			runApps: true
			runKernels: true
			runEdges: true.
		self assert: (tmpDir / 'extract_corpus.st') exists.
		self assert: (tmpDir / 'bench_workload.st') exists.
		self assert: (tmpDir / 'cells_manifest.tsv') exists.

		(tmpDir / 'cell_1.out') writeStreamDo: [ :ws |
			ws nextPutAll: (self sampleCellStdoutScale: 2.0) ].
		(tmpDir / 'cell_1_stats.err') writeStreamDo: [ :ws |
			ws nextPutAll: '[LLVM-IR Pass 3 AOT] table=161 matches=1200 prim_stay=50'; lf ].
		(tmpDir / 'cell_2.out') writeStreamDo: [ :ws |
			ws nextPutAll: (self sampleCellStdoutScale: 1.0) ].
		(tmpDir / 'cell_2_stats.err') writeStreamDo: [ :ws |
			ws nextPutAll: '[LLVM-IR Pass 3 AOT] table=180 matches=9800 prim_stay=12'; lf.
			ws nextPutAll: '[LLVM-IR Pass 2 JIT] compiled=65 aot_pin_declines=13'; lf ].

		report := suite
			          finalizeRunDirectory: tmpDir pathString
			          corpusSize: 33000
			          warmup: 1
			          iterations: 3
			          runApps: true
			          runKernels: true
			          runEdges: true
			          withStats: true
			          jsonOut: jsonFile pathString
			          markdownOut: mdFile pathString.
		self assert: (report at: 'parity_ok').
		self assert: jsonFile exists.
		self assert: mdFile exists.
		self assert: (jsonFile contents includesSubstring: '"aot_pin_declines": 13').
		self assert: (mdFile contents includesSubstring: '**2.00x**')
	] ensure: [ tmpDir ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testM6MarkdownAndJsonReportFormatting [

	| suite pBase pOpt cells report md json |
	suite := LLVMM6BenchmarkSuite new.
	pBase := suite parseCellOutput: (self sampleCellStdoutScale: 2.0).
	pOpt := suite parseCellOutput: (self sampleCellStdoutScale: 1.0).
	cells := Dictionary new.
	cells at: 'native_baseline' put: (Dictionary new
			 at: 'vm' put: 'build/vm-base/pharo';
			 at: 'image' put: 'images/base.image';
			 at: 'is_wasm' put: false;
			 at: 'env' put: Dictionary new;
			 at: 'timings' put: (pBase at: 'timings');
			 at: 'edges' put: (pBase at: 'edges');
			 yourself).
	cells at: 'native_m8' put: (Dictionary new
			 at: 'vm' put: 'build/vm-m8/pharo';
			 at: 'image' put: 'images/annot.image';
			 at: 'is_wasm' put: false;
			 at: 'env' put: (Dictionary new at: 'LLVMIR_AOT_PIN' put: 'auto'; yourself);
			 at: 'timings' put: (pOpt at: 'timings');
			 at: 'edges' put: (pOpt at: 'edges');
			 yourself).
	report := suite
		          assembleReportForCellOrder: #( 'native_baseline' 'native_m8' )
		          cells: cells
		          corpusSize: 33000
		          warmup: 1
		          iterations: 3
		          expectApps: true
		          expectKernels: true
		          expectEdges: true.
	self assert: (report at: 'parity_ok').
	md := suite formatMarkdown: report.
	self assert: (md includesSubstring: '### End-to-End Real-World App Workloads').
	self assert: (md includesSubstring: '### Per-Method Isolated Kernel Benchmarks').
	self assert: (md includesSubstring: '### Bailout / Guard Edge Tests').
	self assert: (md includesSubstring: 'native_m8 vs native_baseline').
	self assert: (md includesSubstring: '**2.00x**').
	self assert: (md includesSubstring: '(OK)').
	self assert: (md includesSubstring: 'PASS (2/2 cells identical)').

	json := suite formatJson: report.
	self assert: (json includesSubstring: '"corpus_size": 33000').
	self assert: (json includesSubstring: '"parity_ok": true').
	self assert: (json includesSubstring: '"native_baseline": {').
	self assert: (json includesSubstring: '"native_m8": {').
	self assert: (json includesSubstring: '"sha256_16": "')
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testM6Sha256AndParityEnforcement [

	| suite p1 p2 cells errs badDigest badEdge missingCell |
	suite := LLVMM6BenchmarkSuite new.
	self
		assert: (LLVMM6BenchmarkSuite sha256Hex16ForString: 'abc')
		equals: 'ba7816bf8f01cfea'.

	p1 := suite parseCellOutput: (self sampleCellStdoutScale: 1.0).
	p2 := suite parseCellOutput: (self sampleCellStdoutScale: 0.5).
	self assert: (p1 at: 'timings') size equals: 21.
	self assert: (p1 at: 'edges') size equals: 4.
	self
		assert: (((p1 at: 'timings') at: 'app_fzf') at: 'median_ms')
		equals: 13.0.
	self
		assert: (((p1 at: 'timings') at: 'app_fzf') at: 'min_ms')
		equals: 11.0.
	self
		assert: (((p1 at: 'timings') at: 'app_fzf') at: 'max_ms')
		equals: 15.0.

	cells := Dictionary new.
	cells at: 'native_baseline' put: p1.
	cells at: 'native_m8' put: p2.
	errs := suite
		        checkParityForCells: cells
		        cellOrder: #( 'native_baseline' 'native_m8' )
		        expectApps: true
		        expectKernels: true
		        expectEdges: true.
	self assert: errs isEmpty.

	badDigest := suite parseCellOutput: (self sampleCellStdoutScale: 0.5).
	((badDigest at: 'timings') at: 'kern_rt_hilbert16')
		at: 'digest' put: 'corrupted_digest';
		at: 'sha256_16' put: (suite sha256Hex16ForString: 'corrupted_digest').
	cells at: 'native_m8' put: badDigest.
	errs := suite
		        checkParityForCells: cells
		        cellOrder: #( 'native_baseline' 'native_m8' )
		        expectApps: true
		        expectKernels: true
		        expectEdges: true.
	self assert: errs size equals: 1.
	self assert: (errs first includesSubstring: 'PARITY MISMATCH on ''kern_rt_hilbert16''').

	badEdge := suite parseCellOutput: (self sampleCellStdoutScale: 0.5).
	(badEdge at: 'edges') at: 'edge_csv_overflow_utf8' put: 'wrong_edge_output'.
	cells at: 'native_m8' put: badEdge.
	errs := suite
		        checkParityForCells: cells
		        cellOrder: #( 'native_baseline' 'native_m8' )
		        expectApps: true
		        expectKernels: true
		        expectEdges: true.
	self assert: errs size equals: 1.
	self assert: (errs first includesSubstring: 'EDGE PARITY MISMATCH on ''edge_csv_overflow_utf8''').

	missingCell := suite parseCellOutput: (self sampleCellStdoutScale: 0.5).
	(missingCell at: 'timings') removeKey: 'app_rtree'.
	(missingCell at: 'edges') removeKey: 'edge_fzf_non_ascii'.
	cells at: 'native_m8' put: missingCell.
	errs := suite
		        checkParityForCells: cells
		        cellOrder: #( 'native_baseline' 'native_m8' )
		        expectApps: true
		        expectKernels: true
		        expectEdges: true.
	self assert: (errs anySatisfy: [ :e | e includesSubstring: 'BENCHMARK SET MISMATCH' ]).
	self assert: (errs anySatisfy: [ :e | e includesSubstring: 'EDGE SET MISMATCH' ])
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testM6SuiteTwentyFiveSpecsAndScriptAst [

	| suite all corpusScript benchScript ast1 ast2 |
	suite := LLVMM6BenchmarkSuite new.
	self assert: suite appSpecs size equals: 4.
	self assert: suite kernelSpecs size equals: 17.
	self assert: suite edgeSpecs size equals: 4.
	all := suite allSpecs.
	self assert: all size equals: 25.
	self assert: suite allSpecNames asSet size equals: 25.
	self
		assert: (suite appSpecs collect: [ :s | s at: 'name' ])
		equals: LLVMM6BenchmarkSuite expectedAppKeys.
	self
		assert: (suite kernelSpecs collect: [ :s | s at: 'name' ])
		equals: LLVMM6BenchmarkSuite expectedKernelKeys.
	self
		assert: (suite edgeSpecs collect: [ :s | s at: 'name' ])
		equals: LLVMM6BenchmarkSuite expectedEdgeKeys.
	all do: [ :spec |
		self assert: (spec at: 'code') isNotEmpty.
		self assert: (spec at: 'description') isNotEmpty.
		self assert: ((spec at: 'code') allSatisfy: [ :ch | ch codePoint < 128 ]) ].

	corpusScript := suite
		                symbolCorpusExtractionScriptForOutputPath: 'tmp/symbols_33k.txt'
		                count: LLVMM6BenchmarkSuite defaultCorpusSize.
	ast1 := RBParser parseExpression: corpusScript.
	self assert: ast1 notNil.
	self assert: (corpusScript includesSubstring: '33000').

	benchScript := suite
		               benchmarkScriptForCorpusPath: 'tmp/symbols_33k.txt'
		               warmup: 1
		               iterations: 5
		               runApps: true
		               runKernels: true
		               runEdges: true.
	self assert: (benchScript allSatisfy: [ :ch | ch codePoint < 128 ]).
	ast2 := RBParser parseExpression: benchScript.
	self assert: ast2 notNil
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testM6TelemetryParsing [

	| suite stderr stats aot jit |
	suite := LLVMM6BenchmarkSuite new.
	stderr := String lf join: #(
		'[LLVM-IR Pass 3 AOT] table=180 matches=41200 first_calls=19 osr=88 prim_stay=1420 prim_bail=12(sw=3 fail=5 ep=2 ip=2) miss_stay=44 miss_bail=1 invals=2 clean_ci=9 fast_flags=0x3ff sel_flags=0x7ff'
		'  [162] FzfAlgorithm>>#calculateScore: hits=5001 spec=5000'
		'[LLVM-IR Pass 2 JIT] compiled=94 declined=13 code_bytes=78432(hot=51200 cold=27232) pic_misses=31 osr=7 flushes=0 scav_scans=4 aot_pin_declines=13 hints(eager=1 never=2 no_osr=3)'
	).
	stats := suite parseAotJitStats: stderr.
	aot := stats at: 'aot_summary'.
	jit := stats at: 'jit_summary'.

	self assert: (aot at: 'table') equals: 180.
	self assert: (aot at: 'matches') equals: 41200.
	self assert: (aot at: 'first_calls') equals: 19.
	self assert: (aot at: 'osr') equals: 88.
	self assert: (aot at: 'prim_stay') equals: 1420.
	self assert: (aot at: 'prim_bail') equals: 12.
	self assert: (aot at: 'prim_bail_sw') equals: 3.
	self assert: (aot at: 'prim_bail_fail') equals: 5.
	self assert: (aot at: 'prim_bail_ep') equals: 2.
	self assert: (aot at: 'prim_bail_ip') equals: 2.
	self assert: (aot at: 'miss_stay') equals: 44.
	self assert: (aot at: 'miss_bail') equals: 1.
	self assert: (aot at: 'invals') equals: 2.
	self assert: (aot at: 'clean_ci') equals: 9.
	self assert: (aot at: 'fast_flags') equals: '0x3ff'.
	self assert: (aot at: 'sel_flags') equals: '0x7ff'.
	self assert: (stats at: 'aot_method_lines') size equals: 1.

	self assert: (jit at: 'compiled') equals: 94.
	self assert: (jit at: 'declined') equals: 13.
	self assert: (jit at: 'code_bytes') equals: 78432.
	self assert: (jit at: 'hot_bytes') equals: 51200.
	self assert: (jit at: 'cold_bytes') equals: 27232.
	self assert: (jit at: 'pic_misses') equals: 31.
	self assert: (jit at: 'osr') equals: 7.
	self assert: (jit at: 'flushes') equals: 0.
	self assert: (jit at: 'scav_scans') equals: 4.
	self assert: (jit at: 'aot_pin_declines') equals: 13.
	self assert: (jit at: 'hint_eager') equals: 1.
	self assert: (jit at: 'hint_never') equals: 2.
	self assert: (jit at: 'hint_no_osr') equals: 3
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testNoHardcodedHostPathsInSuiteClasses [

	| p1 p2 targets |
	p1 := '/' , 'home' , '/'.
	p2 := '/' , 'data' , '/'.
	targets := {
		           LLVMRuntimeStressSuite.
		           LLVMRuntimeStressSuite class.
		           LLVMM6BenchmarkSuite.
		           LLVMM6BenchmarkSuite class.
		           self class }.
	targets do: [ :beh |
		beh methods do: [ :m |
			| src |
			src := m sourceCode.
			self deny: (src includesSubstring: p1).
			self deny: (src includesSubstring: p2) ] ]
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testStressSuiteEmitAndVerifyRunDirectory [

	| suite tmpDir emitted okSummary failSummary |
	suite := LLVMRuntimeStressSuite new.
	tmpDir := FileLocator temp / ('llvm-stress-test-' , UUID new asString).
	[
		emitted := suite
			           emitCasesMatching: #( 's1_' 's5' 's9' )
			           intoDirectory: tmpDir pathString.
		self assert: emitted size equals: 3.
		self assert: (tmpDir / 'manifest.tsv') exists.
		emitted do: [ :spec |
			| name outLine |
			name := spec at: 'name'.
			self assert: (tmpDir / (name , '.st')) exists.
			self assert: (tmpDir / (name , '.env')) exists.
			outLine := (spec at: 'sentinelMode') = #prefixPositiveInt
				           ifTrue: [ (spec at: 'sentinel') , '842' ]
				           ifFalse: [ spec at: 'sentinel' ].
			(tmpDir / (name , '.rc')) writeStreamDo: [ :ws | ws nextPutAll: '0' ].
			(tmpDir / (name , '.time')) writeStreamDo: [ :ws | ws nextPutAll: '0.42' ].
			(tmpDir / (name , '.out')) writeStreamDo: [ :ws | ws nextPutAll: outLine; lf ].
			(tmpDir / (name , '.err')) writeStreamDo: [ :ws |
				ws nextPutAll: '[LLVM-IR Pass 2 JIT] compiled=17 code_bytes=4096'; lf ] ].

		okSummary := suite
			             verifyRunDirectory: tmpDir pathString
			             vmPath: 'vm/pharo'
			             imagePath: 'img/VMMaker.image'.
		self assert: (okSummary at: 'allPassed').
		self assert: (okSummary at: 'passed') equals: 3.
		self assert: (okSummary at: 'failures') equals: 0.
		self assert: ((okSummary at: 'reportText') includesSubstring: '3/3 PASSED').

		(tmpDir / 's9_bulk_become_method_and_class.rc') ensureDelete;
			writeStreamDo: [ :ws | ws nextPutAll: '139' ].
		failSummary := suite
			               verifyRunDirectory: tmpDir pathString
			               vmPath: 'vm/pharo'
			               imagePath: 'img/VMMaker.image'.
		self deny: (failSummary at: 'allPassed').
		self assert: (failSummary at: 'passed') equals: 2.
		self assert: (failSummary at: 'failures') equals: 1.
		self assert: ((failSummary at: 'reportText') includesSubstring: 'FAIL(rc=139)').
		self assert: ((failSummary at: 'reportText') includesSubstring: '2/3 PASSED')
	] ensure: [ tmpDir ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testStressSuiteFilteringAndSentinelValidation [

	| suite filtered rOk rBadRc rWrongSentinel rBare rS5Ok rS5Low rS5Alpha badEnv |
	suite := LLVMRuntimeStressSuite new.
	self assert: (suite selectCasesMatching: #()) size equals: 16.
	filtered := suite selectCasesMatching: #( 'fork' 's7' ).
	self
		assert: (filtered collect: [ :s | s at: 'name' ])
		equals: #( 's1_fork_memfd_atfork_isolation' 's7_rsb_self_mutating_method_inval' ).

	rOk := suite
		       validateCaseNamed: 's1_fork_memfd_atfork_isolation'
		       exitCode: 0
		       stdout: '''STRESS_OK:PASS_S1_FORK_4_ROUNDS'''
		       stderr: '[LLVM-IR Pass 2 JIT] compiled=35 code_bytes=9120'.
	self assert: (rOk at: 'ok').
	self
		assert: (rOk at: 'jitStatsLine')
		equals: '[LLVM-IR Pass 2 JIT] compiled=35 code_bytes=9120'.

	rBadRc := suite
		          validateCaseNamed: 's1_fork_memfd_atfork_isolation'
		          exitCode: 1
		          stdout: 'STRESS_OK:PASS_S1_FORK_4_ROUNDS'
		          stderr: ''.
	self deny: (rBadRc at: 'ok').

	rWrongSentinel := suite
		                  validateCaseNamed: 's1_fork_memfd_atfork_isolation'
		                  exitCode: 0
		                  stdout: 'STRESS_OK:PASS_S2_MEGA_PIC_SUPER'
		                  stderr: ''.
	self deny: (rWrongSentinel at: 'ok').

	rBare := suite
		         validateCaseNamed: 's2_mega_pic_super_invalidation'
		         exitCode: 0
		         stdout: 'STRESS_OK'
		         stderr: ''.
	self deny: (rBare at: 'ok').

	rS5Ok := suite
		         validateCaseNamed: 's5_ffi_callback_reentrant_jit'
		         exitCode: 0
		         stdout: 'STRESS_OK:PASS_S5_FFI_CALLBACK_987'
		         stderr: ''.
	self assert: (rS5Ok at: 'ok').

	rS5Low := suite
		          validateCaseNamed: 's5_ffi_callback_reentrant_jit'
		          exitCode: 0
		          stdout: 'STRESS_OK:PASS_S5_FFI_CALLBACK_500'
		          stderr: ''.
	self deny: (rS5Low at: 'ok').

	rS5Alpha := suite
		            validateCaseNamed: 's5_ffi_callback_reentrant_jit'
		            exitCode: 0
		            stdout: 'STRESS_OK:PASS_S5_FFI_CALLBACK_bad'
		            stderr: ''.
	self deny: (rS5Alpha at: 'ok').

	badEnv := Dictionary new
		          at: 'UNRELATED_ENV_VAR' put: '1';
		          yourself.
	self should: [ suite validateEnvDictionary: badEnv ] raise: Error
]

{ #category : 'tests' }
LLVMRuntimeStressAndM6SuiteTest >> testStressSuiteCaseSpecsAndSyntax [

	| suite specs expectedNames |
	suite := LLVMRuntimeStressSuite new.
	specs := suite caseSpecs.
	self assert: specs size equals: 16.
	expectedNames := #(
		's1_fork_memfd_atfork_isolation'
		's2_mega_pic_super_invalidation'
		's3_retmap_unwind_exceptions_nlr_terminate'
		's4_gc_become_scavenge_storm'
		's5_ffi_callback_reentrant_jit'
		's6_simd_immutability_and_tails'
		's7_rsb_self_mutating_method_inval'
		's8_bytesymbol_pin_and_mega_cache'
		's9_bulk_become_method_and_class'
		's10_arena_flush_with_aot_entries'
		's11_object_as_method'
		's12_aot_recursion_limit_jit_resume'
		's13_bitblt_count_of_empty_rectangle'
		's14_plain_become'
		's15_perform_and_accessors'
		's16_bitblt_rules_match_plugin'
	).
	self assert: (specs collect: [ :s | s at: 'name' ]) equals: expectedNames.
	self assert: suite caseNames asSet size equals: 16.
	specs do: [ :spec |
		| code env ast |
		code := spec at: 'code'.
		env := spec at: 'env'.
		self assert: code isNotEmpty.
		self assert: (code allSatisfy: [ :ch | ch codePoint < 128 ]).
		self assert: (suite validateEnvDictionary: env).
		self assert: (env at: 'LLVMIR_JIT_STATS') equals: '1'.
		self assert: ((spec at: 'sentinel') beginsWith: 'STRESS_OK:PASS_S').
		ast := RBParser parseExpression: code.
		self assert: ast notNil ]
]

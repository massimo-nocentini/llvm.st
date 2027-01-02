"
Pure-Smalltalk cross-tier Pharo SistaV1 differential fuzzing harness, porting
the former Python tool `diff_fuzz.py` into `llvm.st` with zero Python dependency.

Combines the 81 targeted edge cases from `LLVMDiffFuzzTargetedCorpus` with
deterministic seeded SistaV1 cases from `LLVMDiffFuzzRandomASTGenerator`,
emits self-contained batch `.st` scripts verifying OpalCompiler bytecode/literal
digests, exact canonical value representations, and intra-VM tier consistency
(`iter 1` vs `iter N` across Pass 2 JIT and Pass 3 AOT thresholds), parses VM
outputs, crash/timeout logs, and `LLVMIR_JIT_STATS=1` / `LLVMIR_AOT_STATS=1`
telemetry, compares results across reference and stack oracles, and performs
1-minimal delta-debugging statement shrinking on mismatching random AST cases.
"
Class {
	#name : 'LLVMDiffFuzzHarness',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'vm configuration' }
LLVMDiffFuzzHarness class >> allowedVmFlagTokens [

	^ #( 'ref' 'wasm' 'jit' 'aot' 'debug' )
]

{ #category : 'script generation' }
LLVMDiffFuzzHarness class >> buildBatchScriptForCases: cases defaultIters: defaultIters [

	^ self new
		  buildBatchScriptForCases: cases
		  defaultIters: defaultIters
]

{ #category : 'corpus' }
LLVMDiffFuzzHarness class >> buildCorpusWithSeed: seedInteger randomCases: countInteger [

	^ self new
		  buildCorpusWithSeed: seedInteger
		  randomCases: countInteger
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliEmitRemainingFromEnv [

	| env seed casesCount iters debugCases isDebug afterCid outPath allCases laneCases idx remaining script |
	env := OSEnvironment current.
	seed := (env at: 'DIFF_FUZZ_SEED' ifAbsent: [ '1337' ]) asInteger.
	casesCount := (env at: 'DIFF_FUZZ_CASES' ifAbsent: [ '200' ]) asInteger.
	iters := (env at: 'DIFF_FUZZ_ITERS' ifAbsent: [ '40' ]) asInteger.
	debugCases := (env at: 'DIFF_FUZZ_DEBUG_CASES' ifAbsent: [ '90' ]) asInteger.
	isDebug := (env at: 'DIFF_FUZZ_LANE_IS_DEBUG' ifAbsent: [ '0' ]) = '1'.
	afterCid := env at: 'DIFF_FUZZ_AFTER_CASE_ID'.
	outPath := env at: 'DIFF_FUZZ_OUT_SCRIPT'.
	allCases := self buildCorpusWithSeed: seed randomCases: casesCount.
	laneCases := (isDebug and: [ debugCases > 0 and: [ allCases size > debugCases ] ])
		             ifTrue: [ allCases copyFrom: 1 to: debugCases ]
		             ifFalse: [ allCases ].
	idx := 0.
	1 to: laneCases size do: [ :i |
		((laneCases at: i) at: #caseId) = afterCid ifTrue: [ idx := i ] ].
	remaining := (idx > 0 and: [ idx < laneCases size ])
		             ifTrue: [ laneCases copyFrom: idx + 1 to: laneCases size ]
		             ifFalse: [ #() ].
	script := remaining isEmpty
		          ifTrue: [ '' ]
		          ifFalse: [ self buildBatchScriptForCases: remaining defaultIters: iters ].
	self writeUtf8File: outPath contents: script
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliExitError: messageString code: exitCode [

	Stdio stderr
		nextPutAll: 'ERROR: ';
		nextPutAll: messageString;
		lf;
		flush.
	Smalltalk exit: exitCode
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliLoadResolvedVmsFromEnv: env [

	| workDir repoRoot callerPwd specsFile vmsFilter refName vms seen |
	workDir := env at: 'DIFF_FUZZ_WORK_DIR'.
	repoRoot := env at: 'DIFF_FUZZ_REPO_ROOT'.
	callerPwd := env at: 'DIFF_FUZZ_CALLER_PWD' ifAbsent: [ repoRoot ].
	specsFile := workDir , '/vm_specs.txt'.
	vmsFilter := env at: 'DIFF_FUZZ_VMS_FILTER' ifAbsent: [ '' ].
	refName := env at: 'DIFF_FUZZ_REF' ifAbsent: [ '' ].
	vms := OrderedCollection new.
	seen := Set new.
	(specsFile asFileReference exists and: [
		 (self readUtf8File: specsFile) trimBoth isEmpty not ])
		ifTrue: [
			(self readUtf8File: specsFile) linesDo: [ :rawLine |
				| spec |
				spec := rawLine trimBoth.
				spec isEmpty ifFalse: [
					| cfg vpath vref isJs isExec |
					cfg := [ self parseVmSpec: spec ]
						       on: Error
						       do: [ :ex | self cliExitError: ex messageText code: 2 ].
					(seen includes: (cfg at: #name)) ifTrue: [
						self
							cliExitError: 'Duplicate --vm name: ' , (cfg at: #name)
							code: 2 ].
					vpath := self
						         resolvePath: (cfg at: #path)
						         relativeTo: callerPwd.
					cfg at: #path put: vpath.
					vref := vpath asFileReference.
					isJs := vpath asLowercase endsWith: '.js'.
					isExec := (vref respondsTo: #isExecutable)
						          ifTrue: [ vref isExecutable ]
						          ifFalse: [ true ].
					(vref isFile and: [ isJs or: [ isExec ] ]) ifFalse: [
						self
							cliExitError: 'Explicit VM binary not found or not executable: '
								, (cfg at: #name) , ' -> ' , vpath
							code: 2 ].
					seen add: (cfg at: #name).
					vms add: cfg ] ] ]
		ifFalse: [
			vms addAll: (self discoverExecutableVmsInRepoRoot: repoRoot) ].
	vmsFilter trimBoth isEmpty ifFalse: [
		vms := [ self filterVms: vms byCommaList: vmsFilter ]
			       on: Error
			       do: [ :ex | self cliExitError: ex messageText code: 2 ] ].
	vms isEmpty ifTrue: [
		self cliExitError: 'No Pharo VMs found!' code: 2 ].
	[ self resolveOraclesFromVms: vms explicitRefName: refName ]
		on: Error
		do: [ :ex | self cliExitError: ex messageText code: 2 ].
	^ vms asArray
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliPrepareFromEnv [

	| env workDir imagePath seed casesCount iters debugCases vms targeted randomCases allCases harness hasDebugScript fullScriptPath dbgScriptPath |
	env := OSEnvironment current.
	workDir := env at: 'DIFF_FUZZ_WORK_DIR'.
	imagePath := env at: 'DIFF_FUZZ_IMAGE'.
	seed := (env at: 'DIFF_FUZZ_SEED' ifAbsent: [ '1337' ]) asInteger.
	casesCount := (env at: 'DIFF_FUZZ_CASES' ifAbsent: [ '200' ]) asInteger.
	iters := (env at: 'DIFF_FUZZ_ITERS' ifAbsent: [ '40' ]) asInteger.
	debugCases := (env at: 'DIFF_FUZZ_DEBUG_CASES' ifAbsent: [ '90' ]) asInteger.
	vms := self cliLoadResolvedVmsFromEnv: env.
	harness := self new.
	targeted := LLVMDiffFuzzTargetedCorpus buildTargetedCases.
	randomCases := LLVMDiffFuzzRandomASTGenerator
		               generateCases: casesCount
		               seed: seed.
	allCases := targeted , randomCases.
	Stdio stdout
		nextPutAll: 'diff_fuzz: seed=' , seed printString
			, ', targeted=' , targeted size printString
			, ', random=' , randomCases size printString
			, ', total=' , allCases size printString
			, ', iters=' , iters printString
			, ', vms=' , vms size printString;
		lf;
		nextPutAll: '  image: ' , imagePath;
		lf;
		nextPutAll: '  lanes: '
			, (', ' join: (vms collect: [ :v | v at: #name ]));
		lf;
		flush.
	fullScriptPath := workDir , '/batch_all.st'.
	dbgScriptPath := workDir , '/batch_debug.st'.
	self
		writeUtf8File: fullScriptPath
		contents: (harness buildBatchScriptForCases: allCases defaultIters: iters).
	hasDebugScript := vms anySatisfy: [ :v |
		                  (v at: #isDebug) and: [
			                  debugCases > 0 and: [ allCases size > debugCases ] ] ].
	hasDebugScript ifTrue: [
		self
			writeUtf8File: dbgScriptPath
			contents: (harness
					 buildBatchScriptForCases: (allCases copyFrom: 1 to: debugCases)
					 defaultIters: iters) ].
	self
		writeLanesTsvAt: workDir , '/lanes.tsv'
		vms: vms
		allCasesCount: allCases size
		debugCases: debugCases
		fullScriptPath: fullScriptPath
		debugScriptPath: dbgScriptPath
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliPrintAllPassedBannerForReport: report totalCases: totalCases vmCount: vmCount [

	| skipped compared skipNote |
	skipped := report at: #skippedCount.
	compared := report at: #comparedCount.
	skipNote := skipped > 0
		            ifTrue: [
			            ' (' , skipped printString
			            , ' skipped: no non-Cogit stack oracle)' ]
		            ifFalse: [ '' ].
	Stdio stdout
		lf;
		nextPutAll: 'diff_fuzz: ALL ' , compared printString , '/'
			, totalCases printString
			, ' compared cases PASSED with 0 mismatches across '
			, vmCount printString , ' VMs!' , skipNote;
		lf;
		flush
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliPrintCaseBodyForId: cid caseMap: caseMap workDir: workDir [

	| shrunkFile bodyLines |
	shrunkFile := (workDir , '/shrunk/' , cid , '.txt') asFileReference.
	shrunkFile exists ifTrue: [
		| lines reproTag |
		lines := (self readUtf8File: shrunkFile fullName) lines.
		reproTag := lines isEmpty ifTrue: [ 'solo' ] ifFalse: [ lines first ].
		Stdio stdout
			nextPutAll: '    --- Shrunk Smalltalk Body [REPRO: ' , reproTag , '] ---';
			lf.
		2 to: lines size do: [ :lnIdx |
			Stdio stdout
				nextPutAll: '      ';
				nextPutAll: (lines at: lnIdx);
				lf ].
		^ self ].
	Stdio stdout
		nextPutAll: '    --- Smalltalk Body ---';
		lf.
	bodyLines := ((caseMap at: cid) at: #body) lines.
	1 to: (bodyLines size min: 30) do: [ :lnIdx |
		Stdio stdout
			nextPutAll: '      ';
			nextPutAll: (bodyLines at: lnIdx);
			lf ]
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliPrintMismatches: mismatches caseMap: caseMap stockVm: stockVm workDir: workDir [

	| shown limit stkName |
	Stdio stdout
		lf;
		nextPutAll: '=== MISMATCHES FOUND (' , mismatches size printString , ') ===';
		lf.
	shown := Set new.
	stkName := stockVm ifNil: [ 'stack-stock' ] ifNotNil: [ stockVm at: #name ].
	limit := mismatches size min: 25.
	1 to: limit do: [ :i |
		self
			cliPrintOneMismatch: (mismatches at: i)
			caseMap: caseMap
			stkName: stkName
			shown: shown
			workDir: workDir ].
	Stdio stdout flush
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliPrintOneMismatch: m caseMap: caseMap stkName: stkName shown: shown workDir: workDir [

	| cid oracleName vname refO badO stkO tag |
	cid := m at: #caseId.
	oracleName := m at: #oracleName.
	vname := m at: #vmName.
	refO := m at: #oracleOutcome.
	badO := m at: #badOutcome.
	stkO := m at: #stockOutcome.
	tag := (stkO notNil and: [
		        (stkO at: #repr) = (badO at: #repr) and: [
			        (stkO at: #status) = (badO at: #status) ] ])
		       ifTrue: [ ' [NOTE: matches ' , stkName , '; Cogit-only diff]' ]
		       ifFalse: [ '' ].
	Stdio stdout
		lf;
		nextPutAll: '  Case ' , cid , ' (' , (m at: #category) , ') on ' , vname
			, tag , ':';
		lf;
		nextPutAll: '    ' , (self padRight: oracleName to: 18) , ': status='
			, (refO at: #status) , ' digest=' , (refO at: #digest) , ' repr='
			, (self truncate: (refO at: #repr) to: 240);
		lf.
	(stkO notNil and: [ vname ~= stkName and: [ oracleName ~= stkName ] ])
		ifTrue: [
			Stdio stdout
				nextPutAll: '    ' , (self padRight: stkName to: 18) , ': status='
					, (stkO at: #status) , ' digest=' , (stkO at: #digest) , ' repr='
					, (self truncate: (stkO at: #repr) to: 240);
				lf ].
	Stdio stdout
		nextPutAll: '    ' , (self padRight: vname to: 18) , ': status='
			, (badO at: #status) , ' digest=' , (badO at: #digest) , ' repr='
			, (self truncate: (badO at: #repr) to: 240);
		lf.
	(shown includes: cid) ifFalse: [
		shown add: cid.
		self cliPrintCaseBodyForId: cid caseMap: caseMap workDir: workDir ]
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliPrintSummaryForVms: vms results: results allCases: allCases debugCases: debugCases wallMs: wallMs report: report stockVm: stockVm [

	| harness cogitQuirks compileErrors tierErrors |
	harness := self new.
	Stdio stdout
		lf;
		nextPutAll: '=== VM Execution Summary (wall='
			, (self formatMillisAsSeconds: wallMs) , 's) ===';
		lf.
	vms do: [ :vm |
		| r laneCnt okCnt extra extraStr |
		r := results at: (vm at: #name).
		laneCnt := (harness
			            laneCasesForVm: vm
			            fromAllCases: allCases
			            debugCases: debugCases) size.
		okCnt := (r at: #outcomes) values count: [ :o | (o at: #status) = 'OK' ].
		extra := OrderedCollection new.
		(vm at: #expectJit) ifTrue: [
			extra add: 'jit_compiled=' , (r at: #jitCompiled) printString ].
		(vm at: #expectAot) ifTrue: [
			extra add: 'aot_matches=' , (r at: #aotMatches) printString
				, ',aot_calls=' , (r at: #aotFirstCalls) printString ].
		extraStr := extra isEmpty
			            ifTrue: [ '' ]
			            ifFalse: [ ' [' , (', ' join: extra) , ']' ].
		Stdio stdout
			nextPutAll: '  ' , (self padRight: (vm at: #name) to: 20) , ': '
				, (self padLeft: okCnt printString to: 3) , '/'
				, (self padLeft: laneCnt printString to: 3) , ' OK  ('
				, (self padLeft: (self formatMillisAsSeconds: (r at: #elapsedMs)) to: 5)
				, 's)' , extraStr;
			lf ].
	cogitQuirks := report at: #cogitQuirks.
	cogitQuirks isEmpty ifFalse: [
		| stkLbl |
		stkLbl := stockVm ifNil: [ 'skipped' ] ifNotNil: [ stockVm at: #name ].
		Stdio stdout
			lf;
			nextPutAll: '=== Upstream Cogit Quirks (' , cogitQuirks size printString
				, '; stack_oracle=' , stkLbl , ') ===';
			lf.
		1 to: (cogitQuirks size min: 10) do: [ :i |
			| q co so |
			q := cogitQuirks at: i.
			co := q third.
			so := q fourth.
			Stdio stdout
				nextPutAll: '  ' , q first , ' (' , q second , '): cogit='
					, (co at: #status) , ' ' , (self truncate: (co at: #repr) to: 140)
					, ' | ' , stkLbl , '=' , (so at: #status) , ' '
					, (self truncate: (so at: #repr) to: 100);
				lf ] ].
	compileErrors := report at: #compileErrors.
	compileErrors isEmpty ifFalse: [
		Stdio stdout
			lf;
			nextPutAll: '=== Oracle Case Errors (' , compileErrors size printString , ') ===';
			lf.
		1 to: (compileErrors size min: 10) do: [ :i |
			| ce o |
			ce := compileErrors at: i.
			o := ce third.
			Stdio stdout
				nextPutAll: '  ' , ce first , ' [' , ce second , ']: '
					, (o at: #status) , ' ' , (o at: #repr);
				lf ] ].
	tierErrors := report at: #tierErrors.
	tierErrors isEmpty ifFalse: [
		Stdio stdout
			lf;
			nextPutAll: '=== Tier Engagement Failures (' , tierErrors size printString , ') ===';
			lf.
		tierErrors do: [ :te |
			Stdio stdout
				nextPutAll: '  - ' , te;
				lf ] ].
	Stdio stdout flush
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliReadLaneResultForVm: vm laneIndex: idx workDir: workDir laneCases: laneCases [

	| harness res remaining attempt logFile rcFile elapsedFile |
	harness := self new.
	res := harness newVmRunResultFor: vm.
	remaining := laneCases asArray.
	attempt := 1.
	[ remaining isEmpty not and: [ attempt <= 8 ] ] whileTrue: [
		logFile := (workDir , '/lane-' , idx printString , '/attempt-'
		            , attempt printString , '.log') asFileReference.
		rcFile := (workDir , '/lane-' , idx printString , '/attempt-'
		           , attempt printString , '.rc') asFileReference.
		logFile exists
			ifTrue: [
				| outText rcInt |
				outText := self readUtf8File: logFile fullName.
				rcInt := rcFile exists
					         ifTrue: [ (self readUtf8File: rcFile fullName) trimBoth asInteger ]
					         ifFalse: [ 1 ].
				remaining := harness
					             recordBatchAttemptOutput: outText
					             returnCode: rcInt
					             remainingCases: remaining
					             intoResult: res.
				attempt := attempt + 1 ]
			ifFalse: [ attempt := 99 ] ].
	elapsedFile := (workDir , '/lane-' , idx printString , '/elapsed_ms.txt')
		               asFileReference.
	res
		at: #elapsedMs
		put: (elapsedFile exists
				 ifTrue: [ (self readUtf8File: elapsedFile fullName) trimBoth asInteger ]
				 ifFalse: [ 0 ]).
	res at: #elapsed put: (res at: #elapsedMs) asFloat / 1000.0.
	^ res
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliShrinkStepFromEnv [

	| env workDir seed casesCount iters cid origBadStatus shrinkDir stateFile allCases origCase harness stmts setupN |
	env := OSEnvironment current.
	workDir := env at: 'DIFF_FUZZ_WORK_DIR'.
	seed := (env at: 'DIFF_FUZZ_SEED' ifAbsent: [ '1337' ]) asInteger.
	casesCount := (env at: 'DIFF_FUZZ_CASES' ifAbsent: [ '200' ]) asInteger.
	iters := (env at: 'DIFF_FUZZ_ITERS' ifAbsent: [ '40' ]) asInteger.
	cid := env at: 'DIFF_FUZZ_SHRINK_CID'.
	origBadStatus := env at: 'DIFF_FUZZ_SHRINK_ORIG_STATUS'.
	shrinkDir := env at: 'DIFF_FUZZ_SHRINK_DIR'.
	allCases := self buildCorpusWithSeed: seed randomCases: casesCount.
	origCase := allCases detect: [ :c | (c at: #caseId) = cid ].
	harness := self new.
	stmts := origCase at: #stmts.
	setupN := (origCase at: #setupCount ifAbsent: [ 7 ]) min: stmts size.
	stateFile := (shrinkDir , '/state.txt') asFileReference.
	stateFile exists ifFalse: [
		| allIdxCsv |
		allIdxCsv := ',' join: ((1 to: stmts size) collect: #printString).
		self
			writeUtf8File: shrinkDir , '/cand.st'
			contents: (harness buildBatchScriptForCases: { origCase } defaultIters: iters).
		self
			writeUtf8File: stateFile fullName
			contents: 'initial' , String lf , '0' , String lf , allIdxCsv.
		Smalltalk exit: 10 ].
	self
		cliShrinkTransitionInDir: shrinkDir
		workDir: workDir
		origCase: origCase
		origBadStatus: origBadStatus
		setupCount: setupN
		defaultIters: iters
		harness: harness
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliShrinkTransitionInDir: shrinkDir workDir: workDir origCase: origCase origBadStatus: origBadStatus setupCount: setupN defaultIters: iters harness: harness [

	| stateLines phase tryPos kept stmts cid oRef oBad nextTryPos candCase |
	cid := origCase at: #caseId.
	stmts := origCase at: #stmts.
	stateLines := (self readUtf8File: shrinkDir , '/state.txt') lines.
	phase := stateLines first trimBoth.
	tryPos := (stateLines at: 2) trimBoth asInteger.
	kept := (((stateLines at: 3) splitOn: $,) reject: #isEmpty) collect: #asInteger.
	oRef := harness
		        parseSoloOutput: (self readUtf8File: shrinkDir , '/oracle.log')
		        returnCode: (self readUtf8File: shrinkDir , '/oracle.rc') trimBoth asInteger
		        forCase: origCase.
	oBad := harness
		        parseSoloOutput: (self readUtf8File: shrinkDir , '/bad.log')
		        returnCode: (self readUtf8File: shrinkDir , '/bad.rc') trimBoth asInteger
		        forCase: origCase.
	phase = 'initial'
		ifTrue: [
			| reprosSolo |
			reprosSolo := (oRef at: #status) = 'OK' and: [
				              (oBad at: #status) ~= 'OK' or: [
					              (oBad at: #repr) ~= (oRef at: #repr) or: [
						              (oBad at: #digest) ~= (oRef at: #digest) ] ] ].
			(reprosSolo not or: [ kept size <= setupN ]) ifTrue: [
				| tag |
				tag := reprosSolo
					       ifTrue: [ 'solo' ]
					       ifFalse: [ 'batch-only/history-dependent' ].
				self
					writeUtf8File: workDir , '/shrunk/' , cid , '.txt'
					contents: tag , String lf , (origCase at: #body).
				Smalltalk exit: 0 ].
			nextTryPos := kept size ]
		ifFalse: [
			| stillFails |
			stillFails := (oRef at: #status) = 'OK' and: [
				              (oBad at: #status) = origBadStatus and: [
					              (oBad at: #status) ~= 'OK' or: [
						              (oBad at: #repr) ~= (oRef at: #repr) or: [
							              (oBad at: #digest) ~= (oRef at: #digest) ] ] ] ].
			stillFails
				ifTrue: [
					kept := (kept copyFrom: 1 to: tryPos - 1)
					        , (kept copyFrom: tryPos + 1 to: kept size).
					nextTryPos := kept size ]
				ifFalse: [ nextTryPos := tryPos - 1 ] ].
	(nextTryPos <= setupN or: [ kept size <= setupN ]) ifTrue: [
		| finalStmts finalBody |
		finalStmts := kept collect: [ :kIdx | stmts at: kIdx ].
		finalBody := LLVMDiffFuzzRandomASTGenerator
			             formatCaseBodyWithTemps: (origCase at: #temps)
			             statements: finalStmts
			             returnExpr: (origCase at: #retExpr).
		self
			writeUtf8File: workDir , '/shrunk/' , cid , '.txt'
			contents: 'solo' , String lf , finalBody.
		Smalltalk exit: 0 ].
	candCase := harness
		            candidateCaseFrom: origCase
		            statements: (((kept copyFrom: 1 to: nextTryPos - 1)
				              , (kept copyFrom: nextTryPos + 1 to: kept size))
				             collect: [ :kIdx | stmts at: kIdx ]).
	self
		writeUtf8File: shrinkDir , '/cand.st'
		contents: (harness buildBatchScriptForCases: { candCase } defaultIters: iters).
	self
		writeUtf8File: shrinkDir , '/state.txt'
		contents: 'probe' , String lf , nextTryPos printString , String lf
			, (',' join: (kept collect: #printString)).
	Smalltalk exit: 10
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliVerifyFromEnv [

	| env workDir seed casesCount debugCases wallMs noShrink skipSummary refName vms oracles refVm stockVm allCases caseMap harness results report mismatches |
	env := OSEnvironment current.
	workDir := env at: 'DIFF_FUZZ_WORK_DIR'.
	seed := (env at: 'DIFF_FUZZ_SEED' ifAbsent: [ '1337' ]) asInteger.
	casesCount := (env at: 'DIFF_FUZZ_CASES' ifAbsent: [ '200' ]) asInteger.
	debugCases := (env at: 'DIFF_FUZZ_DEBUG_CASES' ifAbsent: [ '90' ]) asInteger.
	wallMs := (env at: 'DIFF_FUZZ_WALL_MS' ifAbsent: [ '0' ]) asInteger.
	noShrink := (env at: 'DIFF_FUZZ_NO_SHRINK' ifAbsent: [ '0' ]) = '1'.
	skipSummary := (env at: 'DIFF_FUZZ_SKIP_SUMMARY' ifAbsent: [ '0' ]) = '1'.
	refName := env at: 'DIFF_FUZZ_REF' ifAbsent: [ '' ].
	vms := self cliLoadResolvedVmsFromEnv: env.
	oracles := self resolveOraclesFromVms: vms explicitRefName: refName.
	refVm := oracles first.
	stockVm := oracles second.
	allCases := self buildCorpusWithSeed: seed randomCases: casesCount.
	caseMap := Dictionary new.
	allCases do: [ :c | caseMap at: (c at: #caseId) put: c ].
	harness := self new.
	results := Dictionary new.
	1 to: vms size do: [ :idx |
		| vm laneCases |
		vm := vms at: idx.
		laneCases := harness
			             laneCasesForVm: vm
			             fromAllCases: allCases
			             debugCases: debugCases.
		results
			at: (vm at: #name)
			put: (self
					 cliReadLaneResultForVm: vm
					 laneIndex: idx
					 workDir: workDir
					 laneCases: laneCases) ].
	report := harness
		          compareResults: results
		          vms: vms
		          allCases: allCases
		          refVm: refVm
		          stockVm: stockVm
		          debugCases: debugCases.
	skipSummary ifFalse: [
		self
			cliPrintSummaryForVms: vms
			results: results
			allCases: allCases
			debugCases: debugCases
			wallMs: wallMs
			report: report
			stockVm: stockVm ].
	mismatches := report at: #mismatches.
	mismatches isEmpty ifFalse: [
		noShrink ifFalse: [
			(self
				 cliWritePendingShrinkPlan: mismatches
				 vms: vms
				 caseMap: caseMap
				 workDir: workDir) ifTrue: [ Smalltalk exit: 3 ] ].
		self
			cliPrintMismatches: mismatches
			caseMap: caseMap
			stockVm: stockVm
			workDir: workDir.
		Smalltalk exit: 1 ].
	((report at: #compileErrors) isEmpty not or: [
		 (report at: #tierErrors) isEmpty not ]) ifTrue: [ Smalltalk exit: 1 ].
	self
		cliPrintAllPassedBannerForReport: report
		totalCases: allCases size
		vmCount: vms size.
	Smalltalk exit: 0
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> cliWritePendingShrinkPlan: mismatches vms: vms caseMap: caseMap workDir: workDir [

	| vmIndexByName pending shown limit |
	vmIndexByName := Dictionary new.
	1 to: vms size do: [ :idx |
		vmIndexByName at: ((vms at: idx) at: #name) put: idx ].
	pending := OrderedCollection new.
	shown := Set new.
	limit := mismatches size min: 25.
	1 to: limit do: [ :i |
		| m cid |
		m := mismatches at: i.
		cid := m at: #caseId.
		(shown includes: cid) ifFalse: [
			shown add: cid.
			(((caseMap at: cid) at: #category) = 'random_ast' and: [
				 ((workDir , '/shrunk/' , cid , '.txt') asFileReference exists) not ])
				ifTrue: [
					pending add: cid , Character tab asString
						, (vmIndexByName at: (m at: #oracleName)) printString
						, Character tab asString
						, (vmIndexByName at: (m at: #vmName)) printString
						, Character tab asString
						, ((m at: #badOutcome) at: #status) ] ] ].
	pending isEmpty ifTrue: [ ^ false ].
	(workDir , '/shrunk') asFileReference ensureCreateDirectory.
	self
		writeUtf8File: workDir , '/shrink_plan.tsv'
		contents: (String lf join: pending) , String lf.
	^ true
]

{ #category : 'vm configuration' }
LLVMDiffFuzzHarness class >> defaultCandidateSpecsForRepoRoot: repoRootString [

	| r |
	r := repoRootString.
	^ {
		  (self
			   vmConfigNamed: 'cogit'
			   path: r , '/build/build/vm/pharo'
			   isWasm: false
			   isDebug: false
			   isRef: true
			   expectJit: false
			   expectAot: false).
		  (self
			   vmConfigNamed: 'stack-stock'
			   path: r , '/build/stack-stock/build/vm/pharo'
			   isWasm: false
			   isDebug: false
			   isRef: true
			   expectJit: false
			   expectAot: false).
		  (self
			   vmConfigNamed: 'pass1-native'
			   path: r , '/build/stack-llvm/build/vm/pharo'
			   isWasm: false
			   isDebug: false
			   isRef: false
			   expectJit: false
			   expectAot: false).
		  (self
			   vmConfigNamed: 'pass2-jit'
			   path: r , '/build/stack-llvm-jit/build/vm/pharo'
			   isWasm: false
			   isDebug: false
			   isRef: false
			   expectJit: true
			   expectAot: false).
		  (self
			   vmConfigNamed: 'pass2-jit-debug'
			   path: r , '/build/stack-llvm-jit-debug/build/vm/pharo'
			   isWasm: false
			   isDebug: true
			   isRef: false
			   expectJit: true
			   expectAot: false).
		  (self
			   vmConfigNamed: 'pass3-aot'
			   path: r , '/build/stack-llvm-aot/build/vm/pharo'
			   isWasm: false
			   isDebug: false
			   isRef: false
			   expectJit: false
			   expectAot: true).
		  (self
			   vmConfigNamed: 'pass3-aot-debug'
			   path: r , '/build/stack-llvm-aot-debug/build/vm/pharo'
			   isWasm: false
			   isDebug: true
			   isRef: false
			   expectJit: false
			   expectAot: true).
		  (self
			   vmConfigNamed: 'hybrid-jit-aot'
			   path: r , '/build/stack-llvm-jit-aot/build/vm/pharo'
			   isWasm: false
			   isDebug: false
			   isRef: false
			   expectJit: true
			   expectAot: true).
		  (self
			   vmConfigNamed: 'hybrid-jit-aot-dbg'
			   path: r , '/build/stack-llvm-jit-aot-debug/build/vm/pharo'
			   isWasm: false
			   isDebug: true
			   isRef: false
			   expectJit: true
			   expectAot: true).
		  (self
			   vmConfigNamed: 'pass1-wasm'
			   path: r , '/build-wasm-llvmir/node/pharo'
			   isWasm: true
			   isDebug: false
			   isRef: false
			   expectJit: false
			   expectAot: false).
		  (self
			   vmConfigNamed: 'pass3-wasm-aot'
			   path: r , '/build-wasm-llvmir-aot/node/pharo'
			   isWasm: true
			   isDebug: false
			   isRef: false
			   expectJit: false
			   expectAot: true) }
]

{ #category : 'vm configuration' }
LLVMDiffFuzzHarness class >> discoverExecutableVmsInRepoRoot: repoRootString [

	^ (self defaultCandidateSpecsForRepoRoot: repoRootString) select: [ :cfg |
		  | ref isExec |
		  ref := (cfg at: #path) asFileReference.
		  isExec := (ref respondsTo: #isExecutable)
			            ifTrue: [ ref isExecutable ]
			            ifFalse: [ true ].
		  ref isFile and: [ isExec ] ]
]

{ #category : 'formatting' }
LLVMDiffFuzzHarness class >> escapeSmalltalkString: aString [

	^ '''' , (aString copyReplaceAll: '''' with: '''''') , ''''
]

{ #category : 'vm configuration' }
LLVMDiffFuzzHarness class >> filterVms: vmConfigs byCommaList: commaString [

	| wanted byName missing |
	wanted := ((commaString splitOn: $,) collect: #trimBoth) reject: #isEmpty.
	byName := Dictionary new.
	vmConfigs do: [ :v | byName at: (v at: #name) put: v ].
	missing := wanted reject: [ :w | byName includesKey: w ].
	missing isEmpty ifFalse: [
		Error signal: 'Requested VM lane(s) not found or not executable: '
			, (', ' join: missing) ].
	^ (wanted collect: [ :w | byName at: w ]) asArray
]

{ #category : 'formatting' }
LLVMDiffFuzzHarness class >> formatMillisAsSeconds: millisInteger [

	| cs whole frac fracStr |
	cs := (millisInteger max: 0) + 5 // 10.
	whole := cs // 100.
	frac := cs \\ 100.
	fracStr := frac < 10
		           ifTrue: [ '0' , frac printString ]
		           ifFalse: [ frac printString ].
	^ whole printString , '.' , fracStr
]

{ #category : 'outcomes' }
LLVMDiffFuzzHarness class >> outcomeStatus: statusString digest: digestString repr: reprString [

	| d |
	d := Dictionary new.
	d at: #status put: statusString.
	d at: #digest put: digestString.
	d at: #repr put: reprString.
	^ d
]

{ #category : 'formatting' }
LLVMDiffFuzzHarness class >> padLeft: aString to: width [

	aString size >= width ifTrue: [ ^ aString ].
	^ (String new: width - aString size withAll: Character space) , aString
]

{ #category : 'formatting' }
LLVMDiffFuzzHarness class >> padRight: aString to: width [

	aString size >= width ifTrue: [ ^ aString ].
	^ aString , (String new: width - aString size withAll: Character space)
]

{ #category : 'vm configuration' }
LLVMDiffFuzzHarness class >> parseVmSpec: specString [
	"Parse --vm NAME=PATH[:flag1,flag2,...] or NAME=wasm:PATH[:flags] / NAME=node:PATH[:flags]."

	| eqIdx name rest prefixWasm colonIdx path flags lname |
	eqIdx := specString indexOf: $=.
	eqIdx = 0 ifTrue: [
		Error signal: 'Invalid --vm spec ' , specString printString
			, ': expected NAME=PATH[:flags]' ].
	name := (specString copyFrom: 1 to: eqIdx - 1) trimBoth.
	name isEmpty ifTrue: [
		Error signal: 'Invalid --vm spec ' , specString printString
			, ': empty VM name' ].
	rest := (specString copyFrom: eqIdx + 1 to: specString size) trimBoth.
	rest isEmpty ifTrue: [
		Error signal: 'Invalid --vm spec ' , specString printString
			, ': empty VM path' ].
	prefixWasm := false.
	(rest asLowercase beginsWith: 'wasm:') ifTrue: [
		prefixWasm := true.
		rest := (rest copyFrom: 6 to: rest size) trimBoth ].
	(rest asLowercase beginsWith: 'node:') ifTrue: [
		prefixWasm := true.
		rest := (rest copyFrom: 6 to: rest size) trimBoth ].
	path := rest.
	flags := nil.
	colonIdx := rest lastIndexOf: $:.
	colonIdx > 1 ifTrue: [
		| candPath candFlags toks |
		candPath := (rest copyFrom: 1 to: colonIdx - 1) trimBoth.
		candFlags := (rest copyFrom: colonIdx + 1 to: rest size) trimBoth.
		toks := ((candFlags splitOn: $,) collect: [ :t | t trimBoth asLowercase ])
			        reject: #isEmpty.
		(toks isEmpty not and: [
			 toks allSatisfy: [ :t | self allowedVmFlagTokens includes: t ] ])
			ifTrue: [
				path := candPath.
				flags := toks asSet ]
			ifFalse: [
				(toks isEmpty not and: [ (candFlags includes: $/) not ]) ifTrue: [
					| bad |
					bad := toks reject: [ :t | self allowedVmFlagTokens includes: t ].
					Error signal: 'Invalid --vm flag(s) ' , bad asArray printString
						, ' in ' , specString printString
						, ': allowed flags are aot, debug, jit, ref, wasm' ] ] ].
	lname := name asLowercase.
	flags ifNotNil: [
		^ self
			  vmConfigNamed: name
			  path: path
			  isWasm: (prefixWasm or: [ flags includes: 'wasm' ])
			  isDebug: (flags includes: 'debug')
			  isRef: (flags includes: 'ref')
			  expectJit: (flags includes: 'jit')
			  expectAot: (flags includes: 'aot') ].
	^ self
		  vmConfigNamed: name
		  path: path
		  isWasm: (prefixWasm or: [
				   (lname includesSubstring: 'wasm') or: [
					   path asLowercase endsWith: '.js' ] ])
		  isDebug: ((lname includesSubstring: 'debug') or: [
				   lname includesSubstring: 'dbg' ])
		  isRef: (lname = 'cogit' or: [ lname = 'stack-stock' ])
		  expectJit: ((lname includesSubstring: 'jit') or: [
				   lname includesSubstring: 'hybrid' ])
		  expectAot: ((lname includesSubstring: 'aot') or: [
				   lname includesSubstring: 'hybrid' ])
]

{ #category : 'file io' }
LLVMDiffFuzzHarness class >> readUtf8File: pathString [

	^ pathString asFileReference readStreamEncoded: 'utf8' do: [ :s | s upToEnd ]
]

{ #category : 'vm configuration' }
LLVMDiffFuzzHarness class >> resolveOraclesFromVms: vmConfigs explicitRefName: refNameOrNil [

	| refVm stockVm |
	(refNameOrNil notNil and: [ refNameOrNil trimBoth isEmpty not ])
		ifTrue: [
			refVm := vmConfigs
				         detect: [ :v | (v at: #name) = refNameOrNil trimBoth ]
				         ifNone: [
					         Error signal: 'Requested --ref oracle '
						         , refNameOrNil printString , ' is not in lanes!' ] ]
		ifFalse: [
			refVm := vmConfigs
				         detect: [ :v | (v at: #name) = 'cogit' ]
				         ifNone: [
					         vmConfigs
						         detect: [ :v | (v at: #name) = 'stack-stock' ]
						         ifNone: [
							         vmConfigs
								         detect: [ :v | v at: #isRef ]
								         ifNone: [ nil ] ] ] ].
	refVm ifNil: [
		Error signal:
			'No reference oracle (`cogit`, `stack-stock`, `:ref`, or `--ref`) is present in lanes!' ].
	stockVm := vmConfigs
		           detect: [ :v | (v at: #name) = 'stack-stock' ]
		           ifNone: [
			           vmConfigs
				           detect: [ :v |
					           (v at: #isRef) and: [
						           (v at: #name) ~= (refVm at: #name) and: [
							           ((v at: #name) asLowercase includesSubstring: 'cogit')
								           not ] ] ]
				           ifNone: [ nil ] ].
	^ {
		  refVm.
		  stockVm }
]

{ #category : 'file io' }
LLVMDiffFuzzHarness class >> resolvePath: pathString relativeTo: baseDirString [

	(pathString beginsWith: '/') ifTrue: [ ^ pathString ].
	^ (baseDirString asFileReference resolveString: pathString) fullName
]

{ #category : 'formatting' }
LLVMDiffFuzzHarness class >> truncate: aString to: maxLen [

	aString size <= maxLen ifTrue: [ ^ aString ].
	^ aString copyFrom: 1 to: maxLen
]

{ #category : 'vm configuration' }
LLVMDiffFuzzHarness class >> vmConfigNamed: nameString path: pathString isWasm: wasmBool isDebug: debugBool isRef: refBool expectJit: jitBool expectAot: aotBool [

	| d |
	d := Dictionary new.
	d at: #name put: nameString.
	d at: #path put: pathString.
	d at: #isWasm put: wasmBool.
	d at: #isDebug put: debugBool.
	d at: #isRef put: refBool.
	d at: #expectJit put: jitBool.
	d at: #expectAot put: aotBool.
	^ d
]

{ #category : 'cli' }
LLVMDiffFuzzHarness class >> writeLanesTsvAt: tsvPath vms: vms allCasesCount: allCount debugCases: debugCases fullScriptPath: fullScriptPath debugScriptPath: debugScriptPath [

	| content |
	content := String streamContents: [ :s |
		           1 to: vms size do: [ :idx |
			           | v useDbg laneCnt scriptPath |
			           v := vms at: idx.
			           useDbg := (v at: #isDebug) and: [
				                     debugCases > 0 and: [ allCount > debugCases ] ].
			           laneCnt := useDbg
				                      ifTrue: [ debugCases ]
				                      ifFalse: [ allCount ].
			           scriptPath := useDbg
				                         ifTrue: [ debugScriptPath ]
				                         ifFalse: [ fullScriptPath ].
			           s
				           nextPutAll: idx printString;
				           tab;
				           nextPutAll: (v at: #name);
				           tab;
				           nextPutAll: (v at: #path);
				           tab;
				           nextPutAll: ((v at: #isWasm) ifTrue: [ '1' ] ifFalse: [ '0' ]);
				           tab;
				           nextPutAll: ((v at: #isDebug) ifTrue: [ '1' ] ifFalse: [ '0' ]);
				           tab;
				           nextPutAll: ((v at: #isRef) ifTrue: [ '1' ] ifFalse: [ '0' ]);
				           tab;
				           nextPutAll: ((v at: #expectJit) ifTrue: [ '1' ] ifFalse: [ '0' ]);
				           tab;
				           nextPutAll: ((v at: #expectAot) ifTrue: [ '1' ] ifFalse: [ '0' ]);
				           tab;
				           nextPutAll: laneCnt printString;
				           tab;
				           nextPutAll: scriptPath;
				           lf ] ].
	self writeUtf8File: tsvPath contents: content
]

{ #category : 'file io' }
LLVMDiffFuzzHarness class >> writeUtf8File: pathString contents: contentString [

	| ref |
	ref := pathString asFileReference.
	ref exists ifTrue: [ ref delete ].
	ref writeStreamEncoded: 'utf8' do: [ :s | s nextPutAll: contentString ]
]

{ #category : 'script generation' }
LLVMDiffFuzzHarness >> buildBatchScriptForCases: cases defaultIters: defaultIters [

	| raw |
	raw := String streamContents: [ :s |
		       s
			       nextPutAll: LLVMDiffFuzzTargetedCorpus pharoSetupPrelude;
			       lf;
			       nextPutAll: 'out := Stdio stdout.';
			       lf.
		       self emitRunOneClosureOn: s.
		       s lf.
		       cases do: [ :c |
			       | nIt |
			       nIt := (c at: #iters ifAbsent: [ nil ]) ifNil: [ defaultIters ].
			       s
				       nextPutAll: 'runOne value: ';
				       nextPutAll: (self class escapeSmalltalkString: (c at: #caseId));
				       nextPutAll: ' value: ';
				       nextPutAll: (self class escapeSmalltalkString: (c at: #body));
				       nextPutAll: ' value: ';
				       nextPutAll: nIt printString;
				       nextPut: $.;
				       lf ].
		       s
			       nextPutAll: 'out nextPutAll: ''DONE''; lf; flush.';
			       lf ].
	^ (raw copyReplaceAll: String crlf with: String lf)
		  copyReplaceAll: String cr
		  with: String lf
]

{ #category : 'corpus' }
LLVMDiffFuzzHarness >> buildCorpusWithSeed: seedInteger randomCases: countInteger [

	^ LLVMDiffFuzzTargetedCorpus buildTargetedCases
	  , (LLVMDiffFuzzRandomASTGenerator
			   generateCases: countInteger
			   seed: seedInteger)
]

{ #category : 'shrinking' }
LLVMDiffFuzzHarness >> candidateCaseFrom: fuzzCase statements: candidateStatements [

	| d |
	d := fuzzCase copy.
	d at: #stmts put: candidateStatements asArray.
	d
		at: #body
		put: (LLVMDiffFuzzRandomASTGenerator
				 formatCaseBodyWithTemps: (fuzzCase at: #temps)
				 statements: candidateStatements
				 returnExpr: (fuzzCase at: #retExpr)).
	^ d
]

{ #category : 'comparison' }
LLVMDiffFuzzHarness >> collectTierErrorsForVms: vmConfigs results: resultsByVmName [

	| tierErrors |
	tierErrors := OrderedCollection new.
	vmConfigs do: [ :vm |
		| r vname |
		vname := vm at: #name.
		r := resultsByVmName at: vname.
		(vm at: #expectJit) ifTrue: [
			(r at: #jitCompiled) = 0 ifTrue: [
				tierErrors add: vname , ': expected JIT compiled > 0, got 0' ] ].
		(vm at: #expectAot) ifTrue: [
			((r at: #aotMatches) = 0 or: [ (r at: #aotFirstCalls) = 0 ])
				ifTrue: [
					tierErrors add: vname
						, ': expected AOT matches>0 & first_calls>0, got matches='
						, (r at: #aotMatches) printString , ', calls='
						, (r at: #aotFirstCalls) printString ] ] ].
	^ tierErrors asArray
]

{ #category : 'comparison' }
LLVMDiffFuzzHarness >> compareCase: fuzzCase vms: vmConfigs results: resultsByVmName refVm: refVm stockVm: stockVmOrNil debugCases: debugCasesLimit allCases: allCases intoMismatches: mismatches compileErrors: compileErrors cogitQuirks: cogitQuirks [

	| cid refOutcomes stkOutcomes refO stkO oracleName oracleO skipCogit |
	cid := fuzzCase at: #caseId.
	refOutcomes := (resultsByVmName at: (refVm at: #name)) at: #outcomes.
	stkOutcomes := stockVmOrNil
		               ifNil: [ nil ]
		               ifNotNil: [ (resultsByVmName at: (stockVmOrNil at: #name)) at: #outcomes ].
	refO := refOutcomes at: cid ifAbsent: [ nil ].
	stkO := stkOutcomes
		        ifNil: [ nil ]
		        ifNotNil: [ stkOutcomes at: cid ifAbsent: [ nil ] ].
	oracleName := refVm at: #name.
	oracleO := refO.
	skipCogit := false.
	((fuzzCase at: #stackOracleOnly ifAbsent: [ false ]) and: [
		 stkO notNil and: [ (stkO at: #status) = 'OK' ] ])
		ifTrue: [
			oracleName := stockVmOrNil at: #name.
			oracleO := stkO.
			skipCogit := true ]
		ifFalse: [
			((fuzzCase at: #stackOracleOnly ifAbsent: [ false ]) and: [
				 ((refVm at: #name) asLowercase includesSubstring: 'cogit') and: [
					 stkO isNil ] ])
				ifTrue: [
					cogitQuirks add: {
							cid.
							'skipped-no-stack-oracle'.
							(refO ifNil: [
								 self class outcomeStatus: 'MISSING' digest: '' repr: '' ]).
							(self class outcomeStatus: 'SKIPPED' digest: '' repr: '') }.
					^ self ]
				ifFalse: [
					(refO notNil and: [
						 (refO at: #status) = 'TIER_MISMATCH' and: [
							 stkO notNil and: [ (stkO at: #status) = 'OK' ] ] ]) ifTrue: [
						cogitQuirks add: {
								cid.
								'cogit-tier-mismatch'.
								refO.
								stkO }.
						oracleName := stockVmOrNil at: #name.
						oracleO := stkO.
						skipCogit := true ] ] ].
	oracleO ifNil: [
		| missing |
		missing := self class outcomeStatus: 'MISSING' digest: '' repr: ''.
		mismatches add: (self
				 mismatchRecordForCase: fuzzCase
				 oracleName: oracleName
				 vmName: oracleName
				 oracleOutcome: missing
				 badOutcome: missing
				 stockOutcome: nil).
		^ self ].
	(oracleO at: #status) = 'OK' ifFalse: [
		compileErrors add: {
				cid.
				oracleName.
				oracleO }.
		^ self ].
	vmConfigs do: [ :vm |
		| vname |
		vname := vm at: #name.
		(vname = oracleName or: [
			 skipCogit and: [ vname asLowercase includesSubstring: 'cogit' ] ])
			ifFalse: [
				| outcomes o |
				outcomes := (resultsByVmName at: vname) at: #outcomes.
				o := outcomes at: cid ifAbsent: [ nil ].
				o
					ifNil: [
						| laneSubset |
						laneSubset := self
							              laneCasesForVm: vm
							              fromAllCases: allCases
							              debugCases: debugCasesLimit.
						(laneSubset anySatisfy: [ :lc | (lc at: #caseId) = cid ])
							ifTrue: [
								mismatches add: (self
										 mismatchRecordForCase: fuzzCase
										 oracleName: oracleName
										 vmName: vname
										 oracleOutcome: oracleO
										 badOutcome:
											 (self class outcomeStatus: 'MISSING' digest: '' repr: '')
										 stockOutcome: stkO) ] ]
					ifNotNil: [
						((o at: #status) ~= 'OK' or: [
							 (o at: #repr) ~= (oracleO at: #repr) or: [
								 (o at: #digest) ~= (oracleO at: #digest) ] ]) ifTrue: [
							mismatches add: (self
									 mismatchRecordForCase: fuzzCase
									 oracleName: oracleName
									 vmName: vname
									 oracleOutcome: oracleO
									 badOutcome: o
									 stockOutcome: stkO) ] ] ] ]
]

{ #category : 'comparison' }
LLVMDiffFuzzHarness >> compareResults: resultsByVmName vms: vmConfigs allCases: allCases refVm: refVm stockVm: stockVmOrNil debugCases: debugCasesLimit [

	| tierErrors mismatches compileErrors cogitQuirks skippedCnt report |
	tierErrors := self
		              collectTierErrorsForVms: vmConfigs
		              results: resultsByVmName.
	mismatches := OrderedCollection new.
	compileErrors := OrderedCollection new.
	cogitQuirks := OrderedCollection new.
	allCases do: [ :c |
		self
			compareCase: c
			vms: vmConfigs
			results: resultsByVmName
			refVm: refVm
			stockVm: stockVmOrNil
			debugCases: debugCasesLimit
			allCases: allCases
			intoMismatches: mismatches
			compileErrors: compileErrors
			cogitQuirks: cogitQuirks ].
	skippedCnt := cogitQuirks count: [ :q |
		              q second = 'skipped-no-stack-oracle' ].
	report := Dictionary new.
	report at: #tierErrors put: tierErrors.
	report at: #mismatches put: mismatches asArray.
	report at: #compileErrors put: compileErrors asArray.
	report at: #cogitQuirks put: cogitQuirks asArray.
	report at: #skippedCount put: skippedCnt.
	report at: #comparedCount put: allCases size - skippedCnt.
	report at: #passed put: (mismatches isEmpty and: [
			 compileErrors isEmpty and: [ tierErrors isEmpty ] ]).
	^ report
]

{ #category : 'script generation' }
LLVMDiffFuzzHarness >> emitRunOneClosureOn: aStream [

	| raw |
	raw := '
runOne := [ :cid :src :nIters |
    | m dig firstRepr lastRepr status |
    out nextPutAll: ''BEGIN ''; nextPutAll: cid; lf; flush.
    status := ''OK''.
    dig := ''NONE''.
    firstRepr := ''''.
    lastRepr := ''''.
    [
        m := installOn value: fuzzCls value: (''runCase '', String lf, src).
        dig := fuzzCls methodDigest: m.
        inst := fuzzCls new.
        1 to: nIters do: [ :iter |
            | val r |
            r := nil.
            val := [ inst runCase ]
                on: Exception
                do: [ :ex |
                    r := (ex isKindOf: MessageNotUnderstood)
                        ifTrue: [ ''ERR(MNU:'', ex receiver class name, ''>>#'', ex message selector asString, '')'' ]
                        ifFalse: [ ''ERR('', ex class name, '')'' ].
                    nil ].
            r ifNil: [
                r := [ fuzzCls fuzzRepr: val depth: 6 ]
                    on: Exception
                    do: [ :ex | status := ''REPR_ERR''. ''REPR_ERR('', ex class name, '')'' ] ].
            iter = 1
                ifTrue: [ firstRepr := r. lastRepr := r ]
                ifFalse: [
                    (status = ''OK'' and: [ r ~= firstRepr ]) ifTrue: [
                        status := ''TIER_MISMATCH''.
                        lastRepr := ''iter1='', firstRepr, '' iter'', iter printString, ''='', r ] ] ]
    ] on: Exception do: [ :ex |
        status := ''COMPILE_ERR''.
        lastRepr := ex class name, '': '', (ex messageText ifNil: [ '''' ]) ].
    out nextPutAll: ''CASE ''; nextPutAll: cid; nextPut: Character space;
        nextPutAll: status; nextPut: Character space;
        nextPutAll: dig; nextPut: Character space;
        nextPutAll: (lastRepr copyReplaceAll: String lf with: '' ''); lf; flush ].
'.
	aStream nextPutAll: ((raw copyReplaceAll: String crlf with: String lf)
			 copyReplaceAll: String cr
			 with: String lf)
]

{ #category : 'parsing - telemetry' }
LLVMDiffFuzzHarness >> extractAotStatsFrom: textString [
	"Parse all `[LLVM-IR Pass 3 AOT] table=<d> matches=<d> first_calls=<d>` occurrences.
	 Returns { maxMatches . maxFirstCalls }."

	| marker pos maxMatches maxCalls hit |
	marker := '[LLVM-IR Pass 3 AOT]'.
	pos := 1.
	maxMatches := 0.
	maxCalls := 0.
	[
		hit := textString findString: marker startingAt: pos.
		hit > 0 ] whileTrue: [
		| cur tPair mPair fPair |
		cur := self
			       skipHorizontalWhitespaceIn: textString
			       from: hit + marker size.
		tPair := self readPrefixedUnsignedInt: 'table=' in: textString at: cur.
		tPair ifNotNil: [
			cur := self skipHorizontalWhitespaceIn: textString from: tPair second.
			mPair := self readPrefixedUnsignedInt: 'matches=' in: textString at: cur.
			mPair ifNotNil: [
				cur := self skipHorizontalWhitespaceIn: textString from: mPair second.
				fPair := self
					         readPrefixedUnsignedInt: 'first_calls='
					         in: textString
					         at: cur.
				fPair ifNotNil: [
					maxMatches := maxMatches max: mPair first.
					maxCalls := maxCalls max: fPair first ] ] ].
		pos := hit + marker size ].
	^ {
		  maxMatches.
		  maxCalls }
]

{ #category : 'parsing - telemetry' }
LLVMDiffFuzzHarness >> extractJitCompiledFrom: textString [
	"Parse all `[LLVM-IR Pass 2 JIT] compiled=<d>` occurrences and return the maximum count."

	| marker pos maxCompiled hit |
	marker := '[LLVM-IR Pass 2 JIT]'.
	pos := 1.
	maxCompiled := 0.
	[
		hit := textString findString: marker startingAt: pos.
		hit > 0 ] whileTrue: [
		| cur pair |
		cur := self skipHorizontalWhitespaceIn: textString from: hit + marker size.
		pair := self readPrefixedUnsignedInt: 'compiled=' in: textString at: cur.
		pair ifNotNil: [ maxCompiled := maxCompiled max: pair first ].
		pos := hit + marker size ].
	^ maxCompiled
]

{ #category : 'parsing - lines' }
LLVMDiffFuzzHarness >> isAssertionFailureLine: lineString [

	| low pos afterAssert |
	low := lineString asLowercase.
	(low beginsWith: '[warn ]') ifTrue: [ ^ true ].
	(low beginsWith: '[error]') ifTrue: [ ^ true ].
	(low includesSubstring: 'aborting:') ifTrue: [ ^ true ].
	pos := low findString: 'assertion' startingAt: 1.
	[ pos > 0 ] whileTrue: [
		afterAssert := pos + 9.
		(afterAssert <= low size and: [ (low at: afterAssert) isSeparator ])
			ifTrue: [
				(low findString: 'failed' startingAt: afterAssert + 1) > 0
					ifTrue: [ ^ true ] ].
		pos := low findString: 'assertion' startingAt: pos + 1 ].
	^ false
]

{ #category : 'parsing - lines' }
LLVMDiffFuzzHarness >> isTimeoutReturnCode: rcInt output: combinedString [

	^ rcInt = -999 or: [
		  rcInt = 124 or: [
			  rcInt = 142 or: [ combinedString includesSubstring: '<TIMEOUT>' ] ] ]
]

{ #category : 'corpus' }
LLVMDiffFuzzHarness >> laneCasesForVm: vmConfig fromAllCases: allCases debugCases: debugCasesLimit [

	((vmConfig at: #isDebug ifAbsent: [ false ]) and: [
		 debugCasesLimit > 0 and: [ allCases size > debugCasesLimit ] ])
		ifTrue: [ ^ allCases copyFrom: 1 to: debugCasesLimit ].
	^ allCases
]

{ #category : 'comparison' }
LLVMDiffFuzzHarness >> mismatchRecordForCase: fuzzCase oracleName: oracleName vmName: vmName oracleOutcome: oracleO badOutcome: badO stockOutcome: stkO [

	| d |
	d := Dictionary new.
	d at: #caseId put: (fuzzCase at: #caseId).
	d at: #category put: (fuzzCase at: #category).
	d at: #oracleName put: oracleName.
	d at: #vmName put: vmName.
	d at: #oracleOutcome put: oracleO.
	d at: #badOutcome put: badO.
	d at: #stockOutcome put: stkO.
	^ d
]

{ #category : 'outcomes' }
LLVMDiffFuzzHarness >> newVmRunResultFor: vmConfig [

	| d |
	d := Dictionary new.
	d at: #vm put: vmConfig.
	d at: #outcomes put: Dictionary new.
	d at: #elapsed put: 0.0.
	d at: #elapsedMs put: 0.
	d at: #jitCompiled put: 0.
	d at: #aotMatches put: 0.
	d at: #aotFirstCalls put: 0.
	d at: #stderrTail put: ''.
	d at: #crashedCases put: OrderedCollection new.
	^ d
]

{ #category : 'parsing - lines' }
LLVMDiffFuzzHarness >> parseBeginLine: lineString [

	| n idx tokStart tokEnd |
	(lineString beginsWith: 'BEGIN') ifFalse: [ ^ nil ].
	n := lineString size.
	(n >= 6 and: [ (lineString at: 6) isSeparator ]) ifFalse: [ ^ nil ].
	idx := 6.
	[ idx <= n and: [ (lineString at: idx) isSeparator ] ] whileTrue: [
		idx := idx + 1 ].
	idx > n ifTrue: [ ^ nil ].
	tokStart := idx.
	[ idx <= n and: [ (lineString at: idx) isSeparator not ] ] whileTrue: [
		idx := idx + 1 ].
	tokEnd := idx - 1.
	[ idx <= n and: [ (lineString at: idx) isSeparator ] ] whileTrue: [
		idx := idx + 1 ].
	idx <= n ifTrue: [ ^ nil ].
	^ lineString copyFrom: tokStart to: tokEnd
]

{ #category : 'parsing - lines' }
LLVMDiffFuzzHarness >> parseCaseLine: lineString [
	"Parse `^CASE\s+(\S+)\s+(\S+)\s+(\S+)\s*(.*)$` into { cid . status . digest . repr } or nil."

	| n idx tokens repr |
	(lineString beginsWith: 'CASE') ifFalse: [ ^ nil ].
	n := lineString size.
	(n >= 5 and: [ (lineString at: 5) isSeparator ]) ifFalse: [ ^ nil ].
	idx := 5.
	tokens := Array new: 3.
	1 to: 3 do: [ :tIdx |
		| start |
		[ idx <= n and: [ (lineString at: idx) isSeparator ] ] whileTrue: [
			idx := idx + 1 ].
		idx > n ifTrue: [ ^ nil ].
		start := idx.
		[ idx <= n and: [ (lineString at: idx) isSeparator not ] ]
			whileTrue: [ idx := idx + 1 ].
		tokens at: tIdx put: (lineString copyFrom: start to: idx - 1) ].
	[ idx <= n and: [ (lineString at: idx) isSeparator ] ] whileTrue: [
		idx := idx + 1 ].
	repr := idx <= n
		        ifTrue: [ lineString copyFrom: idx to: n ]
		        ifFalse: [ '' ].
	^ {
		  tokens first.
		  tokens second.
		  tokens third.
		  repr }
]

{ #category : 'parsing - outcomes' }
LLVMDiffFuzzHarness >> parseSoloOutput: combinedString returnCode: rcInt forCase: fuzzCase [

	| asserts targetCid found trimmed tail status |
	targetCid := fuzzCase at: #caseId.
	asserts := OrderedCollection new.
	found := nil.
	combinedString linesDo: [ :ln |
		| cm |
		(self isAssertionFailureLine: ln) ifTrue: [
			asserts add: (self class truncate: ln trimBoth to: 200) ].
		cm := self parseCaseLine: ln.
		(cm notNil and: [ cm first = targetCid ]) ifTrue: [ found := cm ] ].
	found ifNotNil: [
		asserts isEmpty ifFalse: [
			^ self class
				  outcomeStatus: 'ASSERT_FAIL'
				  digest: found third
				  repr: (' | ' join: (asserts copyFrom: 1 to: (asserts size min: 3))) ].
		rcInt ~= 0 ifTrue: [
			^ self class
				  outcomeStatus: 'SHUTDOWN_FAIL(rc=' , rcInt printString , ')'
				  digest: found third
				  repr: found fourth ].
		^ self class
			  outcomeStatus: found second
			  digest: found third
			  repr: found fourth ].
	trimmed := combinedString trimBoth.
	tail := trimmed size <= 200
		        ifTrue: [ trimmed ]
		        ifFalse: [ trimmed copyFrom: trimmed size - 199 to: trimmed size ].
	status := (self isTimeoutReturnCode: rcInt output: combinedString)
		          ifTrue: [ 'TIMEOUT' ]
		          ifFalse: [ 'CRASH(rc=' , rcInt printString , ')' ].
	^ self class outcomeStatus: status digest: 'NONE' repr: tail
]

{ #category : 'parsing - telemetry' }
LLVMDiffFuzzHarness >> readPrefixedUnsignedInt: prefix in: textString at: startIndex [

	| idx end n val |
	n := textString size.
	startIndex + prefix size > (n + 1) ifTrue: [ ^ nil ].
	1 to: prefix size do: [ :k |
		(textString at: startIndex + k - 1) = (prefix at: k) ifFalse: [ ^ nil ] ].
	idx := startIndex + prefix size.
	(idx <= n and: [ (textString at: idx) isDigit ]) ifFalse: [ ^ nil ].
	end := idx.
	[ end <= n and: [ (textString at: end) isDigit ] ] whileTrue: [
		end := end + 1 ].
	val := (textString copyFrom: idx to: end - 1) asInteger.
	^ {
		  val.
		  end }
]

{ #category : 'parsing - outcomes' }
LLVMDiffFuzzHarness >> recordBatchAttemptOutput: combinedString returnCode: rcInt remainingCases: remainingCases intoResult: vmRunResult [
	"Parse one VM batch attempt output, populate outcomes/telemetry in `vmRunResult`,
	 and return the remaining cases to execute if a mid-batch crash occurred."

	| aotStats trimmed tail600 tail200 lastBegan caseAsserts globalAsserts completedIds sawDone outcomes |
	vmRunResult
		at: #jitCompiled
		put: ((vmRunResult at: #jitCompiled) max:
				 (self extractJitCompiledFrom: combinedString)).
	aotStats := self extractAotStatsFrom: combinedString.
	vmRunResult
		at: #aotMatches
		put: ((vmRunResult at: #aotMatches) max: aotStats first).
	vmRunResult
		at: #aotFirstCalls
		put: ((vmRunResult at: #aotFirstCalls) max: aotStats second).
	trimmed := combinedString trimBoth.
	tail600 := trimmed size <= 600
		           ifTrue: [ trimmed ]
		           ifFalse: [ trimmed copyFrom: trimmed size - 599 to: trimmed size ].
	tail200 := tail600 size <= 200
		           ifTrue: [ tail600 ]
		           ifFalse: [ tail600 copyFrom: tail600 size - 199 to: tail600 size ].
	vmRunResult at: #stderrTail put: tail600.
	lastBegan := nil.
	caseAsserts := Dictionary new.
	globalAsserts := OrderedCollection new.
	completedIds := Set new.
	sawDone := false.
	outcomes := vmRunResult at: #outcomes.
	combinedString linesDo: [ :ln |
		self
			scanBatchLine: ln
			outcomes: outcomes
			caseAsserts: caseAsserts
			globalAsserts: globalAsserts
			completedIds: completedIds
			stateDo: [ :newBegan :doneFlag |
				lastBegan := newBegan.
				doneFlag ifTrue: [ sawDone := true ] ]
			currentBegan: lastBegan ].
	completedIds size = remainingCases size ifTrue: [
		(sawDone not or: [ rcInt ~= 0 or: [ globalAsserts isEmpty not ] ])
			ifTrue: [
				| lastCid reasons |
				lastCid := remainingCases last at: #caseId.
				reasons := OrderedCollection new.
				sawDone ifFalse: [ reasons add: 'missing DONE' ].
				rcInt ~= 0 ifTrue: [ reasons add: 'exit rc=' , rcInt printString ].
				globalAsserts isEmpty ifFalse: [
					reasons add: 'asserts=' , globalAsserts first ].
				outcomes at: lastCid put: (self class
						 outcomeStatus: 'SHUTDOWN_FAIL'
						 digest: ((outcomes at: lastCid) at: #digest)
						 repr: ('; ' join: reasons)) ].
		^ #() ].
	^ self
		  recordMidBatchCrashWithRc: rcInt
		  output: combinedString
		  tail200: tail200
		  lastBegan: lastBegan
		  completedIds: completedIds
		  remainingCases: remainingCases
		  intoResult: vmRunResult
]

{ #category : 'parsing - outcomes' }
LLVMDiffFuzzHarness >> recordMidBatchCrashWithRc: rcInt output: combinedString tail200: tail200 lastBegan: lastBegan completedIds: completedIds remainingCases: remainingCases intoResult: vmRunResult [

	| crashStatus outcomes idxOf |
	crashStatus := (self isTimeoutReturnCode: rcInt output: combinedString)
		               ifTrue: [ 'TIMEOUT' ]
		               ifFalse: [ 'CRASH(rc=' , rcInt printString , ')' ].
	outcomes := vmRunResult at: #outcomes.
	(lastBegan notNil and: [ (completedIds includes: lastBegan) not ])
		ifTrue: [
			outcomes at: lastBegan put: (self class
					 outcomeStatus: crashStatus
					 digest: 'NONE'
					 repr: tail200).
			(vmRunResult at: #crashedCases) add: lastBegan.
			idxOf := 0.
			1 to: remainingCases size do: [ :i |
				((remainingCases at: i) at: #caseId) = lastBegan ifTrue: [ idxOf := i ] ].
			^ (idxOf > 0 and: [ idxOf < remainingCases size ])
				  ifTrue: [ remainingCases copyFrom: idxOf + 1 to: remainingCases size ]
				  ifFalse: [ #() ] ].
	remainingCases do: [ :c |
		| cid |
		cid := c at: #caseId.
		(outcomes includesKey: cid) ifFalse: [
			outcomes at: cid put: (self class
					 outcomeStatus: crashStatus
					 digest: 'NONE'
					 repr: tail200) ] ].
	^ #()
]

{ #category : 'execution' }
LLVMDiffFuzzHarness >> runVmBatchFor: vmConfig cases: laneCases defaultIters: defaultIters timeoutSeconds: timeoutSeconds runner: aThreeArgBlock [

	| res remaining attempts |
	res := self newVmRunResultFor: vmConfig.
	remaining := laneCases asArray.
	attempts := 0.
	[ remaining isEmpty not and: [ attempts < 8 ] ] whileTrue: [
		| script pair |
		attempts := attempts + 1.
		script := self
			          buildBatchScriptForCases: remaining
			          defaultIters: defaultIters.
		pair := aThreeArgBlock
			        value: vmConfig
			        value: script
			        value: timeoutSeconds.
		remaining := self
			             recordBatchAttemptOutput: pair second
			             returnCode: pair first
			             remainingCases: remaining
			             intoResult: res ].
	^ res
]

{ #category : 'parsing - outcomes' }
LLVMDiffFuzzHarness >> scanBatchLine: ln outcomes: outcomes caseAsserts: caseAsserts globalAsserts: globalAsserts completedIds: completedIds stateDo: stateBlock currentBegan: lastBegan [

	| bm cm |
	ln trimBoth = 'DONE' ifTrue: [
		stateBlock value: nil value: true.
		^ self ].
	bm := self parseBeginLine: ln.
	bm ifNotNil: [
		stateBlock value: bm value: false.
		^ self ].
	cm := self parseCaseLine: ln.
	cm ifNotNil: [
		| cid st dig rep |
		cid := cm first.
		st := cm second.
		dig := cm third.
		rep := cm fourth.
		(caseAsserts includesKey: cid) ifTrue: [
			| asserts |
			asserts := caseAsserts at: cid.
			st := 'ASSERT_FAIL'.
			rep := (' | ' join: (asserts copyFrom: 1 to: (asserts size min: 3)))
			       , ' ; ' , rep ].
		outcomes
			at: cid
			put: (self class outcomeStatus: st digest: dig repr: rep).
		completedIds add: cid.
		stateBlock value: nil value: false.
		^ self ].
	(self isAssertionFailureLine: ln) ifTrue: [
		| clipped |
		clipped := self class truncate: ln trimBoth to: 200.
		lastBegan
			ifNotNil: [
				(caseAsserts at: lastBegan ifAbsentPut: [ OrderedCollection new ])
					add: clipped ]
			ifNil: [ globalAsserts add: clipped ] ]
]

{ #category : 'shrinking' }
LLVMDiffFuzzHarness >> shrinkRandomCase: fuzzCase oracleVm: oracleVm badVm: badVm origBadStatus: origBadStatus defaultIters: defaultIters soloRunner: soloRunnerBlock [
	"1-minimal delta-debugging shrinker for a failing random AST case.
	 `soloRunnerBlock` evaluates `[:vmConfig :candidateCase | CaseOutcome]`.
	 Returns `{ shrunkCase . reprosSoloBoolean }`."

	| oRef0 oBad0 reprosSolo stmts retExpr temps setupN curStmts changed |
	oRef0 := soloRunnerBlock value: oracleVm value: fuzzCase.
	oBad0 := soloRunnerBlock value: badVm value: fuzzCase.
	reprosSolo := (oRef0 at: #status) = 'OK' and: [
		              (oBad0 at: #status) ~= 'OK' or: [
			              (oBad0 at: #repr) ~= (oRef0 at: #repr) or: [
				              (oBad0 at: #digest) ~= (oRef0 at: #digest) ] ] ].
	stmts := fuzzCase at: #stmts ifAbsent: [ nil ].
	retExpr := fuzzCase at: #retExpr ifAbsent: [ nil ].
	temps := fuzzCase at: #temps ifAbsent: [ nil ].
	(reprosSolo not or: [
		 stmts isNil or: [ stmts isEmpty or: [ retExpr isNil or: [ temps isNil ] ] ] ])
		ifTrue: [
			^ {
				  fuzzCase.
				  reprosSolo } ].
	setupN := (fuzzCase at: #setupCount ifAbsent: [ 7 ]) min: stmts size.
	curStmts := stmts asArray.
	changed := true.
	[ changed and: [ curStmts size > setupN ] ] whileTrue: [
		| idx |
		changed := false.
		idx := curStmts size.
		[ idx > setupN and: [ changed not ] ] whileTrue: [
			| candStmts cand oRef oBad |
			candStmts := (curStmts copyFrom: 1 to: idx - 1)
			             , (curStmts copyFrom: idx + 1 to: curStmts size).
			cand := self candidateCaseFrom: fuzzCase statements: candStmts.
			oRef := soloRunnerBlock value: oracleVm value: cand.
			oBad := soloRunnerBlock value: badVm value: cand.
			((oRef at: #status) = 'OK' and: [
				 (oBad at: #status) = origBadStatus and: [
					 (oBad at: #status) ~= 'OK' or: [
						 (oBad at: #repr) ~= (oRef at: #repr) or: [
							 (oBad at: #digest) ~= (oRef at: #digest) ] ] ] ])
				ifTrue: [
					curStmts := candStmts.
					changed := true ]
				ifFalse: [ idx := idx - 1 ] ] ].
	^ {
		  (self candidateCaseFrom: fuzzCase statements: curStmts).
		  true }
]

{ #category : 'parsing - telemetry' }
LLVMDiffFuzzHarness >> skipHorizontalWhitespaceIn: textString from: startIndex [

	| idx n |
	idx := startIndex.
	n := textString size.
	[
		idx <= n and: [
			| ch |
			ch := textString at: idx.
			ch == Character space or: [ ch == Character tab ] ] ] whileTrue: [
		idx := idx + 1 ].
	^ idx
]

"
Milestone M6/M7/M8 real-world benchmark, deterministic SHA-256 output-parity
gate, bailout/guard edge verification, and Pass 2 JIT / Pass 3 AOT dispatch
telemetry suite for Native (`stack-llvm-jit-aot`) and WebAssembly
(`WASM_LLVM_IR_AOT=ON`) Pharo VMs, replacing
the former Python tool `m6_real_world_bench.py` with zero Python dependency.

Covers all 25 specs (`4 + 17 + 4`):
  - 4 End-to-End Real-World App Workloads (`app_fzf`, `app_modern_morphic`,
    `app_simdcsv`, `app_rtree`)
  - 17 Per-Method Isolated Kernel Benchmarks (`kern_*`)
  - 4 Bailout / Guard Edge Tests (`edge_*`)
  - Deterministic 33,000-symbol Pharo corpus extraction
  - Strict two-way benchmark/edge set + SHA-256 output-hash parity enforcement
  - `LLVMIR_AOT_STATS=1` / `LLVMIR_JIT_STATS=1` stderr telemetry parser
  - Markdown summary tables and 2-space indented JSON report writer.
"
Class {
	#name : 'LLVMM6BenchmarkSuite',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'accessing' }
LLVMM6BenchmarkSuite class >> allSpecNames [

	^ self new allSpecNames
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite class >> allSpecs [

	^ self new allSpecs
]

{ #category : 'constants' }
LLVMM6BenchmarkSuite class >> defaultCorpusSize [

	^ 33000
]

{ #category : 'constants' }
LLVMM6BenchmarkSuite class >> expectedAppKeys [

	^ #( 'app_fzf' 'app_modern_morphic' 'app_simdcsv' 'app_rtree' )
]

{ #category : 'constants' }
LLVMM6BenchmarkSuite class >> expectedEdgeKeys [

	^ #( 'edge_fzf_non_ascii' 'edge_mm_segment_edges' 'edge_csv_overflow_utf8' 'edge_rtree_hilbert_overflow' )
]

{ #category : 'constants' }
LLVMM6BenchmarkSuite class >> expectedKernelKeys [

	^ #(
		'kern_fzf_isPureAscii'
		'kern_fzf_asciiBounds'
		'kern_fzf_calcScore'
		'kern_fzf_matchV2'
		'kern_fzf_siftDown'
		'kern_mm_premulWord'
		'kern_mm_segDist'
		'kern_mm_unpremul'
		'kern_mm_cornerCov'
		'kern_mm_blendCorner'
		'kern_csv_integerFrom'
		'kern_csv_decodeUTF8'
		'kern_csv_scan'
		'kern_csv_integer'
		'kern_rt_hilbert16'
		'kern_rt_hilbertOrder'
		'kern_rt_gridKeysFor'
	)
]

{ #category : 'hashing' }
LLVMM6BenchmarkSuite class >> sha256Hex16ForString: aString [

	^ ((SHA256 hashMessage: aString asString utf8Encoded) hex asLowercase)
		  copyFrom: 1
		  to: 16
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> allSpecNames [

	^ self allSpecs collect: [ :spec | spec at: 'name' ]
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> allSpecs [

	^ self appSpecs , self kernelSpecs , self edgeSpecs
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> appSpecs [

	^ Array streamContents: [ :s |
		  s
			  nextPut: self specAppFzf;
			  nextPut: self specAppModernMorphic;
			  nextPut: self specAppSimdcsv;
			  nextPut: self specAppRtree ]
]

{ #category : 'reporting' }
LLVMM6BenchmarkSuite >> assembleReportForCellOrder: cellNames cells: cellsDict corpusSize: corpusSizeInteger warmup: warmupInteger iterations: iterationsInteger expectApps: expectAppsBoolean expectKernels: expectKernelsBoolean expectEdges: expectEdgesBoolean [

	| parityErrors report |
	parityErrors := self
		                checkParityForCells: cellsDict
		                cellOrder: cellNames
		                expectApps: expectAppsBoolean
		                expectKernels: expectKernelsBoolean
		                expectEdges: expectEdgesBoolean.
	report := Dictionary new.
	report at: 'corpus_size' put: corpusSizeInteger.
	report at: 'warmup' put: warmupInteger.
	report at: 'iterations' put: iterationsInteger.
	report at: 'parity_ok' put: parityErrors isEmpty.
	report at: 'parity_errors' put: parityErrors.
	report at: 'cell_order' put: cellNames asArray.
	report at: 'cells' put: cellsDict.
	^ report
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> benchmarkPreambleForWarmup: warmupInteger iterations: iterationsInteger [

	^ '| env out fnvMix hashForm hashBytes reportTimed |
env := Dictionary new.
out := WriteStream on: String new.

fnvMix := [ :h :v |
	| x |
	x := v asInteger bitAnd: 16rFFFFFFFF.
	((h bitXor: x) * 16777619) bitAnd: 16rFFFFFFFF ].

hashBytes := [ :bytes |
	| h |
	h := 2166136261.
	1 to: bytes size do: [ :i |
		h := ((h bitXor: (bytes at: i)) * 16777619) bitAnd: 16rFFFFFFFF ].
	h ].

hashForm := [ :form |
	| bits h |
	bits := form bits.
	h := 2166136261.
	1 to: bits size do: [ :i |
		h := ((h bitXor: ((bits at: i) bitAnd: 16rFFFFFFFF)) * 16777619) bitAnd: 16rFFFFFFFF ].
	h ].

reportTimed := [ :name :block |
	| digest times |
	1 to: ' , warmupInteger printString , ' do: [ :w | digest := block value ].
	times := Array new: ' , iterationsInteger printString , '.
	1 to: ' , iterationsInteger printString , ' do: [ :k |
		| t0 t1 d |
		t0 := Time microsecondClockValue.
		d := block value.
		t1 := Time microsecondClockValue.
		times at: k put: (t1 - t0) asFloat / 1000.0.
		k = 1
			ifTrue: [ digest := d ]
			ifFalse: [
				d = digest ifFalse: [
					self error: ''Internal non-deterministic digest in '', name, '': '', d asString, '' vs '', digest asString ] ] ].
	out nextPutAll: ''RESULT|'', name, ''|''.
	1 to: times size do: [ :k |
		k > 1 ifTrue: [ out nextPut: $, ].
		out nextPutAll: ((times at: k) printShowingDecimalPlaces: 3) ].
	out nextPutAll: ''|'', digest asString; lf ].'
]

{ #category : 'script generation' }
LLVMM6BenchmarkSuite >> benchmarkScriptForCorpusPath: corpusPathString warmup: warmupInteger iterations: iterationsInteger runApps: runAppsBoolean runKernels: runKernelsBoolean runEdges: runEdgesBoolean [

	^ String streamContents: [ :ws |
		  ws
			  nextPutAll: (self
					   benchmarkPreambleForWarmup: warmupInteger
					   iterations: iterationsInteger);
			  lf;
			  nextPutAll: (self
					   fixtureSymbolsCodeForCorpusPath: corpusPathString
					   enabled: (runAppsBoolean or: [ runKernelsBoolean ]));
			  lf;
			  nextPutAll: self fixtureFormsCode;
			  lf;
			  nextPutAll: self fixtureCsvCode;
			  lf;
			  nextPutAll: self fixtureRtreeCode;
			  lf.
		  ws
			  nextPutAll: (runAppsBoolean ifTrue: [ 'true' ] ifFalse: [ 'false' ]);
			  nextPutAll: ' ifTrue: [';
			  lf.
		  self appSpecs do: [ :spec |
			  ws
				  nextPutAll: (spec at: 'code');
				  lf ].
		  ws
			  nextPutAll: '].';
			  lf.
		  ws
			  nextPutAll: (runKernelsBoolean ifTrue: [ 'true' ] ifFalse: [ 'false' ]);
			  nextPutAll: ' ifTrue: [';
			  lf;
			  nextPutAll: self kernelCodeBlock;
			  lf;
			  nextPutAll: '].';
			  lf.
		  ws
			  nextPutAll: (runEdgesBoolean ifTrue: [ 'true' ] ifFalse: [ 'false' ]);
			  nextPutAll: ' ifTrue: [';
			  lf.
		  self edgeSpecs do: [ :spec |
			  ws
				  nextPutAll: (spec at: 'code');
				  lf ].
		  ws
			  nextPutAll: '].';
			  lf;
			  nextPutAll:
				  '(ZnCharacterWriteStream on: Stdio stdout encoding: ''utf8'') nextPutAll: out contents printString; lf; flush.';
			  lf;
			  nextPutAll: '''''' ]
]

{ #category : 'private - specs' }
LLVMM6BenchmarkSuite >> buildSpecNamed: nameString category: catString group: groupString description: descString code: codeString [

	| d |
	d := Dictionary new.
	d at: 'name' put: nameString.
	d at: 'category' put: catString.
	d at: 'group' put: groupString.
	d at: 'description' put: descString.
	d at: 'code' put: codeString.
	^ d
]

{ #category : 'private - parity' }
LLVMM6BenchmarkSuite >> checkBenchParityInCells: cellsDict cellOrder: cellNames errors: errorsCol [

	| refCell refTimings |
	refCell := cellNames first.
	refTimings := (cellsDict at: refCell) at: 'timings'.
	cellNames allButFirst do: [ :cell |
		| curTimings allKeys |
		curTimings := (cellsDict at: cell) at: 'timings'.
		allKeys := (refTimings keys asSet union: curTimings keys asSet) asArray sorted.
		allKeys do: [ :bench |
			(refTimings includesKey: bench)
				ifFalse: [
					errorsCol add:
						'EXTRA benchmark ''' , bench , ''' in cell ''' , cell
						, ''' (absent from ''' , refCell , ''')' ]
				ifTrue: [
					(curTimings includesKey: bench)
						ifFalse: [
							errorsCol add: 'MISSING benchmark ''' , bench , ''' in cell ''' , cell , '''' ]
						ifTrue: [
							| refEntry curEntry |
							refEntry := refTimings at: bench.
							curEntry := curTimings at: bench.
							((curEntry at: 'digest') = (refEntry at: 'digest') and: [
								 (curEntry at: 'sha256_16') = (refEntry at: 'sha256_16') ])
								ifFalse: [
									errorsCol add:
										'PARITY MISMATCH on ''' , bench , ''': ' , refCell , '='
										, (refEntry at: 'digest') , ' (' , (refEntry at: 'sha256_16')
										, ') != ' , cell , '=' , (curEntry at: 'digest') , ' ('
										, (curEntry at: 'sha256_16') , ')' ] ] ] ] ]
]

{ #category : 'private - parity' }
LLVMM6BenchmarkSuite >> checkEdgeParityInCells: cellsDict cellOrder: cellNames errors: errorsCol [

	| refCell refEdges |
	refCell := cellNames first.
	refEdges := (cellsDict at: refCell) at: 'edges'.
	cellNames allButFirst do: [ :cell |
		| curEdges allKeys |
		curEdges := (cellsDict at: cell) at: 'edges'.
		allKeys := (refEdges keys asSet union: curEdges keys asSet) asArray sorted.
		allKeys do: [ :ename |
			(refEdges includesKey: ename)
				ifFalse: [
					errorsCol add:
						'EXTRA edge test ''' , ename , ''' in cell ''' , cell
						, ''' (absent from ''' , refCell , ''')' ]
				ifTrue: [
					(curEdges includesKey: ename)
						ifFalse: [
							errorsCol add: 'MISSING edge test ''' , ename , ''' in cell ''' , cell , '''' ]
						ifTrue: [
							| refVal curVal |
							refVal := refEdges at: ename.
							curVal := curEdges at: ename.
							(curVal = refVal and: [
								 (self sha256Hex16ForString: curVal)
								 = (self sha256Hex16ForString: refVal) ])
								ifFalse: [
									errorsCol add:
										'EDGE PARITY MISMATCH on ''' , ename , ''': ' , refCell
										, '=' , refVal , ' != ' , cell , '=' , curVal ] ] ] ] ]
]

{ #category : 'parity' }
LLVMM6BenchmarkSuite >> checkParityForCells: cellsDict cellOrder: cellNamesOrNil expectApps: expectAppsBoolean expectKernels: expectKernelsBoolean expectEdges: expectEdgesBoolean [

	| errors cellNames expectedTimings expectedEdges |
	errors := OrderedCollection new.
	cellNames := cellNamesOrNil ifNil: [ cellsDict keys sorted ].
	cellNames isEmpty ifTrue: [ ^ #() ].
	expectedTimings := Set new.
	expectAppsBoolean ifTrue: [ expectedTimings addAll: self expectedAppKeys ].
	expectKernelsBoolean ifTrue: [ expectedTimings addAll: self expectedKernelKeys ].
	expectedEdges := Set new.
	expectEdgesBoolean ifTrue: [ expectedEdges addAll: self expectedEdgeKeys ].

	cellNames do: [ :cell |
		| cellData gotTimings gotEdges |
		cellData := cellsDict at: cell.
		gotTimings := ((cellData at: 'timings') keys) asSet.
		gotEdges := ((cellData at: 'edges') keys) asSet.
		gotTimings = expectedTimings ifFalse: [
			| missing extra |
			missing := (expectedTimings difference: gotTimings) asArray sorted.
			extra := (gotTimings difference: expectedTimings) asArray sorted.
			errors add:
				'BENCHMARK SET MISMATCH in ''' , cell , ''': missing='
				, missing printString , ', extra=' , extra printString ].
		gotEdges = expectedEdges ifFalse: [
			| missing extra |
			missing := (expectedEdges difference: gotEdges) asArray sorted.
			extra := (gotEdges difference: expectedEdges) asArray sorted.
			errors add:
				'EDGE SET MISMATCH in ''' , cell , ''': missing='
				, missing printString , ', extra=' , extra printString ] ].

	cellNames size >= 2 ifTrue: [
		self checkBenchParityInCells: cellsDict cellOrder: cellNames errors: errors.
		self checkEdgeParityInCells: cellsDict cellOrder: cellNames errors: errors ].

	^ errors asArray
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> edgeSpecs [

	^ Array streamContents: [ :s |
		  s
			  nextPut: self specEdgeFzfNonAscii;
			  nextPut: self specEdgeMmSegmentEdges;
			  nextPut: self specEdgeCsvOverflowUtf8;
			  nextPut: self specEdgeRtreeHilbertOverflow ]
]

{ #category : 'driver' }
LLVMM6BenchmarkSuite >> emitDriverFilesInto: dirPathString cellSpecs: rawCellSpecStrings corpusPath: corpusPathString corpusSize: corpusSizeInteger warmup: warmupInteger iterations: iterationsInteger runApps: runAppsBoolean runKernels: runKernelsBoolean runEdges: runEdgesBoolean [

	| dir parsedCells seenNames |
	dir := dirPathString asFileReference.
	dir ensureCreateDirectory.
	rawCellSpecStrings isEmpty ifTrue: [
		self error: 'At least one --cell specification is required' ].
	seenNames := Set new.
	parsedCells := rawCellSpecStrings collect: [ :raw |
		               | c cname |
		               c := self parseCellSpec: raw.
		               cname := c at: 'name'.
		               (seenNames includes: cname) ifTrue: [
			               self error: 'Duplicate --cell name: ' , cname ].
		               seenNames add: cname.
		               c ].
	self
		writeUtf8File: dir / 'extract_corpus.st'
		contents: (self
				 symbolCorpusExtractionScriptForOutputPath: corpusPathString
				 count: corpusSizeInteger).
	self
		writeUtf8File: dir / 'bench_workload.st'
		contents: (self
				 benchmarkScriptForCorpusPath: corpusPathString
				 warmup: warmupInteger
				 iterations: iterationsInteger
				 runApps: runAppsBoolean
				 runKernels: runKernelsBoolean
				 runEdges: runEdgesBoolean).
	self
		writeUtf8File: dir / 'cells_manifest.tsv'
		contents: (String streamContents: [ :manifest |
				 parsedCells doWithIndex: [ :cell :idx |
					 | envFile envDict |
					 envFile := 'cell_' , idx printString , '.env'.
					 envDict := cell at: 'env'.
					 self
						 writeUtf8File: dir / envFile
						 contents: (String streamContents: [ :ew |
								  envDict keys sorted do: [ :k |
									  ew
										  nextPutAll: k;
										  nextPut: $=;
										  nextPutAll: (envDict at: k);
										  lf ] ]).
					 manifest
						 nextPutAll: idx printString;
						 tab;
						 nextPutAll: (cell at: 'name');
						 tab;
						 nextPutAll: (cell at: 'vm');
						 tab;
						 nextPutAll: (cell at: 'image');
						 tab;
						 nextPutAll: ((cell at: 'is_wasm') ifTrue: [ '1' ] ifFalse: [ '0' ]);
						 tab;
						 nextPutAll: envFile;
						 lf ] ]).
	^ parsedCells
]

{ #category : 'private - formatting' }
LLVMM6BenchmarkSuite >> emitMarkdownTableTitle: titleString benches: benchList cells: cellNames report: reportDict refNative: refNative refWasm: refWasm into: linesCol [

	| hdr cellsMap |
	benchList isEmpty ifTrue: [ ^ self ].
	cellsMap := reportDict at: 'cells'.
	linesCol add: '### ' , titleString.
	linesCol add: ''.
	hdr := OrderedCollection with: 'Workload'.
	cellNames do: [ :c |
		hdr add: c , ' (ms)'.
		((c beginsWith: 'native_') and: [
			 c ~= refNative and: [ cellNames includes: refNative ] ])
			ifTrue: [ hdr add: c , ' vs ' , refNative ]
			ifFalse: [
				((c beginsWith: 'wasm_') and: [
					 refWasm notNil and: [ c ~= refWasm ] ])
					ifTrue: [ hdr add: c , ' vs ' , refWasm ] ] ].
	hdr add: 'Parity SHA-256'.
	linesCol add: '| ' , (' | ' join: hdr) , ' |'.
	linesCol add: '|' , ('|' join: (hdr collect: [ :each | '---' ])) , '|'.

	benchList do: [ :b |
		| row refNativeMs refWasmMs firstSha allSame |
		row := OrderedCollection with: '`' , b , '`'.
		refNativeMs := ((cellNames includes: refNative) and: [
			                ((cellsMap at: refNative) at: 'timings') includesKey: b ])
			               ifTrue: [
				               (((cellsMap at: refNative) at: 'timings') at: b) at: 'median_ms' ]
			               ifFalse: [ nil ].
		refWasmMs := (refWasm notNil and: [
			              ((cellsMap at: refWasm) at: 'timings') includesKey: b ])
			             ifTrue: [
				             (((cellsMap at: refWasm) at: 'timings') at: b) at: 'median_ms' ]
			             ifFalse: [ nil ].
		firstSha := nil.
		allSame := true.
		cellNames do: [ :c |
			| t med iqr sha |
			t := (((cellsMap at: c) at: 'timings') at: b).
			med := t at: 'median_ms'.
			iqr := t at: 'iqr_ms'.
			sha := t at: 'sha256_16'.
			firstSha
				ifNil: [ firstSha := sha ]
				ifNotNil: [ sha = firstSha ifFalse: [ allSame := false ] ].
			row add: (self formatFixed2: med) , ' (IQR ' , (self formatFixed2: iqr) , ')'.
			((c beginsWith: 'native_') and: [ c ~= refNative and: [ refNativeMs notNil ] ])
				ifTrue: [
					| sp |
					sp := med > 0.0 ifTrue: [ refNativeMs / med ] ifFalse: [ 0.0 ].
					row add: '**' , (self formatFixed2: sp) , 'x**' ]
				ifFalse: [
					((c beginsWith: 'wasm_') and: [
						 refWasm notNil and: [ c ~= refWasm and: [ refWasmMs notNil ] ] ])
						ifTrue: [
							| sp |
							sp := med > 0.0 ifTrue: [ refWasmMs / med ] ifFalse: [ 0.0 ].
							row add: '**' , (self formatFixed2: sp) , 'x**' ] ] ].
		row add:
			'`' , (firstSha ifNil: [ '' ]) , '` ('
			, (allSame ifTrue: [ 'OK' ] ifFalse: [ 'MISMATCH' ]) , ')'.
		linesCol add: '| ' , (' | ' join: row) , ' |' ].
	linesCol add: ''
]

{ #category : 'private - json' }
LLVMM6BenchmarkSuite >> escapeJsonString: aString on: aStream [

	aStream nextPut: $".
	aString asString do: [ :ch |
		| cp |
		cp := ch codePoint.
		ch = $"
			ifTrue: [ aStream nextPutAll: '\"' ]
			ifFalse: [
				ch = $\
					ifTrue: [ aStream nextPutAll: '\\' ]
					ifFalse: [
						cp = 8
							ifTrue: [ aStream nextPutAll: '\b' ]
							ifFalse: [
								cp = 12
									ifTrue: [ aStream nextPutAll: '\f' ]
									ifFalse: [
										cp = 10
											ifTrue: [ aStream nextPutAll: '\n' ]
											ifFalse: [
												cp = 13
													ifTrue: [ aStream nextPutAll: '\r' ]
													ifFalse: [
														cp = 9
															ifTrue: [ aStream nextPutAll: '\t' ]
															ifFalse: [
																cp < 32
																	ifTrue: [
																		| hex |
																		hex := (cp printStringBase: 16) asLowercase.
																		aStream
																			nextPutAll: '\u';
																			nextPutAll: (String new: 4 - hex size withAll: $0);
																			nextPutAll: hex ]
																	ifFalse: [ aStream nextPut: ch ] ] ] ] ] ] ] ] ].
	aStream nextPut: $"
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> escapeSmalltalkSingleQuotes: aString [

	^ aString asString copyReplaceAll: '''' with: ''''''
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> expectedAppKeys [

	^ self class expectedAppKeys
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> expectedEdgeKeys [

	^ self class expectedEdgeKeys
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> expectedKernelKeys [

	^ self class expectedKernelKeys
]

{ #category : 'private - telemetry' }
LLVMM6BenchmarkSuite >> extractHexValueForKey: keyString inLine: lineString [

	| needle pos len end hexChars |
	needle := keyString , '=0x'.
	len := lineString size.
	pos := 1.
	[
		pos := lineString findString: needle startingAt: pos.
		pos > 0 ] whileTrue: [
		(pos = 1 or: [ (self isWordChar: (lineString at: pos - 1)) not ])
			ifTrue: [
				end := pos + needle size.
				[ end <= len and: [
					  | ch |
					  ch := lineString at: end.
					  (ch between: $0 and: $9) or: [
						  (ch between: $a and: $f) or: [ ch between: $A and: $F ] ] ] ]
					whileTrue: [ end := end + 1 ].
				hexChars := lineString copyFrom: pos + needle size to: end - 1.
				hexChars isNotEmpty ifTrue: [ ^ '0x' , hexChars ] ].
		pos := pos + 1 ].
	^ nil
]

{ #category : 'private - telemetry' }
LLVMM6BenchmarkSuite >> extractIntValueForKey: keyString inLine: lineString [

	| needle pos len end digits |
	needle := keyString , '='.
	len := lineString size.
	pos := 1.
	[
		pos := lineString findString: needle startingAt: pos.
		pos > 0 ] whileTrue: [
		(pos = 1 or: [ (self isWordChar: (lineString at: pos - 1)) not ])
			ifTrue: [
				end := pos + needle size.
				[ end <= len and: [ (lineString at: end) between: $0 and: $9 ] ]
					whileTrue: [ end := end + 1 ].
				digits := lineString copyFrom: pos + needle size to: end - 1.
				digits isNotEmpty ifTrue: [ ^ digits asInteger ] ].
		pos := pos + 1 ].
	^ nil
]

{ #category : 'driver' }
LLVMM6BenchmarkSuite >> finalizeRunDirectory: dirPathString corpusSize: corpusSizeInteger warmup: warmupInteger iterations: iterationsInteger runApps: runAppsBoolean runKernels: runKernelsBoolean runEdges: runEdgesBoolean withStats: withStatsBoolean jsonOut: jsonOutPathOrEmpty markdownOut: mdOutPathOrEmpty [

	| dir rows cellNames cellsDict report md jsonText |
	dir := dirPathString asFileReference.
	rows := ((self readUtf8File: dir / 'cells_manifest.tsv') lines)
		        reject: [ :ln | ln trimBoth isEmpty ].
	cellNames := OrderedCollection new.
	cellsDict := Dictionary new.
	rows do: [ :row |
		| fields idx cname vmPath imgPath isWasm envFile envDict outText parsed entry |
		fields := row splitOn: Character tab.
		idx := fields first.
		cname := fields second.
		vmPath := fields third.
		imgPath := fields fourth.
		isWasm := (fields at: 5) = '1'.
		envFile := fields at: 6.
		envDict := Dictionary new.
		((self readUtf8File: dir / envFile) lines) do: [ :eln |
			| eq |
			eq := eln indexOf: $=.
			eq > 1 ifTrue: [
				envDict
					at: (eln copyFrom: 1 to: eq - 1)
					put: (eln copyFrom: eq + 1 to: eln size) ] ].
		outText := self readUtf8File: dir / ('cell_' , idx , '.out').
		parsed := self parseCellOutput: outText.
		entry := Dictionary new.
		entry at: 'vm' put: vmPath.
		entry at: 'image' put: imgPath.
		entry at: 'is_wasm' put: isWasm.
		entry at: 'env' put: envDict.
		entry at: 'timings' put: (parsed at: 'timings').
		entry at: 'edges' put: (parsed at: 'edges').
		withStatsBoolean ifTrue: [
			| statsErr |
			statsErr := self readUtf8File: dir / ('cell_' , idx , '_stats.err').
			entry at: 'stats' put: (self parseAotJitStats: statsErr) ].
		cellNames add: cname.
		cellsDict at: cname put: entry ].
	report := self
		          assembleReportForCellOrder: cellNames asArray
		          cells: cellsDict
		          corpusSize: corpusSizeInteger
		          warmup: warmupInteger
		          iterations: iterationsInteger
		          expectApps: runAppsBoolean
		          expectKernels: runKernelsBoolean
		          expectEdges: runEdgesBoolean.
	md := self formatMarkdown: report.
	jsonText := self formatJson: report.
	(jsonOutPathOrEmpty notNil and: [ jsonOutPathOrEmpty isNotEmpty ]) ifTrue: [
		self writeUtf8File: jsonOutPathOrEmpty asFileReference contents: jsonText ].
	(mdOutPathOrEmpty notNil and: [ mdOutPathOrEmpty isNotEmpty ]) ifTrue: [
		self writeUtf8File: mdOutPathOrEmpty asFileReference contents: md ].
	self writeUtf8File: dir / 'report.md' contents: md.
	self writeUtf8File: dir / 'report.json' contents: jsonText.
	^ report
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> fixtureCsvCode [

	^ '[ | csvText csvBytes intCsvText intCsvBytes cities zms helloRocket |
cities := {
	''Milano''.
	#[90 195 188 114 105 99 104] utf8Decoded.
	#[77 111 110 116 114 195 169 97 108] utf8Decoded.
	#[83 195 163 111 32 80 97 117 108 111] utf8Decoded.
	''Tokyo''.
	#[77 195 188 110 99 104 101 110] utf8Decoded.
	#[75 195 184 98 101 110 104 97 118 110] utf8Decoded.
	''Firenze'' }.
csvText := String streamContents: [ :ws |
	ws nextPutAll: ''id,city,notes,amount,delta,code''; nextPut: Character lf.
	1 to: 500 do: [ :row |
		| note |
		note := (row \\ 3 = 0)
			ifTrue: [ ''"quoted, ""escaped"" field #'', row asString, '' with text"'' ]
			ifFalse: [ ''"simple ""note"" '', (cities at: (row \\ 8) + 1), '', row '', row asString, ''"'' ].
		ws
			nextPutAll: (row * 137 + 10000) asString; nextPut: $,;
			nextPutAll: (cities at: (row \\ 8) + 1); nextPut: $,;
			nextPutAll: note; nextPut: $,;
			nextPutAll: (row * 9973 - 500000) asString; nextPut: $,;
			nextPutAll: ((row \\ 2 = 0 ifTrue: [ ''-'' ] ifFalse: [ '''' ]), (row * 41) asString); nextPut: $,;
			nextPutAll: ''ITEM_'', (row * 7) asString; nextPut: Character lf ] ].
csvBytes := csvText utf8Encoded.
env at: #csvBytes put: csvBytes.
env at: #csvDialect put: (SimdCSVDialect comma wordFor: csvBytes final: true lines: true exact: false).
env at: #csvTypes put: #[2 1 1 2 2 1].

intCsvText := String streamContents: [ :ws |
	1 to: 1000 do: [ :row |
		ws
			nextPutAll: (row * 10007) asString; nextPut: $,;
			nextPutAll: (row * -531 + 123456) asString; nextPut: $,;
			nextPutAll: (row * 999983) asString; nextPut: $,;
			nextPutAll: (row * 17 - 9999) asString; nextPut: Character lf ] ].
intCsvBytes := intCsvText utf8Encoded.
env at: #intCsvBytes put: intCsvBytes.
env at: #intCsvDialect put: (SimdCSVDialect comma wordFor: intCsvBytes final: true lines: true exact: false).
env at: #intCsvTypes put: #[2 2 2 2].
env at: #intStrings put: ((1 to: 2000) collect: [ :i |
	(i \\ 5 = 0)
		ifTrue: [ ''  -'', (i * 1234567) asString, ''  '' ]
		ifFalse: [ (i * 987654321) asString ] ]).
zms := #[90 195 188 114 105 99 104 45 77 111 110 116 114 195 169 97 108 45 83 195 163 111 80 97 117 108 111] utf8Decoded.
helloRocket := #[104 195 169 108 108 111 32 228 184 150 231 149 140 32 240 159 154 128 32 99 97 102 195 169 32 110 97 195 175 118 101] utf8Decoded.
env at: #utf8Slices put: ({ ''plainAsciiIdentifierName123''. ''OrderedCollection>>#collect:''. zms. helloRocket. ''SimdCSVSmalltalk_decode_bench_payload_0123456789'' } collect: [ :s | s utf8Encoded ]) ] value.'
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> fixtureFormsCode [

	^ '[ | underForm overForm premulForm |
underForm := Form extent: 32 @ 32 depth: 32.
overForm := Form extent: 32 @ 32 depth: 32.
1 to: 1024 do: [ :i |
	| r g b |
	r := (i * 37) bitAnd: 16rFF.
	g := (i * 73 + 19) bitAnd: 16rFF.
	b := (i * 113 + 41) bitAnd: 16rFF.
	underForm bits at: i put: (16rFF000000 bitOr: ((r bitShift: 16) bitOr: ((g bitShift: 8) bitOr: b))).
	overForm bits at: i put: (16rFF000000 bitOr: (((255 - r) bitShift: 16) bitOr: (((255 - g) bitShift: 8) bitOr: (255 - b)))) ].
premulForm := Form extent: 128 @ 128 depth: 32.
1 to: 16384 do: [ :i |
	| a r g b |
	a := (i * 17) bitAnd: 16rFF.
	r := ((i * 29 bitAnd: 16rFF) * a) // 255.
	g := ((i * 53 bitAnd: 16rFF) * a) // 255.
	b := ((i * 97 bitAnd: 16rFF) * a) // 255.
	premulForm bits at: i put: ((a bitShift: 24) bitOr: ((r bitShift: 16) bitOr: ((g bitShift: 8) bitOr: b))) ].
env at: #underForm put: underForm; at: #overForm put: overForm; at: #premulForm put: premulForm ] value.'
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> fixtureRtreeCode [

	^ '[ | rng boxes2000 |
rng := Random seed: 42.
boxes2000 := (1 to: 2000) collect: [ :i |
	RTreeBox new
		model: i;
		entryIndex: i;
		position: (rng next * 1000.0) @ (rng next * 1000.0);
		extent: (5.0 + (rng next * 25.0)) @ (5.0 + (rng next * 25.0));
		yourself ].
env at: #rtreeBoxes2000 put: boxes2000.
env at: #rtreeBoxes1000 put: (boxes2000 first: 1000).
env at: #queryRects put: ((1 to: 100) collect: [ :i |
	(rng next * 850.0) @ (rng next * 850.0) extent: 120.0 @ 120.0 ]).
env at: #queryPoints put: ((1 to: 100) collect: [ :i |
	(rng next * 1000.0) @ (rng next * 1000.0) ]) ] value.'
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> fixtureSymbolsCodeForCorpusPath: corpusPathString enabled: enabledBoolean [

	| escaped |
	(enabledBoolean and: [ corpusPathString notNil and: [ corpusPathString isNotEmpty ] ])
		ifFalse: [
			^ 'env at: #symbols put: #(). env at: #queries put: #(''ordcol'' ''stream'' ''collect:'' ''Morph'' ''json'').' ].
	escaped := self escapeSmalltalkSingleQuotes: corpusPathString.
	^ '[ | symbols |
symbols := (''' , escaped , ''' asFileReference readStreamDo: [ :rs |
	| col |
	col := OrderedCollection new: 33000.
	[ rs atEnd ] whileFalse: [
		| line |
		line := rs nextLine.
		(line notNil and: [ line isNotEmpty ]) ifTrue: [ col add: line ] ].
	col asArray ]).
env at: #symbols put: symbols.
env at: #queries put: #(''ordcol'' ''stream'' ''collect:'' ''Morph'' ''json'') ] value.'
]

{ #category : 'private - formatting' }
LLVMM6BenchmarkSuite >> formatFixed2: aNumber [

	^ aNumber asFloat printShowingDecimalPlaces: 2
]

{ #category : 'formatting' }
LLVMM6BenchmarkSuite >> formatJson: reportDict [

	| cellOrder cellsMap cellPairs topPairs |
	cellOrder := reportDict
		             at: 'cell_order'
		             ifAbsent: [ (reportDict at: 'cells') keys sorted ].
	cellsMap := reportDict at: 'cells'.
	cellPairs := cellOrder collect: [ :cname |
		             | c cPairs |
		             c := cellsMap at: cname.
		             cPairs := OrderedCollection new.
		             cPairs add: 'vm' -> (c at: 'vm' ifAbsent: [ '' ]).
		             cPairs add: 'image' -> (c at: 'image' ifAbsent: [ '' ]).
		             cPairs add: 'is_wasm' -> (c at: 'is_wasm' ifAbsent: [ false ]).
		             cPairs add: 'env' -> (c at: 'env' ifAbsent: [ Dictionary new ]).
		             cPairs add: 'timings' -> (c at: 'timings' ifAbsent: [ Dictionary new ]).
		             cPairs add: 'edges' -> (c at: 'edges' ifAbsent: [ Dictionary new ]).
		             (c includesKey: 'stats') ifTrue: [
			             cPairs add: 'stats' -> (c at: 'stats') ].
		             cname -> cPairs ].
	topPairs := OrderedCollection new.
	topPairs add: 'corpus_size' -> (reportDict at: 'corpus_size' ifAbsent: [ 0 ]).
	topPairs add: 'warmup' -> (reportDict at: 'warmup' ifAbsent: [ 0 ]).
	topPairs add: 'iterations' -> (reportDict at: 'iterations' ifAbsent: [ 0 ]).
	topPairs add: 'parity_ok' -> (reportDict at: 'parity_ok' ifAbsent: [ true ]).
	topPairs add: 'parity_errors' -> (reportDict at: 'parity_errors' ifAbsent: [ #() ]).
	topPairs add: 'cells' -> cellPairs.
	^ String streamContents: [ :ws |
		  self writeJsonPairs: topPairs indent: 0 on: ws.
		  ws lf ]
]

{ #category : 'formatting' }
LLVMM6BenchmarkSuite >> formatMarkdown: reportDict [

	| cellsMap cellNames refNative refWasm firstTimings appBenches kernBenches lines firstEdges edgeKeys |
	cellsMap := reportDict at: 'cells' ifAbsent: [ Dictionary new ].
	cellsMap isEmpty ifTrue: [ ^ '' ].
	cellNames := reportDict
		             at: 'cell_order'
		             ifAbsent: [ cellsMap keys sorted ].
	cellNames isEmpty ifTrue: [ ^ '' ].
	refNative := (cellNames includes: 'native_baseline')
		             ifTrue: [ 'native_baseline' ]
		             ifFalse: [ cellNames first ].
	refWasm := (cellNames includes: 'wasm_baseline')
		           ifTrue: [ 'wasm_baseline' ]
		           ifFalse: [ nil ].
	firstTimings := (cellsMap at: cellNames first) at: 'timings'.
	appBenches := self expectedAppKeys select: [ :k | firstTimings includesKey: k ].
	kernBenches := self expectedKernelKeys select: [ :k | firstTimings includesKey: k ].
	lines := OrderedCollection new.
	self
		emitMarkdownTableTitle: 'End-to-End Real-World App Workloads'
		benches: appBenches
		cells: cellNames
		report: reportDict
		refNative: refNative
		refWasm: refWasm
		into: lines.
	self
		emitMarkdownTableTitle: 'Per-Method Isolated Kernel Benchmarks'
		benches: kernBenches
		cells: cellNames
		report: reportDict
		refNative: refNative
		refWasm: refWasm
		into: lines.
	firstEdges := (cellsMap at: cellNames first) at: 'edges'.
	firstEdges isEmpty ifFalse: [
		lines add: '### Bailout / Guard Edge Tests'.
		lines add: ''.
		lines add: '| Edge Test | Status | SHA-256 (16 hex) | Sample Output |'.
		lines add: '|---|---|---|---|'.
		edgeKeys := (self expectedEdgeKeys select: [ :k | firstEdges includesKey: k ])
			            , ((firstEdges keys reject: [ :k | self expectedEdgeKeys includes: k ]) sorted).
		edgeKeys do: [ :ename |
			| payload sha sample allIdent status |
			payload := firstEdges at: ename.
			sha := self sha256Hex16ForString: payload.
			sample := payload size <= 72
				          ifTrue: [ payload ]
				          ifFalse: [ (payload copyFrom: 1 to: 69) , '...' ].
			allIdent := cellNames allSatisfy: [ :c |
				            (((cellsMap at: c) at: 'edges') at: ename ifAbsent: [ nil ]) = payload ].
			status := allIdent
				          ifTrue: [
					          'PASS (' , cellNames size printString , '/'
					          , cellNames size printString , ' cells identical)' ]
				          ifFalse: [ 'FAIL (mismatch)' ].
			lines add:
				'| `' , ename , '` | ' , status , ' | `' , sha , '` | `' , sample , '` |' ].
		lines add: '' ].
	^ String lf join: lines
]

{ #category : 'private - telemetry' }
LLVMM6BenchmarkSuite >> isAotMethodStatsLine: s [

	| arrowIdx prefix hasWord afterStart selEnd tail |
	arrowIdx := s findString: '>>'.
	arrowIdx > 1 ifFalse: [ ^ false ].
	arrowIdx + 2 <= s size ifFalse: [ ^ false ].
	(s at: arrowIdx + 2) isSeparator ifTrue: [ ^ false ].
	prefix := s copyFrom: 1 to: arrowIdx - 1.
	hasWord := false.
	prefix do: [ :ch |
		(self isWordChar: ch)
			ifTrue: [ hasWord := true ]
			ifFalse: [
				(ch = Character space or: [ ch = $[ or: [ ch = $] ] ])
					ifFalse: [ "allow leading bracketed index e.g. [161] ClassName" ] ] ].
	hasWord ifFalse: [ ^ false ].
	afterStart := arrowIdx + 2.
	selEnd := afterStart.
	[ selEnd <= s size and: [ (s at: selEnd) isSeparator not ] ]
		whileTrue: [ selEnd := selEnd + 1 ].
	selEnd <= s size ifFalse: [ ^ false ].
	tail := s copyFrom: selEnd to: s size.
	^ (tail includesSubstring: 'hits') or: [
		  (tail includesSubstring: 'calls') or: [
			  (tail includesSubstring: 'entries') or: [ tail includesSubstring: 'spec' ] ] ]
]

{ #category : 'private - telemetry' }
LLVMM6BenchmarkSuite >> isWordChar: aCharacter [

	^ (aCharacter between: $a and: $z) or: [
		  (aCharacter between: $A and: $Z) or: [
			  (aCharacter between: $0 and: $9) or: [ aCharacter = $_ ] ] ]
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> kernelCodeBlock [

	| byGroup |
	byGroup := Dictionary new.
	#( 'fzf' 'modern_morphic' 'simdcsv' 'rtree' ) do: [ :g |
		byGroup at: g put: OrderedCollection new ].
	self kernelSpecs do: [ :spec |
		(byGroup at: (spec at: 'group')) add: (spec at: 'code') ].
	^ String streamContents: [ :ws |
		  ws
			  nextPutAll: '[ ';
			  nextPutAll: self kernelFzfPreludeCode;
			  lf;
			  nextPutAll: (String lf join: (byGroup at: 'fzf'));
			  nextPutAll: ' ] value.';
			  lf;
			  nextPutAll: '[ ';
			  nextPutAll: self kernelMmPreludeCode;
			  lf;
			  nextPutAll: (String lf join: (byGroup at: 'modern_morphic'));
			  nextPutAll: ' ] value.';
			  lf;
			  nextPutAll: '[ ';
			  nextPutAll: self kernelCsvPreludeCode;
			  lf;
			  nextPutAll: (String lf join: (byGroup at: 'simdcsv'));
			  nextPutAll: ' ] value.';
			  lf;
			  nextPutAll: '[ ';
			  nextPutAll: self kernelRtreePreludeCode;
			  lf;
			  nextPutAll: (String lf join: (byGroup at: 'rtree'));
			  nextPutAll: ' ] value.' ]
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> kernelCsvPreludeCode [

	^ '| stUtf8 intStrings utf8Slices csvBytes csvDialect intCsvBytes intCsvDialect intCsvTypes |
stUtf8 := SimdCSVSmalltalk new.
stUtf8 types: nil fieldCount: 0 wideStringClass: WideString empty: nil.
intStrings := env at: #intStrings.
utf8Slices := env at: #utf8Slices.
csvBytes := env at: #csvBytes.
csvDialect := env at: #csvDialect.
intCsvBytes := env at: #intCsvBytes.
intCsvDialect := env at: #intCsvDialect.
intCsvTypes := env at: #intCsvTypes.'
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> kernelFzfPreludeCode [

	^ '| algo slab kSamples heapItems |
algo := FzfAlgorithm default.
slab := FzfSlab new.
kSamples := (env at: #symbols) first: 1000.
heapItems := (1 to: 5000) collect: [ :i |
	FzfRankedMatch
		item: i
		text: ''sym''
		index: i
		matchData: { (i * 7919) \\ 500. 1. 10. 15. false. nil }
		criteria: #( #score #length #index ) ].'
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> kernelMmPreludeCode [

	^ '| cov32 bCol u32 o32 premulForm |
cov32 := ModernCairoStamps renderCornerCoverageFallbackSize: 32 cornerIndex: 1 borderWidth: 2.
bCol := Color r: 0.35 g: 0.45 b: 0.65 alpha: 0.9.
u32 := env at: #underForm.
o32 := env at: #overForm.
premulForm := env at: #premulForm.'
]

{ #category : 'private - script generation' }
LLVMM6BenchmarkSuite >> kernelRtreePreludeCode [

	^ '| ptInst rtInst gridInst gridBoxes gridItems |
ptInst := RTPackedTreeCollection new.
rtInst := RTreeCollection new.
gridBoxes := env at: #rtreeBoxes1000.
gridInst := RTGridCollection new.
gridInst bulkLoad: gridBoxes.
gridItems := gridBoxes collect: [ :box | gridInst itemFor: box ].'
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> kernelSpecs [

	^ Array streamContents: [ :s |
		  s
			  nextPut: self specKernFzfIsPureAscii;
			  nextPut: self specKernFzfAsciiBounds;
			  nextPut: self specKernFzfCalcScore;
			  nextPut: self specKernFzfMatchV2;
			  nextPut: self specKernFzfSiftDown;
			  nextPut: self specKernMmPremulWord;
			  nextPut: self specKernMmSegDist;
			  nextPut: self specKernMmUnpremul;
			  nextPut: self specKernMmCornerCov;
			  nextPut: self specKernMmBlendCorner;
			  nextPut: self specKernCsvIntegerFrom;
			  nextPut: self specKernCsvDecodeUTF8;
			  nextPut: self specKernCsvScan;
			  nextPut: self specKernCsvInteger;
			  nextPut: self specKernRtHilbert16;
			  nextPut: self specKernRtHilbertOrder;
			  nextPut: self specKernRtGridKeysFor ]
]

{ #category : 'private - statistics' }
LLVMM6BenchmarkSuite >> medianOfSortedFloats: sortedValues [

	| n mid |
	n := sortedValues size.
	mid := n // 2.
	^ n odd
		  ifTrue: [ sortedValues at: mid + 1 ]
		  ifFalse: [ ((sortedValues at: mid) + (sortedValues at: mid + 1)) / 2.0 ]
]

{ #category : 'telemetry' }
LLVMM6BenchmarkSuite >> parseAotJitStats: stderrString [

	| text aotLines jitLines aotMethods aotSummary jitSummary res |
	text := stderrString ifNil: [ '' ].
	aotLines := OrderedCollection new.
	jitLines := OrderedCollection new.
	aotMethods := OrderedCollection new.
	aotSummary := Dictionary new.
	jitSummary := Dictionary new.
	text linesDo: [ :raw |
		| s lower |
		s := raw trimBoth.
		lower := s asLowercase.
		((s includesSubstring: '[LLVM-IR Pass 3 AOT]') or: [
			 (s includesSubstring: '[LLVMIR-AOT]') or: [
				 (s includesSubstring: '[AOT]') or: [ lower includesSubstring: 'aot_' ] ] ])
			ifTrue: [ aotLines add: s ].
		((s includesSubstring: '[LLVM-IR Pass 2 JIT]') or: [
			 (s includesSubstring: '[LLVMIR-JIT]') or: [
				 (s includesSubstring: '[JIT]') or: [ lower includesSubstring: 'jit_' ] ] ])
			ifTrue: [ jitLines add: s ].
		(s includesSubstring: '[LLVM-IR Pass 3 AOT]') ifTrue: [
			self parseAotSummaryLine: s into: aotSummary ].
		(s includesSubstring: '[LLVM-IR Pass 2 JIT]') ifTrue: [
			self parseJitSummaryLine: s into: jitSummary ].
		(self isAotMethodStatsLine: s) ifTrue: [ aotMethods add: s ] ].
	res := Dictionary new.
	res at: 'aot_lines' put: aotLines asArray.
	res at: 'jit_lines' put: jitLines asArray.
	res at: 'aot_summary' put: aotSummary.
	res at: 'jit_summary' put: jitSummary.
	res at: 'aot_method_lines' put: aotMethods asArray.
	res at: 'raw_stderr' put: text.
	^ res
]

{ #category : 'private - telemetry' }
LLVMM6BenchmarkSuite >> parseAotSummaryLine: s into: aotSummary [

	| pbIdx openIdx closeIdx |
	#( 'table' 'matches' 'first_calls' 'osr' 'prim_stay' 'prim_bail' 'miss_stay' 'miss_bail' 'invals' 'clean_ci' )
		do: [ :key |
			(self extractIntValueForKey: key inLine: s) ifNotNil: [ :v |
				aotSummary at: key put: v ] ].
	pbIdx := s findString: 'prim_bail='.
	pbIdx > 0 ifTrue: [
		openIdx := s findString: '(' startingAt: pbIdx.
		closeIdx := openIdx > 0
			            ifTrue: [ s findString: ')' startingAt: openIdx ]
			            ifFalse: [ 0 ].
		(openIdx > 0 and: [ closeIdx > openIdx ]) ifTrue: [
			| sub |
			sub := s copyFrom: openIdx + 1 to: closeIdx - 1.
			#( 'sw' 'fail' 'ep' 'ip' ) do: [ :subKey |
				(self extractIntValueForKey: subKey inLine: sub) ifNotNil: [ :v |
					aotSummary at: 'prim_bail_' , subKey put: v ] ] ] ].
	#( 'fast_flags' 'sel_flags' ) do: [ :hkey |
		(self extractHexValueForKey: hkey inLine: s) ifNotNil: [ :hv |
			aotSummary at: hkey put: hv ] ]
]

{ #category : 'private - parsing' }
LLVMM6BenchmarkSuite >> parseCellEnvOption: rawKv inSpec: specString into: envDict [

	rawKv isEmpty ifTrue: [ ^ self ].
	(rawKv splitOn: $,) do: [ :item |
		| eq k v |
		eq := item indexOf: $=.
		eq <= 0 ifTrue: [
			self error:
				'Invalid env entry ''' , item , ''' in --cell ''' , specString
				, ''': expected K=V' ].
		k := item copyFrom: 1 to: eq - 1.
		v := item copyFrom: eq + 1 to: item size.
		k isEmpty ifTrue: [
			self error: 'Empty env key in --cell ''' , specString , '''' ].
		envDict at: k put: v ]
]

{ #category : 'parsing' }
LLVMM6BenchmarkSuite >> parseCellOutput: stdoutString [

	| timings edges res |
	timings := Dictionary new.
	edges := Dictionary new.
	(stdoutString ifNil: [ '' ]) linesDo: [ :rawLine |
		| line |
		line := self stripOuterSingleQuotes: rawLine trimBoth.
		(line beginsWith: 'RESULT|')
			ifTrue: [
				(self parseResultTimingLine: line) ifNotNil: [ :assoc |
					timings at: assoc key put: assoc value ] ]
			ifFalse: [
				(line beginsWith: 'EDGE|') ifTrue: [
					| secondBar |
					secondBar := line indexOf: $| startingAt: 6.
					secondBar > 6 ifTrue: [
						| ename payload |
						ename := line copyFrom: 6 to: secondBar - 1.
						payload := line copyFrom: secondBar + 1 to: line size.
						edges at: ename put: payload ] ] ] ].
	res := Dictionary new.
	res at: 'timings' put: timings.
	res at: 'edges' put: edges.
	^ res
]

{ #category : 'parsing' }
LLVMM6BenchmarkSuite >> parseCellSpec: specString [

	| eqIdx name rest parts vmPath imgPath isWasm cellEnv res |
	eqIdx := specString indexOf: $=.
	eqIdx <= 1 ifTrue: [
		self error:
			'Invalid --cell ''' , specString
			, ''': expected NAME=VM::IMAGE[::wasm][::env=K=V,...]' ].
	name := specString copyFrom: 1 to: eqIdx - 1.
	rest := specString copyFrom: eqIdx + 1 to: specString size.
	parts := rest splitOn: '::'.
	parts size < 2 ifTrue: [
		self error:
			'Invalid --cell ''' , specString
			, ''': expected NAME=VM::IMAGE[::wasm][::env=K=V,...]' ].
	vmPath := parts first.
	imgPath := parts second.
	(vmPath isEmpty or: [ imgPath isEmpty ]) ifTrue: [
		self error: 'Invalid --cell ''' , specString , ''': empty VM or IMAGE path' ].
	isWasm := name beginsWith: 'wasm'.
	cellEnv := Dictionary new.
	3 to: parts size do: [ :i |
		| opt |
		opt := parts at: i.
		opt asLowercase = 'wasm'
			ifTrue: [ isWasm := true ]
			ifFalse: [
				(opt beginsWith: 'env=')
					ifTrue: [
						self
							parseCellEnvOption: (opt copyFrom: 5 to: opt size)
							inSpec: specString
							into: cellEnv ]
					ifFalse: [
						self error:
							'Unknown --cell option ''' , opt , ''' in ''' , specString
							, ''': expected ''wasm'' or ''env=K=V,...''' ] ] ].
	res := Dictionary new.
	res at: 'name' put: name.
	res at: 'vm' put: vmPath.
	res at: 'image' put: imgPath.
	res at: 'is_wasm' put: isWasm.
	res at: 'env' put: cellEnv.
	^ res
]

{ #category : 'private - telemetry' }
LLVMM6BenchmarkSuite >> parseJitSummaryLine: s into: jitSummary [

	| hcIdx hcClose hintsIdx hintsClose |
	#( 'compiled' 'declined' 'code_bytes' 'pic_misses' 'osr' 'flushes' 'scav_scans' 'aot_pin_declines' )
		do: [ :key |
			(self extractIntValueForKey: key inLine: s) ifNotNil: [ :v |
				jitSummary at: key put: v ] ].
	hcIdx := s findString: '(hot='.
	hcIdx > 0 ifTrue: [
		hcClose := s findString: ')' startingAt: hcIdx.
		hcClose > hcIdx ifTrue: [
			| sub |
			sub := s copyFrom: hcIdx + 1 to: hcClose - 1.
			(self extractIntValueForKey: 'hot' inLine: sub) ifNotNil: [ :v |
				jitSummary at: 'hot_bytes' put: v ].
			(self extractIntValueForKey: 'cold' inLine: sub) ifNotNil: [ :v |
				jitSummary at: 'cold_bytes' put: v ] ] ].
	hintsIdx := s findString: 'hints('.
	hintsIdx > 0 ifTrue: [
		hintsClose := s findString: ')' startingAt: hintsIdx.
		hintsClose > hintsIdx ifTrue: [
			| sub |
			sub := s copyFrom: hintsIdx + 6 to: hintsClose - 1.
			(self extractIntValueForKey: 'eager' inLine: sub) ifNotNil: [ :v |
				jitSummary at: 'hint_eager' put: v ].
			(self extractIntValueForKey: 'never' inLine: sub) ifNotNil: [ :v |
				jitSummary at: 'hint_never' put: v ].
			(self extractIntValueForKey: 'no_osr' inLine: sub) ifNotNil: [ :v |
				jitSummary at: 'hint_no_osr' put: v ] ] ]
]

{ #category : 'private - parsing' }
LLVMM6BenchmarkSuite >> parseResultTimingLine: line [

	| bar2 bar3 name timesCsv digest vals sorted n med q1 q3 entry |
	bar2 := line indexOf: $| startingAt: 8.
	bar2 > 8 ifFalse: [ ^ nil ].
	bar3 := line indexOf: $| startingAt: bar2 + 1.
	bar3 > (bar2 + 1) ifFalse: [ ^ nil ].
	name := line copyFrom: 8 to: bar2 - 1.
	timesCsv := line copyFrom: bar2 + 1 to: bar3 - 1.
	digest := line copyFrom: bar3 + 1 to: line size.
	vals := ((timesCsv splitOn: $,) reject: [ :tok | tok trimBoth isEmpty ])
		        collect: [ :tok | tok trimBoth asNumber asFloat ].
	vals isEmpty ifTrue: [ ^ nil ].
	sorted := vals asArray sorted.
	n := sorted size.
	med := self medianOfSortedFloats: sorted.
	q1 := sorted at: (n // 4) + 1.
	q3 := sorted at: ((3 * n) // 4) + 1.
	entry := Dictionary new.
	entry at: 'samples_ms' put: vals asArray.
	entry at: 'median_ms' put: (self roundTo3: med).
	entry at: 'min_ms' put: (self roundTo3: sorted first).
	entry at: 'max_ms' put: (self roundTo3: sorted last).
	entry at: 'iqr_ms' put: (self roundTo3: q3 - q1).
	entry at: 'digest' put: digest.
	entry at: 'sha256_16' put: (self sha256Hex16ForString: digest).
	^ name -> entry
]

{ #category : 'private - io' }
LLVMM6BenchmarkSuite >> readUtf8File: aFileReference [

	| bytes |
	aFileReference exists ifFalse: [ ^ '' ].
	bytes := aFileReference binaryReadStreamDo: [ :bs | bs contents ].
	^ [ bytes utf8Decoded ]
		  on: Error
		  do: [ :e |
			  String withAll: (bytes asArray collect: [ :b | Character value: b ]) ]
]

{ #category : 'private - statistics' }
LLVMM6BenchmarkSuite >> roundTo3: aFloat [

	^ ((aFloat * 1000.0) rounded / 1000.0) asFloat
]

{ #category : 'hashing' }
LLVMM6BenchmarkSuite >> sha256Hex16ForString: aString [

	^ self class sha256Hex16ForString: aString
]

{ #category : 'specs - apps' }
LLVMM6BenchmarkSuite >> specAppFzf [

	^ self
		  buildSpecNamed: 'app_fzf'
		  category: 'app'
		  group: 'fzf'
		  description: 'FzfMatcher topK:50 over 33,000 Pharo symbols (5 queries)'
		  code: 'reportTimed value: ''app_fzf'' value: [
	| matcher h totalCount symbols queries |
	symbols := env at: #symbols.
	queries := env at: #queries.
	matcher := FzfMatcher new topK: 50; yourself.
	h := 2166136261.
	totalCount := 0.
	queries do: [ :q |
		| res |
		matcher clearCache.
		res := matcher filter: symbols query: q.
		totalCount := totalCount + res size.
		res do: [ :r |
			h := fnvMix value: h value: r score.
			h := fnvMix value: h value: r index.
			h := fnvMix value: h value: r text size ] ].
	totalCount asString, '':'', h asString ].'
]

{ #category : 'specs - apps' }
LLVMM6BenchmarkSuite >> specAppModernMorphic [

	^ self
		  buildSpecNamed: 'app_modern_morphic'
		  category: 'app'
		  group: 'modern_morphic'
		  description: 'ModernCornerRounder + ModernCairoStamps SDF/blend/unpremultiply'
		  code: 'reportTimed value: ''app_modern_morphic'' value: [
	| h u24 o24 bCol premulForm |
	u24 := (env at: #underForm) copy: (0 @ 0 extent: 24 @ 24).
	o24 := (env at: #overForm) copy: (0 @ 0 extent: 24 @ 24).
	premulForm := env at: #premulForm.
	bCol := Color r: 0.35 g: 0.45 b: 0.65 alpha: 0.9.
	h := 2166136261.
	1 to: 4 do: [ :rep |
		1 to: 4 do: [ :ci |
			| cov blended |
			cov := ModernCairoStamps renderCornerCoverageFallbackSize: 24 cornerIndex: ci borderWidth: 2.
			h := fnvMix value: h value: (hashBytes value: cov first).
			h := fnvMix value: h value: (hashBytes value: cov second).
			blended := ModernCornerRounder
				blendCornerUnder: u24 over: o24
				outerAlphas: cov first borderAlphas: cov second
				borderColor: bCol size: 24.
			h := fnvMix value: h value: (hashForm value: blended) ] ].
	h := fnvMix value: h value: (hashForm value: (ModernCairoStamps unpremultiplyForm: premulForm)).
	0 to: 47 do: [ :py |
		0 to: 47 do: [ :px |
			| d a w |
			d := ModernCairoStamps segmentDistanceX: px asFloat y: py asFloat x1: 8.5 y1: 8.5 x2: 39.5 y2: 39.5.
			a := (((2.5 - d) * 120.0) rounded max: 0) min: 255.
			w := ModernCairoStamps premultipliedWordAlpha: a red: 220 green: 230 blue: 245.
			h := fnvMix value: h value: w ] ].
	h asString ].'
]

{ #category : 'specs - apps' }
LLVMM6BenchmarkSuite >> specAppRtree [

	^ self
		  buildSpecNamed: 'app_rtree'
		  category: 'app'
		  group: 'rtree'
		  description: 'RTPackedTreeCollection + RTGridCollection + RTreeCollection bulkLoad & spatial queries'
		  code: 'reportTimed value: ''app_rtree'' value: [
	| packed grid rtree h hits boxes2000 boxes1000 qRects qPts |
	boxes2000 := env at: #rtreeBoxes2000.
	boxes1000 := env at: #rtreeBoxes1000.
	qRects := env at: #queryRects.
	qPts := env at: #queryPoints.
	packed := RTPackedTreeCollection new.
	packed bulkLoad: boxes2000.
	h := 2166136261.
	hits := 0.
	qRects do: [ :rect |
		| res |
		res := packed entriesAtRectangle: rect.
		hits := hits + res size.
		res do: [ :e | h := fnvMix value: h value: e entryIndex ] ].
	qPts do: [ :pt |
		| res |
		res := packed entriesAtPoint: pt.
		hits := hits + res size.
		res do: [ :e | h := fnvMix value: h value: e entryIndex ] ].
	grid := RTGridCollection new.
	grid bulkLoad: boxes1000.
	boxes1000 do: [ :box |
		| ks |
		ks := grid keysFor: (grid itemFor: box).
		ks ifNotNil: [
			h := fnvMix value: h value: ks size.
			ks do: [ :k | h := fnvMix value: h value: k ] ] ].
	rtree := RTreeCollection new.
	rtree bulkLoad: boxes1000.
	h := fnvMix value: h value: rtree height.
	h := fnvMix value: h value: (rtree entriesAtRectangle: (100 @ 100 extent: 300 @ 300)) size.
	hits asString, '':'', h asString ].'
]

{ #category : 'specs - apps' }
LLVMM6BenchmarkSuite >> specAppSimdcsv [

	^ self
		  buildSpecNamed: 'app_simdcsv'
		  category: 'app'
		  group: 'simdcsv'
		  description: 'SimdCSVSmalltalk scan + typed rows + SimdCSVNumbers integerFrom:'
		  code: 'reportTimed value: ''app_simdcsv'' value: [
	| csvBytes dialect csvTypes intStrings idx idxAns dest rowAns h numSum |
	csvBytes := env at: #csvBytes.
	dialect := env at: #csvDialect.
	csvTypes := env at: #csvTypes.
	intStrings := env at: #intStrings.
	idx := WordArray new: csvBytes size + 1.
	idxAns := SimdCSVSmalltalk
		index: csvBytes base: 1 from: 1 to: csvBytes size
		dialect: dialect into: idx from: 1.
	dest := Array new: idxAns second + 1.
	rowAns := SimdCSVSmalltalk
		rows: csvBytes base: 1 to: csvBytes size
		dialect: dialect index: idx from: 1 to: idxAns second
		types: csvTypes fieldCount: 6 into: dest from: 1
		wideStringClass: WideString empty: nil budget: -1.
	h := 2166136261.
	h := fnvMix value: h value: idxAns second.
	h := fnvMix value: h value: rowAns second.
	1 to: rowAns second do: [ :r |
		| row |
		row := dest at: r.
		h := fnvMix value: h value: row size.
		row do: [ :cell |
			cell isInteger
				ifTrue: [ h := fnvMix value: h value: cell ]
				ifFalse: [
					cell isString ifTrue: [
						h := fnvMix value: h value: cell size.
						cell isEmpty ifFalse: [ h := fnvMix value: h value: (cell at: 1) codePoint ] ] ] ] ].
	numSum := 0.
	intStrings do: [ :s | numSum := numSum + (SimdCSVNumbers integerFrom: s) ].
	h := fnvMix value: h value: (numSum bitAnd: 16rFFFFFFFF).
	idxAns second asString, '':'', rowAns second asString, '':'', h asString ].'
]

{ #category : 'specs - edges' }
LLVMM6BenchmarkSuite >> specEdgeCsvOverflowUtf8 [

	^ self
		  buildSpecNamed: 'edge_csv_overflow_utf8'
		  category: 'edge'
		  group: 'simdcsv'
		  description: 'SimdCSV LargeInteger overflow + WideString guard bailout + multi-byte/malformed UTF-8'
		  code: '[ | e3 bigPos bigNeg wideInt st validBytes uValid uBad1 uBad2 uBad3 |
bigPos := SimdCSVNumbers integerFrom: ''999999999999999999999999999999''.
bigNeg := SimdCSVNumbers integerFrom: ''-999999999999999999999999999999''.
wideInt := SimdCSVNumbers integerFrom: (''12345'' asWideString).
st := SimdCSVSmalltalk new.
st types: nil fieldCount: 0 wideStringClass: WideString empty: nil.
validBytes := #[104 195 169 108 108 111 32 228 184 150 231 149 140 32 240 159 154 128].
uValid := st decodeUTF8: validBytes from: 1 to: validBytes size.
uBad1 := st decodeUTF8: #[16rFF 16r80] from: 1 to: 2.
uBad2 := st decodeUTF8: #[16rC0 16rAF] from: 1 to: 2.
uBad3 := st decodeUTF8: #[16rED 16rA0 16r80] from: 1 to: 3.
e3 := String streamContents: [ :ws |
	ws
		nextPutAll: bigPos printString; nextPut: $|;
		nextPutAll: bigPos class name; nextPut: $|;
		nextPutAll: bigNeg printString; nextPut: $|;
		nextPutAll: wideInt printString; nextPut: $|;
		nextPutAll: (uValid collect: [ :c | c codePoint ] as: Array) printString; nextPut: $|;
		nextPutAll: uBad1 printString; nextPut: $|;
		nextPutAll: uBad2 printString; nextPut: $|;
		nextPutAll: uBad3 printString ].
out nextPutAll: ''EDGE|edge_csv_overflow_utf8|'', e3; lf ] value.'
]

{ #category : 'specs - edges' }
LLVMM6BenchmarkSuite >> specEdgeFzfNonAscii [

	^ self
		  buildSpecNamed: 'edge_fzf_non_ascii'
		  category: 'edge'
		  group: 'fzf'
		  description: 'Fzf non-ASCII accented normalization + WideString guard bailout'
		  code: '[ | e1 matcher cafe naive resume accented wide resA resW normS |
cafe := #[99 97 102 195 169] utf8Decoded.
naive := #[110 97 195 175 118 101] utf8Decoded.
resume := #[114 195 169 115 117 109 195 169] utf8Decoded.
accented := #[99 97 102 195 169 32 110 97 195 175 118 101 32 114 195 169 115 117 109 195 169] utf8Decoded.
wide := #[230 151 165 230 156 172 232 170 158 227 131 134 227 130 185 227 131 136] utf8Decoded.
matcher := FzfMatcher new normalize: true; yourself.
resA := matcher filter: { cafe. naive. resume. accented. ''plain''. wide } query: ''cafe''.
resW := FzfAlgorithm default fuzzyMatchV2: accented pattern: ''cnr'' caseSensitive: false normalize: true forward: true withPositions: true slab: FzfSlab new.
normS := FzfNormalizer normalizeString: accented.
e1 := String streamContents: [ :ws |
	ws
		nextPutAll: (FzfNormalizer isPureAscii: ''hello'') asString; nextPut: $|;
		nextPutAll: (FzfNormalizer isPureAscii: accented) asString; nextPut: $|;
		nextPutAll: (FzfNormalizer isPureAscii: wide) asString; nextPut: $|;
		nextPutAll: normS; nextPut: $|;
		nextPutAll: (resA collect: [ :r | r text, '':'', r score asString ]) printString; nextPut: $|;
		nextPutAll: resW score asString, '':'', resW positions printString ].
out nextPutAll: ''EDGE|edge_fzf_non_ascii|'', e1; lf ] value.'
]

{ #category : 'specs - edges' }
LLVMM6BenchmarkSuite >> specEdgeMmSegmentEdges [

	^ self
		  buildSpecNamed: 'edge_mm_segment_edges'
		  category: 'edge'
		  group: 'modern_morphic'
		  description: 'ModernMorphic zero-length segment + non-Float Fraction/Integer guard bailout'
		  code: '[ | e2 d0 dInt dFrac p0 p255 pNeg pHi |
d0 := ModernCairoStamps segmentDistanceX: 3.0 y: 4.0 x1: 0.0 y1: 0.0 x2: 0.0 y2: 0.0.
dInt := ModernCairoStamps segmentDistanceX: 3 y: 4 x1: 0 y1: 0 x2: 0 y2: 0.
dFrac := ModernCairoStamps segmentDistanceX: (1 / 2) y: (3 / 2) x1: 0 y1: 0 x2: 2 y2: 0.
p0 := ModernCairoStamps premultipliedWordAlpha: 0 red: 200 green: 100 blue: 50.
p255 := ModernCairoStamps premultipliedWordAlpha: 255 red: 200 green: 100 blue: 50.
pNeg := ModernCairoStamps premultipliedWordAlpha: -5 red: 200 green: 100 blue: 50.
pHi := ModernCairoStamps premultipliedWordAlpha: 300 red: 200 green: 100 blue: 50.
e2 := String streamContents: [ :ws |
	ws
		nextPutAll: d0 printString; nextPut: $|;
		nextPutAll: dInt printString; nextPut: $|;
		nextPutAll: dFrac printString; nextPut: $|;
		nextPutAll: p0 asString; nextPut: $|;
		nextPutAll: p255 asString; nextPut: $|;
		nextPutAll: pNeg asString; nextPut: $|;
		nextPutAll: pHi asString ].
out nextPutAll: ''EDGE|edge_mm_segment_edges|'', e2; lf ] value.'
]

{ #category : 'specs - edges' }
LLVMM6BenchmarkSuite >> specEdgeRtreeHilbertOverflow [

	^ self
		  buildSpecNamed: 'edge_rtree_hilbert_overflow'
		  category: 'edge'
		  group: 'rtree'
		  description: 'RTree Hilbert LargeInteger coordinate and order overflow'
		  code: '[ | e4 pt rt hLargeArg hOrder31 hOrder32 |
pt := RTPackedTreeCollection new.
rt := RTreeCollection new.
hLargeArg := pt hilbertX: (1 bitShift: 62) y: 17.
hOrder31 := rt hilbertX: 123456789 y: 987654321 order: 31.
hOrder32 := rt hilbertX: (1 bitShift: 31) + 5 y: 987654321 order: 32.
e4 := String streamContents: [ :ws |
	ws
		nextPutAll: hLargeArg printString; nextPut: $|;
		nextPutAll: hOrder31 printString; nextPut: $|;
		nextPutAll: hOrder32 printString; nextPut: $|;
		nextPutAll: hOrder32 class name ].
out nextPutAll: ''EDGE|edge_rtree_hilbert_overflow|'', e4; lf ] value.'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernCsvDecodeUTF8 [

	^ self
		  buildSpecNamed: 'kern_csv_decodeUTF8'
		  category: 'kernel'
		  group: 'simdcsv'
		  description: 'SimdCSVSmalltalk>>decodeUTF8:from:to:'
		  code: 'reportTimed value: ''kern_csv_decodeUTF8'' value: [
	| h |
	h := 2166136261.
	1 to: 1000 do: [ :rep |
		utf8Slices do: [ :bs |
			| s |
			s := stUtf8 decodeUTF8: bs from: 1 to: bs size.
			h := fnvMix value: h value: s size.
			h := fnvMix value: h value: (s at: 1) codePoint ] ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernCsvInteger [

	^ self
		  buildSpecNamed: 'kern_csv_integer'
		  category: 'kernel'
		  group: 'simdcsv'
		  description: 'SimdCSVSmalltalk>>integer typed row extraction'
		  code: 'reportTimed value: ''kern_csv_integer'' value: [
	| idx idxAns dest rowAns sum |
	idx := WordArray new: intCsvBytes size + 1.
	idxAns := SimdCSVSmalltalk
		index: intCsvBytes base: 1 from: 1 to: intCsvBytes size
		dialect: intCsvDialect into: idx from: 1.
	dest := Array new: idxAns second + 1.
	rowAns := SimdCSVSmalltalk
		rows: intCsvBytes base: 1 to: intCsvBytes size
		dialect: intCsvDialect index: idx from: 1 to: idxAns second
		types: intCsvTypes fieldCount: 4 into: dest from: 1
		wideStringClass: WideString empty: nil budget: -1.
	sum := 0.
	1 to: rowAns second do: [ :r |
		(dest at: r) do: [ :v | sum := sum + v ] ].
	(sum bitAnd: 16rFFFFFFFF) asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernCsvIntegerFrom [

	^ self
		  buildSpecNamed: 'kern_csv_integerFrom'
		  category: 'kernel'
		  group: 'simdcsv'
		  description: 'SimdCSVNumbers class>>integerFrom:'
		  code: 'reportTimed value: ''kern_csv_integerFrom'' value: [
	| sum |
	sum := 0.
	1 to: 5 do: [ :rep |
		intStrings do: [ :s | sum := sum + (SimdCSVNumbers integerFrom: s) ] ].
	(sum bitAnd: 16rFFFFFFFF) asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernCsvScan [

	^ self
		  buildSpecNamed: 'kern_csv_scan'
		  category: 'kernel'
		  group: 'simdcsv'
		  description: 'SimdCSVSmalltalk class>>index:base:from:to:dialect:into:from:'
		  code: 'reportTimed value: ''kern_csv_scan'' value: [
	| idx h |
	idx := WordArray new: csvBytes size + 1.
	h := 2166136261.
	1 to: 4 do: [ :rep |
		| ans |
		ans := SimdCSVSmalltalk
			index: csvBytes base: 1 from: 1 to: csvBytes size
			dialect: csvDialect into: idx from: 1.
		h := fnvMix value: h value: ans second.
		h := fnvMix value: h value: (idx at: ans second) ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernFzfAsciiBounds [

	^ self
		  buildSpecNamed: 'kern_fzf_asciiBounds'
		  category: 'kernel'
		  group: 'fzf'
		  description: 'FzfAlgorithm>>asciiFuzzyBoundsFor:pattern:caseSensitive:normalize:'
		  code: 'reportTimed value: ''kern_fzf_asciiBounds'' value: [
	| cnt |
	cnt := 0.
	1 to: 20 do: [ :rep |
		1 to: 1000 do: [ :i |
			(algo asciiFuzzyBoundsFor: (kSamples at: i) pattern: ''col'' caseSensitive: false normalize: true)
				ifTrue: [ cnt := cnt + 1 ] ] ].
	cnt asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernFzfCalcScore [

	^ self
		  buildSpecNamed: 'kern_fzf_calcScore'
		  category: 'kernel'
		  group: 'fzf'
		  description: 'FzfAlgorithm>>calculateScore:pattern:start:end:caseSensitive:normalize:withPositions:'
		  code: 'reportTimed value: ''kern_fzf_calcScore'' value: [
	| sum |
	sum := 0.
	1 to: 5000 do: [ :i |
		| res |
		res := algo calculateScore: ''OrderedCollection>>#select:thenCollect:'' pattern: ''ordcol'' start: 1 end: 10 caseSensitive: false normalize: true withPositions: false.
		sum := sum + res first ].
	sum asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernFzfIsPureAscii [

	^ self
		  buildSpecNamed: 'kern_fzf_isPureAscii'
		  category: 'kernel'
		  group: 'fzf'
		  description: 'FzfNormalizer class>>isPureAscii:'
		  code: 'reportTimed value: ''kern_fzf_isPureAscii'' value: [
	| cnt |
	cnt := 0.
	1 to: 20 do: [ :rep |
		1 to: 1000 do: [ :i |
			(FzfNormalizer isPureAscii: (kSamples at: i)) ifTrue: [ cnt := cnt + 1 ] ] ].
	cnt asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernFzfMatchV2 [

	^ self
		  buildSpecNamed: 'kern_fzf_matchV2'
		  category: 'kernel'
		  group: 'fzf'
		  description: 'FzfAlgorithm>>fuzzyMatchV2:pattern:caseSensitive:normalize:forward:withPositions:slab:'
		  code: 'reportTimed value: ''kern_fzf_matchV2'' value: [
	| sum |
	sum := 0.
	1 to: 2 do: [ :rep |
		1 to: 1000 do: [ :i |
			| r |
			r := algo fuzzyMatchV2: (kSamples at: i) pattern: ''str'' caseSensitive: false normalize: true forward: true withPositions: false slab: slab.
			sum := sum + r score ] ].
	sum asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernFzfSiftDown [

	^ self
		  buildSpecNamed: 'kern_fzf_siftDown'
		  category: 'kernel'
		  group: 'fzf'
		  description: 'FzfTopKHeap>>siftDown:'
		  code: 'reportTimed value: ''kern_fzf_siftDown'' value: [
	| h |
	h := 2166136261.
	1 to: 20 do: [ :rep |
		| heap |
		heap := FzfTopKHeap capacity: 50 tac: false.
		heapItems do: [ :item | heap add: item ].
		heap sortedResults do: [ :r |
			h := fnvMix value: h value: r score.
			h := fnvMix value: h value: r index ] ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernMmBlendCorner [

	^ self
		  buildSpecNamed: 'kern_mm_blendCorner'
		  category: 'kernel'
		  group: 'modern_morphic'
		  description: 'ModernCornerRounder class>>blendCornerUnder:over:outerAlphas:borderAlphas:borderColor:size:'
		  code: 'reportTimed value: ''kern_mm_blendCorner'' value: [
	| h |
	h := 2166136261.
	1 to: 15 do: [ :rep |
		| f |
		f := ModernCornerRounder
			blendCornerUnder: u32 over: o32
			outerAlphas: cov32 first borderAlphas: cov32 second
			borderColor: bCol size: 32.
		h := fnvMix value: h value: (hashForm value: f) ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernMmCornerCov [

	^ self
		  buildSpecNamed: 'kern_mm_cornerCov'
		  category: 'kernel'
		  group: 'modern_morphic'
		  description: 'ModernCairoStamps class>>renderCornerCoverageFallbackSize:cornerIndex:borderWidth:'
		  code: 'reportTimed value: ''kern_mm_cornerCov'' value: [
	| h |
	h := 2166136261.
	1 to: 10 do: [ :rep |
		| cov |
		cov := ModernCairoStamps renderCornerCoverageFallbackSize: 24 cornerIndex: ((rep - 1) \\ 4) + 1 borderWidth: 2.
		h := fnvMix value: h value: (hashBytes value: cov first).
		h := fnvMix value: h value: (hashBytes value: cov second) ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernMmPremulWord [

	^ self
		  buildSpecNamed: 'kern_mm_premulWord'
		  category: 'kernel'
		  group: 'modern_morphic'
		  description: 'ModernCairoStamps class>>premultipliedWordAlpha:red:green:blue:'
		  code: 'reportTimed value: ''kern_mm_premulWord'' value: [
	| h |
	h := 2166136261.
	1 to: 100000 do: [ :i |
		| w |
		w := ModernCairoStamps premultipliedWordAlpha: (i bitAnd: 255) red: ((i * 3) bitAnd: 255) green: ((i * 5) bitAnd: 255) blue: ((i * 7) bitAnd: 255).
		h := ((h bitXor: w) * 16777619) bitAnd: 16rFFFFFFFF ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernMmSegDist [

	^ self
		  buildSpecNamed: 'kern_mm_segDist'
		  category: 'kernel'
		  group: 'modern_morphic'
		  description: 'ModernCairoStamps class>>segmentDistanceX:y:x1:y1:x2:y2:'
		  code: 'reportTimed value: ''kern_mm_segDist'' value: [
	| sum |
	sum := 0.0.
	1 to: 50000 do: [ :i |
		| px py |
		px := (i \\ 200) asFloat * 0.25.
		py := (i // 200) asFloat * 0.25.
		sum := sum + (ModernCairoStamps segmentDistanceX: px y: py x1: 5.5 y1: 7.25 x2: 42.5 y2: 38.75) ].
	(sum * 1000.0) rounded asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernMmUnpremul [

	^ self
		  buildSpecNamed: 'kern_mm_unpremul'
		  category: 'kernel'
		  group: 'modern_morphic'
		  description: 'ModernCairoStamps class>>unpremultiplyForm:'
		  code: 'reportTimed value: ''kern_mm_unpremul'' value: [
	| h |
	h := 2166136261.
	1 to: 4 do: [ :rep |
		h := fnvMix value: h value: (hashForm value: (ModernCairoStamps unpremultiplyForm: premulForm)) ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernRtGridKeysFor [

	^ self
		  buildSpecNamed: 'kern_rt_gridKeysFor'
		  category: 'kernel'
		  group: 'rtree'
		  description: 'RTGridCollection>>keysFor:'
		  code: 'reportTimed value: ''kern_rt_gridKeysFor'' value: [
	| h |
	h := 2166136261.
	1 to: 5 do: [ :rep |
		gridItems do: [ :item |
			| ks |
			ks := gridInst keysFor: item.
			ks ifNotNil: [
				h := fnvMix value: h value: ks size.
				ks do: [ :k | h := fnvMix value: h value: k ] ] ] ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernRtHilbert16 [

	^ self
		  buildSpecNamed: 'kern_rt_hilbert16'
		  category: 'kernel'
		  group: 'rtree'
		  description: 'RTPackedTreeCollection>>hilbertX:y:'
		  code: 'reportTimed value: ''kern_rt_hilbert16'' value: [
	| h |
	h := 2166136261.
	1 to: 20000 do: [ :i |
		| hv |
		hv := ptInst hilbertX: ((i * 37) bitAnd: 65535) y: ((i * 91 + 13) bitAnd: 65535).
		h := ((h bitXor: (hv bitAnd: 16rFFFFFFFF)) * 16777619) bitAnd: 16rFFFFFFFF ].
	h asString ].'
]

{ #category : 'specs - kernels' }
LLVMM6BenchmarkSuite >> specKernRtHilbertOrder [

	^ self
		  buildSpecNamed: 'kern_rt_hilbertOrder'
		  category: 'kernel'
		  group: 'rtree'
		  description: 'RTreeCollection>>hilbertX:y:order:'
		  code: 'reportTimed value: ''kern_rt_hilbertOrder'' value: [
	| h |
	h := 2166136261.
	1 to: 20000 do: [ :i |
		| hv |
		hv := rtInst hilbertX: ((i * 37) bitAnd: 65535) y: ((i * 91 + 13) bitAnd: 65535) order: 16.
		h := ((h bitXor: (hv bitAnd: 16rFFFFFFFF)) * 16777619) bitAnd: 16rFFFFFFFF ].
	h asString ].'
]

{ #category : 'accessing' }
LLVMM6BenchmarkSuite >> specNamed: aString [

	^ self allSpecs
		  detect: [ :spec | (spec at: 'name') = aString ]
		  ifNone: [ self error: 'Unknown M6 benchmark/edge spec: ' , aString asString ]
]

{ #category : 'private - parsing' }
LLVMM6BenchmarkSuite >> stripOuterSingleQuotes: aString [

	| s |
	s := aString.
	(s isNotEmpty and: [ s first = $' ]) ifTrue: [
		s := s copyFrom: 2 to: s size ].
	(s isNotEmpty and: [ s last = $' ]) ifTrue: [
		s := s copyFrom: 1 to: s size - 1 ].
	^ s
]

{ #category : 'script generation' }
LLVMM6BenchmarkSuite >> symbolCorpusExtractionScriptForOutputPath: outPathString count: countInteger [

	| escaped |
	countInteger > 0 ifFalse: [
		self error: 'Symbol corpus count must be positive' ].
	escaped := self escapeSmalltalkSingleQuotes: outPathString.
	^ '| syms step |
syms := (Symbol allSymbols select: [ :s | s isByteString and: [ s size > 0 ] ]) asSortedCollection.
step := (syms size // ' , countInteger printString , ') max: 1.
''' , escaped , ''' asFileReference ensureDelete; binaryWriteStreamDo: [ :bs |
	| ws written i |
	ws := ZnCharacterWriteStream on: bs encoding: ''utf8''.
	written := 0.
	i := 1.
	[ written < ' , countInteger printString , ' and: [ i <= syms size ] ] whileTrue: [
		ws nextPutAll: (syms at: i); lf.
		written := written + 1.
		i := i + step ].
	ws flush.
	written ]'
]

{ #category : 'private - json' }
LLVMM6BenchmarkSuite >> writeJsonArray: aCollection indent: indentInteger on: aStream [

	| innerPad outerPad items |
	items := aCollection asArray.
	items isEmpty ifTrue: [
		aStream nextPutAll: '[]'.
		^ self ].
	innerPad := String new: indentInteger + 2 withAll: Character space.
	outerPad := String new: indentInteger withAll: Character space.
	aStream
		nextPut: $[;
		lf.
	items doWithIndex: [ :item :idx |
		aStream nextPutAll: innerPad.
		self writeJsonValue: item indent: indentInteger + 2 on: aStream.
		idx < items size ifTrue: [ aStream nextPut: $, ].
		aStream lf ].
	aStream
		nextPutAll: outerPad;
		nextPut: $]
]

{ #category : 'private - json' }
LLVMM6BenchmarkSuite >> writeJsonPairs: assocCollection indent: indentInteger on: aStream [

	| pairs innerPad outerPad |
	pairs := assocCollection asArray.
	pairs isEmpty ifTrue: [
		aStream nextPutAll: '{}'.
		^ self ].
	innerPad := String new: indentInteger + 2 withAll: Character space.
	outerPad := String new: indentInteger withAll: Character space.
	aStream
		nextPut: ${;
		lf.
	pairs doWithIndex: [ :assoc :idx |
		aStream nextPutAll: innerPad.
		self escapeJsonString: assoc key asString on: aStream.
		aStream nextPutAll: ': '.
		self writeJsonValue: assoc value indent: indentInteger + 2 on: aStream.
		idx < pairs size ifTrue: [ aStream nextPut: $, ].
		aStream lf ].
	aStream
		nextPutAll: outerPad;
		nextPut: $}
]

{ #category : 'private - json' }
LLVMM6BenchmarkSuite >> writeJsonValue: anObject indent: indentInteger on: aStream [

	anObject ifNil: [
		aStream nextPutAll: 'null'.
		^ self ].
	(anObject == true or: [ anObject == false ]) ifTrue: [
		aStream nextPutAll: (anObject ifTrue: [ 'true' ] ifFalse: [ 'false' ]).
		^ self ].
	anObject isInteger ifTrue: [
		aStream nextPutAll: anObject printString.
		^ self ].
	anObject isFloat ifTrue: [
		aStream nextPutAll: anObject printString.
		^ self ].
	anObject isNumber ifTrue: [
		aStream nextPutAll: anObject asFloat printString.
		^ self ].
	(anObject isString or: [ anObject isSymbol ]) ifTrue: [
		self escapeJsonString: anObject asString on: aStream.
		^ self ].
	anObject isDictionary ifTrue: [
		| pairs |
		pairs := anObject keys sorted collect: [ :k | k -> (anObject at: k) ].
		self writeJsonPairs: pairs indent: indentInteger on: aStream.
		^ self ].
	(anObject isSequenceable and: [
		 anObject isNotEmpty and: [ anObject first class == Association ] ])
		ifTrue: [
			self writeJsonPairs: anObject indent: indentInteger on: aStream.
			^ self ].
	anObject isCollection ifTrue: [
		self writeJsonArray: anObject indent: indentInteger on: aStream.
		^ self ].
	self escapeJsonString: anObject printString on: aStream
]

{ #category : 'private - io' }
LLVMM6BenchmarkSuite >> writeUtf8File: aFileReference contents: aString [

	aFileReference ensureDelete.
	aFileReference binaryWriteStreamDo: [ :bs |
		bs nextPutAll: aString asString utf8Encoded ]
]

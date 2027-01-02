"
I test Wave 2A `<llvmFastMath>` (`reassoc contract`) and `<llvmBranchless>` (`!unpredictable`) IR lowering across `LLVMAOTArithmeticAndSendEmitter`, `LLVMAOTFastLoopEmitter`, and `LLVMAOTSpecializationAndVectorPass`.

I verify:
- `<llvmFastMath>` emits `reassoc contract` on scalar `SmallFloat64` (`+`, `-`, `*`, `/`) and vector `Float64Array`/`Float32Array` arithmetic, and unlocks strip-mined auto-vectorization + FMA contraction for float reduction and dot-product loops under `opt -passes='default<O3>'`;
- Identical methods WITHOUT `<llvmFastMath>` emit ZERO fast-math tokens (`fast`, `reassoc`, `contract`, `nnan`, `ninf`, `nsz`, `arcp`, `afn`) and reject float reductions from strip-mined vectorization (strict IEEE-754 default);
- `<llvmBranchless>` emits `, !unpredictable !N` on user-level conditional branches (SmallInteger, SmallFloat64, and identity comparisons fused with forward conditional jumps, plus sparse-slot Dictionary fast-loop branches) while preserving `!prof` on ALL VM safety, tag, overflow, bounds, OSR, and heartbeat guards (never marking guards or loop exits `!unpredictable`);
- Offline `LLVMAOTMethodSpec` profile compilation honors both method-level (`aot_fast_math` / `aot_branchless`) and per-specialization (`fastMath` / `branchless`) flags without leaking to non-opted-in variants;
- Generated IR passes `opt -passes=verify`, `opt -passes='default<O3>'`, and `llc` for `x86_64`, `aarch64`, and `wasm64`.
"
Class {
	#name : 'LLVMFastMathAndBranchlessTest',
	#superclass : 'TestCase',
	#instVars : [
		'previouslyInstalledPlugins',
		'temporaryClasses'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMFastMathAndBranchlessTest >> defaultTimeLimit [

	^ 120 seconds
]

{ #category : 'running' }
LLVMFastMathAndBranchlessTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler install.
	temporaryClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMFastMathAndBranchlessTest >> tearDown [

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryClasses := nil.
	LLVMCompiler uninstall.
	previouslyInstalledPlugins ifNotNil: [
		previouslyInstalledPlugins do: #install ].
	previouslyInstalledPlugins := nil.
	super tearDown
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> assertNoFastMathTokensInIr: irString description: descString [

	| fastMathWords |
	fastMathWords := #( 'fast' 'reassoc' 'contract' 'nnan' 'ninf' 'nsz' 'arcp' 'afn' ).
	irString linesDo: [ :rawLine |
		| line trimmed |
		trimmed := rawLine trimBoth.
		((trimmed includesSubstring: ' = fadd ')
			or: [ (trimmed includesSubstring: ' = fsub ')
			or: [ (trimmed includesSubstring: ' = fmul ')
			or: [ trimmed includesSubstring: ' = fdiv ' ] ] ]) ifTrue: [
			line := trimmed.
			fastMathWords do: [ :tok |
				self
					deny: (self lineHasWordToken: tok in: line)
					description: descString , ': unexpected fast-math flag "' , tok , '" in: ' , line ] ] ]
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> assertGuardsKeepProfAndNeverUnpredictableInIr: irString [
	"Verify no conditional branch combines !prof with !unpredictable, no guard/bailout/heartbeat/OSR branch carries !unpredictable, and !prof guard branches are preserved."

	| profCount unpredCount |
	profCount := 0.
	unpredCount := 0.
	irString linesDo: [ :rawLine |
		| line |
		line := rawLine trimBoth.
		(line beginsWith: 'br i1 ') ifTrue: [
			| hasProf hasUnpred |
			hasProf := line includesSubstring: ', !prof !'.
			hasUnpred := line includesSubstring: ', !unpredictable !'.
			hasProf ifTrue: [ profCount := profCount + 1 ].
			hasUnpred ifTrue: [
				unpredCount := unpredCount + 1.
				self
					deny: hasProf
					description: 'Branch must never have both !prof and !unpredictable: ' , line.
				#( 'bail_pc_' 'osr_entry' 'ev_chk' 'ev_bail' 'ret_slow' 'ar_mix' 'ar_nsmi' 'sf_box' 'fdiv_nz' 'smi_ok' 'mul_ok' ) do: [ :guardLbl |
					self
						deny: (line includesSubstring: 'label %' , guardLbl)
						description: 'Guard/safepoint branch must not carry !unpredictable: ' , line ] ] ] ].
	self assert: profCount > 0 description: 'Expected guard/safepoint branches to retain !prof metadata'.
	^ unpredCount
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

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
		fallbackCandidate := homeDir asFileReference / '.local' / 'opt' / 'llvm' / 'bin' / toolName.
		fallbackCandidate isFile ifTrue: [ ^ fallbackCandidate fullName ].
		fallbackCandidate := homeDir asFileReference / '.local' / 'opt' / 'llvm-23.1.7' / 'bin' / toolName.
		fallbackCandidate isFile ifTrue: [ ^ fallbackCandidate fullName ] ].
	^ nil
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> lineHasWordToken: wordString in: lineString [

	| idx len prevOk nextOk |
	idx := 1.
	len := wordString size.
	[
		idx := lineString findString: wordString startingAt: idx.
		idx > 0 ] whileTrue: [
		prevOk := idx = 1 or: [
			          | ch |
			          ch := lineString at: idx - 1.
			          (ch isAlphaNumeric or: [ ch = $_ or: [ ch = $. or: [ ch = $% or: [ ch = $@ ] ] ] ]) not ].
		nextOk := (idx + len) > lineString size or: [
			          | ch |
			          ch := lineString at: idx + len.
			          (ch isAlphaNumeric or: [ ch = $_ or: [ ch = $. ] ]) not ].
		(prevOk and: [ nextOk ]) ifTrue: [ ^ true ].
		idx := idx + len ].
	^ false
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> lowerMethod: aCompiledMethod forTriple: tripleString [

	| layout |
	layout := (tripleString includesSubstring: 'wasm')
		          ifTrue: [
			          (LLVMTargetLayout defaultWasm64EmscriptenAddress32: true)
				          targetTriple: tripleString;
				          yourself ]
		          ifFalse: [
			          LLVMTargetLayout defaultOffline
				          targetTriple: tripleString;
				          yourself ].
	^ LLVMAOTSliceLowering lowerMethod: aCompiledMethod layout: layout
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> makeTempClassNamed: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> reachableIrFromEntryLabel: entryLabel excludingLabels: excludedSet inIr: irString [
	"Extract textual IR of all CFG blocks reachable from `entryLabel` in the primary AOT function without traversing any block in `excludedSet`."

	| mod fn blocks succs visited queue |
	mod := LLVMIRVerifier parseIrText: irString.
	fn := mod funcs at: mod funcOrder first.
	blocks := fn at: #blocks.
	succs := LLVMIRVerifierPass3AndSimd buildCfgFor: fn.
	visited := Set new.
	queue := OrderedCollection new.
	((blocks includesKey: entryLabel) and: [ (excludedSet includes: entryLabel) not ]) ifTrue: [
		visited add: entryLabel.
		queue addLast: entryLabel ].
	[ queue isEmpty ] whileFalse: [
		| cur |
		cur := queue removeFirst.
		(succs at: cur ifAbsent: [ #(  ) ]) do: [ :nxt |
			((visited includes: nxt) not and: [ (excludedSet includes: nxt) not ]) ifTrue: [
				visited add: nxt.
				queue addLast: nxt ] ] ].
	^ String streamContents: [ :s |
		  (fn at: #blockOrder) do: [ :blk |
			  (visited includes: blk) ifTrue: [
				  s nextPutAll: blk; nextPut: $:; lf.
				  (blocks at: blk) do: [ :pair |
					  s nextPutAll: '  '; nextPutAll: pair second; lf ] ] ] ]
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> reachableBlockNamesFromEntryLabel: entryLabel inIr: irString [

	| mod fn blocks succs visited queue |
	mod := LLVMIRVerifier parseIrText: irString.
	fn := mod funcs at: mod funcOrder first.
	blocks := fn at: #blocks.
	succs := LLVMIRVerifierPass3AndSimd buildCfgFor: fn.
	visited := Set new.
	queue := OrderedCollection new.
	(blocks includesKey: entryLabel) ifTrue: [
		visited add: entryLabel.
		queue addLast: entryLabel ].
	[ queue isEmpty ] whileFalse: [
		| cur |
		cur := queue removeFirst.
		(succs at: cur ifAbsent: [ #(  ) ]) do: [ :nxt |
			(visited includes: nxt) ifFalse: [
				visited add: nxt.
				queue addLast: nxt ] ] ].
	^ visited
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'helpers' }
LLVMFastMathAndBranchlessTest >> verifyIRWithOptAndLlc: irString triples: triplesArray label: labelString [
	"Verify IR with `opt -passes=verify`, optimize with `opt -passes='default<O3>'`, and lower with `llc` for every requested target triple; return optimized IR text."

	| optBin llcBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	(optBin isNil or: [ triplesArray isNotEmpty and: [ llcBin isNil ] ]) ifTrue: [
		self skip: 'opt/llc not available on PATH' ].

	tmpDir := FileLocator temp / ('llvm_fmbl_test_' , labelString , '_' , UUID new asString36).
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
						, (errFile exists ifTrue: [ errFile contents ] ifFalse: [ '' ]) ] ].
		^ optFile contents ]
		ensure: [
			[ tmpDir ensureDeleteAll ] on: Error do: [ :ex | ] ]
]

{ #category : 'tests - fastMath' }
LLVMFastMathAndBranchlessTest >> testFastMathFloat64ArrayReductionAndDotProduct [
	"Float64Array sum and dot-product loops with <llvmFastMath> + <llvmAotVectorize> emit strip-mined vector loops with `reassoc contract`, vectorize/FMA under -O3, and pass llc on x86_64/aarch64/wasm64; identical methods without <llvmFastMath> emit zero fast-math tokens and are not vectorized."

	| cls cmSumFM cmSumStrict cmDotFM cmDotStrict cmF32SumFM irSumFM irSumStrict irDotFM irDotStrict irF32FM optSumFM optDotFM optF32FM triples |
	cls := self makeTempClassNamed: #LLVMFastMathVecFixture.
	cls compile: 'f64SumFast: a
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := 0.0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	cls compile: 'f64SumStrict: a
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotVectorize>
	| s |
	s := 0.0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	cls compile: 'f64DotFast: a with: b
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := 0.0.
	1 to: a size do: [ :i | s := s + ((a at: i) * (b at: i)) ].
	^ s'.
	cls compile: 'f64DotStrict: a with: b
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotVectorize>
	| s |
	s := 0.0.
	1 to: a size do: [ :i | s := s + ((a at: i) * (b at: i)) ].
	^ s'.
	cls compile: 'f32SumFast: a
	<llvmAot>
	<llvmAotType: #a as: #Float32Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := 0.0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.

	cmSumFM := cls >> #f64SumFast:.
	cmSumStrict := cls >> #f64SumStrict:.
	cmDotFM := cls >> #f64DotFast:with:.
	cmDotStrict := cls >> #f64DotStrict:with:.
	cmF32SumFM := cls >> #f32SumFast:.

	irSumFM := (self lowerMethod: cmSumFM forTriple: 'x86_64-unknown-linux-gnu') irString.
	irSumStrict := (self lowerMethod: cmSumStrict forTriple: 'x86_64-unknown-linux-gnu') irString.
	irDotFM := (self lowerMethod: cmDotFM forTriple: 'x86_64-unknown-linux-gnu') irString.
	irDotStrict := (self lowerMethod: cmDotStrict forTriple: 'x86_64-unknown-linux-gnu') irString.
	irF32FM := (self lowerMethod: cmF32SumFM forTriple: 'x86_64-unknown-linux-gnu') irString.

	"1. Fast-math methods emit strip-mined _vec_inner loops with `fadd reassoc contract` / `fmul reassoc contract`"
	self assert: (irSumFM includesSubstring: '_vec_inner:').
	self assert: (irSumFM includesSubstring: 'fadd reassoc contract double').
	self assert: (irDotFM includesSubstring: '_vec_inner:').
	self assert: (irDotFM includesSubstring: 'fmul reassoc contract double').
	self assert: (irDotFM includesSubstring: 'fadd reassoc contract double').
	self assert: (irF32FM includesSubstring: '_vec_inner:').
	self assert: (irF32FM includesSubstring: 'fadd reassoc contract double').

	"2. Strict IEEE-754 twins emit ZERO fast-math tokens and reject float reductions from vectorization"
	self deny: (irSumStrict includesSubstring: '_vec_inner:').
	self deny: (irDotStrict includesSubstring: '_vec_inner:').
	self assertNoFastMathTokensInIr: irSumStrict description: 'f64SumStrict'.
	self assertNoFastMathTokensInIr: irDotStrict description: 'f64DotStrict'.

	"3. Verify across x86_64, aarch64, and wasm64 via opt -passes=verify, opt -O3, and llc"
	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	optSumFM := self verifyIRWithOptAndLlc: irSumFM triples: triples label: 'f64_sum_fm'.
	optDotFM := self verifyIRWithOptAndLlc: irDotFM triples: triples label: 'f64_dot_fm'.
	optF32FM := self verifyIRWithOptAndLlc: irF32FM triples: triples label: 'f32_sum_fm'.
	self verifyIRWithOptAndLlc: irSumStrict triples: triples label: 'f64_sum_strict'.

	"4. Confirm -O3 vectorizes fast-math float reductions (vector <2 x double>/<4 x double>/<4 x float> or fmuladd/fma)"
	self
		assert: ((optSumFM includesSubstring: '<2 x double>')
			or: [ (optSumFM includesSubstring: '<4 x double>')
			or: [ optSumFM includesSubstring: 'vector.reduce.fadd' ] ])
		description: 'Expected -O3 to vectorize <llvmFastMath> Float64Array sum reduction'.
	self
		assert: ((optDotFM includesSubstring: '<2 x double>')
			or: [ (optDotFM includesSubstring: '<4 x double>')
			or: [ (optDotFM includesSubstring: 'fmuladd')
			or: [ optDotFM includesSubstring: 'vector.reduce.fadd' ] ] ])
		description: 'Expected -O3 to vectorize or contract FMA on <llvmFastMath> Float64Array dot product'.
	self
		assert: ((optF32FM includesSubstring: '<2 x double>')
			or: [ (optF32FM includesSubstring: '<4 x double>')
			or: [ (optF32FM includesSubstring: '<4 x float>')
			or: [ optF32FM includesSubstring: 'vector.reduce.fadd' ] ] ])
		description: 'Expected -O3 to vectorize <llvmFastMath> Float32Array sum reduction'.

	"5. Also verify wasm64 lowering directly"
	self
		verifyIRWithOptAndLlc: (self lowerMethod: cmDotFM forTriple: 'wasm64-unknown-emscripten') irString
		triples: #( 'wasm64-unknown-emscripten' )
		label: 'f64_dot_fm_wasm'.

	"6. Verify full Pass-3 batch IR passes LLVMIRVerifier verifyPass3AotIr: across x86_64, aarch64, and wasm64"
	{
		{ 'x86_64'. LLVMTargetLayout defaultNativeX86_64WithJIT }.
		{ 'aarch64'. LLVMTargetLayout defaultNativeAArch64LinuxWithJIT }.
		{ 'wasm64'. (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false) } } do: [ :pair |
		| targetName layout batchIr errs |
		targetName := pair first.
		layout := pair second.
		batchIr := (LLVMAOTProfileCompiler new
			            targetLayout: layout;
			            yourself) compileMethods: { cmSumFM. cmDotFM. cmF32SumFM }.
		self assert: (batchIr includesSubstring: '_vec_inner:').
		self assert: (batchIr includesSubstring: 'fadd reassoc contract double').
		errs := (LLVMIRVerifier verifyPass3AotIr: batchIr target: targetName canonicalPath: nil) first.
		self
			assert: errs isEmpty
			description: 'Pass 3 verifier failed for <llvmFastMath> float reductions on ' , targetName , ': ' , errs printString ]
]

{ #category : 'tests - fastMath' }
LLVMFastMathAndBranchlessTest >> testFastMathConditionalFloatReductionNegZeroAndRejectsSmiAccumulator [
	"Wave 2A H2 + H3: conditional float reduction under <llvmFastMath> uses IEEE -0.0 (0x8000000000000000, never +0.0) as the false-branch identity even when 0.0 also appears in the loop, rejects SmallInteger accumulators in the preheader (allowSmi: false -> falls back to scalar instead of turning 0 into 0.0), and passes LLVMIRVerifier + opt/llc."

	| cls cmCondArr cmCondZero cmUncond irCondArr irCondZero irUncond innerSlice selectLines batchIr errs triples |
	cls := self makeTempClassNamed: #LLVMFastMathCondRedFixture.
	cls compile: 'condF64Sum: a gt: b init: init
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := init.
	1 to: a size do: [ :i |
		| x |
		x := a at: i.
		x > (b at: i) ifTrue: [ s := s + x ] ].
	^ s'.
	cls compile: 'condF64SumPos: a init: init
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := init.
	1 to: a size do: [ :i |
		| x |
		x := a at: i.
		x > 0.0 ifTrue: [ s := s + x ] ].
	^ s'.
	cls compile: 'uncondF64Sum: a init: init
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := init.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.

	cmCondArr := cls >> #condF64Sum:gt:init:.
	cmCondZero := cls >> #condF64SumPos:init:.
	cmUncond := cls >> #uncondF64Sum:init:.

	irCondArr := (self lowerMethod: cmCondArr forTriple: 'x86_64-unknown-linux-gnu') irString.
	irCondZero := (self lowerMethod: cmCondZero forTriple: 'x86_64-unknown-linux-gnu') irString.
	irUncond := (self lowerMethod: cmUncond forTriple: 'x86_64-unknown-linux-gnu') irString.

	"1. Both conditional float reductions vectorize and use IEEE -0.0 (0x8000000000000000), NEVER +0.0 (0x0000000000000000)"
	{ irCondArr. irCondZero } do: [ :ir |
		self assert: (ir includesSubstring: '_vec_inner:').
		self assert: (ir includesSubstring: 'fadd reassoc contract double').
		innerSlice := ir copyFrom: (ir findString: '_vec_inner:') to: (ir findString: '_vec_olatch:').
		selectLines := innerSlice lines select: [ :l | l includesSubstring: ' = select i1 ' ].
		self assert: selectLines isNotEmpty description: 'Expected select i1 in conditional float reduction _vec_inner'.
		self
			assert: (selectLines anySatisfy: [ :l | l includesSubstring: 'double 0x8000000000000000' ])
			description: 'Conditional float reduction must use IEEE -0.0 (0x8000000000000000), got: ' , selectLines printString.
		self
			deny: (selectLines anySatisfy: [ :l |
				 (l includesSubstring: 'double 0x0000000000000000') or: [ l includesSubstring: 'double 0.0' ] ])
			description: 'Conditional float reduction must never use +0.0 identity: ' , selectLines printString ].

	"2. Conditional float reduction rejects SmallInteger accumulator in preheader (no uf_schk / uf_smi); unconditional keeps allowSmi: true"
	self deny: (irCondArr includesSubstring: 'uf_schk') description: 'Conditional float reduction preheader must reject SmallInteger accumulator (allowSmi: false)'.
	self deny: (irCondArr includesSubstring: 'uf_smi') description: 'Conditional float reduction preheader must not convert SmallInteger accumulator to Float'.
	self assert: (irUncond includesSubstring: 'uf_schk') description: 'Unconditional float reduction preheader keeps allowSmi: true'.

	"3. Pass-3 verifier + opt/llc across x86_64, aarch64, wasm64"
	batchIr := (LLVMAOTProfileCompiler new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64WithJIT;
		            yourself) compileMethods: { cmCondArr. cmCondZero }.
	errs := (LLVMIRVerifier verifyPass3AotIr: batchIr target: 'x86_64' canonicalPath: nil) first.
	self assert: errs isEmpty description: 'Pass 3 verifier failed for conditional float reduction: ' , errs printString.

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: irCondArr triples: triples label: 'cond_f64_sum_arr'.
	self verifyIRWithOptAndLlc: irCondZero triples: triples label: 'cond_f64_sum_zero'
]

{ #category : 'tests - fastMath' }
LLVMFastMathAndBranchlessTest >> testFastMathScalarSmallFloat64AndStandaloneOrc [
	"Scalar SmallFloat64 arithmetic emits `reassoc contract` for `+`, `-`, `*`, `/` under both <llvmAot>+<llvmFastMath> and standalone <llvmFastMath>, and zero fast-math tokens without <llvmFastMath>."

	| cls cmTypedFM cmSoloFM cmStrict irTypedFM irSoloFM irStrict triples |
	cls := self makeTempClassNamed: #LLVMFastMathScalarFixture.
	cls compile: 'fmaTyped: a mul: b add: c sub: d div: e
	<llvmAot>
	<llvmAotType: #a as: #SmallFloat64>
	<llvmAotType: #b as: #SmallFloat64>
	<llvmAotType: #c as: #SmallFloat64>
	<llvmAotType: #d as: #SmallFloat64>
	<llvmAotType: #e as: #SmallFloat64>
	<llvmFastMath>
	^ ((a * b) + c - d) / e'.
	cls compile: 'fmaSolo: a mul: b add: c
	<llvmFastMath>
	^ (a * b) + c'.
	cls compile: 'fmaStrict: a mul: b add: c sub: d div: e
	<llvmAot>
	<llvmAotType: #a as: #SmallFloat64>
	<llvmAotType: #b as: #SmallFloat64>
	<llvmAotType: #c as: #SmallFloat64>
	<llvmAotType: #d as: #SmallFloat64>
	<llvmAotType: #e as: #SmallFloat64>
	^ ((a * b) + c - d) / e'.

	cmTypedFM := cls >> #fmaTyped:mul:add:sub:div:.
	cmSoloFM := cls >> #fmaSolo:mul:add:.
	cmStrict := cls >> #fmaStrict:mul:add:sub:div:.

	irTypedFM := (self lowerMethod: cmTypedFM forTriple: 'x86_64-unknown-linux-gnu') irString.
	irSoloFM := (self lowerMethod: cmSoloFM forTriple: 'x86_64-unknown-linux-gnu') irString.
	irStrict := (self lowerMethod: cmStrict forTriple: 'x86_64-unknown-linux-gnu') irString.

	#( 'fmul reassoc contract double' 'fadd reassoc contract double' 'fsub reassoc contract double' 'fdiv reassoc contract double' ) do: [ :needle |
		self assert: (irTypedFM includesSubstring: needle) description: 'Missing ' , needle , ' in typed <llvmFastMath> IR' ].

	self assert: (irSoloFM includesSubstring: 'fmul reassoc contract double').
	self assert: (irSoloFM includesSubstring: 'fadd reassoc contract double').

	self assertNoFastMathTokensInIr: irStrict description: 'fmaStrict'.

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: irTypedFM triples: triples label: 'scalar_sf_typed_fm'.
	self verifyIRWithOptAndLlc: irSoloFM triples: triples label: 'scalar_sf_solo_fm'.
	self verifyIRWithOptAndLlc: irStrict triples: triples label: 'scalar_sf_strict'
]

{ #category : 'tests - fastMath' }
LLVMFastMathAndBranchlessTest >> testFastMathOfflineMethodSpecSpecializationIsolation [
	"Wave 2A L5: Method-level <llvmFastMath> exports both aot_fast_math: true and spec fastMath: true for Live ORC / Offline AOT parity, while an offline multi-spec JSON record omitting aot_fast_math isolates per-specialization fastMath: true strictly to that variant (not generic or non-fastMath variants)."

	| cls cmTyped cmUntyped expTyped specTyped irTyped expUntyped specUntyped irUntyped multiRec multiSpec irMulti genericSlice v1Slice v2Slice genBlocks |
	cls := self makeTempClassNamed: #LLVMFastMathSpecFixture.
	cls compile: 'f64SumTypedSpec: a
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := 0.0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	cls compile: 'f64PairUntypedSpec: a with: b
	<llvmAot>
	<llvmFastMath>
	^ (a * b) + a'.

	cmTyped := cls >> #f64SumTypedSpec:.
	cmUntyped := cls >> #f64PairUntypedSpec:with:.

	"1. Exported typed <llvmFastMath> method sets both method-level aot_fast_math and spec fastMath for ORC/offline parity"
	expTyped := LLVMAOTProfileExporter forMethods: { cmTyped } target: #all sourceTag: 'test'.
	specTyped := LLVMAOTMethodSpec fromProfileRecord: expTyped entries first.
	self assert: specTyped fastMath.
	self assert: (specTyped specializations first at: 'fastMath').

	irTyped := (LLVMAOTSliceLowering lowerMethod: specTyped layout: LLVMTargetLayout defaultOffline) irString.
	self assert: (irTyped includesSubstring: 'v1_pc_').
	self assert: (irTyped includesSubstring: '_vec_inner:').
	self assert: (irTyped includesSubstring: 'fadd reassoc contract double').
	genericSlice := self reachableIrFromEntryLabel: 'pc_0_entry' excludingLabels: Set new inIr: irTyped.
	self assert: (genericSlice includesSubstring: 'fadd reassoc contract double') description: 'Generic variant must match Live ORC when method carries <llvmFastMath>'.

	"2. Explicit offline multi-spec JSON omitting aot_fast_math isolates fastMath strictly to v1 (not generic or v2)"
	multiRec := expTyped entries first copy.
	multiRec removeKey: 'aot_fast_math' ifAbsent: [  ].
	multiRec at: 'specializations' put: {
		(Dictionary new
			 at: 'types' put: (Dictionary new at: '0' put: 'Float64Array'; yourself);
			 at: 'vectorize' put: true;
			 at: 'fastMath' put: true;
			 yourself).
		(Dictionary new
			 at: 'types' put: (Dictionary new at: '0' put: 'Float32Array'; yourself);
			 at: 'vectorize' put: true;
			 yourself) }.
	multiSpec := LLVMAOTMethodSpec fromProfileRecord: multiRec.
	self deny: multiSpec fastMath.
	self assert: (multiSpec specializations first at: 'fastMath').
	self deny: (multiSpec specializations second at: 'fastMath' ifAbsent: [ false ]).
	irMulti := (LLVMAOTSliceLowering lowerMethod: multiSpec layout: LLVMTargetLayout defaultOffline) irString.
	genBlocks := self reachableBlockNamesFromEntryLabel: 'pc_0_entry' inIr: irMulti.
	genericSlice := self reachableIrFromEntryLabel: 'pc_0_entry' excludingLabels: Set new inIr: irMulti.
	v1Slice := self reachableIrFromEntryLabel: 'v1_pc_0_entry' excludingLabels: genBlocks inIr: irMulti.
	v2Slice := self reachableIrFromEntryLabel: 'v2_pc_0_entry' excludingLabels: genBlocks inIr: irMulti.
	self assertNoFastMathTokensInIr: genericSlice description: 'generic variant of isolated multi-spec JSON'.
	self assert: (v1Slice includesSubstring: 'fadd reassoc contract double').
	self assertNoFastMathTokensInIr: v2Slice description: 'non-fastMath v2 variant of isolated multi-spec JSON'.

	expUntyped := LLVMAOTProfileExporter forMethods: { cmUntyped } target: #all sourceTag: 'test'.
	specUntyped := LLVMAOTMethodSpec fromProfileRecord: expUntyped entries first.
	self assert: specUntyped fastMath.
	irUntyped := (LLVMAOTSliceLowering lowerMethod: specUntyped layout: LLVMTargetLayout defaultOffline) irString.
	self assert: (irUntyped includesSubstring: 'fmul reassoc contract double').
	self assert: (irUntyped includesSubstring: 'fadd reassoc contract double').

	self
		verifyIRWithOptAndLlc: irTyped
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'spec_typed_fm'.
	self
		verifyIRWithOptAndLlc: irMulti
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'spec_multi_isolated_fm'.
	self
		verifyIRWithOptAndLlc: irUntyped
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'spec_untyped_fm'
]

{ #category : 'tests - branchless' }
LLVMFastMathAndBranchlessTest >> testBranchlessScalarSelectClampAndFloat [
	"<llvmBranchless> emits `, !unpredictable !N` on user conditional branches (SmallInteger, SmallFloat64, and identity comparisons) while keeping all VM guards on `!prof`; identical methods without <llvmBranchless> emit zero `!unpredictable`."

	| cls cmClampBL cmClampPlain cmFloatBL cmFloatPlain cmIdBL cmSoloBL irClampBL irClampPlain irFloatBL irFloatPlain irIdBL irSoloBL triples unpredCount |
	cls := self makeTempClassNamed: #LLVMBranchlessFixture.
	cls compile: 'clampBranchless: x min: lo max: hi
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotType: #lo as: #SmallInteger>
	<llvmAotType: #hi as: #SmallInteger>
	<llvmBranchless>
	| r |
	r := x < lo ifTrue: [ lo ] ifFalse: [ x ].
	^ r > hi ifTrue: [ hi ] ifFalse: [ r ]'.
	cls compile: 'clampPlain: x min: lo max: hi
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotType: #lo as: #SmallInteger>
	<llvmAotType: #hi as: #SmallInteger>
	| r |
	r := x < lo ifTrue: [ lo ] ifFalse: [ x ].
	^ r > hi ifTrue: [ hi ] ifFalse: [ r ]'.
	cls compile: 'floatMaxBranchless: a with: b
	<llvmAot>
	<llvmAotType: #a as: #SmallFloat64>
	<llvmAotType: #b as: #SmallFloat64>
	<llvmBranchless>
	^ a > b ifTrue: [ a ] ifFalse: [ b ]'.
	cls compile: 'floatMaxPlain: a with: b
	<llvmAot>
	<llvmAotType: #a as: #SmallFloat64>
	<llvmAotType: #b as: #SmallFloat64>
	^ a > b ifTrue: [ a ] ifFalse: [ b ]'.
	cls compile: 'identicalSelectBranchless: x with: y a: a b: b
	<llvmBranchless>
	^ x == y ifTrue: [ a ] ifFalse: [ b ]'.
	cls compile: 'soloMaxBranchless: a with: b
	<llvmBranchless>
	^ a > b ifTrue: [ a ] ifFalse: [ b ]'.

	cmClampBL := cls >> #clampBranchless:min:max:.
	cmClampPlain := cls >> #clampPlain:min:max:.
	cmFloatBL := cls >> #floatMaxBranchless:with:.
	cmFloatPlain := cls >> #floatMaxPlain:with:.
	cmIdBL := cls >> #identicalSelectBranchless:with:a:b:.
	cmSoloBL := cls >> #soloMaxBranchless:with:.

	irClampBL := (self lowerMethod: cmClampBL forTriple: 'x86_64-unknown-linux-gnu') irString.
	irClampPlain := (self lowerMethod: cmClampPlain forTriple: 'x86_64-unknown-linux-gnu') irString.
	irFloatBL := (self lowerMethod: cmFloatBL forTriple: 'x86_64-unknown-linux-gnu') irString.
	irFloatPlain := (self lowerMethod: cmFloatPlain forTriple: 'x86_64-unknown-linux-gnu') irString.
	irIdBL := (self lowerMethod: cmIdBL forTriple: 'x86_64-unknown-linux-gnu') irString.
	irSoloBL := (self lowerMethod: cmSoloBL forTriple: 'x86_64-unknown-linux-gnu') irString.

	"1. Branchless methods emit !unpredictable on user branches and keep !prof on all VM guards"
	unpredCount := self assertGuardsKeepProfAndNeverUnpredictableInIr: irClampBL.
	self assert: unpredCount >= 2 description: 'Expected >= 2 !unpredictable branches in clampBranchless'.
	self assert: (self assertGuardsKeepProfAndNeverUnpredictableInIr: irFloatBL) >= 1.
	self assert: (self assertGuardsKeepProfAndNeverUnpredictableInIr: irIdBL) >= 1.
	self assert: (self assertGuardsKeepProfAndNeverUnpredictableInIr: irSoloBL) >= 1.

	"2. Non-branchless twins emit ZERO !unpredictable metadata"
	self deny: (irClampPlain includesSubstring: '!unpredictable').
	self deny: (irFloatPlain includesSubstring: '!unpredictable').

	"3. Verify across x86_64, aarch64, and wasm64 via opt -passes=verify, opt -O3, and llc"
	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: irClampBL triples: triples label: 'branchless_clamp'.
	self verifyIRWithOptAndLlc: irFloatBL triples: triples label: 'branchless_float_max'.
	self verifyIRWithOptAndLlc: irIdBL triples: triples label: 'branchless_identical'.
	self verifyIRWithOptAndLlc: irSoloBL triples: triples label: 'branchless_solo_max'
]

{ #category : 'tests - branchless' }
LLVMFastMathAndBranchlessTest >> testBranchlessConditionalSumLoopPreservesLoopExitAndGuards [
	"In a loop with a data-dependent `ifTrue:` body branch under <llvmBranchless>, the inner user branch gets `!unpredictable`, while loop back-edge heartbeat, overflow guards, and bounds/tag guards keep `!prof` and NEVER get `!unpredictable`."

	| cls cmLoopBL cmLoopPlain irLoopBL irLoopPlain triples unpredCount |
	cls := self makeTempClassNamed: #LLVMBranchlessLoopFixture.
	cls compile: 'condSumBranchless: arr threshold: t
	<llvmAot>
	<llvmAotType: #arr as: #ByteArray>
	<llvmAotType: #t as: #SmallInteger>
	<llvmBranchless>
	| sum i n x |
	sum := 0.
	i := 1.
	n := arr size.
	[ i <= n ] whileTrue: [
		x := arr at: i.
		x > t ifTrue: [ sum := sum + x ].
		i := i + 1 ].
	^ sum'.
	cls compile: 'condSumPlain: arr threshold: t
	<llvmAot>
	<llvmAotType: #arr as: #ByteArray>
	<llvmAotType: #t as: #SmallInteger>
	| sum i n x |
	sum := 0.
	i := 1.
	n := arr size.
	[ i <= n ] whileTrue: [
		x := arr at: i.
		x > t ifTrue: [ sum := sum + x ].
		i := i + 1 ].
	^ sum'.

	cmLoopBL := cls >> #condSumBranchless:threshold:.
	cmLoopPlain := cls >> #condSumPlain:threshold:.

	irLoopBL := (self lowerMethod: cmLoopBL forTriple: 'x86_64-unknown-linux-gnu') irString.
	irLoopPlain := (self lowerMethod: cmLoopPlain forTriple: 'x86_64-unknown-linux-gnu') irString.

	unpredCount := self assertGuardsKeepProfAndNeverUnpredictableInIr: irLoopBL.
	self assert: unpredCount >= 1 description: 'Expected inner x > t user branch to carry !unpredictable'.
	self deny: (irLoopPlain includesSubstring: '!unpredictable').
	self assertNoFastMathTokensInIr: irLoopBL description: 'condSumBranchless'.

	"Wave 2A M1: verify NO loop-exit branch and NO back-edge/OSR-header branch carries !unpredictable"
	[
		| dec exitPcs osrPcs forbiddenLabels |
		dec := LLVMSistaDecoder decodeMethod: cmLoopBL.
		osrPcs := dec osrPCs asSet.
		exitPcs := Set new.
		dec reachableInstructions do: [ :ins |
			| op |
			op := ins opcode.
			(((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) and: [ ins isBackwardJump not ]) ifTrue: [
				(dec reachableInstructions anySatisfy: [ :bIns |
					 bIns isBackwardJump
						 and: [ bIns jumpTarget <= ins pc
						 and: [ bIns pc >= ins nextPc
						 and: [ ins jumpTarget > bIns pc ] ] ] ]) ifTrue: [
					exitPcs add: ins jumpTarget ] ] ].
		self assert: exitPcs isNotEmpty description: 'Expected at least one loop-exit target PC in condSumBranchless:'.
		forbiddenLabels := OrderedCollection with: 'cj_back'.
		exitPcs do: [ :epc |
			forbiddenLabels
				add: 'pc_' , epc asString , '_entry';
				add: 'v1_pc_' , epc asString , '_entry' ].
		osrPcs do: [ :opc |
			forbiddenLabels
				add: 'pc_' , opc asString , '_entry';
				add: 'v1_pc_' , opc asString , '_entry' ].
		irLoopBL linesDo: [ :rawLine |
			| line |
			line := rawLine trimBoth.
			((line beginsWith: 'br i1 ') and: [ line includesSubstring: ', !unpredictable !' ]) ifTrue: [
				forbiddenLabels do: [ :lbl |
					self
						deny: (line includesSubstring: 'label %' , lbl)
						description: 'Loop-exit or back-edge branch must NEVER carry !unpredictable: ' , line ] ] ] ] value.

	"Also verify non-fused boolean-temp loop-exit branch NEVER carries !unpredictable"
	[
		| cmNonFused irNonFused |
		cls compile: 'nonFusedLoopExitBranchless: n
	<llvmBranchless>
	| i s keepGoing |
	i := 1.
	s := 0.
	keepGoing := i <= n.
	[ keepGoing ] whileTrue: [
		s := s + i.
		i := i + 1.
		keepGoing := i <= n ].
	^ s'.
		cmNonFused := cls >> #nonFusedLoopExitBranchless:.
		irNonFused := (self lowerMethod: cmNonFused forTriple: 'x86_64-unknown-linux-gnu') irString.
		self
			deny: (irNonFused includesSubstring: '!unpredictable')
			description: 'Loop with only a loop-exit conditional jump must emit ZERO !unpredictable branches' ] value.

	"Verify offline LLVMAOTMethodSpec round-trip for <llvmBranchless> preserves isolation"
	[
		| exp spec irSpec genBlocks genericSlice specSlice |
		exp := LLVMAOTProfileExporter forMethods: { cmLoopBL } target: #all sourceTag: 'test'.
		spec := LLVMAOTMethodSpec fromProfileRecord: exp entries first.
		self deny: spec branchless.
		self assert: (spec specializations first at: 'branchless').
		irSpec := (LLVMAOTSliceLowering lowerMethod: spec layout: LLVMTargetLayout defaultOffline) irString.
		genBlocks := self reachableBlockNamesFromEntryLabel: 'pc_0_entry' inIr: irSpec.
		genericSlice := self reachableIrFromEntryLabel: 'pc_0_entry' excludingLabels: Set new inIr: irSpec.
		specSlice := self reachableIrFromEntryLabel: 'v1_pc_0_entry' excludingLabels: genBlocks inIr: irSpec.
		self deny: (genericSlice includesSubstring: '!unpredictable').
		self assert: (specSlice includesSubstring: ', !unpredictable !') ] value.

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: irLoopBL triples: triples label: 'branchless_cond_sum'.
	self
		verifyIRWithOptAndLlc: (self lowerMethod: cmLoopBL forTriple: 'wasm64-unknown-emscripten') irString
		triples: #( 'wasm64-unknown-emscripten' )
		label: 'branchless_cond_sum_wasm'
]

{ #category : 'tests - branchless' }
LLVMFastMathAndBranchlessTest >> testBranchlessFastLoopDictionarySparseSlotCheck [
	"In LLVMAOTFastLoopEmitter, Dictionary>>#associationsDo: marks only the sparse-slot `el == nil` branch `!unpredictable` when `aot_branchless` is true, keeps all fast-loop guards on `!prof`, and emits zero `!unpredictable` when `aot_branchless` is false."

	| makeSpec specBL specPlain irBL irPlain unpredCount |
	makeSpec := [ :branchlessBool |
	            | bc hd entry |
	            bc := LLVMAOTFastLoopEmitter dictionaryAssociationsDoMethodBytecodes.
	            hd := ((((1 bitShift: 63) bitOr: (1 bitShift: 27)) bitOr: (1 bitShift: 21)) bitOr: (4 bitShift: 3)) bitOr: 1.
	            entry := Dictionary new
		                     at: 'id' put: (branchlessBool ifTrue: [ 'ado_bl' ] ifFalse: [ 'ado_plain' ]);
		                     at: 'name' put: 'Dictionary>>#associationsDo:';
		                     at: 'header_oop' put: (LLVMAOTRuntimeABI hex64: hd);
		                     at: 'num_args' put: 1;
		                     at: 'num_temps' put: 1;
		                     at: 'num_literals' put: 4;
		                     at: 'bc_start' put: (hd bitAnd: 16r3FFF8) + 16;
		                     at: 'bc_len' put: bc size;
		                     at: 'fnv1a_64' put: (LLVMAOTRuntimeABI hex64: (LLVMAOTRuntimeABI fnv1a64ForHeaderOop: hd bytecodes: bc));
		                     at: 'bytecodes' put: bc asArray;
		                     yourself.
	            branchlessBool ifTrue: [ entry at: 'aot_branchless' put: true ].
	            LLVMAOTMethodSpec fromProfileRecord: entry ].

	specBL := makeSpec value: true.
	specPlain := makeSpec value: false.
	irBL := (LLVMAOTSliceLowering lowerMethod: specBL layout: LLVMTargetLayout defaultOffline) irString.
	irPlain := (LLVMAOTSliceLowering lowerMethod: specPlain layout: LLVMTargetLayout defaultOffline) irString.

	self assert: (irBL includesSubstring: 'fl_ado_ld:').
	unpredCount := self assertGuardsKeepProfAndNeverUnpredictableInIr: irBL.
	self assert: unpredCount >= 1 description: 'Expected sparse-slot nil check in fl_ado_ld to carry !unpredictable'.
	self deny: (irPlain includesSubstring: '!unpredictable').
	self
		verifyIRWithOptAndLlc: irBL
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'branchless_fastloop_ado'
]

{ #category : 'tests - twins' }
LLVMFastMathAndBranchlessTest >> testFastMathCodeIsNotUsedByPlainTwin [
	"The AOT key has no pragmas. Code with relaxed arithmetic is keyed on the literals too, with selector and class."

	| fast plain engine wasEnabled data artifact |
	fast := self makeTempClassNamed: #LLVMFastMathTwinFast.
	plain := self makeTempClassNamed: #LLVMFastMathTwinPlain.
	fast compile: 'sum: arr
	<llvmAot>
	<llvmFastMath>
	<llvmAotVectorize>
	<llvmAotType: #arr as: #Float64Array>
	| s |
	s := 0.0.
	1 to: arr size do: [ :i | s := s + (arr at: i) ].
	^ s'.
	plain compile: 'sum: arr
	| s |
	s := 0.0.
	1 to: arr size do: [ :i | s := s + (arr at: i) ].
	^ s'.
	{ fast. plain } do: [ :each | each compile: 'run: arr
	| r |
	1 to: 50 do: [ :i | r := self sum: arr ].
	^ r' ].
	self assert: (fast >> #sum:) bytecodes equals: (plain >> #sum:) bytecodes.
	artifact := LLVMAOTSliceLowering lowerMethod: fast >> #sum: layout: LLVMTargetLayout defaultOffline.
	self assert: artifact usedLiteralKeying.
	self assert: artifact expectedLiteralHash notNil.
	self deny: (LLVMAOTSliceLowering lowerMethod: plain >> #sum: layout: LLVMTargetLayout defaultOffline) usedLiteralKeying.

	engine := LLVMOrcEngine default.
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	data := Float64Array new: 64.
	1 to: 64 do: [ :i | data at: i put: (#( 1.0 1.0e16 -1.0e16 1.0 ) at: i - 1 \\ 4 + 1) ].
	wasEnabled := engine isEnabled.
	engine enable.
	[
	| installed |
	installed := engine compileAndInstall: fast >> #sum:.
	fast new run: data.
	self assert: installed hits >= 1.
	self assert: (plain new run: data) equals: 31.0 ] ensure: [
		engine retireAll.
		wasEnabled ifFalse: [ engine disable ] ]
]

"
I collect the runnable Phase 1 (`LLVM-Spec` X-Ray Tool) and Phase 2 (Wave 2A hardware intrinsics / `<llvmFastMath>` / `<llvmBranchless>` / Spur64 metadata + Wave 2B `'spur64'` ORC pipeline / `preserve_mostcc` / widenable speculative guards) benchmark kernels and presenter launchers shown in `docs/gallery.md`.

Try in a Playground:
	LLVMXRayExamples inspectGcdXRay.
	LLVMXRayExamples inspectWave2AIntrinsicsAndFastMath.
	LLVMXRayExamples inspectWave2BPreserveMostAndGuards.
	LLVMXRayExamples openWorkbenchOnDotProductAB.
"
Class {
	#name : 'LLVMXRayExamples',
	#superclass : 'Object',
	#classVars : [
		'DefaultInstance',
		'SampleFloat64ArrayA',
		'SampleFloat64ArrayB'
	],
	#category : 'LLVM-Spec-Examples',
	#package : 'LLVM-Spec',
	#tag : 'Examples'
}

{ #category : 'benchmarks' }
LLVMXRayExamples class >> defaultInstance [

	^ DefaultInstance ifNil: [ DefaultInstance := self new ]
]

{ #category : 'examples' }
LLVMXRayExamples class >> inspectGcdXRay [
	"Phase 1: Warm up SmallInteger>>#gcd: so Pass 2 records its Stage 1B monoPure PIC on #abs, promote via live ORC when available, and open an Inspector."

	<script>
	| method engine |
	method := SmallInteger >> #gcd:.
	3000 timesRepeat: [ 1071 gcd: 462 ].
	engine := LLVMOrcEngine default.
	LLVMOrcEngine isAvailable ifTrue: [
		engine enable.
		[ engine compileAndInstall: method optLevel: 3 ] on: Error do: [ :ignore | ].
		1000 timesRepeat: [ 1071 gcd: 462 ] ].
	^ method inspect
]

{ #category : 'examples' }
LLVMXRayExamples class >> inspectWave2AIntrinsicsAndFastMath [
	"Phase 2 Wave 2A: Warm up #clampBranchless:to: (<llvmBranchless> + @llvm.smin/@llvm.smax/@llvm.ctlz) and #fmaFast:b:c: (<llvmFastMath> reassoc contract), then inspect both CompiledMethods."

	<script>
	| inst mClamp mFma |
	inst := self defaultInstance.
	mClamp := self >> #clampBranchless:to:.
	mFma := self >> #fmaFast:b:c:.
	2000 timesRepeat: [ inst clampBranchless: 42 to: 1023 ].
	2000 timesRepeat: [ inst clampBranchless: 1023 to: 42 ].
	2000 timesRepeat: [ inst fmaFast: 1.5 b: 2.5 c: 3.5 ].
	mClamp inspect.
	^ mFma inspect
]

{ #category : 'examples' }
LLVMXRayExamples class >> inspectWave2BPreserveMostAndGuards [
	"Phase 2 Wave 2B: Warm up #speculativeBitLoop: so Stage 1B PIC records SmallInteger>>#highBit as monoPure, yielding @llvm.experimental.widenable.condition(), @llvm.ctlz.i64, and preserve_mostcc cold helpers."

	<script>
	| inst method engine |
	inst := self defaultInstance.
	method := self >> #speculativeBitLoop:.
	2000 timesRepeat: [ inst speculativeBitLoop: 64 ].
	engine := LLVMOrcEngine default.
	LLVMOrcEngine isAvailable ifTrue: [
		engine enable.
		[ engine compileAndInstall: method optLevel: 3 ] on: Error do: [ :ignore | ].
		1000 timesRepeat: [ inst speculativeBitLoop: 64 ] ].
	^ method inspect
]

{ #category : 'examples' }
LLVMXRayExamples class >> openWorkbenchOnDotProductAB [
	"Phase 2 Wave 2A+2B: Open LLVMWorkbenchPresenter pre-configured to A/B benchmark the 2,048-element <llvmFastMath> <llvmAotVectorize> Float64Array dot product under Pass 2 JIT vs Live 'spur64' ORC -O3."

	<script>
	| wb nb benchPage |
	self sampleFloat64ArrayA.
	self sampleFloat64ArrayB.
	wb := LLVMWorkbenchPresenter new.
	wb open.
	nb := wb instVarNamed: #notebook.
	benchPage := nb pages detect: [ :p | p title includesSubstring: 'Benchmark' ] ifNone: [ nil ].
	benchPage ifNotNil: [ nb selectPage: benchPage ].
	(wb instVarNamed: #benchMethodInput) text: 'LLVMXRayExamples>>#f64DotFast:with:'.
	(wb instVarNamed: #benchIterationsInput) text: '3000'.
	(wb instVarNamed: #benchCodeText) text: self phase2DotProductBenchmarkExpression.
	^ wb
]

{ #category : 'benchmarks' }
LLVMXRayExamples class >> phase2DotProductBenchmarkExpression [

	^ 'LLVMXRayExamples defaultInstance f64DotFast: LLVMXRayExamples sampleFloat64ArrayA with: LLVMXRayExamples sampleFloat64ArrayB'
]

{ #category : 'benchmarks' }
LLVMXRayExamples class >> resetSampleArrays [

	DefaultInstance := nil.
	SampleFloat64ArrayA := nil.
	SampleFloat64ArrayB := nil
]

{ #category : 'benchmarks' }
LLVMXRayExamples class >> sampleFloat64ArrayA [

	^ SampleFloat64ArrayA ifNil: [
		  | arr |
		  arr := Float64Array new: 2048.
		  1 to: 2048 do: [ :i | arr at: i put: i asFloat * 0.001 ].
		  SampleFloat64ArrayA := arr ]
]

{ #category : 'benchmarks' }
LLVMXRayExamples class >> sampleFloat64ArrayB [

	^ SampleFloat64ArrayB ifNil: [
		  | arr |
		  arr := Float64Array new: 2048.
		  1 to: 2048 do: [ :i | arr at: i put: (2049 - i) asFloat * 0.0005 ].
		  SampleFloat64ArrayB := arr ]
]

{ #category : 'examples' }
LLVMXRayExamples class >> warmUpAndPromoteAll [
	"Warm up all Phase 1 & Phase 2 showcase methods on Pass 2 JIT and promote them via live ORC when LLVMOrcPlugin is loaded."

	<script>
	| inst a b engine |
	inst := self defaultInstance.
	a := self sampleFloat64ArrayA.
	b := self sampleFloat64ArrayB.
	2000 timesRepeat: [ inst clampBranchless: 42 to: 1023 ].
	2000 timesRepeat: [ inst clampBranchless: 1023 to: 42 ].
	2000 timesRepeat: [ inst fmaFast: 1.5 b: 2.5 c: 3.5 ].
	2000 timesRepeat: [ inst speculativeBitLoop: 64 ].
	1000 timesRepeat: [ inst sumTo: 200 ].
	1000 timesRepeat: [ inst fib: 30 ].
	1000 timesRepeat: [ 1071 gcd: 462 ].
	50 timesRepeat: [ inst f64DotFast: a with: b ].

	engine := LLVMOrcEngine default.
	LLVMOrcEngine isAvailable ifTrue: [
		engine enable.
		{
			(self >> #clampBranchless:to:).
			(self >> #fmaFast:b:c:).
			(self >> #sumTo:).
			(self >> #fib:).
			(SmallInteger >> #gcd:).
			(self >> #f64DotFast:with:).
			(self >> #speculativeBitLoop:) } do: [ :cm |
			[ engine compileAndInstall: cm optLevel: 3 ] on: Error do: [ :ignore | ] ] ].
	^ inst
]

{ #category : 'kernels - wave 2a' }
LLVMXRayExamples >> clampBranchless: a to: b [
	<llvmAot>
	<llvmBranchless>
	| x |
	x := a < b
		     ifTrue: [ a min: b ]
		     ifFalse: [ a max: b ].
	^ x highBit
]

{ #category : 'kernels - wave 2a' }
LLVMXRayExamples >> f64DotFast: a with: b [
	<llvmAot>
	<llvmAotType: #a as: #Float64Array>
	<llvmAotType: #b as: #Float64Array>
	<llvmAotVectorize>
	<llvmFastMath>
	| s |
	s := 0.0.
	1 to: a size do: [ :i | s := s + ((a at: i) * (b at: i)) ].
	^ s
]

{ #category : 'kernels - phase 1' }
LLVMXRayExamples >> fib: n [
	<llvmAot>
	| a b i t |
	a := 0.
	b := 1.
	i := 0.
	[ i < n ] whileTrue: [
		t := a + b.
		a := b.
		b := t.
		i := i + 1 ].
	^ a
]

{ #category : 'kernels - wave 2a' }
LLVMXRayExamples >> fmaFast: a b: b c: c [
	<llvmAot>
	<llvmFastMath>
	^ a * b + c
]

{ #category : 'kernels - wave 2b' }
LLVMXRayExamples >> speculativeBitLoop: n [
	<llvmAot>
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + i highBit.
		i := i + 1 ].
	^ acc
]

{ #category : 'kernels - phase 1' }
LLVMXRayExamples >> sumTo: n [
	<llvmAot>
	<llvmAotVectorize>
	<llvmAotType: #n as: #SmallInteger>
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s
]

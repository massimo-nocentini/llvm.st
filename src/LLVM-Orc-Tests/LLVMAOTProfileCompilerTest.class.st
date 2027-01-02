"
I verify `LLVMTargetLayout` cross-architecture presets (`x86_64`, `aarch64` Linux/Darwin, `wasm64`) and `LLVMAOTProfileCompiler` offline batch Pass 3 AOT module generation (empty inputs, exact Bloom filter calculation, signed 64-bit table literals, helper/declaration/metadata deduplication across >10 mixed methods, `withJIT:` vs `NoJIT` Entry-0 stubs, target filtering, and `LLVMAOTProfileExporter` integration).

I have zero VM plugin dependencies and run on stock Pharo 12-15 and WebAssembly VMs.
"
Class {
	#name : 'LLVMAOTProfileCompilerTest',
	#superclass : 'TestCase',
	#instVars : [
		'temporaryClasses'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMAOTProfileCompilerTest >> buildMixedBatchFixtureClass [

	| cls |
	cls := self newTempClassNamed: #LLVMAOTBatchFixture slots: #( 'xVal' 'yVal' ).
	cls compile: 'sumTo: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s'.
	cls compile: 'unrolledSum: n
	<llvmAot>
	<llvmAotUnroll: 4>
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (i * 2).
		i := i + 1 ].
	^ s'.
	cls compile: 'vecScaleF32: arr factor: k
	<llvmAot>
	<llvmAotType: #arr as: #Float32Array>
	<llvmAotType: #k as: #SmallFloat64>
	<llvmAotVectorize>
	| i n |
	i := 1.
	n := arr size.
	[ i <= n ] whileTrue: [
		arr at: i put: (arr at: i) * k.
		i := i + 1 ].
	^ arr'.
	cls compile: 'vecSumBytes: ba
	<llvmAot>
	<llvmAotType: #ba as: #ByteArray>
	<llvmAotVectorize>
	| s i n |
	s := 0.
	i := 1.
	n := ba size.
	[ i <= n ] whileTrue: [
		s := s + (ba at: i).
		i := i + 1 ].
	^ s'.
	cls compile: 'knownSends: ba idx: i a: a b: b
	^ (ba byteAt: i) + (a min: b) + (a bitXor: b)'.
	cls compile: 'floatKernel: x
	^ x sqrt + 1.5'.
	cls compile: 'pointAndIvar: a b: b
	xVal := a @ b.
	^ xVal x + xVal y'.
	cls compile: 'closureAndCtx: a
	| c |
	c := a + 1.
	^ [ :z | z + c ] value: 10'.
	cls compile: 'ctxMethod
	^ thisContext'.
	cls compile: 'sendHelper: a
	^ (self helperOne: a) + 1'.
	cls compile: 'helperOne: a
	^ a * 2'.
	cls compile: 'superHash
	^ super hash'.
	cls compile: 'nativeOnlyKernel: x
	<llvmAot: #native>
	^ x + 42'.
	cls compile: 'wasmOnlyKernel: x
	<llvmAot: #wasm>
	^ (x * 3) + 84'.
	^ cls
]

{ #category : 'helpers' }
LLVMAOTProfileCompilerTest >> countOccurrencesOf: aSubstring in: aString [

	| count idx |
	count := 0.
	idx := 1.
	[
		idx := aString findString: aSubstring startingAt: idx.
		idx > 0 ] whileTrue: [
		count := count + 1.
		idx := idx + aSubstring size ].
	^ count
]

{ #category : 'helpers' }
LLVMAOTProfileCompilerTest >> extractDefinedMetadataIdsFrom: anIRString [

	| lines ids |
	lines := anIRString lines.
	ids := OrderedCollection new.
	lines do: [ :ln |
		(ln beginsWith: '!') ifTrue: [
			| eqIdx lhs num |
			eqIdx := ln indexOf: $=.
			eqIdx > 2 ifTrue: [
				lhs := (ln copyFrom: 2 to: eqIdx - 1) trimBoth.
				(lhs allSatisfy: [ :ch | ch codePoint between: 48 and: 57 ]) ifTrue: [
					num := lhs asInteger.
					ids add: num ] ] ] ].
	^ ids
]

{ #category : 'helpers' }
LLVMAOTProfileCompilerTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMAOTProfileCompilerTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMAOTProfileCompilerTest >> tearDown [

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryClasses := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMAOTProfileCompilerTest >> testBatchMixedMethodsWithJITAndNoJITAcrossArchitectures [

	| cls methods configs ir1 ir2 |
	cls := self buildMixedBatchFixtureClass.
	methods := {
		           (cls >> #sumTo:).
		           (cls >> #unrolledSum:).
		           (cls >> #vecScaleF32:factor:).
		           (cls >> #vecSumBytes:).
		           (cls >> #knownSends:idx:a:b:).
		           (cls >> #floatKernel:).
		           (cls >> #pointAndIvar:b:).
		           (cls >> #closureAndCtx:).
		           (cls >> #ctxMethod).
		           (cls >> #sendHelper:).
		           (cls >> #helperOne:).
		           (cls >> #superHash) }.
	self assert: methods size equals: 12.

	configs := {
		           { (LLVMTargetLayout forArch: #x86_64 os: #linux withJIT: true address32: false). true. 'ghccc'. false }.
		           { (LLVMTargetLayout forArch: #x86_64 os: #linux withJIT: false address32: false). false. 'ghccc'. false }.
		           { (LLVMTargetLayout forArch: #aarch64 os: #linux withJIT: true address32: false). true. 'preserve_nonecc'. false }.
		           { (LLVMTargetLayout forArch: #aarch64 os: #darwin withJIT: false address32: false). false. 'preserve_nonecc'. false }.
		           { (LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: false address32: false). false. 'ccc'. true } }.

	configs do: [ :cfg |
		| layout expectJit expectedCC expectWasm compiler ir mdIds fnCount declLines |
		layout := cfg first.
		expectJit := cfg second.
		expectedCC := cfg third.
		expectWasm := cfg fourth.

		compiler := LLVMAOTProfileCompiler new.
		ir := compiler compileMethods: methods targetLayout: layout.
		self assert: compiler compiledEntries size equals: 12.
		self assert: compiler skipped isEmpty.

		self assert: (ir includesSubstring: 'source_filename = "llvmir_pass3_aot.ll"').
		self assert: (ir includesSubstring: 'target triple = "' , layout targetTriple , '"').
		self assert: (ir includesSubstring: 'target datalayout = "' , layout targetDataLayout , '"').
		self assert: (ir includesSubstring: '@llvmir_aot_table = dso_local constant [12 x %struct.LLVMIRAotEntry]').
		self assert: (ir includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 12, align 4').
		self deny: (ir includesSubstring: '!llvmir.aot.entries').

		"Shared internal probe helper and globals/declarations must appear at most once."
		self assert: (self countOccurrencesOf: 'define internal i64 @orc_send_probe(' in: ir) equals: 1.
		self assert: (self countOccurrencesOf: '@llvmir_aot_ksel = external global' in: ir) equals: 1.
		self assert: (self countOccurrencesOf: 'declare { i64, i1 } @llvm.sadd.with.overflow.i64(' in: ir) equals: 1.
		self assert: (self countOccurrencesOf: 'declare double @llvm.sqrt.f64(' in: ir) equals: 1.
		declLines := ir lines select: [ :ln | ln beginsWith: 'declare ' ].
		self assert: declLines asSet size equals: declLines size.

		fnCount := self countOccurrencesOf: 'define i64 @llvmir_aot_fn_' in: ir.
		self assert: fnCount equals: 12.

		expectWasm
			ifTrue: [
				self assert:
					(self countOccurrencesOf: '@ioHeartbeatPollCountdown = external global i32, align 4' in: ir)
					equals: 1.
				self assert: (ir includesSubstring: 'load i32, ptr @ioHeartbeatPollCountdown, align 4').
				self assert: (ir includesSubstring: 'store i32 ').
				self assert: (ir includesSubstring: ', ptr @ioHeartbeatPollCountdown, align 4').
				self assert: (ir includesSubstring: 'icmp slt i32 ').
				self deny: (ir includesSubstring: 'load volatile ptr, ptr') ]
			ifFalse: [
				self deny: (ir includesSubstring: '@ioHeartbeatPollCountdown').
				self assert: (ir includesSubstring: 'load volatile ptr, ptr') ].

		expectJit
			ifTrue: [
				self assert: (ir includesSubstring: 'declare ' , expectedCC , ' i64 @llvmir_aot_exec_e0(').
				self assert: (ir includesSubstring: '@llvmir_aot_chunks = external global [256 x ptr], align 8').
				self assert: (self countOccurrencesOf: 'define internal ' , expectedCC , ' i64 @llvmir_aot_e0_' in: ir) equals: 12.
				self assert: (self countOccurrencesOf: 'musttail call ' , expectedCC , ' i64 @llvmir_aot_exec_e0(' in: ir) equals: 12 ]
			ifFalse: [
				self deny: (ir includesSubstring: '@llvmir_aot_exec_e0').
				self deny: (ir includesSubstring: '@llvmir_aot_e0_').
				self deny: (ir includesSubstring: '@llvmir_aot_chunks').
				self assert: (self countOccurrencesOf: ', ptr null }' in: ir) equals: 12 ].

		"Metadata nodes must be numbered 0..K-1 with zero duplicates or gaps."
		mdIds := self extractDefinedMetadataIdsFrom: ir.
		self assert: mdIds isNotEmpty.
		self assert: mdIds asArray equals: (0 to: mdIds size - 1) asArray ].

	"Deterministic output across repeated runs"
	ir1 := LLVMAOTProfileCompiler compileMethods: methods targetLayout: LLVMTargetLayout defaultNativeAArch64LinuxWithJIT.
	ir2 := LLVMAOTProfileCompiler compileMethods: methods targetLayout: LLVMTargetLayout defaultNativeAArch64LinuxWithJIT.
	self assert: ir1 equals: ir2
]

{ #category : 'tests' }
LLVMAOTProfileCompilerTest >> testCrossArchTargetLayoutPresets [

	| x64Jit x64NoJit a64LinJit a64LinNoJit a64DarJit a64DarNoJit wasm32 wasm64 |
	"Existing x86_64 presets and hashes remain untouched"
	x64Jit := LLVMTargetLayout defaultNativeX86_64WithJIT.
	x64NoJit := LLVMTargetLayout defaultNativeX86_64NoJIT.
	self assert: x64Jit hotStateSize equals: 520.
	self assert: x64NoJit hotStateSize equals: 400.
	self assert: x64Jit computedLayoutHash equals: 5303477605429629362.
	self assert: x64NoJit computedLayoutHash equals: 13451777481058789818.
	self deny: x64Jit address32.
	self deny: x64Jit isWasm.
	self assert: x64Jit callingConventionName equals: 'ghccc'.
	self assert: LLVMTargetLayout defaultOffline hotStateSize equals: 520.

	"AArch64 Linux presets"
	a64LinJit := LLVMTargetLayout defaultNativeAArch64LinuxWithJIT.
	a64LinNoJit := LLVMTargetLayout defaultNativeAArch64LinuxNoJIT.
	self assert: a64LinJit targetTriple equals: 'aarch64-unknown-linux-gnu'.
	self
		assert: a64LinJit targetDataLayout
		equals: 'e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32'.
	self assert: a64LinJit callingConventionName equals: 'preserve_nonecc'.
	self assert: a64LinJit hasJit.
	self assert: a64LinJit hotStateSize equals: 520.
	self assert: a64LinJit computedLayoutHash equals: x64Jit computedLayoutHash.
	self deny: a64LinJit isWasm.
	self deny: a64LinJit address32.
	self deny: a64LinNoJit hasJit.
	self assert: a64LinNoJit hotStateSize equals: 400.
	self assert: a64LinNoJit callingConventionName equals: 'preserve_nonecc'.

	"AArch64 Darwin presets"
	a64DarJit := LLVMTargetLayout defaultNativeAArch64DarwinWithJIT.
	a64DarNoJit := LLVMTargetLayout defaultNativeAArch64DarwinNoJIT.
	self assert: a64DarJit targetTriple equals: 'arm64-apple-macos11.0'.
	self
		assert: a64DarJit targetDataLayout
		equals: 'e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32'.
	self assert: a64DarJit callingConventionName equals: 'preserve_nonecc'.
	self assert: a64DarJit hasJit.
	self deny: a64DarNoJit hasJit.
	self assert: a64DarNoJit hotStateSize equals: 400.

	"Wasm64 Emscripten presets"
	wasm64 := LLVMTargetLayout defaultWasm64EmscriptenAddress32: false.
	wasm32 := LLVMTargetLayout defaultWasm64EmscriptenAddress32: true.
	self assert: wasm64 targetTriple equals: 'wasm64-unknown-emscripten'.
	self
		assert: wasm64 targetDataLayout
		equals: 'e-m:e-p:64:64-p10:8:8-p20:8:8-i64:64-i128:128-f128:64-n32:64-S128-ni:1:10:20'.
	self assert: wasm64 callingConventionName equals: 'ccc'.
	self assert: wasm64 isWasm.
	self deny: wasm64 hasJit.
	self assert: wasm64 hasAot.
	self deny: wasm64 address32.
	self assert: wasm32 address32.
	self deny: wasm32 hasJit.

	"Parameterized selector"
	self
		assert: (LLVMTargetLayout forArch: #x86_64 os: #linux withJIT: true address32: false) targetTriple
		equals: 'x86_64-unknown-linux-gnu'.
	self
		assert: (LLVMTargetLayout forArch: #x86_64 os: #darwin withJIT: false address32: false) targetTriple
		equals: 'x86_64-apple-macos11.0'.
	self
		assert: (LLVMTargetLayout forArch: #aarch64 os: #linux withJIT: true address32: false) callingConventionName
		equals: 'preserve_nonecc'.
	self
		assert: (LLVMTargetLayout forArch: #aarch64 os: #darwin withJIT: false address32: false) targetTriple
		equals: 'arm64-apple-macos11.0'.
	self
		assert: (LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: true address32: true) hasJit
		equals: false.
	self
		assert: (LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: true address32: true) address32
		equals: true.
	self
		should: [ LLVMTargetLayout forArch: #x86_64 os: #emscripten withJIT: true address32: false ]
		raise: Error.
	self
		should: [ LLVMTargetLayout forArch: #riscv64 os: #linux withJIT: false address32: false ]
		raise: Error
]

{ #category : 'tests' }
LLVMAOTProfileCompilerTest >> testEmptyMethodListAndEmptyProfile [

	| irNativeJit irA64NoJit irWasm irProf |
	irNativeJit := LLVMAOTProfileCompiler
		               compileMethods: #(  )
		               targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self assert: (irNativeJit includesSubstring: 'source_filename = "llvmir_pass3_aot.ll"').
	self assert: (irNativeJit includesSubstring: '%struct.LLVMIRAotEntry = type { i64, i64, i32, i32, ptr, ptr, ptr }').
	self assert: (irNativeJit includesSubstring: 'declare ghccc i64 @llvmir_aot_exec_e0(').
	self assert: (irNativeJit includesSubstring: '@llvmir_aot_chunks = external global [256 x ptr], align 8').
	self assert: (irNativeJit includesSubstring: '@llvmir_aot_ksel = external global [16 x i64], align 8').
	self assert: (irNativeJit includesSubstring: '@llvmir_aot_table = dso_local constant [0 x %struct.LLVMIRAotEntry] zeroinitializer, align 8').
	self assert: (irNativeJit includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 0, align 4').
	self assert: (irNativeJit includesSubstring: '@llvmir_aot_max_bclen = dso_local constant i32 0, align 4').
	self deny: (irNativeJit includesSubstring: '@ioHeartbeatPollCountdown').

	irA64NoJit := LLVMAOTProfileCompiler
		              compileMethods: #(  )
		              targetLayout: LLVMTargetLayout defaultNativeAArch64DarwinNoJIT.
	self assert: (irA64NoJit includesSubstring: 'target triple = "arm64-apple-macos11.0"').
	self deny: (irA64NoJit includesSubstring: '@llvmir_aot_exec_e0').
	self deny: (irA64NoJit includesSubstring: '@llvmir_aot_chunks').

	irWasm := LLVMAOTProfileCompiler
		          compileMethods: #(  )
		          targetLayout: (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false).
	self assert: (irWasm includesSubstring: 'target triple = "wasm64-unknown-emscripten"').
	self assert: (irWasm includesSubstring: '@ioHeartbeatPollCountdown = external global i32, align 4').
	self deny: (irWasm includesSubstring: '@llvmir_aot_exec_e0').
	irWasm := LLVMAOTProfileCompiler
		          compileMethods: #(  )
		          targetLayout: (LLVMTargetLayout defaultWasm64EmscriptenAddress32: true).
	self assert: (irWasm includesSubstring: 'target triple = "wasm64-unknown-emscripten"').
	self assert: (irWasm includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 0, align 4').
	self
		should: [
			LLVMAOTProfileCompiler
				compileMethods: #(  )
				targetLayout: (LLVMTargetLayout defaultNativeX86_64LinuxWithJIT copy
						 address32: true;
						 yourself) ]
		raise: Error.

	irProf := LLVMAOTProfileCompiler
		          compileProfileDictionary: (Dictionary new
				           at: 'format_version' put: 1;
				           at: 'methods' put: #(  );
				           yourself)
		          targetLayout: LLVMTargetLayout defaultNativeAArch64LinuxWithJIT.
	self assert: (irProf includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 0, align 4')
]

{ #category : 'tests' }
LLVMAOTProfileCompilerTest >> testExactBloomFilterAndSigned64Literals [

	| cls m compiler ir rec bc hd u64Mask b0 bk bb1 bb2 expectedWords expectedLine hdSigned hashSigned |
	cls := self newTempClassNamed: #LLVMAOTBloomFixture slots: #(  ).
	cls compile: 'addTwo: x ^ x + 2'.
	m := cls >> #addTwo:.

	compiler := LLVMAOTProfileCompiler new.
	ir := compiler compileMethods: { m } targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	self assert: compiler compiledEntries size equals: 1.
	rec := compiler compiledEntries first.
	bc := rec at: #bytecodes.
	hd := rec at: #headerOop.
	self assert: (hd bitShift: -63) equals: 1.

	"Signed 64-bit literals in LLVMIRAotEntry"
	hdSigned := hd - 16r10000000000000000.
	hashSigned := (rec at: #fnv1a64) >= 16r8000000000000000
		              ifTrue: [ (rec at: #fnv1a64) - 16r10000000000000000 ]
		              ifFalse: [ rec at: #fnv1a64 ].
	self assert: (ir includesSubstring: 'i64 ' , hashSigned asString , ', i64 ' , hdSigned asString).

	"Exact 1024-bit Bloom filter matching lower_pass3_aot.py:11760-11777"
	u64Mask := 16rFFFFFFFFFFFFFFFF.
	b0 := bc at: 1.
	bk := ((hd bitXor: (bc size bitShift: 32)) bitXor: (b0 bitShift: 48)) bitAnd: u64Mask.
	bb1 := ((bk * 16r9E3779B97F4A7C15) bitAnd: u64Mask) bitShift: -54.
	bb2 := (((bk bitXor: (bk bitShift: -29)) * 16rBF58476D1CE4E5B9) bitAnd: u64Mask) bitShift: -54.
	expectedWords := Array new: 16 withAll: 0.
	expectedWords
		at: (bb1 bitShift: -6) + 1
		put: ((expectedWords at: (bb1 bitShift: -6) + 1) bitOr: (1 bitShift: (bb1 bitAnd: 63))).
	expectedWords
		at: (bb2 bitShift: -6) + 1
		put: ((expectedWords at: (bb2 bitShift: -6) + 1) bitOr: (1 bitShift: (bb2 bitAnd: 63))).

	expectedWords withIndexDo: [ :w :idx |
		expectedWords
			at: idx
			put: (w >= 16r8000000000000000 ifTrue: [ w - 16r10000000000000000 ] ifFalse: [ w ]) ].
	expectedLine := String streamContents: [ :s |
		                s nextPutAll: '@llvmir_aot_bloom = dso_local constant [16 x i64] [ '.
		                expectedWords withIndexDo: [ :w :idx |
			                idx > 1 ifTrue: [ s nextPutAll: ', ' ].
			                s nextPutAll: 'i64 '; print: w ].
		                s nextPutAll: ' ], align 8' ].
	self assert: (ir includesSubstring: expectedLine).
	self assert: (ir includesSubstring: '@llvmir_aot_max_bclen = dso_local constant i32 ' , bc size asString , ', align 4')
]

{ #category : 'tests' }
LLVMAOTProfileCompilerTest >> testPinPoliciesAndErrorHandling [

	| cls loopCm plainCm irAuto irM6 irNone compilerWithSkip irSkipped |
	cls := self newTempClassNamed: #LLVMAOTPolicyFixture slots: #(  ).
	cls compile: 'loopKernel: n
	<llvmAot>
	<llvmAotType: #n as: #SmallInteger>
	<llvmAotUnroll: 4>
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (self helperVal: i).
		i := i + 1 ].
	^ s'.
	cls compile: 'plainAdd: x ^ x + 1'.
	loopCm := cls >> #loopKernel:.
	plainCm := cls >> #plainAdd:.

	irAuto := LLVMAOTProfileCompiler
		          compileMethods: { loopCm. plainCm }
		          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		          options: (Dictionary new at: #pinPolicy put: #auto; yourself).
	self assert: (irAuto includesSubstring: ', i32 3, ptr @llvmir_aot_bc_').
	self assert: (irAuto includesSubstring: ', i32 0, ptr @llvmir_aot_bc_').

	irM6 := LLVMAOTProfileCompiler
		        compileMethods: { loopCm. plainCm }
		        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		        options: (Dictionary new at: #pinPolicy put: #m6; yourself).
	self assert: (irM6 includesSubstring: ', i32 11, ptr @llvmir_aot_bc_').
	self assert: (irM6 includesSubstring: ', i32 0, ptr @llvmir_aot_bc_').

	irNone := LLVMAOTProfileCompiler
		          compileMethods: { loopCm. plainCm }
		          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT
		          options: (Dictionary new at: #pinPolicy put: #none; yourself).
	self assert: (irNone includesSubstring: ', i32 3, ptr @llvmir_aot_bc_').
	self deny: (irNone includesSubstring: 'pin=1').

	"skipUnsupported skips primitive methods cleanly; default raises LLVMOrcUnsupportedMethod"
	self
		should: [
			LLVMAOTProfileCompiler
				compileMethods: { SmallInteger >> #+ }
				targetLayout: LLVMTargetLayout defaultOffline ]
		raise: LLVMOrcUnsupportedMethod.

	compilerWithSkip := LLVMAOTProfileCompiler new.
	irSkipped := compilerWithSkip
		             compileMethods: { SmallInteger >> #+. plainCm }
		             targetLayout: LLVMTargetLayout defaultNativeAArch64LinuxWithJIT
		             options: (Dictionary new at: #skipUnsupported put: true; yourself).
	self assert: compilerWithSkip compiledEntries size equals: 1.
	self assert: compilerWithSkip skipped size equals: 1.
	self assert: (irSkipped includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 1, align 4').

	self
		should: [
			LLVMAOTProfileCompiler
				compileMethods: { plainCm }
				targetLayout: LLVMTargetLayout defaultOffline
				options: (Dictionary new at: #pinPolicy put: #bogus; yourself) ]
		raise: Error
]

{ #category : 'tests' }
LLVMAOTProfileCompilerTest >> testProfileDictionaryAndExporterIntegration [

	| cls exporter profileDict irNative irWasm compilerCurated irCurated |
	cls := self buildMixedBatchFixtureClass.
	exporter := LLVMAOTProfileExporter
		            forMethods: {
				            (cls >> #unrolledSum:).
				            (cls >> #vecScaleF32:factor:).
				            (cls >> #knownSends:idx:a:b:).
				            (cls >> #nativeOnlyKernel:).
				            (cls >> #wasmOnlyKernel:) }
		            target: #all
		            sourceTag: 'm9b2-test'.
	profileDict := LLVMAOTProfileAuditor parseJSONString: exporter toJSONString.

	"Native compilation keeps native + all entries and filters out #wasm-only entry"
	irNative := LLVMAOTProfileCompiler
		            compileProfileDictionary: profileDict
		            targetLayout: LLVMTargetLayout defaultNativeAArch64LinuxWithJIT.
	self assert: (irNative includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 4, align 4').
	self assert: (irNative includesSubstring: 'nativeOnlyKernel').
	self deny: (irNative includesSubstring: 'wasmOnlyKernel').
	self assert: (irNative includesSubstring: 'llvmir_aot_verify_ksel').
	self assert: (irNative includesSubstring: 'llvm.loop.unroll.count').
	self assert: (irNative includesSubstring: 'llvm.loop.vectorize.enable').

	"Wasm compilation keeps wasm + all entries and filters out #native-only entry"
	irWasm := LLVMAOTProfileCompiler
		          compileProfileJSON: exporter toJSONString
		          targetLayout: (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false)
		          options: nil.
	self assert: (irWasm includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 4, align 4').
	self assert: (irWasm includesSubstring: 'wasmOnlyKernel').
	self deny: (irWasm includesSubstring: 'nativeOnlyKernel').

	"Curated spec arrays + deduplication + static Pass-3 entry flag parity (only isRootExtra gets bit 4)"
	compilerCurated := LLVMAOTProfileCompiler new.
	irCurated := compilerCurated
		             compileMethods: {
				             #( 'Integer' false #gcd: ).
				             #( 'Point' true #x:y: ).
				             (Integer >> #gcd:) }
		             targetLayout: LLVMTargetLayout defaultNativeX86_64DarwinWithJIT.
	self assert: compilerCurated compiledEntries size equals: 2.
	self assert: (irCurated includesSubstring: '@llvmir_aot_table_count = dso_local constant i32 2, align 4').
	self assert: ((compilerCurated compiledEntries first at: #flags) bitAnd: 4) equals: 4.
	self assert: ((compilerCurated compiledEntries second at: #flags) bitAnd: 4) equals: 0
]

{ #category : 'tests' }
LLVMAOTProfileCompilerTest >> testFastMathEntriesCarryTheirFlag [
	"The VM enters an entry with flag 64 (LLVMIR_AOT_FLAG_FAST_MATH) only for a method with <llvmFastMath>."

	| cls body compiler |
	cls := Object newAnonymousSubclass.
	body := '
	<llvmAot>
	<llvmAotVectorize>
	<llvmAotType: #arr as: #Float64Array>
	| s |
	s := 0.0.
	1 to: arr size do: [ :i | s := s + (arr at: i) ].
	^ s'.
	cls compile: 'fast: arr
	<llvmFastMath>' , body.
	cls compile: 'plain: arr' , body.
	#( #fast: 64 #plain: 0 ) pairsDo: [ :selector :flag |
		compiler := LLVMAOTProfileCompiler new.
		compiler compileMethods: { cls >> selector } targetLayout: LLVMTargetLayout defaultNativeX86_64DarwinWithJIT.
		self assert: ((compiler compiledEntries first at: #flags) bitAnd: 64) equals: flag ]
]

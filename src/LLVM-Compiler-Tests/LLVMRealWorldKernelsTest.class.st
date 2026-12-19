"
I showcase and test practical Pharo kernels exercising Milestones M1–M5 together (`<llvmInlineSelf:>`, `<llvmTailRecursive>`, `<llvmJit: #eager>`, `<llvmAot>`, `<llvmAotType:as:>`, `<llvmAotUnroll:>`, `<llvmAotVectorize>`), verifying exact results, Pass 3 AOT eligibility, profile JSON export, and 100% clean `LLVMAOTProfileAuditor` verification:

1. Fuzzy subsequence & ASCII case-fold scanner (modeled on `fzf.st`'s inner loop);
2. ARGB `WordArray` alpha-channel mask (`16r00FFFFFF` — Pharo `Form` pixel layout) & `ByteArray` XOR/sum checksum;
3. 2D Affine / Roassal coordinate batch transform (`Float32Array` & `Float64Array`);
4. Tail-recursive accumulator fold (`O(1)` stack depth at 20,000 iterations + `<llvmJit: #eager>`).
"
Class {
	#name : 'LLVMRealWorldKernelsTest',
	#superclass : 'TestCase',
	#instVars : [
		'previouslyInstalledPlugins',
		'temporaryGlobalClasses',
		'temporaryFiles'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'helpers' }
LLVMRealWorldKernelsTest >> assertFloatArray: actual bitExactEquals: expected [

	self assert: actual size equals: expected size.
	1 to: actual size do: [ :i |
		| aVal eVal |
		aVal := actual at: i.
		eVal := expected at: i.
		eVal isNaN
			ifTrue: [ self assert: aVal isNaN ]
			ifFalse: [
				self assert: (actual basicAt: i) equals: (expected basicAt: i) ] ]
]

{ #category : 'helpers' }
LLVMRealWorldKernelsTest >> installShowcaseKernelsIn: cls [
	"Install all 4 practical kernel families into cls and answer the collection of <llvmAot> CompiledMethods"

	cls compile: 'asciiLower: b
	(b >= 65 and: [ b <= 90 ]) ifTrue: [ ^ b + 32 ].
	^ b'.

	cls compile: 'fuzzyScore: pattern in: text
	<llvmInlineSelf: #(asciiLower:) mode: #unchecked>
	<llvmAot>
	<llvmAotType: #pattern as: #ByteString>
	<llvmAotType: #text as: #ByteString>
	<llvmAotUnroll: 4>
	| pLen tLen pi score consec pByte tByte |
	pLen := pattern size.
	pLen = 0 ifTrue: [ ^ 0 ].
	tLen := text size.
	pi := 1.
	score := 0.
	consec := 0.
	1 to: tLen do: [ :ti |
		pByte := self asciiLower: (pattern byteAt: pi).
		tByte := self asciiLower: (text byteAt: ti).
		tByte = pByte
			ifTrue: [
				consec := consec + 1.
				score := score + 1 + (consec * 2).
				pi := pi + 1.
				pi > pLen ifTrue: [ ^ score ] ]
			ifFalse: [ consec := 0 ] ].
	^ -1'.

	cls compile: 'maskAlpha: pixels with: mask into: out
	<llvmAot>
	<llvmAotType: #pixels as: #WordArray>
	<llvmAotType: #mask as: #SmallInteger>
	<llvmAotType: #out as: #WordArray>
	<llvmAotVectorize>
	1 to: pixels size do: [ :i | out at: i put: ((pixels at: i) bitAnd: mask) ].
	^ out'.

	cls compile: 'xorBytes: a with: b into: out
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotType: #b as: #ByteArray>
	<llvmAotType: #out as: #ByteArray>
	<llvmAotVectorize>
	1 to: a size do: [ :i | out at: i put: ((a at: i) bitXor: (b at: i)) ].
	^ out'.

	cls compile: 'checksumBytes: bytes
	<llvmAot>
	<llvmAotType: #bytes as: #ByteArray>
	<llvmAotVectorize>
	| sum |
	sum := 0.
	1 to: bytes size do: [ :i | sum := sum + (bytes at: i) ].
	^ sum'.

	cls compile: 'affineTransformF32: coords scale: scale offset: offset into: out
	<llvmAot>
	<llvmAotType: #coords as: #Float32Array>
	<llvmAotType: #scale as: #SmallFloat64>
	<llvmAotType: #offset as: #SmallFloat64>
	<llvmAotType: #out as: #Float32Array>
	<llvmAotVectorize>
	1 to: coords size do: [ :i | out at: i put: (coords at: i) * scale + offset ].
	^ out'.

	cls compile: 'affineTransformF64: coords scale: scale offset: offset into: out
	<llvmAot>
	<llvmAotType: #coords as: #Float64Array>
	<llvmAotType: #scale as: #SmallFloat64>
	<llvmAotType: #offset as: #SmallFloat64>
	<llvmAotType: #out as: #Float64Array>
	<llvmAotVectorize>
	1 to: coords size do: [ :i | out at: i put: (coords at: i) * scale + offset ].
	^ out'.

	cls compile: 'currentStackDepth
	| ctx depth |
	ctx := thisContext.
	depth := 0.
	[ ctx notNil ] whileTrue: [
		depth := depth + 1.
		ctx := ctx sender ].
	^ depth'.

	cls compile: 'foldRangeFrom: idx to: limit acc: acc
	<llvmTailRecursive>
	<llvmJit: #eager>
	<llvmAot>
	idx > limit ifTrue: [ ^ acc ].
	^ self foldRangeFrom: idx + 1 to: limit acc: acc + idx'.

	cls compile: 'foldWithDepthFrom: idx to: limit acc: acc
	<llvmTailRecursive>
	<llvmJit: #eager>
	idx > limit ifTrue: [ ^ { acc. self currentStackDepth } ].
	^ self foldWithDepthFrom: idx + 1 to: limit acc: acc + idx'.

	^ {
		  cls >> #fuzzyScore:in:.
		  cls >> #maskAlpha:with:into:.
		  cls >> #xorBytes:with:into:.
		  cls >> #checksumBytes:.
		  cls >> #affineTransformF32:scale:offset:into:.
		  cls >> #affineTransformF64:scale:offset:into:.
		  cls >> #foldRangeFrom:to:acc: }
]

{ #category : 'helpers' }
LLVMRealWorldKernelsTest >> newNamedSubclassOf: aSuperclass named: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMRealWorldKernelsTest >> referenceFuzzyScore: pattern in: text [
	"Plain Smalltalk reference implementation for fuzzy subsequence scoring"

	| pLow tLow pi score consec |
	pattern isEmpty ifTrue: [ ^ 0 ].
	pLow := pattern asLowercase.
	tLow := text asLowercase.
	pi := 1.
	score := 0.
	consec := 0.
	1 to: tLow size do: [ :ti |
		(tLow at: ti) = (pLow at: pi)
			ifTrue: [
				consec := consec + 1.
				score := score + 1 + (consec * 2).
				pi := pi + 1.
				pi > pLow size ifTrue: [ ^ score ] ]
			ifFalse: [ consec := 0 ] ].
	^ -1
]

{ #category : 'helpers' }
LLVMRealWorldKernelsTest >> removeTemporaryPackageIfEmpty [

	| org pkg |
	org := (Smalltalk globals
		        at: #PackageOrganizer
		        ifAbsent: [ Smalltalk globals at: #RPackageOrganizer ifAbsent: [ nil ] ])
		       ifNotNil: [ :cls | cls default ].
	org ifNil: [ ^ self ].
	pkg := org packageNamed: 'LLVM-Compiler-Tests-Temp' ifAbsent: [ nil ].
	(pkg notNil and: [ pkg isEmpty ]) ifTrue: [ org removePackage: pkg ]
]

{ #category : 'running' }
LLVMRealWorldKernelsTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	temporaryGlobalClasses := OrderedCollection new.
	temporaryFiles := OrderedCollection new
]

{ #category : 'running' }
LLVMRealWorldKernelsTest >> tearDown [

	temporaryFiles ifNotNil: [
		temporaryFiles do: [ :ref | ref ensureDelete ] ].
	temporaryFiles := nil.
	temporaryGlobalClasses ifNotNil: [
		temporaryGlobalClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryGlobalClasses := nil.
	self removeTemporaryPackageIfEmpty.
	LLVMCompiler uninstall.
	previouslyInstalledPlugins ifNotNil: [
		previouslyInstalledPlugins do: #install ].
	previouslyInstalledPlugins := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMRealWorldKernelsTest >> test2DAffineCoordinateBatchTransform [
	"2D Affine / Roassal coordinate batch transform on Float32Array and Float64Array preserves bit-exact IEEE-754 results"

	| cls obj lengths |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMKernelAffineFixture.
	self installShowcaseKernelsIn: cls.
	obj := cls new.
	lengths := #( 0 1 3 4 7 8 15 16 33 257 ).

	lengths do: [ :len |
		| in32 out32 exp32 in64 out64 exp64 scale offset |
		scale := 1.75.
		offset := -42.25.
		in32 := Float32Array new: len.
		out32 := Float32Array new: len.
		exp32 := Float32Array new: len.
		in64 := Float64Array new: len.
		out64 := Float64Array new: len.
		exp64 := Float64Array new: len.

		1 to: len do: [ :i |
			| v |
			v := (i - (len // 2)) asFloat * 0.375.
			in32 at: i put: v.
			exp32 at: i put: (in32 at: i) * scale + offset.
			in64 at: i put: v.
			exp64 at: i put: (in64 at: i) * scale + offset ].

		obj affineTransformF32: in32 scale: scale offset: offset into: out32.
		self assertFloatArray: out32 bitExactEquals: exp32.

		obj affineTransformF64: in64 scale: scale offset: offset into: out64.
		self assertFloatArray: out64 bitExactEquals: exp64 ].

	"IEEE-754 special values (-0.0, +inf, -inf, NaN, large values)"
	{ Float32Array. Float64Array } do: [ :arrClass |
		| specials out exp |
		specials := arrClass new: 6.
		specials
			at: 1 put: 0.0;
			at: 2 put: -0.0;
			at: 3 put: Float infinity;
			at: 4 put: Float negativeInfinity;
			at: 5 put: Float nan;
			at: 6 put: 1.0e12.
		out := arrClass new: 6.
		exp := arrClass new: 6.
		1 to: 6 do: [ :i | exp at: i put: (specials at: i) * -2.0 + 0.5 ].
		arrClass == Float32Array
			ifTrue: [ obj affineTransformF32: specials scale: -2.0 offset: 0.5 into: out ]
			ifFalse: [ obj affineTransformF64: specials scale: -2.0 offset: 0.5 into: out ].
		self assertFloatArray: out bitExactEquals: exp ]
]

{ #category : 'tests' }
LLVMRealWorldKernelsTest >> testAllRealWorldKernelsAOTEligibleExportedAndAuditClean [
	"All <llvmAot> real-world showcase kernels are Pass 3 AOT eligible, export cleanly with specializations/loop hints (F32 & F64 affine transforms deduplicate into one entry with 2 specializations), and pass LLVMAOTProfileAuditor 100% clean"

	| cls aotMethods exporter affineEntry json fileRef auditor |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMKernelAuditShowcaseFixture.
	aotMethods := self installShowcaseKernelsIn: cls.

	aotMethods do: [ :cm |
		| report |
		report := LLVMCompiler aotEligibilityFor: cm.
		self assert: report isEligible description: 'Expected eligible: ' , cm selector asString.
		self assert: report bytecodeSize <= 1024 ].

	exporter := LLVMAOTProfileExporter
		            forMethods: aotMethods
		            target: #all
		            sourceTag: 'real-world-showcase'.
	self assert: exporter skipped isEmpty.
	"7 <llvmAot> methods deduplicate into 6 entries: affineTransformF32 and affineTransformF64 share identical bytecodes and merge 2 specializations"
	self assert: exporter entries size equals: 6.
	affineEntry := exporter entries detect: [ :e |
		               (e at: 'name') includesSubstring: 'affineTransformF' ].
	self assert: (affineEntry at: 'aliases') size equals: 2.
	self assert: (affineEntry at: 'specializations') size equals: 2.

	fileRef := FileLocator temp / ('llvm_real_world_kernels_' , 100000 atRandom asString , '.json').
	temporaryFiles add: fileRef.
	exporter writeToFileNamed: fileRef fullName.
	json := fileRef contents.

	auditor := LLVMAOTProfileAuditor
		           auditFileNamed: fileRef fullName
		           methods: aotMethods
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matchRate equals: 100.0.
	self assert: auditor matched size equals: 6.
	self assert: auditor drifted isEmpty.
	self assert: auditor ineligible isEmpty.
	self assert: auditor unreferenced isEmpty.

	"Verify JSON round-trip string audit too"
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: json
		           methods: aotMethods
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matchRate equals: 100.0
]

{ #category : 'tests' }
LLVMRealWorldKernelsTest >> testFuzzySubsequenceAndAsciiCaseFoldScanner [
	"Fuzzy subsequence & ASCII case-fold scanner (<llvmInlineSelf: #(asciiLower:)> + <llvmAot> + <llvmAotType:as:> + <llvmAotUnroll: 4>) matches reference scorer exactly"

	| cls obj cases cm |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMKernelFuzzyFixture.
	self installShowcaseKernelsIn: cls.
	obj := cls new.
	cm := cls >> #fuzzyScore:in:.

	"Confirm asciiLower: was actually inlined (no remaining send, helper constants present, zero closure blocks) and method remains AOT-eligible"
	self deny: (cm messages includes: #asciiLower:).
	self assert: (cm literals includes: 65).
	self assert: (cm literals includes: 90).
	self assert: (cm literals includes: 32).
	self deny: (cm literals anySatisfy: [ :lit | lit isCompiledBlock ]).
	self assert: (LLVMCompiler aotEligibilityFor: cm) isEligible.
	self assert: (LLVMCompiler aotHintsFor: cm) equals: (Dictionary newFrom: {
			 #target -> #all.
			 #types -> (Dictionary newFrom: { '0' -> 'ByteString'. '1' -> 'ByteString' }).
			 #unroll -> 4.
			 #vectorize -> false.
			 #fastMath -> false.
			 #branchless -> false }).

	cases := {
		         '' -> 'PharoVM'.
		         'a' -> ''.
		         'llvm' -> 'src/LLVM-Compiler/LLVMAOTProfileAuditor.class.st'.
		         'LLVM' -> 'src/llvm.st/README.md'.
		         'fZf' -> 'fzf.st/fuzzyScore'.
		         'abc' -> 'abcdef'.
		         'abc' -> 'a_b_c_d'.
		         'zzz' -> 'Pharo15-Spur64'.
		         'toolongpattern' -> 'short'.
		         'A0Z!' -> 'xxa0z!yy' }.
	cases do: [ :pair |
		self
			assert: (obj fuzzyScore: pair key in: pair value)
			equals: (self referenceFuzzyScore: pair key in: pair value) ].

	"Consecutive match scores strictly higher than scattered match"
	self assert: (obj fuzzyScore: 'abc' in: 'abcdef') > (obj fuzzyScore: 'abc' in: 'a_b_c_d')
]

{ #category : 'tests' }
LLVMRealWorldKernelsTest >> testARGBMaskAndByteArrayXorChecksum [
	"ARGB WordArray alpha-channel mask (16r00FFFFFF — Pharo Form pixel layout) and ByteArray XOR/sum checksum produce bit-exact results across vector and tail lengths"

	| cls obj lengths edgePx edgeOut |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMKernelPixelChecksumFixture.
	self installShowcaseKernelsIn: cls.
	obj := cls new.
	lengths := #( 0 1 3 4 7 8 15 16 17 65 257 ).

	lengths do: [ :len |
		| pixels masked expectedMask bytesA bytesB xored restored expectedSum |
		pixels := WordArray new: len.
		masked := WordArray new: len.
		expectedMask := WordArray new: len.
		bytesA := ByteArray new: len.
		bytesB := ByteArray new: len.
		xored := ByteArray new: len.
		restored := ByteArray new: len.
		expectedSum := 0.

		1 to: len do: [ :i |
			| px a b |
			px := ((i * 16r01030507 + 16r80AA5501) bitAnd: 16rFFFFFFFF).
			pixels at: i put: px.
			expectedMask at: i put: (px bitAnd: 16r00FFFFFF).
			a := (i * 37 + 11) bitAnd: 16rFF.
			b := (i * 91 + 53) bitAnd: 16rFF.
			bytesA at: i put: a.
			bytesB at: i put: b.
			expectedSum := expectedSum + a ].

		obj maskAlpha: pixels with: 16r00FFFFFF into: masked.
		self assert: masked equals: expectedMask.

		obj xorBytes: bytesA with: bytesB into: xored.
		1 to: len do: [ :i |
			self assert: (xored at: i) equals: ((bytesA at: i) bitXor: (bytesB at: i)) ].
		obj xorBytes: xored with: bytesB into: restored.
		self assert: restored equals: bytesA.

		self assert: (obj checksumBytes: bytesA) equals: expectedSum ].

	"Unsigned 32-bit boundary values for WordArray alpha mask"
	edgePx := WordArray withAll: #( 0 16rFFFFFFFF 16r80000001 16rFF123456 16r00ABCDEF ).
	edgeOut := WordArray new: edgePx size.
	obj maskAlpha: edgePx with: 16rFF000000 into: edgeOut.
	self assert: edgeOut equals: (WordArray withAll: #( 0 16rFF000000 16r80000000 16rFF000000 0 ))
]

{ #category : 'tests' }
LLVMRealWorldKernelsTest >> testTailRecursiveAccumulatorFoldO1StackAndJitEager [
	"Tail-recursive accumulator fold with <llvmTailRecursive> and <llvmJit: #eager> runs 20,000 iterations in O(1) stack depth with exact result"

	| cls obj cmFold cmDepth smallRes deepRes |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMKernelTailFoldFixture.
	self installShowcaseKernelsIn: cls.
	obj := cls new.
	cmFold := cls >> #foldRangeFrom:to:acc:.
	cmDepth := cls >> #foldWithDepthFrom:to:acc:.

	self assert: (LLVMCompiler jitHintsFor: cmFold) equals: (Dictionary newFrom: {
			 #mode -> #eager.
			 #noOSR -> false }).
	self assert: (LLVMCompiler jitHintsFor: cmDepth) equals: (Dictionary newFrom: {
			 #mode -> #eager.
			 #noOSR -> false }).
	self assert: (LLVMCompiler aotEligibilityFor: cmFold) isEligible.
	self assert: (LLVMCompiler aotEligibilityFor: cmFold) hasBackwardJump.

	self assert: (obj foldRangeFrom: 1 to: 20000 acc: 0) equals: 200010000.

	smallRes := obj foldWithDepthFrom: 1 to: 10 acc: 0.
	deepRes := obj foldWithDepthFrom: 1 to: 20000 acc: 0.
	self assert: smallRes first equals: 55.
	self assert: deepRes first equals: 200010000.
	"Exact O(1) stack depth: 20,000 iterations uses the exact same frame depth as 10 iterations"
	self assert: deepRes second equals: smallRes second
]

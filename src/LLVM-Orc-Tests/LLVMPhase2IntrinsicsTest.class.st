"
I verify Wave 2A Lane A hardware-intrinsic lowering in `LLVMAOTKnownSendEmitter` and `LLVMAOTSpeculativeInliner`:
- Known-send SmallInteger `min:` / `max:` upgraded to `@llvm.smin.i64` / `@llvm.smax.i64` directly on tagged Spur64 oops;
- Known-send SmallFloat64 `min:` / `max:` keeping strict IEEE-754 `fcmp olt`/`ogt + select` by default (exact Pharo NaN and signed-zero semantics) and emitting `@llvm.minnum.f64` / `@llvm.maxnum.f64` only under `<llvmFastMath>`;
- Stage 1B speculative PIC hardware intrinsics for `SmallInteger>>#abs` (`@llvm.smax.i64` with `SmallInteger minVal` fallback guard), `SmallFloat64>>#abs` (`@llvm.fabs.f64`), `SmallInteger>>#bitCount` (`@llvm.ctpop.i64` with `>= 0` fallback guard), `SmallInteger>>#highBit` / `#highBitOfPositiveReceiver` (`@llvm.ctlz.i64` with `>= 0` fallback guard), `SmallInteger>>#lowBit` (`@llvm.cttz.i64` with zero branch), and `SmallInteger` `Magnitude>>#min:` / `#max:` (`@llvm.smin.i64` / `@llvm.smax.i64` with arg tag guard);
- Full `opt -passes=verify`, `opt -passes='default<O3>'`, and `llc` (`x86_64`, `aarch64`, `wasm64`) verification plus live `LLVMOrcEngine` execution of all edge cases when `LLVMOrcPlugin` is available.
"
Class {
	#name : 'LLVMPhase2IntrinsicsTest',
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

{ #category : 'running' }
LLVMPhase2IntrinsicsTest >> defaultTimeLimit [

	^ 60 seconds
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> compileUnchecked: sourceString on: aClass [
	"Compile without LLVMAOTPragmaPlugin, whether or not LLVMCompiler is installed, so that a test can build a method with a pragma that the checker rejects. Does not install the method."

	| compiler |
	compiler := aClass compiler.
	compiler compilationContext astParseTransformPlugins remove: LLVMAOTPragmaPlugin ifAbsent: [  ].
	^ compiler
		  source: sourceString;
		  compile
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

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
LLVMPhase2IntrinsicsTest >> extractBytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> findSendPcOfSelector: aSelector inMethod: aCompiledMethod [

	| dec |
	dec := LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: aCompiledMethod).
	dec instructions do: [ :ins |
		| op |
		op := ins opcode.
		((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
			| lit |
			lit := aCompiledMethod literalAt: ins sendLiteralIndex + 1.
			lit == aSelector ifTrue: [ ^ ins pc ] ] ].
	self error:
		'Could not locate literal send of #' , aSelector asString , ' in ' , aCompiledMethod printString
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> makeMonoPurePicSiteAtPc: pc nargs: nargs rcvrClassIdx: rcvrCi callee: calleeMethod [

	| litHash site |
	litHash := LLVMAOTRuntimeABI literalHashForMethod: calleeMethod.
	site := LLVMOrcPicSite fromPrimitiveTuple: { pc. nargs. 1. rcvrCi. 0. 0. 0. 0. litHash }.
	site resolvedCalleeMethod: calleeMethod.
	^ site
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'running' }
LLVMPhase2IntrinsicsTest >> setUp [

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
LLVMPhase2IntrinsicsTest >> skipUnlessLiveTelemetry [

	LLVMOrcEngine isAvailable ifFalse: [
		self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine isTelemetrySupported ifFalse: [
		self skip: 'Loaded LLVMOrcPlugin/VM does not support Pass 2 telemetry primitives' ]
]

{ #category : 'running' }
LLVMPhase2IntrinsicsTest >> tearDown [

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
LLVMPhase2IntrinsicsTest >> verifyIRWithOptAndLlc: irString triples: triplesArray label: labelString [

	| optBin llcBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	(optBin isNil or: [ triplesArray isNotEmpty and: [ llcBin isNil ] ]) ifTrue: [ ^ nil ].

	tmpDir := FileLocator temp / ('llvm_p2intr_test_' , labelString , '_' , UUID new asString36).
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

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> reachableInstructionsFromBlockNamed: startName inFunction: fn stopPredicate: stopBlock [
	"Collect all IR instruction strings reachable from `startName` without entering blocks where `stopBlock value: blkName` is true."

	| byName visited work out |
	byName := Dictionary new.
	fn blocks do: [ :bb | byName at: bb name put: bb ].
	visited := Set new.
	work := OrderedCollection with: startName.
	out := OrderedCollection new.
	[ work isEmpty ] whileFalse: [
		| curName bb |
		curName := work removeLast.
		(visited includes: curName) ifFalse: [
			visited add: curName.
			bb := byName at: curName ifAbsent: [ nil ].
			bb ifNotNil: [
				bb instructions do: [ :ins |
					| idx |
					out add: ins.
					idx := 1.
					[ (idx := ins findString: 'label %' startingAt: idx) > 0 ] whileTrue: [
						| start end target |
						start := idx + 7.
						end := start.
						[ end <= ins size and: [
							| ch |
							ch := ins at: end.
							ch isAlphaNumeric or: [ '_$.-' includes: ch ] ] ] whileTrue: [
							end := end + 1 ].
						target := ins copyFrom: start to: end - 1.
						((visited includes: target) not and: [
							 (stopBlock value: target) not ]) ifTrue: [
							work add: target ].
						idx := end ] ] ] ] ].
	^ out
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> withPatchedMethodOn: aClass selector: aSelector source: sourceString do: aBlock [
	"Compile `sourceString` on `aClass` BEFORE mutating `aClass methodDict`, then see #withPatchedMethodOn:selector:method:do:."

	^ self
		  withPatchedMethodOn: aClass
		  selector: aSelector
		  method: (aClass compiler
				   source: sourceString;
				   compile)
		  do: aBlock
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> withPatchedMethodOn: aClass selector: aSelector method: patched do: aBlock [
	"Swap the already compiled `patched` in directly so compiler/tools never execute the patched kernel method, run `aBlock value: patched`, and restore the original method cleanly inside `ensure:`."

	| orig |
	orig := aClass compiledMethodAt: aSelector ifAbsent: [ nil ].
	[
		aClass methodDict at: aSelector put: patched.
		aClass flushCache.
		^ aBlock value: patched ]
		ensure: [
			orig
				ifNil: [
					(aClass methodDict includesKey: aSelector) ifTrue: [
						aClass methodDict removeKey: aSelector.
						aClass flushCache ] ]
				ifNotNil: [
					aClass methodDict at: aSelector put: orig.
					aClass flushCache ] ]
]

{ #category : 'helpers' }
LLVMPhase2IntrinsicsTest >> withTemporarySmallIntegerBitCountDo: aBlock [

	| orig |
	orig := SmallInteger compiledMethodAt: #bitCount ifAbsent: [ nil ].
	[
		orig ifNil: [
			SmallInteger compile: 'bitCount
	<llvmIntrinsic: #ctpop>
	| n cnt |
	self < 0 ifTrue: [ ^ self error: ''bitCount is not defined for negative integers'' ].
	n := self.
	cnt := 0.
	[ n > 0 ] whileTrue: [
		cnt := cnt + (n bitAnd: 1).
		n := n bitShift: -1 ].
	^ cnt' ].
		^ aBlock value ]
		ensure: [
			orig ifNil: [
				(SmallInteger includesSelector: #bitCount) ifTrue: [
					SmallInteger removeSelector: #bitCount ] ] ]
]

{ #category : 'tests - known send' }
LLVMPhase2IntrinsicsTest >> testKnownSendMinMaxSmallIntegerEmitsSminSmax [

	| cls cmTyped cmDyn artTyped artDyn irTyped irDyn triples |
	cls := self newTempClassNamed: #LLVMP2KnownSmiMinMaxFixture slots: #().
	cls compile: 'typedClamp: x lo: lo hi: hi
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotType: #lo as: #SmallInteger>
	<llvmAotType: #hi as: #SmallInteger>
	^ (x max: lo) min: hi'.
	cls compile: 'dynClamp: x lo: lo hi: hi
	^ (x max: lo) min: hi'.

	cmTyped := cls >> #typedClamp:lo:hi:.
	cmDyn := cls >> #dynClamp:lo:hi:.

	artTyped := (LLVMAOTSliceLowering new
		             targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		             yourself) lowerMethod: cmTyped.
	irTyped := artTyped irString.
	self assert: (irTyped includesSubstring: 'call i64 @llvm.smin.i64(').
	self assert: (irTyped includesSubstring: 'call i64 @llvm.smax.i64(').
	self assert: (irTyped includesSubstring: 'declare i64 @llvm.smin.i64(i64, i64)').
	self assert: (irTyped includesSubstring: 'declare i64 @llvm.smax.i64(i64, i64)').

	artDyn := (LLVMAOTSliceLowering new
		           targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		           yourself) lowerMethod: cmDyn.
	irDyn := artDyn irString.
	self assert: (irDyn includesSubstring: 'call i64 @llvm.smin.i64(').
	self assert: (irDyn includesSubstring: 'call i64 @llvm.smax.i64(').

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: irTyped triples: triples label: 'ks_smi_minmax_typed'.
	self verifyIRWithOptAndLlc: irDyn triples: triples label: 'ks_smi_minmax_dyn'
]

{ #category : 'tests - known send' }
LLVMPhase2IntrinsicsTest >> testKnownSendMinMaxSmallFloatStrictByDefaultAndFastMathUsesMinnumMaxnum [

	| cls cmStrict cmFast cmFastUntyped artStrict artFast artFastUntyped irStrict irFast irFastUntyped expFast jsonFast parsedRecs specFast artSpec irSpec triples |
	cls := self newTempClassNamed: #LLVMP2KnownFloatMinMaxFixture slots: #().
	cls compile: 'strictClamp: x lo: lo hi: hi
	<llvmAot>
	<llvmAotType: #x as: #SmallFloat64>
	<llvmAotType: #lo as: #SmallFloat64>
	<llvmAotType: #hi as: #SmallFloat64>
	^ (x max: lo) min: hi'.
	cls compile: 'fastClamp: x lo: lo hi: hi
	<llvmAot>
	<llvmAotType: #x as: #SmallFloat64>
	<llvmAotType: #lo as: #SmallFloat64>
	<llvmAotType: #hi as: #SmallFloat64>
	<llvmFastMath>
	^ (x max: lo) min: hi'.
	cls compile: 'fastUntypedClamp: x lo: lo hi: hi
	<llvmAot>
	<llvmFastMath>
	^ (x max: lo) min: hi'.

	cmStrict := cls >> #strictClamp:lo:hi:.
	cmFast := cls >> #fastClamp:lo:hi:.
	cmFastUntyped := cls >> #fastUntypedClamp:lo:hi:.

	"1. Strict IEEE-754 default: uses fcmp olt / fcmp ogt + select, NEVER minnum/maxnum"
	artStrict := (LLVMAOTSliceLowering new
		              targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		              yourself) lowerMethod: cmStrict.
	irStrict := artStrict irString.
	self assert: (irStrict includesSubstring: 'fcmp olt double').
	self assert: (irStrict includesSubstring: 'fcmp ogt double').
	self deny: (irStrict includesSubstring: '@llvm.minnum.f64').
	self deny: (irStrict includesSubstring: '@llvm.maxnum.f64').

	"2. <llvmFastMath> typed method: emits @llvm.minnum.f64 and @llvm.maxnum.f64"
	artFast := (LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            yourself) lowerMethod: cmFast.
	irFast := artFast irString.
	self assert: (irFast includesSubstring: 'call double @llvm.minnum.f64(').
	self assert: (irFast includesSubstring: 'call double @llvm.maxnum.f64(').
	self assert: (irFast includesSubstring: 'declare double @llvm.minnum.f64(double, double)').
	self assert: (irFast includesSubstring: 'declare double @llvm.maxnum.f64(double, double)').

	"3. <llvmFastMath> untyped method (dynamic SmallFloat64 branch): also emits minnum/maxnum"
	artFastUntyped := (LLVMAOTSliceLowering new
		                   targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		                   yourself) lowerMethod: cmFastUntyped.
	irFastUntyped := artFastUntyped irString.
	self assert: (irFastUntyped includesSubstring: 'call double @llvm.minnum.f64(').
	self assert: (irFastUntyped includesSubstring: 'call double @llvm.maxnum.f64(').

	"4. Offline LLVMAOTMethodSpec with fastMath round-trip. The exporter drops fastMath when the strict twin is there."
	cls removeSelector: #strictClamp:lo:hi:.
	expFast := LLVMAOTProfileExporter forMethods: { cmFast } target: #all sourceTag: 'p2intr'.
	jsonFast := expFast toJSONString.
	parsedRecs := (LLVMAOTProfileAuditor parseJSONString: jsonFast) at: 'methods'.
	specFast := LLVMAOTMethodSpec fromProfileRecord: parsedRecs first.
	artSpec := (LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            yourself) lowerMethod: specFast.
	irSpec := artSpec irString.
	self assert: (irSpec includesSubstring: 'call double @llvm.minnum.f64(').
	self assert: (irSpec includesSubstring: 'call double @llvm.maxnum.f64(').

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: irStrict triples: triples label: 'ks_sf_minmax_strict'.
	self verifyIRWithOptAndLlc: irFast triples: triples label: 'ks_sf_minmax_fast'.
	self verifyIRWithOptAndLlc: irFastUntyped triples: triples label: 'ks_sf_minmax_fast_dyn'
]

{ #category : 'tests - known send' }
LLVMPhase2IntrinsicsTest >> testKnownSendMinMaxPerSpecFastMathDoesNotLeakToGenericBody [
	"Verify per-spec `fastMath: true` on a typed SmallFloat64 method emits `@llvm.minnum.f64`/`@llvm.maxnum.f64` ONLY in the fast-math specialization variant (`v1_`) and keeps strict `fcmp olt`/`ogt` + `select` in the generic body (`pc_0_...`) and any non-fast-math variant."

	| cls cm fastSpec strictSpec art fn genStart v1Start v2Start genIns v1Ins v2Ins genText v1Text v2Text ir triples |
	cls := self newTempClassNamed: #LLVMP2PerSpecFastMathFixture slots: #().
	cls compile: 'perSpecClamp: x lo: lo hi: hi
	<llvmAot>
	<llvmAotType: #x as: #SmallFloat64>
	<llvmAotType: #lo as: #SmallFloat64>
	<llvmAotType: #hi as: #SmallFloat64>
	^ (x max: lo) min: hi'.
	cm := cls >> #perSpecClamp:lo:hi:.

	fastSpec := Dictionary new
		            at: 'types' put: (Dictionary new
				             at: '0' put: 'SmallFloat64';
				             at: '1' put: 'SmallFloat64';
				             at: '2' put: 'SmallFloat64';
				             yourself);
		            at: 'fastMath' put: true;
		            yourself.
	strictSpec := Dictionary new
		              at: 'types' put: (Dictionary new
				               at: '0' put: 'SmallFloat64';
				               at: '1' put: 'SmallFloat64';
				               at: '2' put: 'SmallFloat64';
				               yourself);
		              at: 'fastMath' put: false;
		              yourself.

	art := (LLVMAOTSliceLowering new
		        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		        specializationsOverride: { fastSpec. strictSpec };
		        yourself) lowerMethod: cm.
	fn := art module functions first.
	genStart := (fn blocks detect: [ :bb | bb name beginsWith: 'pc_0_' ]) name.
	v1Start := (fn blocks detect: [ :bb | bb name beginsWith: 'v1_pc_0_' ]) name.
	v2Start := (fn blocks detect: [ :bb | bb name beginsWith: 'v2_pc_0_' ]) name.

	genIns := self
		          reachableInstructionsFromBlockNamed: genStart
		          inFunction: fn
		          stopPredicate: [ :name | false ].
	v1Ins := self
		         reachableInstructionsFromBlockNamed: v1Start
		         inFunction: fn
		         stopPredicate: [ :name | name beginsWith: 'pc_' ].
	v2Ins := self
		         reachableInstructionsFromBlockNamed: v2Start
		         inFunction: fn
		         stopPredicate: [ :name | name beginsWith: 'pc_' ].

	genText := String lf join: genIns.
	v1Text := String lf join: v1Ins.
	v2Text := String lf join: v2Ins.

	"Generic body (variant 0): strict fcmp + select, ZERO minnum/maxnum"
	self assert: (genText includesSubstring: 'fcmp olt double').
	self assert: (genText includesSubstring: 'fcmp ogt double').
	self assert: (genText includesSubstring: 'select i1 ').
	self deny: (genText includesSubstring: '@llvm.minnum.f64').
	self deny: (genText includesSubstring: '@llvm.maxnum.f64').

	"Variant 1 (fastMath: true): emits minnum/maxnum, ZERO strict fcmp"
	self assert: (v1Text includesSubstring: 'call double @llvm.minnum.f64(').
	self assert: (v1Text includesSubstring: 'call double @llvm.maxnum.f64(').
	self deny: (v1Text includesSubstring: 'fcmp olt double').
	self deny: (v1Text includesSubstring: 'fcmp ogt double').

	"Variant 2 (fastMath: false): strict fcmp + select, ZERO minnum/maxnum"
	self assert: (v2Text includesSubstring: 'fcmp olt double').
	self assert: (v2Text includesSubstring: 'fcmp ogt double').
	self assert: (v2Text includesSubstring: 'select i1 ').
	self deny: (v2Text includesSubstring: '@llvm.minnum.f64').
	self deny: (v2Text includesSubstring: '@llvm.maxnum.f64').

	ir := art irString.
	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: ir triples: triples label: 'ks_sf_minmax_perspec'
]

{ #category : 'tests - speculative intrinsics' }
LLVMPhase2IntrinsicsTest >> testSpeculativeIntrinsicSmallIntegerAbsEmitsSmaxAndMinValGuard [

	| cls cm sendPc callee site art ir triples |
	cls := self newTempClassNamed: #LLVMP2SpecSmiAbsFixture slots: #().
	cls compile: 'absOf: x ^ x abs'.
	cm := cls >> #absOf:.
	sendPc := self findSendPcOfSelector: #abs inMethod: cm.
	callee := SmallInteger lookupSelector: #abs.
	self assert: callee methodClass equals: Number.

	site := self
		        makeMonoPurePicSiteAtPc: sendPc
		        nargs: 0
		        rcvrClassIdx: LLVMAOTFrameModel spurSmiTag
		        callee: callee.
	self assert: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: site nargs: 0).
	self
		assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0)
		equals: #smiAbs.

	art := (LLVMAOTSliceLowering new
		        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		        picFeedback: (Dictionary new at: sendPc put: site; yourself);
		        speculativeEpoch: 11;
		        yourself) lowerMethod: cm.
	ir := art irString.

	self assert: art usedSpeculation.
	self assert: (ir includesSubstring: '!llvmir.aot.speculative').
	self assert: (ir includesSubstring: 'spec_intr').
	self assert: (ir includesSubstring: 'intr_abs_ok').
	"Verify SmallInteger minVal (-2^60 = -1152921504606846976) guard branches to spec_fb"
	self assert: (ir includesSubstring: 'icmp eq i64 ').
	self assert: (ir includesSubstring: ', -1152921504606846976').
	self assert: (ir includesSubstring: 'call i64 @llvm.smax.i64(').
	self assert: (ir includesSubstring: 'declare i64 @llvm.smax.i64(i64, i64)').

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: ir triples: triples label: 'spec_smi_abs'
]

{ #category : 'tests - speculative intrinsics' }
LLVMPhase2IntrinsicsTest >> testSpeculativeIntrinsicSmallFloatAbsEmitsFabs [

	| cls cm sendPc sfCls callee site art ir triples |
	cls := self newTempClassNamed: #LLVMP2SpecSfAbsFixture slots: #().
	cls compile: 'absFloat: x ^ x abs'.
	cm := cls >> #absFloat:.
	sendPc := self findSendPcOfSelector: #abs inMethod: cm.
	sfCls := Smalltalk globals at: #SmallFloat64 ifAbsent: [ Float ].
	callee := sfCls lookupSelector: #abs.
	self assert: callee methodClass equals: Float.

	site := self
		        makeMonoPurePicSiteAtPc: sendPc
		        nargs: 0
		        rcvrClassIdx: LLVMAOTFrameModel spurSmallFloatTag
		        callee: callee.
	self assert: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: site nargs: 0).
	self
		assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0)
		equals: #sfAbs.

	art := (LLVMAOTSliceLowering new
		        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		        picFeedback: (Dictionary new at: sendPc put: site; yourself);
		        speculativeEpoch: 12;
		        yourself) lowerMethod: cm.
	ir := art irString.

	self assert: art usedSpeculation.
	self assert: (ir includesSubstring: 'spec_intr').
	self assert: (ir includesSubstring: 'call double @llvm.fabs.f64(').
	self assert: (ir includesSubstring: 'declare double @llvm.fabs.f64(double)').
	self deny: (ir includesSubstring: 'spec_inl').

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: ir triples: triples label: 'spec_sf_abs'
]

{ #category : 'tests - speculative intrinsics' }
LLVMPhase2IntrinsicsTest >> testSpeculativeIntrinsicBitCountHighBitLowBitEmitsCtpopCtlzCttzAndGuards [

	| cls triples |
	cls := self newTempClassNamed: #LLVMP2SpecBitOpsFixture slots: #().
	cls compile: 'highBitOf: x ^ x highBit'.
	cls compile: 'highBitPosOf: x ^ x highBitOfPositiveReceiver'.
	cls compile: 'lowBitOf: x ^ x lowBit'.
	cls compile: 'bitCountOf: x ^ x bitCount'.
	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).

	"1. highBit -> @llvm.ctlz.i64(v, false) with >= 0 negative fallback guard"
	[
		| cm pc callee site art ir |
		cm := cls >> #highBitOf:.
		pc := self findSendPcOfSelector: #highBit inMethod: cm.
		callee := SmallInteger lookupSelector: #highBit.
		site := self makeMonoPurePicSiteAtPc: pc nargs: 0 rcvrClassIdx: 1 callee: callee.
		self
			assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0)
			equals: #smiHighBit.
		art := (LLVMAOTSliceLowering new
			        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
			        picFeedback: (Dictionary new at: pc put: site; yourself);
			        speculativeEpoch: 13;
			        yourself) lowerMethod: cm.
		ir := art irString.
		self assert: art usedSpeculation.
		self assert: (ir includesSubstring: 'intr_hb_ok').
		self assert: (ir includesSubstring: 'icmp sge i64 ').
		self assert: (ir includesSubstring: ', 0').
		self assert: (ir includesSubstring: 'call i64 @llvm.ctlz.i64(i64 ').
		self assert: (ir includesSubstring: ', i1 false)').
		self assert: (ir includesSubstring: 'sub i64 64, ').
		self verifyIRWithOptAndLlc: ir triples: triples label: 'spec_smi_highbit' ] value.

	"2. highBitOfPositiveReceiver -> @llvm.ctlz.i64(v, false) with >= 0 negative fallback guard"
	[
		| cm pc callee site art ir |
		cm := cls >> #highBitPosOf:.
		pc := self findSendPcOfSelector: #highBitOfPositiveReceiver inMethod: cm.
		callee := SmallInteger lookupSelector: #highBitOfPositiveReceiver.
		site := self makeMonoPurePicSiteAtPc: pc nargs: 0 rcvrClassIdx: 1 callee: callee.
		self
			assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0)
			equals: #smiHighBit.
		art := (LLVMAOTSliceLowering new
			        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
			        picFeedback: (Dictionary new at: pc put: site; yourself);
			        speculativeEpoch: 14;
			        yourself) lowerMethod: cm.
		ir := art irString.
		self assert: art usedSpeculation.
		self assert: (ir includesSubstring: 'call i64 @llvm.ctlz.i64(').
		self verifyIRWithOptAndLlc: ir triples: triples label: 'spec_smi_highbitpos' ] value.

	"3. lowBit -> @llvm.cttz.i64(v, true) + 1 with zero branch returning tagged 0 (i64 1)"
	[
		| cm pc callee site art ir |
		cm := cls >> #lowBitOf:.
		pc := self findSendPcOfSelector: #lowBit inMethod: cm.
		callee := SmallInteger lookupSelector: #lowBit.
		site := self makeMonoPurePicSiteAtPc: pc nargs: 0 rcvrClassIdx: 1 callee: callee.
		self
			assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0)
			equals: #smiLowBit.
		art := (LLVMAOTSliceLowering new
			        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
			        picFeedback: (Dictionary new at: pc put: site; yourself);
			        speculativeEpoch: 15;
			        yourself) lowerMethod: cm.
		ir := art irString.
		self assert: art usedSpeculation.
		self assert: (ir includesSubstring: 'intr_lb_z').
		self assert: (ir includesSubstring: 'intr_lb_nz').
		self assert: (ir includesSubstring: 'icmp eq i64 ').
		self assert: (ir includesSubstring: 'call i64 @llvm.cttz.i64(i64 ').
		self assert: (ir includesSubstring: ', i1 true)').
		self verifyIRWithOptAndLlc: ir triples: triples label: 'spec_smi_lowbit' ] value.

	"4. bitCount -> @llvm.ctpop.i64(v) with >= 0 negative fallback guard"
	self withTemporarySmallIntegerBitCountDo: [
		| cm pc callee site art ir |
		cm := cls >> #bitCountOf:.
		pc := self findSendPcOfSelector: #bitCount inMethod: cm.
		callee := SmallInteger lookupSelector: #bitCount.
		site := self makeMonoPurePicSiteAtPc: pc nargs: 0 rcvrClassIdx: 1 callee: callee.
		self
			assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0)
			equals: #smiBitCount.
		art := (LLVMAOTSliceLowering new
			        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
			        picFeedback: (Dictionary new at: pc put: site; yourself);
			        speculativeEpoch: 16;
			        yourself) lowerMethod: cm.
		ir := art irString.
		self assert: art usedSpeculation.
		self assert: (ir includesSubstring: 'intr_bc_ok').
		self assert: (ir includesSubstring: 'icmp sge i64 ').
		self assert: (ir includesSubstring: 'call i64 @llvm.ctpop.i64(').
		self assert: (ir includesSubstring: 'declare i64 @llvm.ctpop.i64(i64)').
		self verifyIRWithOptAndLlc: ir triples: triples label: 'spec_smi_bitcount' ]
]

{ #category : 'tests - speculative intrinsics' }
LLVMPhase2IntrinsicsTest >> testSpeculativeIntrinsicSmallIntegerMinMaxEmitsSminSmaxAndArgGuard [

	| cls cm minPc maxPc minCallee maxCallee minSite maxSite picMap art ir triples |
	cls := self newTempClassNamed: #LLVMP2SpecSmiMinMaxFixture slots: #().
	cls compile: 'clamp: x lo: lo hi: hi ^ (x max: lo) min: hi'.
	cm := cls >> #clamp:lo:hi:.
	minPc := self findSendPcOfSelector: #min: inMethod: cm.
	maxPc := self findSendPcOfSelector: #max: inMethod: cm.
	minCallee := SmallInteger lookupSelector: #min:.
	maxCallee := SmallInteger lookupSelector: #max:.
	self assert: minCallee methodClass equals: Magnitude.
	self assert: maxCallee methodClass equals: Magnitude.

	minSite := self makeMonoPurePicSiteAtPc: minPc nargs: 1 rcvrClassIdx: 1 callee: minCallee.
	maxSite := self makeMonoPurePicSiteAtPc: maxPc nargs: 1 rcvrClassIdx: 1 callee: maxCallee.
	self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: minSite nargs: 1) equals: #smiMin.
	self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: maxSite nargs: 1) equals: #smiMax.

	picMap := Dictionary new
		          at: minPc put: minSite;
		          at: maxPc put: maxSite;
		          yourself.

	"Bypass Layer B knownSendMap so Stage 1B speculative intrinsic lowering directly handles min:/max:"
	art := (LLVMAOTSliceLowering new
		        targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		        knownSendMapOverride: Dictionary new;
		        picFeedback: picMap;
		        speculativeEpoch: 21;
		        yourself) lowerMethod: cm.
	ir := art irString.

	self assert: art usedSpeculation.
	self assert: (ir includesSubstring: 'spec_intr').
	self assert: (ir includesSubstring: 'intr_mm_ok').
	self assert: (ir includesSubstring: 'call i64 @llvm.smin.i64(').
	self assert: (ir includesSubstring: 'call i64 @llvm.smax.i64(').
	self deny: (ir includesSubstring: 'spec_inl').

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: ir triples: triples label: 'spec_smi_minmax'
]

{ #category : 'tests - speculative intrinsics' }
LLVMPhase2IntrinsicsTest >> testSpeculativeIntrinsicEligibilityRejectsInvalidOrMonkeyPatchedSites [

	| absSmi absSf minMag realHash siteZero siteWrong siteWrongCi siteWrongNargs origSmiMin |
	absSmi := SmallInteger lookupSelector: #abs.
	absSf := (Smalltalk globals at: #SmallFloat64 ifAbsent: [ Float ]) lookupSelector: #abs.
	minMag := SmallInteger lookupSelector: #min:.
	realHash := LLVMAOTRuntimeABI literalHashForMethod: absSmi.

	"1. Zero litHash rejected"
	siteZero := LLVMOrcPicSite fromPrimitiveTuple: { 0. 0. 1. 1. 0. 0. 0. 0. 0 }.
	siteZero resolvedCalleeMethod: absSmi.
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: siteZero nargs: 0).

	"2. Mismatched litHash rejected"
	siteWrong := LLVMOrcPicSite fromPrimitiveTuple: { 0. 0. 1. 1. 0. 0. 0. 0. (realHash bitXor: 16rFF) }.
	siteWrong resolvedCalleeMethod: absSmi.
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: siteWrong nargs: 0).

	"3. Wrong receiver class index rejected (Number>>#abs on SmallFloat64, Float>>#abs on SmallInteger)"
	siteWrongCi := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 4 callee: absSmi.
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: siteWrongCi nargs: 0).
	siteWrongCi := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: absSf.
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: siteWrongCi nargs: 0).

	"4. Wrong nargs rejected"
	siteWrongNargs := self makeMonoPurePicSiteAtPc: 0 nargs: 1 rcvrClassIdx: 1 callee: minMag.
	self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: siteWrongNargs nargs: 0).

	"5. Monkey-patched SmallInteger>>#min: is NOT matched as #smiMin (both uninstalled and installed override)"
	[
		| uninst patchedSite |
		uninst := SmallInteger compiler
			          source: 'min: other ^ 777';
			          compile.
		patchedSite := self makeMonoPurePicSiteAtPc: 0 nargs: 1 rcvrClassIdx: 1 callee: uninst.
		self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: patchedSite nargs: 1) ]
		value.

	origSmiMin := SmallInteger compiledMethodAt: #min: ifAbsent: [ nil ].
	[
		| patched patchedSite |
		SmallInteger compile: 'min: other ^ self < other ifTrue: [ self ] ifFalse: [ other ]'.
		patched := SmallInteger >> #min:.
		patchedSite := self makeMonoPurePicSiteAtPc: 0 nargs: 1 rcvrClassIdx: 1 callee: patched.
		self deny: (LLVMAOTSpeculativeInliner isEligibleForSpeculativeIntrinsicSite: patchedSite nargs: 1) ]
		ensure: [
			origSmiMin
				ifNil: [
					(SmallInteger includesSelector: #min:) ifTrue: [
						SmallInteger removeSelector: #min: ] ]
				ifNotNil: [
					SmallInteger methodDict at: #min: put: origSmiMin.
					SmallInteger flushCache ] ].

	"6. Arbitrary user-defined SmallInteger>>#bitCount WITHOUT <llvmIntrinsic: #ctpop> (or with wrong pragma) is REJECTED"
	self
		withPatchedMethodOn: SmallInteger
		selector: #bitCount
		source: 'bitCount ^ 42'
		do: [ :patched |
			| patchedSite |
			patchedSite := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: patchedSite nargs: 0) isNil ].
	self
		withPatchedMethodOn: SmallInteger
		selector: #bitCount
		method: (self
				 compileUnchecked: 'bitCount
	<llvmIntrinsic: #wrong>
	^ 42'
				 on: SmallInteger)
		do: [ :patched |
			| patchedSite |
			self assert: (patched pragmas collect: [ :p | p argumentAt: 1 ]) asArray equals: #( #wrong ).
			patchedSite := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: patchedSite nargs: 0) isNil ].

	"7. In-place monkey-patching of stock Number>>#abs, Number>>#negated, Float>>#abs, Magnitude>>#min:/#max:, SmallInteger>>#highBit/#highBitOfPositiveReceiver/#lowBit is REJECTED"
	self
		withPatchedMethodOn: Number
		selector: #abs
		source: 'abs ^ 999'
		do: [ :patched |
			| site |
			site := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0) isNil ].
	self
		withPatchedMethodOn: Number
		selector: #negated
		source: 'negated ^ 123'
		do: [ :ignored |
			| site |
			site := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: absSmi.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0) isNil ].
	self
		withPatchedMethodOn: Float
		selector: #abs
		source: 'abs ^ self <= -0.0 ifTrue: [ -0.0 - self ] ifFalse: [ self ]'
		do: [ :patched |
			| site |
			site := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 4 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0) isNil ].
	self
		withPatchedMethodOn: Magnitude
		selector: #min:
		source: 'min: aMagnitude ^ aMagnitude'
		do: [ :patched |
			| site |
			site := self makeMonoPurePicSiteAtPc: 0 nargs: 1 rcvrClassIdx: 1 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 1) isNil ].
	self
		withPatchedMethodOn: Magnitude
		selector: #max:
		source: 'max: aMagnitude ^ self'
		do: [ :patched |
			| site |
			site := self makeMonoPurePicSiteAtPc: 0 nargs: 1 rcvrClassIdx: 1 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 1) isNil ].
	self
		withPatchedMethodOn: SmallInteger
		selector: #highBit
		source: 'highBit ^ 7'
		do: [ :patched |
			| site |
			site := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0) isNil ].
	self
		withPatchedMethodOn: SmallInteger
		selector: #highBitOfPositiveReceiver
		source: 'highBitOfPositiveReceiver ^ 7'
		do: [ :patched |
			| posSite hbSite |
			posSite := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: patched.
			hbSite := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: (SmallInteger >> #highBit).
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: posSite nargs: 0) isNil.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: hbSite nargs: 0) isNil ].
	self
		withPatchedMethodOn: SmallInteger
		selector: #lowBit
		source: 'lowBit ^ 5'
		do: [ :patched |
			| site |
			site := self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: patched.
			self assert: (LLVMAOTSpeculativeInliner intrinsicKindForSite: site nargs: 0) isNil ]
]

{ #category : 'tests - pragma validity' }
LLVMPhase2IntrinsicsTest >> testCtpopOptInAcceptedByCheckerIsHonouredByOrc [
	"The <llvmIntrinsic: #ctpop> placement accepted by LLVMAOTPragmaPlugin is the one LLVMAOTSpeculativeInliner turns into #smiBitCount; with another, invalid pragma on the same method neither accepts it."

	| kindOf |
	kindOf := [ :patched |
	          LLVMAOTSpeculativeInliner
		          intrinsicKindForSite:
			          (self makeMonoPurePicSiteAtPc: 0 nargs: 0 rcvrClassIdx: 1 callee: patched)
		          nargs: 0 ].
	self
		withPatchedMethodOn: SmallInteger
		selector: #bitCount
		method: (LLVMAOTPragmaPlugin
				 compile: 'bitCount
	<llvmIntrinsic: #ctpop>
	^ 42'
				 in: SmallInteger)
		do: [ :patched | self assert: (kindOf value: patched) equals: #smiBitCount ].
	self
		withPatchedMethodOn: SmallInteger
		selector: #bitCount
		method: (self
				 compileUnchecked: 'bitCount
	<llvmIntrinsic: #ctpop>
	<llvmIntrinsic: #wrong>
	^ 42'
				 on: SmallInteger)
		do: [ :patched | self assert: (kindOf value: patched) isNil ]
]

{ #category : 'tests - pragma validity' }
LLVMPhase2IntrinsicsTest >> testLoweringHonoursOnlyPragmasAcceptedByChecker [
	"ORC lowering takes the hints of a CompiledMethod from LLVMAOTPragmaPlugin, so a pragma set that the checker rejects has no effect when the method was compiled without the checker."

	| cls irOf typed loop |
	cls := self newTempClassNamed: #LLVMP2PragmaValidityFixture slots: #().
	irOf := [ :source |
	        ((LLVMAOTSliceLowering new
		          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		          yourself) lowerMethod: (self compileUnchecked: source on: cls)) irString ].

	"Type specialization and loop hints need <llvmAot>, for the checker and for ORC"
	typed := 'clamp: x lo: lo {1}
	<llvmAotType: #x as: #SmallInteger>
	^ x max: lo'.
	loop := 'count: n {1}
	<llvmAotUnroll: 7>
	| i |
	i := 0.
	[ i < n ] whileTrue: [ i := i + 1 ].
	^ i'.
	{ (typed -> 'v1_pc_0_'). (loop -> '"llvm.loop.unroll.count", i32 7') } do: [ :each |
		| valid invalid |
		valid := each key format: { '<llvmAot>' }.
		invalid := each key format: { '' }.
		self assert: (LLVMAOTPragmaPlugin compile: valid in: cls) isCompiledMethod.
		self assert: ((irOf value: valid) includesSubstring: each value).
		self
			should: [ LLVMAOTPragmaPlugin compile: invalid in: cls ]
			raise: LLVMPragmaPlugin compileErrorClass.
		self deny: ((irOf value: invalid) includesSubstring: each value) ].

	"Both sides know the same specialization types"
	self
		assert: (LLVMAOTSpecializationAndVectorPass supportedSpecTypes collect: [ :each | each asSymbol ])
		equals: LLVMAOTPragmaPlugin validTypeNames
]

{ #category : 'tests - live' }
LLVMPhase2IntrinsicsTest >> testLiveOrcIntrinsicsEdgeCases [

	| cls driver |
	self skipUnlessLiveTelemetry.
	engine enable.

	cls := self newTempClassNamed: #LLVMP2LiveIntrinsicsDriver slots: #().
	cls compile: 'smiAbs: x ^ x abs'.
	cls compile: 'sfAbs: x ^ x abs'.
	cls compile: 'smiHighBit: x ^ x highBit'.
	cls compile: 'smiHighBitPos: x ^ x highBitOfPositiveReceiver'.
	cls compile: 'smiLowBit: x ^ x lowBit'.
	cls compile: 'smiBitCount: x ^ x bitCount'.
	cls compile: 'strictMin: a with: b ^ a min: b'.
	cls compile: 'strictMax: a with: b ^ a max: b'.
	driver := cls new.

	self withTemporarySmallIntegerBitCountDo: [
		engine resetTelemetry.
		1 to: 50 do: [ :k |
			self assert: (driver smiAbs: -7) equals: 7.
			self assert: (driver sfAbs: -3.5) equals: 3.5.
			self assert: (driver smiHighBit: 40) equals: 6.
			self assert: (driver smiHighBitPos: 40) equals: 6.
			self assert: (driver smiLowBit: 8) equals: 4.
			self assert: (driver smiBitCount: 2r101101) equals: 4.
			self assert: (driver strictMin: 3 with: 7) equals: 3.
			self assert: (driver strictMax: 3 with: 7) equals: 7 ].

		#( #smiAbs: #sfAbs: #smiHighBit: #smiHighBitPos: #smiLowBit: #smiBitCount: #strictMin:with: #strictMax:with: )
			do: [ :sel |
				| cm |
				cm := cls >> sel.
				engine compileAndInstall: cm.
				self assert: (engine isMethodInstalled: cm) ].

		"1. SmallInteger abs edge cases including minVal -> LargePositiveInteger promotion"
		self assert: (driver smiAbs: 0) equals: 0.
		self assert: (driver smiAbs: -42) equals: 42.
		self assert: (driver smiAbs: 42) equals: 42.
		self assert: (driver smiAbs: SmallInteger maxVal) equals: SmallInteger maxVal.
		self assert: (driver smiAbs: SmallInteger minVal + 1) equals: SmallInteger maxVal.
		self assert: (driver smiAbs: SmallInteger minVal) equals: SmallInteger minVal negated.
		self assert: (driver smiAbs: SmallInteger minVal) isLarge.

		"2. SmallFloat64 abs edge cases including (-0.0) abs = +0.0 and NaN fallback"
		self assert: (driver sfAbs: -0.0) equals: 0.0.
		self assert: (((driver sfAbs: -0.0) basicAt: 1) bitShift: -31) equals: 0.
		self assert: (driver sfAbs: -3.5) equals: 3.5.
		self assert: (driver sfAbs: Float nan) isNaN.

		"3. highBit & highBitOfPositiveReceiver edge cases including 0 -> 0 and negative -> Error"
		self assert: (driver smiHighBit: 0) equals: 0.
		self assert: (driver smiHighBit: 1) equals: 1.
		self assert: (driver smiHighBit: 40) equals: 6.
		self assert: (driver smiHighBit: SmallInteger maxVal) equals: 60.
		self should: [ driver smiHighBit: -1 ] raise: Error.
		self assert: (driver smiHighBitPos: 0) equals: 0.
		self assert: (driver smiHighBitPos: SmallInteger maxVal) equals: 60.

		"4. lowBit edge cases including 0 -> 0, negative ints, and SmallInteger minVal -> 61"
		self assert: (driver smiLowBit: 0) equals: 0.
		self assert: (driver smiLowBit: 1) equals: 1.
		self assert: (driver smiLowBit: 8) equals: 4.
		self assert: (driver smiLowBit: -8) equals: 4.
		self assert: (driver smiLowBit: -1) equals: 1.
		self assert: (driver smiLowBit: SmallInteger minVal) equals: 61.
		self assert: (driver smiLowBit: SmallInteger maxVal) equals: 1.

		"5. bitCount edge cases including 0, maxVal -> 60, and negative -> Error"
		self assert: (driver smiBitCount: 0) equals: 0.
		self assert: (driver smiBitCount: 1) equals: 1.
		self assert: (driver smiBitCount: 2r101101) equals: 4.
		self assert: (driver smiBitCount: SmallInteger maxVal) equals: 60.
		self should: [ driver smiBitCount: -1 ] raise: Error.

		"6. Strict min:/max: on SmallInteger, SmallFloat64 (signed zeros), NaN, and mixed fallback"
		self assert: (driver strictMin: SmallInteger minVal with: SmallInteger maxVal) equals: SmallInteger minVal.
		self assert: (driver strictMax: SmallInteger minVal with: SmallInteger maxVal) equals: SmallInteger maxVal.
		self assert: (driver strictMin: 5 with: 3.5) equals: 3.5.
		self assert: (driver strictMin: Float nan with: 1.0) equals: 1.0.
		self assert: (driver strictMin: 1.0 with: Float nan) isNaN.
		self assert: (driver strictMax: Float nan with: 1.0) equals: 1.0.
		self assert: (driver strictMax: 1.0 with: Float nan) isNaN.
		self assert: (((driver strictMin: 0.0 with: -0.0) basicAt: 1) bitShift: -31) equals: 1.
		self assert: (((driver strictMin: -0.0 with: 0.0) basicAt: 1) bitShift: -31) equals: 0 ]
]

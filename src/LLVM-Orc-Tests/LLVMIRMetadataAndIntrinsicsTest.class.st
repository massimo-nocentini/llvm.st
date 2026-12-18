"
I verify Pack B Lane C first-class LLVM metadata and hardware overflow intrinsics:
- `LLVMModule` lazy, deduplicated, deterministic 4-leaf disjoint Spur64 TBAA hierarchy (`vm_hot_state`, `stack_frame`, `spur_header`, `spur_payload`) and cached `!prof` branch weights;
- `LLVMIRBuilder` `!tbaa` load/store, `!prof` conditional branch, `extractValue:type:index:resultType:name:`, and `saddWithOverflow64:` / `ssubWithOverflow64:` / `smulWithOverflow64:` helpers;
- Live `LLVM-AOT` lowering (`LLVMAOTSliceLowering`, `LLVMAOTArithmeticAndSendEmitter`, `LLVMAOTCollectionAndClosureEmitter`, `LLVMAOTFastLoopEmitter`, `LLVMAOTRuntimeABI`) emitting valid `!tbaa`, `!prof`, and overflow intrinsics with zero `!invariant.load` and preserved volatile heartbeat loads;
- `opt -passes=verify`, `opt -passes='default<O3>'` (including TBAA load hoisting), `llc` (`x86_64`, `aarch64`, `wasm64`), `LLVMAOTProfileCompiler`, and `LLVMIRVerifier` (`pass3-aot`);
- Exact Spur64 61-bit SmallInteger boundary overflow semantics in IR and live ORC execution when `LLVMOrcPlugin` is available.
"
Class {
	#name : 'LLVMIRMetadataAndIntrinsicsTest',
	#superclass : 'TestCase',
	#instVars : [
		'temporaryClasses'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMIRMetadataAndIntrinsicsTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMIRMetadataAndIntrinsicsTest >> tearDown [

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryClasses := nil.
	super tearDown
]

{ #category : 'helpers' }
LLVMIRMetadataAndIntrinsicsTest >> countOccurrencesOf: aSubstring in: aString [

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
LLVMIRMetadataAndIntrinsicsTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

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
LLVMIRMetadataAndIntrinsicsTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMIRMetadataAndIntrinsicsTest >> runShellCommand: aCommandString [
	"Execute a shell command via LibC when available; return exit status or nil if unavailable."

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'helpers' }
LLVMIRMetadataAndIntrinsicsTest >> verifyIRWithOptAndLlc: irString triples: triplesArray label: labelString [
	"Discover opt and llc via LLVMIR_OPT/LLVMIR_LLC, PATH, and $HOME/.local/opt/llvm-23.1.7/bin, then run opt -passes=verify, opt -O3, and llc for each triple. Calls #skip: instead of silently passing if opt/llc are unavailable."

	| optBin llcBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	(optBin isNil or: [ triplesArray isNotEmpty and: [ llcBin isNil ] ]) ifTrue: [
		self skip: 'opt/llc not available on PATH' ].

	tmpDir := FileLocator temp / ('llvm_meta_test_' , labelString , '_' , UUID new asString36).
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

{ #category : 'tests' }
LLVMIRMetadataAndIntrinsicsTest >> testModuleMetadataDeduplicationAndDeterministicSpur64TbaaTree [

	| mod fn entry loop exit b vm obj n iPhi v off off8 ep i1 cond sadd ssub smul sVal sOvf ir ir2 optIr |
	mod := LLVMModule named: 'tbaa_prof_ovf_test'.
	mod targetTriple: 'x86_64-unknown-linux-gnu'.

	"Verify lazy, cached, deduplicated branch weights & 4-leaf Spur64 TBAA tree"
	self assert: mod metadataNodes isEmpty.
	self assert: mod ensureLikelyBranchWeightsId equals: 0.
	self assert: mod ensureLikelyBranchWeightsId equals: 0.
	self assert: mod ensureUnlikelyBranchWeightsId equals: 1.
	self assert: mod ensureUnlikelyBranchWeightsId equals: 1.

	mod ensureSpur64TbaaTree.
	self assert: mod metadataNodes size equals: 11.
	mod ensureSpur64TbaaTree.
	self assert: mod metadataNodes size equals: 11.
	self
		assert: {
				mod tbaaVmHotStateId.
				mod tbaaStackFrameId.
				mod tbaaSpurHeaderId.
				mod tbaaSpurPayloadId } asSet size
		equals: 4.

	fn := mod
		      defineFunction: 'tbaa_hoist_and_ovf'
		      returnType: LLVMType i64
		      paramTypes: {
				      LLVMType ptr.
				      LLVMType ptr.
				      LLVMType i64 }
		      paramNames: #( 'vm' 'obj' 'n' ).
	vm := fn argumentAt: 1.
	obj := fn argumentAt: 2.
	n := fn argumentAt: 3.
	entry := fn appendBlock: 'entry'.
	loop := fn appendBlock: 'loop'.
	exit := fn appendBlock: 'exit'.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	"Verify 64-bit overflow helpers reject non-i64 operands"
	self should: [ b saddWithOverflow64: (LLVMValue i32: 1) and: n ] raise: Error.
	self should: [ b saddWithOverflow64: n and: (LLVMValue i32: 1) ] raise: Error.
	self should: [ b ssubWithOverflow64: (LLVMValue i32: 1) and: n ] raise: Error.
	self should: [ b ssubWithOverflow64: n and: (LLVMValue i1: true) ] raise: Error.
	self should: [ b smulWithOverflow64: (LLVMValue f64: 1.0) and: n ] raise: Error.
	self should: [ b smulWithOverflow64: n and: LLVMValue nullPtr ] raise: Error.

	sadd := b saddWithOverflow64: n and: (LLVMValue i64: 8).
	ssub := b ssubWithOverflow64: n and: (LLVMValue i64: 8).
	smul := b smulWithOverflow64: n and: (LLVMValue i64: 2).
	sVal := b
		        extractValue: sadd
		        type: '{ i64, i1 }'
		        index: 0
		        resultType: LLVMType i64
		        name: 'sum'.
	sOvf := b
		        extractValue: sadd
		        type: '{ i64, i1 }'
		        index: 1
		        resultType: LLVMType i1
		        name: 'ovf'.
	b extractValue: ssub index: 0.
	b extractValue: smul index: 0.
	b condBrUnlikely: sOvf trueBlock: exit falseBlock: loop.

	b positionAtEnd: loop.
	iPhi := b
		        phi: LLVMType i64
		        incoming: {
				        (LLVMValue i64: 0) -> entry.
				        (LLVMValue register: 'i1' type: LLVMType i64) -> loop }.
	v := b
		     load: LLVMType i64
		     from: vm
		     name: 'hotv'
		     align: 8
		     tbaa: mod tbaaVmHotStateId.
	off := b shl: iPhi by: (LLVMValue i64: 3).
	off8 := b add: off and: (LLVMValue i64: 8).
	ep := b gepI8: obj offset: off8.
	b store: v to: ep align: 8 tbaa: mod tbaaSpurPayloadId.
	i1 := b addNuwNsw: iPhi and: (LLVMValue i64: 1).
	"Patch phi back-edge to exact generated register name"
	loop instructions
		at: 1
		put: iPhi irOperand , ' = phi i64 [ 0, %entry ], [ ' , i1 irOperand , ', %loop ]'.
	cond := b icmp: #ult lhs: i1 rhs: n.
	b condBrLikely: cond trueBlock: loop falseBlock: exit.

	b positionAtEnd: exit.
	b ret: (b phi: LLVMType i64 incoming: {
				 sVal -> entry.
				 v -> loop }).

	ir := mod printIR.
	ir2 := mod printIR.
	self assert: ir equals: ir2.

	self assert: (ir includesSubstring: '!0 = !{!"branch_weights", i32 2000, i32 1}').
	self assert: (ir includesSubstring: '!1 = !{!"branch_weights", i32 1, i32 2000}').
	self assert: (ir includesSubstring: '!2 = !{!"Spur64 TBAA"}').
	self assert: (ir includesSubstring: '!3 = !{!"vm_hot_state", !2, i64 0}').
	self assert: (ir includesSubstring: '!4 = !{!3, !3, i64 0}').
	self assert: (ir includesSubstring: '!5 = !{!"stack_frame", !2, i64 0}').
	self assert: (ir includesSubstring: '!6 = !{!5, !5, i64 0}').
	self assert: (ir includesSubstring: '!7 = !{!"spur_header", !2, i64 0}').
	self assert: (ir includesSubstring: '!8 = !{!7, !7, i64 0}').
	self assert: (ir includesSubstring: '!9 = !{!"spur_payload", !2, i64 0}').
	self assert: (ir includesSubstring: '!10 = !{!9, !9, i64 0}').
	self assert: (ir includesSubstring: '%hotv = load i64, ptr %vm, align 8, !tbaa !4').
	self assert: (ir includesSubstring: 'store i64 %hotv, ptr %').
	self assert: (ir includesSubstring: ', align 8, !tbaa !10').
	self assert: (ir includesSubstring: ', !prof !0').
	self assert: (ir includesSubstring: ', !prof !1').
	self assert: (ir includesSubstring: '@llvm.sadd.with.overflow.i64').
	self assert: (ir includesSubstring: '@llvm.ssub.with.overflow.i64').
	self assert: (ir includesSubstring: '@llvm.smul.with.overflow.i64').
	self deny: (ir includesSubstring: '!invariant.load').

	optIr := self
		         verifyIRWithOptAndLlc: ir
		         triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		         label: 'builder_tbaa'.
	optIr ifNotNil: [
		| loopIdx loadIdx |
		"Verify LLVM -O3 actually hoisted the vm_hot_state load before the loop body!"
		loopIdx := optIr findString: 'loop:' startingAt: 1.
		loadIdx := optIr findString: 'load i64, ptr %vm' startingAt: 1.
		self assert: loadIdx > 0.
		self assert: loadIdx < loopIdx description: 'Expected O3 TBAA to hoist vm_hot_state load out of spur_payload store loop' ]
]

{ #category : 'tests' }
LLVMIRMetadataAndIntrinsicsTest >> testSliceLoweringEmitsTbaaProfAndOverflowIntrinsics [

	| cls arithCm colCm sendCm artArith artCol artSend irArith irCol irSend |
	cls := self newTempClassNamed: #LLVMMetadataLoweringFixture slots: #( 'slotA' 'slotB' ).
	arithCm := cls compiler
		           source: 'sumAddSubMul: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (i * 3) - 1.
		i := i + 1 ].
	^ s';
		           compile.
	colCm := cls compiler
		         source: 'touchCollections: arr bytes: ba str: s f32: f32 f64: f64 words: wa
	| pt |
	slotA := arr at: 1.
	arr at: 1 put: slotA.
	ba at: 1 put: (ba at: 1).
	s at: 1 put: (s at: 1).
	f32 at: 1 put: (f32 at: 1).
	f64 at: 1 put: (f64 at: 1).
	wa at: 1 put: (wa at: 1).
	pt := (arr size) @ (ba size).
	slotB := pt x + pt y.
	^ slotB';
		         compile.
	sendCm := cls compiler
		          source: 'callAndClose: x
	| c |
	c := self helperVal: x.
	^ [ :z | z + c ] value: 5';
		          compile.

	artArith := LLVMAOTSliceLowering lowerMethod: arithCm.
	artCol := LLVMAOTSliceLowering lowerMethod: colCm.
	artSend := LLVMAOTSliceLowering lowerMethod: sendCm.

	irArith := artArith irString.
	irCol := artCol irString.
	irSend := artSend irString.

	{ irArith. irCol. irSend } do: [ :ir |
		self assert: (ir includesSubstring: '!{!"Spur64 TBAA"}').
		self assert: (ir includesSubstring: '!"vm_hot_state"').
		self assert: (ir includesSubstring: '!"stack_frame"').
		self assert: (ir includesSubstring: '!"spur_header"').
		self assert: (ir includesSubstring: '!"spur_payload"').
		self assert: (ir includesSubstring: ', !tbaa !').
		self assert: (ir includesSubstring: ', !prof !').
		self assert: (ir includesSubstring: '!{!"branch_weights", i32 2000, i32 1}').
		self assert: (ir includesSubstring: '!{!"branch_weights", i32 1, i32 2000}').
		"Soundness: never emit !invariant.load and never duplicate TBAA root in one module"
		self deny: (ir includesSubstring: '!invariant.load').
		self assert: (self countOccurrencesOf: '!{!"Spur64 TBAA"}' in: ir) equals: 1 ].

	"Overflow intrinsics for +, -, *"
	self assert: (irArith includesSubstring: 'call { i64, i1 } @llvm.sadd.with.overflow.i64(').
	self assert: (irArith includesSubstring: 'call { i64, i1 } @llvm.ssub.with.overflow.i64(').
	self assert: (irArith includesSubstring: 'call { i64, i1 } @llvm.smul.with.overflow.i64(').
	"Heartbeat stackLimit load must remain volatile on native"
	self assert: (irArith includesSubstring: 'load volatile ptr, ptr %vm_limp, align 8, !tbaa !').

	self
		verifyIRWithOptAndLlc: irArith
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'slice_arith'.
	self
		verifyIRWithOptAndLlc: irCol
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'slice_col'.
	self
		verifyIRWithOptAndLlc: irSend
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'slice_send'
]

{ #category : 'tests' }
LLVMIRMetadataAndIntrinsicsTest >> testBatchProfileCompilerAndPass3VerifierWithTbaaAndProf [

	| cls methods targets |
	cls := self newTempClassNamed: #LLVMMetadataBatchFixture slots: #( 'acc' ).
	cls compile: 'sumLoop: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + (i * 2) - 1.
		i := i + 1 ].
	^ s'.
	cls compile: 'arraySum: arr
	| s i n |
	s := 0.
	i := 1.
	n := arr size.
	[ i <= n ] whileTrue: [
		s := s + (arr at: i).
		i := i + 1 ].
	acc := s.
	^ s'.
	methods := {
		           (cls >> #sumLoop:).
		           (cls >> #arraySum:).
		           (Collection >> #inject:into:).
		           (SequenceableCollection >> #do:) }.

	targets := {
		           { 'x86_64'. LLVMTargetLayout defaultNativeX86_64WithJIT. 'x86_64-unknown-linux-gnu' }.
		           { 'aarch64'. LLVMTargetLayout defaultNativeAArch64LinuxWithJIT. 'aarch64-unknown-linux-gnu' }.
		           { 'wasm64'. (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false). 'wasm64-unknown-emscripten' } }.

	targets do: [ :spec |
		| targetName layout triple compiler ir res errors |
		targetName := spec first.
		layout := spec second.
		triple := spec third.
		compiler := LLVMAOTProfileCompiler new
			            targetLayout: layout;
			            yourself.
		ir := compiler compileMethods: methods.

		self assert: (ir includesSubstring: '!{!"Spur64 TBAA"}').
		self assert: (ir includesSubstring: ', !tbaa !').
		self assert: (ir includesSubstring: ', !prof !').
		self deny: (ir includesSubstring: '!invariant.load').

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
			label: 'batch_' , targetName ]
]

{ #category : 'tests' }
LLVMIRMetadataAndIntrinsicsTest >> testSmallIntegerBoundaryOverflowSemanticsInIRAndLiveOrc [

	| cls addCm subCm mulCm addIr subIr mulIr engine insts |
	cls := self newTempClassNamed: #LLVMSmiBoundaryFixture slots: #(  ).
	cls compile: 'addA: a b: b ^ a + b'.
	cls compile: 'subA: a b: b ^ a - b'.
	cls compile: 'mulA: a b: b ^ a * b'.
	addCm := cls >> #addA:b:.
	subCm := cls >> #subA:b:.
	mulCm := cls >> #mulA:b:.

	addIr := (LLVMAOTSliceLowering lowerMethod: addCm) irString.
	subIr := (LLVMAOTSliceLowering lowerMethod: subCm) irString.
	mulIr := (LLVMAOTSliceLowering lowerMethod: mulCm) irString.

	self assert: (addIr includesSubstring: 'call { i64, i1 } @llvm.sadd.with.overflow.i64(').
	self assert: (addIr includesSubstring: 'extractvalue { i64, i1 }').
	self assert: (subIr includesSubstring: 'call { i64, i1 } @llvm.ssub.with.overflow.i64(').
	self assert: (subIr includesSubstring: 'extractvalue { i64, i1 }').
	self assert: (mulIr includesSubstring: 'ashr i64 ').
	self assert: (mulIr includesSubstring: 'call { i64, i1 } @llvm.smul.with.overflow.i64(').
	self assert: (mulIr includesSubstring: 'extractvalue { i64, i1 }').

	self
		verifyIRWithOptAndLlc: addIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'smi_add'.
	self
		verifyIRWithOptAndLlc: subIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'smi_sub'.
	self
		verifyIRWithOptAndLlc: mulIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'smi_mul'.

	"When live LLVMOrcPlugin is present, execute exact 61-bit Spur64 SmallInteger boundary cases!"
	LLVMOrcEngine isAvailable ifFalse: [ ^ self ].
	engine := LLVMOrcEngine new.
	insts := OrderedCollection new.
	[
		| obj maxV minV |
		{ addCm. subCm. mulCm } do: [ :cm |
			insts add: (engine compileAndInstall: cm) ].
		obj := cls new.
		maxV := SmallInteger maxVal.
		minV := SmallInteger minVal.

		self assert: (obj addA: 0 b: 0) equals: 0.
		self assert: (obj addA: maxV b: 0) equals: maxV.
		self assert: (obj addA: minV b: 0) equals: minV.
		self assert: (obj addA: maxV b: 1) equals: maxV + 1.
		self assert: (obj addA: maxV b: 1) class equals: LargePositiveInteger.
		self assert: (obj addA: minV b: -1) equals: minV - 1.
		self assert: (obj addA: minV b: -1) class equals: LargeNegativeInteger.

		self assert: (obj subA: 0 b: 0) equals: 0.
		self assert: (obj subA: minV b: 1) equals: minV - 1.
		self assert: (obj subA: minV b: 1) class equals: LargeNegativeInteger.
		self assert: (obj subA: maxV b: -1) equals: maxV + 1.
		self assert: (obj subA: maxV b: -1) class equals: LargePositiveInteger.
		self assert: (obj subA: 0 b: minV) equals: minV negated.
		self assert: (obj subA: 0 b: minV) class equals: LargePositiveInteger.
		self assert: (obj subA: -1 b: maxV) equals: minV.
		self assert: (obj subA: -1 b: maxV) class equals: SmallInteger.

		self assert: (obj mulA: 0 b: minV) equals: 0.
		self assert: (obj mulA: minV b: 1) equals: minV.
		self assert: (obj mulA: minV b: 1) class equals: SmallInteger.
		self assert: (obj mulA: 1 b: minV) equals: minV.
		self assert: (obj mulA: 1 b: minV) class equals: SmallInteger.
		self assert: (obj mulA: minV b: -1) equals: minV negated.
		self assert: (obj mulA: minV b: -1) class equals: LargePositiveInteger.
		self assert: (obj mulA: -1 b: minV) equals: minV negated.
		self assert: (obj mulA: -1 b: minV) class equals: LargePositiveInteger.
		self assert: (obj mulA: maxV b: 2) equals: maxV * 2.
		self assert: (obj mulA: maxV b: 2) class equals: LargePositiveInteger.

		self assert: (insts allSatisfy: [ :im | im hits >= 1 ]) ]
		ensure: [
			insts do: [ :im | [ im unit retire ] on: Error do: [ :ex | ] ].
			engine uninstallSystemHooks ]
]

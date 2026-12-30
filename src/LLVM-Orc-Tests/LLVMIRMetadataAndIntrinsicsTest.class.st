"
I verify first-class LLVM metadata, hardware overflow intrinsics, and Spur64 soundness invariants:
- `LLVMModule` lazy, deduplicated, deterministic 4-leaf disjoint Spur64 TBAA hierarchy (`vm_hot_state`, `stack_frame`, `spur_header`, `spur_payload`), cached `!prof` branch weights, `!invariant.load`, `!unpredictable`, and `!range`;
- `LLVMIRBuilder` `!tbaa` / `!invariant.load` / `!range` loads, `@llvm.assume` nonnull & alignment, `!prof` & `!unpredictable` conditional branches, `extractValue:type:index:resultType:name:`, and `saddWithOverflow64:` / `ssubWithOverflow64:` / `smulWithOverflow64:` helpers;
- Live `LLVM-AOT` lowering (`LLVMAOTSliceLowering`, `LLVMAOTRuntimeABI`, `LLVMAOTFrameModel`, etc.) emitting sound `!invariant.load` ONLY on VM-lifetime-immutable `LLVMIRHotState` slots (`nilObj`, `trueObj`, `falseObj`, `aotEpochPtr` pointer — never on `spur_header`, `spur_payload`, `stack_frame`, `*aotEpochPtr`, `aotSelFlags`, or volatile `stackLimit`), sound `!range` (`[0, 2)` on `FoxIFrameHasContext`, `[0, 65536)` on `aotSelFlags`), `@llvm.assume` nonnull/8-byte alignment on `%vm`/`%sp`/`%fp`, sound helper `memory(...)` attributes, and `<llvmBranchless>` `!unpredictable` on user conditional jumps only;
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
LLVMIRMetadataAndIntrinsicsTest >> assertEntryAssumeNonNullAndAlignedInIr: irString [
	"Verify entry-block @llvm.assume nonnull and 8-byte alignment assumptions for %vm, %sp, and %fp."

	self assert: (irString includesSubstring: 'declare void @llvm.assume(i1)').
	#( '%vm' '%sp' '%fp' ) do: [ :argName |
		self
			assert: (irString includesSubstring: 'icmp ne ptr ' , argName , ', null')
			description: 'Missing nonnull assume predicate for ' , argName.
		self
			assert: (irString includesSubstring: 'ptrtoint ptr ' , argName , ' to i64')
			description: 'Missing alignment ptrtoint for ' , argName ].
	self assert: (irString includesSubstring: 'call void @llvm.assume(i1 ')
]

{ #category : 'helpers' }
LLVMIRMetadataAndIntrinsicsTest >> assertSoundInvariantLoadsInIr: irString expectMinCount: minCount [
	"Verify !invariant.load appears ONLY on non-volatile vm_hot_state loads (never on stack_frame, spur_header, spur_payload, %vm_limp, or volatile loads)."

	| typeIdsByName tagIdsByName invCount vmHotIds forbiddenIds |
	typeIdsByName := Dictionary new.
	tagIdsByName := Dictionary new.
	#( 'vm_hot_state' 'stack_frame' 'spur_header' 'spur_payload' 'spur_method_literal' ) do: [ :leaf |
		typeIdsByName at: leaf put: Set new.
		tagIdsByName at: leaf put: Set new ].

	"Pass 1: find TBAA type descriptor node IDs (`!N = !{!""<leaf>"", !..., i64 0}`)."
	irString linesDo: [ :rawLine |
		| line eqIdx idStr rhs |
		line := rawLine trimBoth.
		(line beginsWith: '!') ifTrue: [
			eqIdx := line findString: ' = ' startingAt: 1.
			eqIdx > 2 ifTrue: [
				idStr := line copyFrom: 2 to: eqIdx - 1.
				(idStr allSatisfy: #isDigit) ifTrue: [
					rhs := line copyFrom: eqIdx + 3 to: line size.
					typeIdsByName keysAndValuesDo: [ :leaf :idSet |
						(rhs beginsWith: '!{!"' , leaf , '", ') ifTrue: [
							idSet add: idStr ] ] ] ] ] ].

	"Pass 2: find TBAA access tag node IDs (`!M = !{!N, !N, i64 0}`)."
	irString linesDo: [ :rawLine |
		| line eqIdx idStr rhs |
		line := rawLine trimBoth.
		(line beginsWith: '!') ifTrue: [
			eqIdx := line findString: ' = ' startingAt: 1.
			eqIdx > 2 ifTrue: [
				idStr := line copyFrom: 2 to: eqIdx - 1.
				(idStr allSatisfy: #isDigit) ifTrue: [
					rhs := line copyFrom: eqIdx + 3 to: line size.
					typeIdsByName keysAndValuesDo: [ :leaf :typeIds |
						typeIds do: [ :tid |
							rhs = ('!{!' , tid , ', !' , tid , ', i64 0}') ifTrue: [
								(tagIdsByName at: leaf) add: idStr ] ] ] ] ] ] ].

	vmHotIds := tagIdsByName at: 'vm_hot_state'.
	forbiddenIds := (tagIdsByName at: 'stack_frame')
		                union: ((tagIdsByName at: 'spur_header')
				                 union: ((tagIdsByName at: 'spur_payload')
						                  union: (tagIdsByName at: 'spur_method_literal'))).
	self assert: vmHotIds isNotEmpty description: 'Expected vm_hot_state TBAA access tag'.

	invCount := 0.
	irString linesDo: [ :rawLine |
		| line |
		line := rawLine trimBoth.
		(line includesSubstring: '!invariant.load') ifTrue: [
			| tbaaMarker tbaaIdx idEnd tbaaId |
			invCount := invCount + 1.
			self
				deny: (line includesSubstring: 'load volatile')
				description: 'Volatile load must never carry !invariant.load: ' , line.
			self
				deny: (line includesSubstring: '%vm_limp')
				description: '%vm_limp load must never carry !invariant.load: ' , line.
			tbaaMarker := ', !tbaa !'.
			tbaaIdx := line findString: tbaaMarker startingAt: 1.
			self
				assert: tbaaIdx > 0
				description: '!invariant.load must carry vm_hot_state !tbaa: ' , line.
			idEnd := tbaaIdx + tbaaMarker size.
			[ idEnd <= line size and: [ (line at: idEnd) isDigit ] ] whileTrue: [
				idEnd := idEnd + 1 ].
			tbaaId := line copyFrom: tbaaIdx + tbaaMarker size to: idEnd - 1.
			self
				assert: (vmHotIds includes: tbaaId)
				description: '!invariant.load must only appear on vm_hot_state loads, got: ' , line.
			self
				deny: (forbiddenIds includes: tbaaId)
				description: '!invariant.load forbidden on stack_frame/spur_header/spur_payload: ' , line ] ].

	self
		assert: invCount >= minCount
		description: 'Expected at least ' , minCount asString , ' sound !invariant.load sites, found ' , invCount asString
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
		"Soundness: !invariant.load ONLY on immutable vm_hot_state constants, entry @llvm.assume, !range on FoxIFrameHasContext, and single TBAA root"
		self assertSoundInvariantLoadsInIr: ir expectMinCount: 3.
		self assertEntryAssumeNonNullAndAlignedInIr: ir.
		self assert: (ir includesSubstring: '!range !').
		self assert: (ir includesSubstring: '!{i8 0, i8 2}').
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
		self assertSoundInvariantLoadsInIr: ir expectMinCount: 12.
		self assertEntryAssumeNonNullAndAlignedInIr: ir.
		self assert: (ir includesSubstring: '!{i8 0, i8 2}').
		self assert: (ir includesSubstring: (targetName = 'wasm64'
				  ifTrue: [ 'declare i32 @llvmir_aot_is_bitxor_sel(ptr captures(none), i64) cold noinline memory(readwrite, argmem: none)' ]
				  ifFalse: [ 'declare preserve_mostcc i32 @llvmir_aot_is_bitxor_sel(ptr captures(none), i64) cold noinline nounwind memory(readwrite, argmem: none)' ])).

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

	| cls addCm subCm mulCm addIr subIr mulIr engine wasEnabled insts |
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
	wasEnabled := engine isEnabled.
	insts := OrderedCollection new.
	[
		| obj maxV minV |
		engine enable.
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
			[ engine enable: wasEnabled ] on: Error do: [ :ignore | ].
			engine uninstallSystemHooks ]
]

{ #category : 'tests' }
LLVMIRMetadataAndIntrinsicsTest >> testSoundRuntimeABIMetadataAndHelperMemoryAttributes [
	"Verify sound !invariant.load on vm->aotEpochPtr (never *aotEpochPtr!), sound !range on vm->aotSelFlags (never !invariant.load!), and sound helper memory(...) attributes across native and Wasm targets."

	| layout nativeMod wasmMod fn entry b vm epPtr epVal selFlags nativeIr wasmIr |
	layout := LLVMTargetLayout defaultNativeX86_64WithJIT.

	nativeMod := LLVMModule named: 'abi_soundness_native'.
	nativeMod targetTriple: 'x86_64-unknown-linux-gnu'.
	nativeMod preserveMostColdHelpers: true.
	wasmMod := LLVMModule named: 'abi_soundness_wasm'.
	wasmMod targetTriple: 'wasm64-unknown-emscripten'.

	{ nativeMod. wasmMod } do: [ :mod |
		LLVMAOTRuntimeABI declareIsBitXorSelOn: mod.
		LLVMAOTRuntimeABI declareVerifyKselOn: mod.
		LLVMAOTRuntimeABI declareTryAdoptWordCiOn: mod.
		LLVMAOTRuntimeABI declareAotEventsOn: mod.
		LLVMAOTRuntimeABI declareAotSendMissOn: mod.
		LLVMAOTRuntimeABI declareAotPrimOn: mod.
		LLVMAOTRuntimeABI declareGenericOn: mod.
		LLVMAOTRuntimeABI declareOverflowOn: mod.
		LLVMAOTRuntimeABI declareArithMixedOn: mod.
		LLVMAOTRuntimeABI declareFloatBoxOn: mod.
		LLVMAOTRuntimeABI declareExecMethodOn: mod.
		LLVMAOTRuntimeABI declareReturnOn: mod.
		LLVMAOTRuntimeABI declareAotTierupJitOn: mod.
		LLVMAOTRuntimeABI declareContextIvarOn: mod.
		LLVMAOTRuntimeABI declareMarryThisContextOn: mod.
		LLVMAOTRuntimeABI declareMarryForClosureOn: mod.
		LLVMAOTRuntimeABI declareExecE0On: mod hasJit: true e0CC: #ghccc.

		fn := mod
			      defineFunction: 'test_epoch_and_selflags'
			      returnType: LLVMType i64
			      paramTypes: { LLVMType ptr }
			      paramNames: #( 'vm' )
			      attributes: ((LLVMAOTRuntimeABI isWasmModule: mod)
					       ifTrue: [ '' ]
					       ifFalse: [ 'nounwind' ]).
		vm := fn argumentAt: 1.
		entry := fn appendBlock: 'entry'.
		b := LLVMIRBuilder new.
		b positionAtEnd: entry.
		b assumeNonNull: vm.
		b assumeAligned: vm align: 8.
		epPtr := LLVMAOTRuntimeABI emitLoadAotEpochPtrOn: b vm: vm layout: layout.
		"Dereferencing *aotEpochPtr MUST be non-invariant because g_aot_epoch increments on invalidation."
		epVal := b load: LLVMType i64 from: epPtr align: 8 tbaa: mod tbaaVmHotStateId.
		selFlags := LLVMAOTRuntimeABI emitLoadAotSelFlagsOn: b vm: vm layout: layout.
		b ret: (b add: epVal and: (b zext: selFlags to: LLVMType i64)) ].

	nativeIr := nativeMod printIR.
	wasmIr := wasmMod printIR.

	"1. Sound memory(...) on llvmir_aot_is_bitxor_sel: NOT memory(read), YES memory(readwrite, argmem: none), preserve_mostcc on native only."
	self assert: (nativeIr includesSubstring:
		 'declare preserve_mostcc i32 @llvmir_aot_is_bitxor_sel(ptr captures(none), i64) cold noinline nounwind memory(readwrite, argmem: none)').
	self assert: (wasmIr includesSubstring:
		 'declare i32 @llvmir_aot_is_bitxor_sel(ptr captures(none), i64) cold noinline memory(readwrite, argmem: none)').
	self deny: (nativeIr includesSubstring: 'memory(read)').
	self deny: (wasmIr includesSubstring: 'memory(read)').
	self deny: (wasmIr includesSubstring: 'nounwind').

	"2. All mutating/GC helpers MUST remain memory-unconstrained (no memory(...) clause on their declare lines)."
	#(
		'llvmir_aot_verify_ksel'
		'llvmir_aot_try_adopt_word_ci'
		'llvmir_rt_aot_events'
		'llvmir_rt_aot_send_miss'
		'llvmir_rt_aot_prim'
		'llvmir_rt_generic'
		'llvmir_rt_overflow'
		'llvmir_rt_arith_mixed'
		'llvmir_rt_float_box'
		'llvmir_rt_exec_method'
		'llvmir_rt_return'
		'llvmir_rt_aot_tierup_jit'
		'llvmir_rt_context_ivar'
		'llvmir_rt_marry_this_context'
		'llvmir_rt_marry_for_closure'
		'llvmir_aot_exec_e0' ) do: [ :helperName |
		| declLine |
		declLine := nativeMod declarations
			            detect: [ :ln | ln includesSubstring: '@' , helperName , '(' ]
			            ifNone: [ nil ].
		self assert: declLine notNil description: 'Missing declaration for ' , helperName.
		self
			deny: (declLine includesSubstring: 'memory(')
			description: 'Mutating/GC helper must not restrict memory(...): ' , declLine ].

	"3. Exactly 1 !invariant.load (vm->aotEpochPtr pointer), ZERO !invariant.load on *aotEpochPtr or vm->aotSelFlags, and !range [0, 65536) on aotSelFlags."
	self assertSoundInvariantLoadsInIr: nativeIr expectMinCount: 1.
	self assert: (self countOccurrencesOf: '!invariant.load' in: nativeIr) equals: 1.
	self assert: (nativeIr includesSubstring: 'load ptr, ptr %gep').
	self assert: (nativeIr includesSubstring: '!{i32 0, i32 65536}').
	nativeIr linesDo: [ :rawLine |
		| ln |
		ln := rawLine trimBoth.
		(ln includesSubstring: 'load i64, ptr ') ifTrue: [
			self
				deny: (ln includesSubstring: '!invariant.load')
				description: '*aotEpochPtr dereference must never carry !invariant.load: ' , ln ].
		(ln includesSubstring: 'load i32, ptr ') ifTrue: [
			self
				deny: (ln includesSubstring: '!invariant.load')
				description: 'vm->aotSelFlags load must never carry !invariant.load: ' , ln.
			self
				assert: (ln includesSubstring: ', !range !')
				description: 'vm->aotSelFlags load must carry !range metadata: ' , ln ] ].

	self
		verifyIRWithOptAndLlc: nativeIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'abi_soundness_native'.
	self
		verifyIRWithOptAndLlc: wasmIr
		triples: #( 'wasm64-unknown-emscripten' )
		label: 'abi_soundness_wasm'
]

{ #category : 'tests' }
LLVMIRMetadataAndIntrinsicsTest >> testBranchlessConditionalJumpsEmitUnpredictableOnlyOnUserBranches [
	"Verify <llvmBranchless> attaches !unpredictable ONLY to user SistaV1 conditional jump branches (never to boolean type guards or loop safepoints), and emits zero !unpredictable when absent."

	| cls normalCm branchlessCm normalIr branchlessIr unpredCount specRecord spec specIr |
	cls := self newTempClassNamed: #LLVMBranchlessJumpFixture slots: #(  ).
	normalCm := cls compiler
		            source: 'selectVal: x flag: flag
	^ flag
		ifTrue: [ x + 1 ]
		ifFalse: [ x - 1 ]';
		            compile.
	branchlessCm := cls compiler
		                source: 'selectValBranchless: x flag: flag
	<llvmBranchless>
	^ flag
		ifTrue: [ x + 1 ]
		ifFalse: [ x - 1 ]';
		                compile.

	normalIr := (LLVMAOTSliceLowering lowerMethod: normalCm) irString.
	branchlessIr := (LLVMAOTSliceLowering lowerMethod: branchlessCm) irString.

	self deny: (normalIr includesSubstring: '!unpredictable').
	self assert: (branchlessIr includesSubstring: '!unpredictable !').

	unpredCount := 0.
	branchlessIr linesDo: [ :rawLine |
		| ln |
		ln := rawLine trimBoth.
		(ln includesSubstring: '!unpredictable') ifTrue: [
			unpredCount := unpredCount + 1.
			self
				assert: (ln includesSubstring: ', label %cj_chk')
				description: '!unpredictable must only attach to user conditional jump branches: ' , ln.
			self
				deny: (ln includesSubstring: '!prof')
				description: 'User !unpredictable branch must not mix with !prof guard weights: ' , ln ].
		(ln includesSubstring: 'label %bail_pc_') ifTrue: [
			self
				deny: (ln includesSubstring: '!unpredictable')
				description: 'Guard/bail branch must never carry !unpredictable: ' , ln ] ].
	self assert: unpredCount >= 1.

	"Also verify offline LLVMAOTMethodSpec with branchless: true"
	specRecord := Dictionary new
		              at: 'id' put: 'm000_bl';
		              at: 'name' put: 'LLVMBranchlessJumpFixture>>#selectVal:flag:';
		              at: 'class' put: 'LLVMBranchlessJumpFixture';
		              at: 'is_class_side' put: false;
		              at: 'selector' put: 'selectVal:flag:';
		              at: 'header_oop' put: (LLVMAOTRuntimeABI hex64: (LLVMAOTFrameModel headerOopForMethod: normalCm));
		              at: 'bc_start' put: (LLVMAOTFrameModel bcStartForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: normalCm));
		              at: 'num_args' put: normalCm numArgs;
		              at: 'num_temps' put: normalCm numTemps;
		              at: 'num_literals' put: normalCm numLiterals;
		              at: 'bytecodes' put: ((normalCm initialPC to: normalCm endPC) collect: [ :i | normalCm at: i ]) asArray;
		              at: 'branchless' put: true;
		              yourself.
	specRecord
		at: 'fnv1a_64'
		put: (LLVMAOTRuntimeABI hex64: (LLVMAOTRuntimeABI
				  fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: normalCm)
				  bytecodes: (specRecord at: 'bytecodes') asByteArray)).
	spec := LLVMAOTMethodSpec fromProfileRecord: specRecord.
	specIr := (LLVMAOTSliceLowering lowerMethod: spec) irString.
	self assert: (specIr includesSubstring: '!unpredictable !').

	self
		verifyIRWithOptAndLlc: branchlessIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' )
		label: 'branchless_cond_jump'
]

{ #category : 'tests' }
LLVMIRMetadataAndIntrinsicsTest >> testRealLoweredKnownSendRangeAndSpeculativeEpochInvariantLoad [
	"Verify real lowered known-send IR carries `!range !{i32 0, i32 65536}` on `vm->aotSelFlags` (and no `!invariant.load`), and real lowered speculative IR carries `!invariant.load` on `vm->aotEpochPtr` (and NEVER on `*aotEpochPtr`)."

	| cls layout ksCm specCm ksArt ksIr foundSelFlagsRange dec sendPc callee litHash site specArt specIr epOffToken epGepReg epPtrReg foundEpochPtrLoad foundEpochValLoad triples |
	layout := LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	cls := self newTempClassNamed: #LLVMRealLoweredAbiMetaFixture slots: #(  ).
	cls compile: 'ksMin: a with: b ^ a min: b'.
	cls compile: 'specAbs: x ^ x abs'.
	ksCm := cls >> #ksMin:with:.
	specCm := cls >> #specAbs:.

	"1. Real lowered known-send IR: vm->aotSelFlags load must carry !tbaa + !range !{i32 0, i32 65536} and NO !invariant.load"
	ksArt := (LLVMAOTSliceLowering new
		          targetLayout: layout;
		          yourself) lowerMethod: ksCm.
	ksIr := ksArt irString.
	self assert: (ksIr includesSubstring: '!{i32 0, i32 65536}').
	self assertSoundInvariantLoadsInIr: ksIr expectMinCount: 3.
	foundSelFlagsRange := false.
	ksIr linesDo: [ :rawLine |
		| ln |
		ln := rawLine trimBoth.
		((ln includesSubstring: 'load i32, ptr ') and: [ ln includesSubstring: ', !range !' ]) ifTrue: [
			foundSelFlagsRange := true.
			self assert: (ln includesSubstring: ', !tbaa !').
			self deny: (ln includesSubstring: '!invariant.load') ] ].
	self
		assert: foundSelFlagsRange
		description: 'Expected real lowered known-send IR to emit !range on vm->aotSelFlags i32 load'.

	"2. Real lowered speculative IR: vm->aotEpochPtr load must carry !invariant.load, while *aotEpochPtr dereference must NOT"
	dec := LLVMSistaDecoder decodeMethod: specCm.
	sendPc := (dec instructions detect: [ :ins |
		           ((ins opcode between: 128 and: 175) or: [ ins opcode = 234 ]) and: [
			           (specCm literalAt: ins sendLiteralIndex + 1) == #abs ] ]) pc.
	callee := SmallInteger lookupSelector: #abs.
	litHash := LLVMAOTRuntimeABI literalHashForMethod: callee.
	site := LLVMOrcPicSite fromPrimitiveTuple: { sendPc. 0. 1. 1. 0. 0. 0. 0. litHash }.
	site resolvedCalleeMethod: callee.
	specArt := (LLVMAOTSliceLowering new
		            targetLayout: layout;
		            picFeedback: (Dictionary new at: sendPc put: site; yourself);
		            speculativeEpoch: 19;
		            yourself) lowerMethod: specCm.
	specIr := specArt irString.
	self assert: specArt usedSpeculation.
	self assertSoundInvariantLoadsInIr: specIr expectMinCount: 4.

	epOffToken := 'getelementptr inbounds i8, ptr %vm, i64 ' , layout offAotEpochPtr asString.
	epGepReg := nil.
	epPtrReg := nil.
	foundEpochPtrLoad := false.
	foundEpochValLoad := false.
	specIr linesDo: [ :rawLine |
		| ln eqIdx |
		ln := rawLine trimBoth.
		(epGepReg isNil and: [ ln includesSubstring: epOffToken ]) ifTrue: [
			eqIdx := ln findString: ' = ' startingAt: 1.
			eqIdx > 1 ifTrue: [ epGepReg := ln copyFrom: 1 to: eqIdx - 1 ] ].
		(epGepReg notNil and: [ ln includesSubstring: 'load ptr, ptr ' , epGepReg , ',' ]) ifTrue: [
			foundEpochPtrLoad := true.
			self assert: (ln includesSubstring: ', !tbaa !').
			self assert: (ln includesSubstring: ', !invariant.load !').
			eqIdx := ln findString: ' = ' startingAt: 1.
			eqIdx > 1 ifTrue: [ epPtrReg := ln copyFrom: 1 to: eqIdx - 1 ] ].
		(epPtrReg notNil and: [ ln includesSubstring: 'load i64, ptr ' , epPtrReg , ',' ]) ifTrue: [
			foundEpochValLoad := true.
			self assert: (ln includesSubstring: ', !tbaa !').
			self
				deny: (ln includesSubstring: '!invariant.load')
				description: '*aotEpochPtr dereference must NEVER carry !invariant.load: ' , ln ] ].
	self assert: foundEpochPtrLoad description: 'Expected !invariant.load on vm->aotEpochPtr in speculative IR'.
	self assert: foundEpochValLoad description: 'Expected non-invariant load i64 on *aotEpochPtr in speculative IR'.

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	self verifyIRWithOptAndLlc: ksIr triples: triples label: 'real_ks_selflags_range'.
	self verifyIRWithOptAndLlc: specIr triples: triples label: 'real_spec_epoch_inv'
]

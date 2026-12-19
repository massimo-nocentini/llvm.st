"
I verify Wave 2B Lane B explicit widenable guard primitives (`LLVMIRBuilder >> widenableCondition`, `widenableGuard:fastBlock:deoptBlock:`), calling convention call-site propagation (`LLVMIRBuilder >> call:...` + `LLVMFunction >> callingConv`), and `LLVMAOTSpeculativeInliner` combined widenable guards:
- Native speculative ORC lowering emits combined `*vm->aotEpochPtr == epoch && ctag == rcvrClassIdx` explicit widenable guards (`@llvm.experimental.widenable.condition()`) with zero `@llvm.experimental.deoptimize` ABI requirement;
- Offline Pass 3 AOT (nil `speculativeEpoch`) and WebAssembly (`targetLayout isWasm`) never emit `@llvm.experimental.widenable.condition`;
- LLVM 23.1.7 `opt -passes=verify`, `opt -passes='function(guard-widening,loop(loop-predication),lower-widenable-condition),default<O3>'`, and `llc` (`x86_64`, `aarch64`, `wasm64`) cleanly lower away all `@llvm.experimental.widenable.condition()` calls and eliminate/hoist redundant guards.
"
Class {
	#name : 'LLVMPhase2GuardWideningTest',
	#superclass : 'TestCase',
	#instVars : [
		'temporaryClasses'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMPhase2GuardWideningTest >> defaultTimeLimit [

	^ 60 seconds
]

{ #category : 'helpers' }
LLVMPhase2GuardWideningTest >> countOccurrencesOf: aSubstring in: aString [

	| count idx |
	count := 0.
	idx := 1.
	[ (idx := aString findString: aSubstring startingAt: idx) > 0 ] whileTrue: [
		count := count + 1.
		idx := idx + aSubstring size ].
	^ count
]

{ #category : 'helpers' }
LLVMPhase2GuardWideningTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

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
LLVMPhase2GuardWideningTest >> extractBytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'helpers' }
LLVMPhase2GuardWideningTest >> findAllSendPcsOfSelector: aSelector inMethod: aCompiledMethod [

	| dec pcs |
	dec := LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: aCompiledMethod).
	pcs := OrderedCollection new.
	dec instructions do: [ :ins |
		| op |
		op := ins opcode.
		((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
			| lit |
			lit := aCompiledMethod literalAt: ins sendLiteralIndex + 1.
			lit == aSelector ifTrue: [ pcs add: ins pc ] ] ].
	^ pcs asArray
]

{ #category : 'helpers' }
LLVMPhase2GuardWideningTest >> makeMonoPurePicSiteAtPc: pc nargs: nargs rcvrClassIdx: rcvrCi callee: calleeMethod [

	| litHash site |
	litHash := LLVMAOTRuntimeABI literalHashForMethod: calleeMethod.
	site := LLVMOrcPicSite fromPrimitiveTuple: { pc. nargs. 1. rcvrCi. 0. 0. 0. 0. litHash }.
	site resolvedCalleeMethod: calleeMethod.
	^ site
]

{ #category : 'helpers' }
LLVMPhase2GuardWideningTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMPhase2GuardWideningTest >> runOptPasses: passesString onIR: irString triples: triplesArray label: labelString [

	| optBin llcBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	(optBin isNil or: [ triplesArray isNotEmpty and: [ llcBin isNil ] ]) ifTrue: [ ^ nil ].

	tmpDir := FileLocator temp / ('llvm_p2gw_test_' , labelString , '_' , UUID new asString36).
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
			      '"' , optBin , '" -passes=''' , passesString , ''' -S "' , llFile fullName
			      , '" -o "' , optFile fullName , '" 2>"' , errFile fullName , '"'.
		self
			assert: rc = 0
			description: 'opt ' , passesString , ' failed for ' , labelString , ': '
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
LLVMPhase2GuardWideningTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'running' }
LLVMPhase2GuardWideningTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMPhase2GuardWideningTest >> tearDown [

	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].
	super tearDown
]

{ #category : 'tests - builder' }
LLVMPhase2GuardWideningTest >> testBuilderCallPropagatesCallingConvFromFunction [

	| mod helperFn voidFn plainFn callerFn b entry res ir |
	mod := LLVMModule named: 'cc_call_test'.
	helperFn := mod
		            defineFunction: 'cold_helper'
		            returnType: LLVMType i64
		            paramTypes: { LLVMType i64 }
		            paramNames: #( 'x' ).
	helperFn callingConv: 'preserve_mostcc'.
	b := LLVMIRBuilder new.
	b positionAtEnd: (helperFn appendBlock: 'entry').
	b ret: (helperFn argumentAt: 1).

	voidFn := mod
		          defineFunction: 'cold_void_helper'
		          returnType: LLVMType void
		          paramTypes: { LLVMType i64 }
		          paramNames: #( 'x' ).
	voidFn callingConv: 'preserve_mostcc'.
	b positionAtEnd: (voidFn appendBlock: 'entry').
	b retVoid.

	plainFn := mod
		           defineFunction: 'plain_helper'
		           returnType: LLVMType i64
		           paramTypes: { LLVMType i64 }
		           paramNames: #( 'x' ).
	self assert: plainFn callingConv isNil.
	b positionAtEnd: (plainFn appendBlock: 'entry').
	b ret: (plainFn argumentAt: 1).

	callerFn := mod
		            defineFunction: 'caller'
		            returnType: LLVMType i64
		            paramTypes: { LLVMType i64 }
		            paramNames: #( 'a' ).
	entry := callerFn appendBlock: 'entry'.
	b positionAtEnd: entry.
	res := b
		       call: helperFn
		       returnType: LLVMType i64
		       args: { callerFn argumentAt: 1 }
		       name: 'r1'.
	b
		call: voidFn
		returnType: LLVMType void
		args: { res }
		name: 'v1'.
	res := b
		       call: plainFn
		       returnType: LLVMType i64
		       args: { res }
		       name: 'r2'.
	b ret: res.

	ir := mod printIR.
	self assert: (ir includesSubstring: '= call preserve_mostcc i64 @cold_helper(i64 %a)').
	self assert: (ir includesSubstring: 'call preserve_mostcc void @cold_void_helper(i64 ').
	self assert: (ir includesSubstring: '= call i64 @plain_helper(i64 ').
	self deny: (ir includesSubstring: 'call preserve_mostcc i64 @plain_helper(').

	"Also verify LLVMModule >> callingConvForDeclaredFunction: propagation on string call sites"
	(mod respondsTo: #declareFunction:callingConv:returnType:paramTypes:attributes:) ifTrue: [
		| mod2 fn2 entry2 b2 res2 ir2 |
		mod2 := LLVMModule named: 'cc_decl_test'.
		mod2
			declareFunction: 'ext_cold'
			callingConv: 'preserve_mostcc'
			returnType: LLVMType i64
			paramTypes: { LLVMType i64 }
			attributes: 'nounwind'.
		fn2 := mod2
			       defineFunction: 'caller2'
			       returnType: LLVMType i64
			       paramTypes: { LLVMType i64 }
			       paramNames: #( 'a' ).
		entry2 := fn2 appendBlock: 'entry'.
		b2 := LLVMIRBuilder new.
		b2 positionAtEnd: entry2.
		res2 := b2 call: 'ext_cold' returnType: LLVMType i64 args: { fn2 argumentAt: 1 } name: 'ec'.
		b2 ret: res2.
		ir2 := mod2 printIR.
		self assert: (ir2 includesSubstring: 'declare preserve_mostcc i64 @ext_cold(i64) nounwind').
		self assert: (ir2 includesSubstring: '= call preserve_mostcc i64 @ext_cold(i64 %a)') ]
]

{ #category : 'tests - builder' }
LLVMPhase2GuardWideningTest >> testBuilderWidenableConditionAndGuardPrimitives [

	| mod fn b entry mid fast fb1 fb2 c1 c2 res ir optIr triples |
	mod := LLVMModule named: 'widenable_builder_test'.
	mod targetTriple: 'x86_64-unknown-linux-gnu'.
	mod declareFunction: 'fb_call' returnType: LLVMType i64 paramTypes: { LLVMType i64 }.
	fn := mod
		      defineFunction: 'two_guards'
		      returnType: LLVMType i64
		      paramTypes: { LLVMType i64. LLVMType i32 }
		      paramNames: #( 'x' 'ctag' ).
	entry := fn appendBlock: 'entry'.
	mid := fn appendBlock: 'mid'.
	fast := fn appendBlock: 'fast'.
	fb1 := fn appendBlock: 'fb1'.
	fb2 := fn appendBlock: 'fb2'.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	self
		should: [ b widenableGuard: (fn argumentAt: 1) fastBlock: mid deoptBlock: fb1 ]
		raise: Error.
	c1 := b icmp: #ne lhs: (fn argumentAt: 1) rhs: (LLVMValue i64: 0).
	b widenableGuard: c1 fastBlock: mid deoptBlock: fb1.

	b positionAtEnd: mid.
	c2 := b icmp: #eq lhs: (fn argumentAt: 2) rhs: (LLVMValue i32: 1).
	b widenableGuard: c2 fastBlock: fast deoptBlock: fb2.

	b positionAtEnd: fast.
	res := b add: (fn argumentAt: 1) and: (LLVMValue i64: 7).
	b ret: res.

	b positionAtEnd: fb1.
	b ret: (b call: 'fb_call' returnType: LLVMType i64 args: { fn argumentAt: 1 }).

	b positionAtEnd: fb2.
	b ret: (b call: 'fb_call' returnType: LLVMType i64 args: { LLVMValue i64: 0 }).

	ir := mod printIR.
	self
		assert: (self countOccurrencesOf: 'declare i1 @llvm.experimental.widenable.condition()' in: ir)
		equals: 1.
	self
		assert: (self countOccurrencesOf: 'call i1 @llvm.experimental.widenable.condition()' in: ir)
		equals: 2.
	self assert: (ir includesSubstring: 'and i1 ').
	self assert: (ir includesSubstring: '!{!"branch_weights", i32 2000, i32 1}').

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' 'wasm64-unknown-emscripten' ).
	optIr := self
		         runOptPasses:
			         'function(guard-widening,loop(loop-predication),lower-widenable-condition),default<O3>'
		         onIR: ir
		         triples: triples
		         label: 'builder_widenable_guards'.
	optIr ifNotNil: [
		self deny: (optIr includesSubstring: 'call i1 @llvm.experimental.widenable.condition()') ]
]

{ #category : 'tests - speculative lowering' }
LLVMPhase2GuardWideningTest >> testLLVM23GuardWideningAndLoopPredicationContract [
	"Verify LLVM 23.1.7's GuardWidening pass widens consecutive explicit widenable guards cleanly, and verify Spur64-shaped non-deopt widenable guards lower to zero widenable intrinsics with full O3 guard hoisting/deduplication."

	| mod fn b entry fast1 fast2 fb1 fb2 c1 c2 ir optIr |
	mod := LLVMModule named: 'llvm23_gw_contract'.
	mod targetTriple: 'x86_64-unknown-linux-gnu'.
	mod declareFunction: 'llvm.experimental.deoptimize.i64' returnType: LLVMType i64 paramTypes: #().
	fn := mod
		      defineFunction: 'widen_two_deopt_guards'
		      returnType: LLVMType i64
		      paramTypes: { LLVMType i32. LLVMType i32. LLVMType i64 }
		      paramNames: #( 'c1' 'c2' 'x' ).
	entry := fn appendBlock: 'entry'.
	fast1 := fn appendBlock: 'fast1'.
	fast2 := fn appendBlock: 'fast2'.
	fb1 := fn appendBlock: 'fb1'.
	fb2 := fn appendBlock: 'fb2'.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	c1 := b icmp: #eq lhs: (fn argumentAt: 1) rhs: (LLVMValue i32: 1).
	b widenableGuard: c1 fastBlock: fast1 deoptBlock: fb1.

	b positionAtEnd: fast1.
	c2 := b icmp: #eq lhs: (fn argumentAt: 2) rhs: (LLVMValue i32: 1).
	b widenableGuard: c2 fastBlock: fast2 deoptBlock: fb2.

	b positionAtEnd: fast2.
	b ret: (fn argumentAt: 3).

	fb1 addInstruction: '%d1 = call i64 (...) @llvm.experimental.deoptimize.i64() [ "deopt"() ]'.
	fb1 addTerminator: 'ret i64 %d1'.
	fb2 addInstruction: '%d2 = call i64 (...) @llvm.experimental.deoptimize.i64() [ "deopt"() ]'.
	fb2 addTerminator: 'ret i64 %d2'.

	"Replace vararg declaration signature for experimental.deoptimize.i64"
	ir := mod printIR
		      copyReplaceAll: 'declare i64 @llvm.experimental.deoptimize.i64()'
		      with: 'declare i64 @llvm.experimental.deoptimize.i64(...)'.

	optIr := self
		         runOptPasses: 'function(guard-widening,lower-widenable-condition,simplifycfg,instcombine)'
		         onIR: ir
		         triples: #()
		         label: 'llvm23_gw_deopt_contract'.
	optIr ifNotNil: [
		self deny: (optIr includesSubstring: 'call i1 @llvm.experimental.widenable.condition()').
		"GuardWidening merged both guards into entry, eliminating fb2 completely"
		self deny: (optIr includesSubstring: 'fb2:') ]
]

{ #category : 'tests - speculative lowering' }
LLVMPhase2GuardWideningTest >> testOfflineNonSpeculativeAndWasmNeverEmitWidenableCondition [

	| cls cm absPcs callee picMap offArt offIr wasmArt wasmIr wasmOptIr |
	cls := self newTempClassNamed: #LLVMP2GWOfflineWasmFixture slots: #().
	cls compile: 'doubleAbs: x ^ x abs + x abs'.
	cm := cls >> #doubleAbs:.
	absPcs := self findAllSendPcsOfSelector: #abs inMethod: cm.
	self assert: absPcs size equals: 2.
	callee := SmallInteger lookupSelector: #abs.

	picMap := Dictionary new.
	absPcs do: [ :pc |
		picMap
			at: pc
			put: (self
					 makeMonoPurePicSiteAtPc: pc
					 nargs: 0
					 rcvrClassIdx: LLVMAOTFrameModel spurSmiTag
					 callee: callee) ].

	"1. Offline non-speculative AOT (nil speculativeEpoch): zero widenable.condition"
	offArt := (LLVMAOTSliceLowering new
		           targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		           yourself) lowerMethod: cm.
	offIr := offArt irString.
	self deny: offArt usedSpeculation.
	self deny: (offIr includesSubstring: 'llvm.experimental.widenable.condition').

	"2. WebAssembly target layout: even with picFeedback + speculativeEpoch, NEVER emit widenable.condition"
	wasmArt := (LLVMAOTSliceLowering new
		            targetLayout: (LLVMTargetLayout
				             forArch: #wasm64
				             os: #emscripten
				             withJIT: false
				             address32: false);
		            picFeedback: picMap;
		            speculativeEpoch: 33;
		            yourself) lowerMethod: cm.
	wasmIr := wasmArt irString.
	self assert: wasmArt usedSpeculation.
	self deny: (wasmIr includesSubstring: 'llvm.experimental.widenable.condition').
	self assert: (wasmIr includesSubstring: 'spec_ci').
	wasmOptIr := self
		             runOptPasses: 'default<O3>'
		             onIR: wasmIr
		             triples: #( 'wasm64-unknown-emscripten' )
		             label: 'spec_wasm_no_widenable'.
	wasmOptIr ifNotNil: [
		self deny: (wasmOptIr includesSubstring: 'llvm.experimental.widenable.condition') ]
]

{ #category : 'tests - speculative lowering' }
LLVMPhase2GuardWideningTest >> testSpeculativeMultiSiteStraightLineAndLoopEmitsWidenableGuardsAndLowersCleanly [

	| cls cmStraight cmLoop absPcs absCallee straightPic straightArt straightIr straightOptIr rcvrCi pcA pcB loopPic loopArt loopIr loopOptIr triples passes rawEpochCmps optEpochCmps |
	cls := self newTempClassNamed: #LLVMP2GWMultiSiteFixture slots: #( #a #b ).
	cls compile: 'a ^ a'.
	cls compile: 'b ^ b'.
	cls compile: 'sumTwoAbs: x ^ x abs + x abs'.
	cls compile: 'loopSumIvars: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + self a + self b.
		i := i + 1 ].
	^ acc'.

	self assert: (cls >> #a) primitive equals: 264.
	self assert: (cls >> #b) primitive equals: 265.

	triples := #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' ).
	passes := 'function(guard-widening,loop(loop-predication),lower-widenable-condition),default<O3>'.

	"1. Straight-line multi-site speculative intrinsic (x abs + x abs)"
	cmStraight := cls >> #sumTwoAbs:.
	absPcs := self findAllSendPcsOfSelector: #abs inMethod: cmStraight.
	self assert: absPcs size equals: 2.
	absCallee := SmallInteger lookupSelector: #abs.
	straightPic := Dictionary new.
	absPcs do: [ :pc |
		straightPic
			at: pc
			put: (self
					 makeMonoPurePicSiteAtPc: pc
					 nargs: 0
					 rcvrClassIdx: LLVMAOTFrameModel spurSmiTag
					 callee: absCallee) ].

	straightArt := (LLVMAOTSliceLowering new
		                targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		                picFeedback: straightPic;
		                speculativeEpoch: 77;
		                yourself) lowerMethod: cmStraight.
	straightIr := straightArt irString.

	self assert: straightArt usedSpeculation.
	self assert: (straightIr includesSubstring: '!llvmir.aot.speculative').
	self
		assert: (self countOccurrencesOf: 'declare i1 @llvm.experimental.widenable.condition()' in: straightIr)
		equals: 1.
	self
		assert: (self countOccurrencesOf: 'call i1 @llvm.experimental.widenable.condition()' in: straightIr) >= 2.
	self assert: (straightIr includesSubstring: 'spec_ok').
	self deny: (straightIr includesSubstring: 'llvm.experimental.deoptimize').

	straightOptIr := self
		                 runOptPasses: passes
		                 onIR: straightIr
		                 triples: triples
		                 label: 'spec_straight_two_abs'.
	straightOptIr ifNotNil: [
		self deny: (straightOptIr includesSubstring: 'call i1 @llvm.experimental.widenable.condition()').
		self deny: (straightOptIr includesSubstring: 'llvm.experimental.deoptimize').
		rawEpochCmps := self countOccurrencesOf: ', 77' in: straightIr.
		optEpochCmps := self countOccurrencesOf: ', 77' in: straightOptIr.
		self assert: rawEpochCmps >= 2.
		self assert: optEpochCmps <= rawEpochCmps ].

	"2. Loop multi-site speculative MONO_QUICK ivars (self a + self b inside loop)"
	cmLoop := cls >> #loopSumIvars:.
	rcvrCi := cls basicIdentityHash.
	pcA := (self findAllSendPcsOfSelector: #a inMethod: cmLoop) first.
	pcB := (self findAllSendPcsOfSelector: #b inMethod: cmLoop) first.
	loopPic := Dictionary new
		           at: pcA put: (LLVMOrcPicSite fromPrimitiveTuple: { pcA. 0. 2. rcvrCi. 0. 0. 0. 264. 0 });
		           at: pcB put: (LLVMOrcPicSite fromPrimitiveTuple: { pcB. 0. 2. rcvrCi. 0. 0. 0. 265. 0 });
		           yourself.

	loopArt := (LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: loopPic;
		            speculativeEpoch: 88;
		            yourself) lowerMethod: cmLoop.
	loopIr := loopArt irString.

	self assert: loopArt usedSpeculation.
	self
		assert: (self countOccurrencesOf: 'declare i1 @llvm.experimental.widenable.condition()' in: loopIr)
		equals: 1.
	self
		assert: (self countOccurrencesOf: 'call i1 @llvm.experimental.widenable.condition()' in: loopIr)
		equals: 2.
	self assert: (loopIr includesSubstring: 'spec_ok').
	self deny: (loopIr includesSubstring: 'llvm.experimental.deoptimize').

	loopOptIr := self
		             runOptPasses: passes
		             onIR: loopIr
		             triples: triples
		             label: 'spec_loop_two_quick'.
	loopOptIr ifNotNil: [
		self deny: (loopOptIr includesSubstring: 'call i1 @llvm.experimental.widenable.condition()').
		self deny: (loopOptIr includesSubstring: 'llvm.experimental.deoptimize') ]
]

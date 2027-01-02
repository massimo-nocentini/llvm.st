"
I verify the `llvm.st` Frontend Performance Pack (`Pack 3`):
- Workstream A: `LLVMIRBuilder` `inbounds nuw` byte/typed GEPs, `shl nuw nsw` / `shl nuw` / `shl nsw`, `sub nuw nsw`, `or disjoint`, and `usubSat64:and:`, plus shared `LLVMAOTRuntimeABI` Spur64 collection length (`@llvm.umax.i64` + `sub nuw nsw` canonicalizing to `@llvm.usub.sat.i64` under `opt -O3` and saturating malformed `ns = 0, odd > 0` headers to `0`), payload element pointer, 1-based SmallInteger index unboxing, and disjoint-OR immediate tagging across all 6 `LLVM-AOT` collection/tagging emitters, `llc -O3` x86-64 indexed addressing-mode folding, non-`nuw` `%vm`/`%fp`/`%sp`/`-8` GEP preservation, and 0-error `LLVMIRVerifier` validation across `x86_64`, `aarch64`, and `wasm64`;
- Workstream B1: lazy 5th disjoint Spur64 TBAA leaf `spur_method_literal` (`LLVMModule >> tbaaSpurMethodLiteralId`) keeping `ensureSpur64TbaaTree` at 11 baseline metadata nodes, retagging all `CompiledMethod` / `CompiledBlock` header (`+8`) and literal-frame (`literalByteOffset:`) loads across all `LLVM-AOT` emitters while keeping `Association` `value` loads/stores (`+16`) on `spur_payload`, forbidding `!invariant.load` on `spur_method_literal`, and proving `opt -passes='default<O3>'` loop hoisting across `!spur_payload` stores;
- Workstream B2: `isUffiStub` separation on `LLVMAOTCompiledArtifact` & `LLVMOrcInstalledMethod` and opt-in `foldImmediateLiterals` (default `false` preserving `become:` survival, opt-in `true` folding signed two's-complement 64-bit `SmallInteger` / `Character` / `SmallFloat64` literals with `LLVMIR_AOT_FLAG_LIT_KEYED = 32` while excluding `staticBatchMode` / Wasm / `forceBail`, disambiguating live twin-bytecode methods, surviving `retireInstalledUffiMethods`, upgrading `-O1 -> -O3`, and invalidating subsequent sends after `objectAt:put:` literal mutation).
"
Class {
	#name : 'LLVMFrontendPerformancePackTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasAutoCompileOnIdle',
		'wasUseSpeculative',
		'wasTwoTier',
		'wasAsync',
		'wasFoldImmediateLiterals'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> assertNoNuwOnVmFpSpOrNegativeGepsInIr: irString [

	irString linesDo: [ :rawLine |
		| line |
		line := rawLine trimBoth.
		(line includesSubstring: 'getelementptr inbounds nuw') ifTrue: [
			self
				deny: (line includesSubstring: 'ptr %vm,')
				description: '%vm GEP must keep non-nuw getelementptr inbounds: ' , line.
			self
				deny: (line includesSubstring: 'ptr %fp,')
				description: '%fp GEP must keep non-nuw getelementptr inbounds: ' , line.
			self
				deny: (line includesSubstring: 'ptr %sp,')
				description: '%sp GEP must keep non-nuw getelementptr inbounds: ' , line.
			self
				deny: (line includesSubstring: 'ptr %sp_base')
				description: '%sp_base GEP must keep non-nuw getelementptr inbounds: ' , line.
			self
				deny: (line includesSubstring: ', i64 -')
				description: 'Negative offset GEP must never carry nuw: ' , line ] ]
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> countOccurrencesOf: aSubstring in: aString [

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
LLVMFrontendPerformancePackTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

	| envVal pathEnv homeDir |
	envVal := [ OSEnvironment current at: envVarName ifAbsent: [ nil ] ]
		          on: Error
		          do: [ nil ].
	(envVal notNil and: [ envVal isNotEmpty and: [ envVal asFileReference isFile ] ]) ifTrue: [
		^ envVal ].
	pathEnv := [ OSEnvironment current at: 'PATH' ifAbsent: [ '' ] ]
		           on: Error
		           do: [ '' ].
	(pathEnv splitOn: $:) do: [ :dir |
		dir isNotEmpty ifTrue: [
			| candidate |
			candidate := dir asFileReference / toolName.
			candidate isFile ifTrue: [ ^ candidate fullName ] ] ].
	homeDir := [ OSEnvironment current at: 'HOME' ifAbsent: [ nil ] ]
		           on: Error
		           do: [ nil ].
	(homeDir notNil and: [ homeDir isNotEmpty ]) ifTrue: [
		#( 'llvm' 'llvm-23.1.7' ) do: [ :sub |
			| candidate |
			candidate := homeDir asFileReference / '.local' / 'opt' / sub / 'bin' / toolName.
			candidate isFile ifTrue: [ ^ candidate fullName ] ] ].
	^ nil
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> extractBytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> findSendPcOfSelector: aSelector inMethod: aCompiledMethod [

	| dec |
	dec := LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: aCompiledMethod).
	dec instructions do: [ :ins |
		| op |
		op := ins opcode.
		((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
			| lit |
			lit := aCompiledMethod literalAt: ins sendLiteralIndex + 1.
			lit == aSelector ifTrue: [ ^ ins pc ] ] ].
	self error: 'Could not locate literal send of #' , aSelector asString
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> newTempClassNamed: aSymbol slots: aSlotNamesArray [

	^ self newTempClassNamed: aSymbol superclass: Object slots: aSlotNamesArray
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> newTempClassNamed: aSymbol superclass: aSuperclass slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		[ old removeFromSystem ] on: Error do: [ :ignore | ] ].
	cls := (aSuperclass << aSymbol
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> runLlcAsmOnIr: irString triple: tripleString optFlag: optFlagString label: labelString [

	| optBin llcBin tmpDir llFile optFile asmFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	(optBin isNil or: [ llcBin isNil ]) ifTrue: [ ^ nil ].
	(Smalltalk globals includesKey: #LibC) ifFalse: [ ^ nil ].

	tmpDir := FileLocator temp / ('llvm_pack3_llc_' , labelString , '_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		llFile := tmpDir / 'in.ll'.
		optFile := tmpDir / 'opt.ll'.
		asmFile := tmpDir / 'out.s'.
		errFile := tmpDir / 'err.txt'.
		llFile writeStreamDo: [ :s | s nextPutAll: irString ].
		rc := self runShellCommand:
			      '"' , optBin , '" -passes=''default<O3>'' -S "' , llFile fullName
			      , '" -o "' , optFile fullName , '" 2>"' , errFile fullName , '"'.
		rc ifNil: [ ^ nil ].
		self
			assert: rc = 0
			description: 'opt -O3 failed for ' , labelString , ': '
				, (errFile exists ifTrue: [ errFile contents ] ifFalse: [ '' ]).
		rc := self runShellCommand:
			      '"' , llcBin , '" -mtriple=' , tripleString , ' ' , optFlagString
			      , ' -filetype=asm "' , optFile fullName , '" -o "' , asmFile fullName
			      , '" 2>"' , errFile fullName , '"'.
		self
			assert: rc = 0
			description: 'llc failed for ' , labelString , ': '
				, (errFile exists ifTrue: [ errFile contents ] ifFalse: [ '' ]).
		^ asmFile contents ]
		ensure: [ [ tmpDir ensureDeleteAll ] on: Error do: [ :ignore | ] ]
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> runOptO3OnIr: irString label: labelString [

	| optBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	optBin ifNil: [ ^ nil ].
	(Smalltalk globals includesKey: #LibC) ifFalse: [ ^ nil ].

	tmpDir := FileLocator temp / ('llvm_pack3_opt_' , labelString , '_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		llFile := tmpDir / 'in.ll'.
		optFile := tmpDir / 'opt.ll'.
		errFile := tmpDir / 'err.txt'.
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
		^ optFile contents ]
		ensure: [ [ tmpDir ensureDeleteAll ] on: Error do: [ :ignore | ] ]
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'running' }
LLVMFrontendPerformancePackTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isEnabled.
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasUseSpeculative := engine useSpeculativePicFeedback.
	wasTwoTier := engine twoTierPromotion.
	wasAsync := engine useAsyncCompile.
	wasFoldImmediateLiterals := (engine respondsTo: #foldImmediateLiterals)
		                            ifTrue: [ engine foldImmediateLiterals ]
		                            ifFalse: [ false ].
	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ] ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false.
	engine useSpeculativePicFeedback: true.
	engine twoTierPromotion: true.
	engine useAsyncCompile: false.
	(engine respondsTo: #foldImmediateLiterals:) ifTrue: [
		engine foldImmediateLiterals: false ]
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> tbaaTagIdsByLeafInIr: irString [

	| typeIdsByName tagIdsByName |
	typeIdsByName := Dictionary new.
	tagIdsByName := Dictionary new.
	#( 'vm_hot_state' 'stack_frame' 'spur_header' 'spur_payload' 'spur_method_literal' ) do: [ :leaf |
		typeIdsByName at: leaf put: Set new.
		tagIdsByName at: leaf put: Set new ].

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
	^ tagIdsByName
]

{ #category : 'running' }
LLVMFrontendPerformancePackTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].
	engine autoCompilePragmas: wasAutoCompile == true.
	engine autoTierUp: wasAutoTierUp == true.
	engine useSpeculativePicFeedback: wasUseSpeculative == true.
	engine twoTierPromotion: (wasTwoTier ifNil: [ true ]).
	engine useAsyncCompile: wasAsync.
	(engine respondsTo: #foldImmediateLiterals:) ifTrue: [
		engine foldImmediateLiterals: wasFoldImmediateLiterals == true ].
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine revertAllPrimitives ] on: Error do: [ :ignore | ].
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine enable: wasEnabled == true ] on: Error do: [ :ignore | ] ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'tests - workstream a' }
LLVMFrontendPerformancePackTest >> testWorkstreamABuilderPrimitivesAndValidation [

	| mod fn b p a c w g0 g8 gDyn gt1 gt2 sh1 sh2 sh3 sub1 or1 us1 ir optIr |
	mod := LLVMModule named: 'pack3_ws_a_builder'.
	mod targetTriple: 'x86_64-unknown-linux-gnu'.
	fn := mod
		      defineFunction: 'ws_a_builder_fn'
		      returnType: LLVMType i64
		      paramTypes: { LLVMType ptr. LLVMType i64. LLVMType i64. LLVMType i32 }
		      paramNames: #( 'p' 'a' 'c' 'w' ).
	p := fn argumentAt: 1.
	a := fn argumentAt: 2.
	c := fn argumentAt: 3.
	w := fn argumentAt: 4.
	b := LLVMIRBuilder new.
	b positionAtEnd: (fn appendBlock: 'entry').

	g0 := b gepI8InboundsNuw: p offset: 0.
	g8 := b gepI8InboundsNuw: g0 offset: 8.
	gDyn := b gepI8InboundsNuw: g8 offset: a.
	gt1 := b gepTypedInboundsNuw: LLVMType i32 ptr: gDyn index: 3.
	gt2 := b gepTypedInboundsNuw: LLVMType i64 ptr: gt1 index: c.

	sh1 := b shlNuwNsw: a by: (LLVMValue i64: 3).
	sh2 := b shlNuw: c by: (LLVMValue i64: 2).
	sh3 := b shlNsw: a by: (LLVMValue i64: 3).
	sub1 := b subNuwNsw: sh1 and: (LLVMValue i64: 0).
	or1 := b orDisjoint: sh3 and: (LLVMValue i64: 1).
	us1 := b usubSat64: sub1 and: sh2.
	b store: or1 to: gt2 align: 8.
	b ret: us1.

	"Error validation for bad base pointers, negative constants, and bad operand types"
	self should: [ b gepI8InboundsNuw: nil offset: 0 ] raise: Error.
	self should: [ b gepI8InboundsNuw: a offset: 0 ] raise: Error.
	self should: [ b gepI8InboundsNuw: p offset: -1 ] raise: Error.
	self should: [ b gepI8InboundsNuw: p offset: (LLVMValue i64: -8) ] raise: Error.
	self should: [ b gepI8InboundsNuw: p offset: (LLVMValue i32: -1) ] raise: Error.
	self should: [ b gepTypedInboundsNuw: LLVMType i32 ptr: p index: -1 ] raise: Error.
	self should: [ b gepTypedInboundsNuw: LLVMType i32 ptr: p index: (LLVMValue i64: -1) ] raise: Error.
	self should: [ b gepTypedInboundsNuw: LLVMType i32 ptr: a index: 0 ] raise: Error.
	self should: [ b gepTypedInboundsNuw: nil ptr: p index: 0 ] raise: Error.
	self should: [ b shlNuwNsw: a by: w ] raise: Error.
	self should: [ b shlNuw: a by: w ] raise: Error.
	self should: [ b shlNsw: a by: w ] raise: Error.
	self should: [ b subNuwNsw: a and: w ] raise: Error.
	self should: [ b orDisjoint: a and: w ] raise: Error.
	self should: [ b orDisjoint: p and: p ] raise: Error.
	self should: [ b usubSat64: w and: a ] raise: Error.
	self should: [ b usubSat64: a and: w ] raise: Error.

	ir := mod printIR.
	self assert: (ir includesSubstring: 'getelementptr inbounds nuw i8, ptr %p, i64 0').
	self assert: (ir includesSubstring: 'getelementptr inbounds nuw i8, ptr ' , g0 irOperand , ', i64 8').
	self assert: (ir includesSubstring: 'getelementptr inbounds nuw i32, ptr ' , gDyn irOperand , ', i64 3').
	self assert: (ir includesSubstring: 'getelementptr inbounds nuw i64, ptr ' , gt1 irOperand , ', i64 %c').
	self assert: (ir includesSubstring: '= shl nuw nsw i64 %a, 3').
	self assert: (ir includesSubstring: '= shl nuw i64 %c, 2').
	self assert: (ir includesSubstring: '= shl nsw i64 %a, 3').
	self assert: (ir includesSubstring: '= sub nuw nsw i64 ').
	self assert: (ir includesSubstring: '= or disjoint i64 ').
	self assert: (ir includesSubstring: 'declare i64 @llvm.usub.sat.i64(i64, i64)').
	self assert: (ir includesSubstring: '= call i64 @llvm.usub.sat.i64(i64 ').

	optIr := self runOptO3OnIr: ir label: 'ws_a_builder'.
	optIr ifNotNil: [
		self assert: (optIr includesSubstring: '@ws_a_builder_fn(') ]
]

{ #category : 'tests - workstream a' }
LLVMFrontendPerformancePackTest >> testWorkstreamASpurLengthSaturationInOptAndLiveOrc [

	| mod buildLenFn fnArr fnF64 fnWord fnF32 fnByte fnStr evalBadByte evalBadWord evalGoodByte ir optIr primMod primFn pb primIr primCls override |
	mod := LLVMModule named: 'pack3_spur_len_sat'.
	mod targetTriple: 'x86_64-unknown-linux-gnu'.
	buildLenFn := [ :fnName :typeName |
		              | fn b hdr ns len |
		              fn := mod
			                    defineFunction: fnName
			                    returnType: LLVMType i64
			                    paramTypes: { LLVMType i64. LLVMType i64 }
			                    paramNames: #( 'hdr' 'ns' ).
		              b := LLVMIRBuilder new.
		              b positionAtEnd: (fn appendBlock: 'entry').
		              hdr := fn argumentAt: 1.
		              ns := b and: (fn argumentAt: 2) and: (LLVMValue i64: 16r00FFFFFFFFFFFFFF).
		              len := LLVMAOTRuntimeABI
			                     emitSpurCollectionLengthForType: typeName
			                     header64: hdr
			                     numSlots: ns
			                     on: b.
		              b ret: len.
		              fn ].
	fnArr := buildLenFn value: 'len_array' value: 'Array'.
	fnF64 := buildLenFn value: 'len_f64' value: 'Float64Array'.
	fnWord := buildLenFn value: 'len_word' value: 'WordArray'.
	fnF32 := buildLenFn value: 'len_f32' value: 'Float32Array'.
	fnByte := buildLenFn value: 'len_byte' value: 'ByteArray'.
	fnStr := buildLenFn value: 'len_str' value: 'ByteString'.

	"Constant-evaluation wrappers for malformed (ns = 0, odd > 0) and valid headers"
	evalBadByte := mod defineFunction: 'eval_malformed_byte' returnType: LLVMType i64 paramTypes: #(  ) paramNames: #(  ).
	LLVMIRBuilder new
		positionAtEnd: (evalBadByte appendBlock: 'entry');
		ret: (LLVMIRBuilder new
				 positionAtEnd: evalBadByte blocks first;
				 call: fnByte name returnType: LLVMType i64 args: { (LLVMValue i64: (7 bitShift: 24)). (LLVMValue i64: 0) }).
	evalBadWord := mod defineFunction: 'eval_malformed_word' returnType: LLVMType i64 paramTypes: #(  ) paramNames: #(  ).
	LLVMIRBuilder new
		positionAtEnd: (evalBadWord appendBlock: 'entry');
		ret: (LLVMIRBuilder new
				 positionAtEnd: evalBadWord blocks first;
				 call: fnWord name returnType: LLVMType i64 args: { (LLVMValue i64: (1 bitShift: 24)). (LLVMValue i64: 0) }).
	evalGoodByte := mod defineFunction: 'eval_valid_byte' returnType: LLVMType i64 paramTypes: #(  ) paramNames: #(  ).
	LLVMIRBuilder new
		positionAtEnd: (evalGoodByte appendBlock: 'entry');
		ret: (LLVMIRBuilder new
				 positionAtEnd: evalGoodByte blocks first;
				 call: fnStr name returnType: LLVMType i64 args: { (LLVMValue i64: (3 bitShift: 24)). (LLVMValue i64: 2) }).

	ir := mod printIR.
	self assert: (ir includesSubstring: 'declare i64 @llvm.umax.i64(i64, i64)').
	self assert: (ir includesSubstring: '= shl nuw nsw i64 ').
	self assert: (ir includesSubstring: '= call i64 @llvm.umax.i64(i64 ').
	self assert: (ir includesSubstring: '= sub nuw nsw i64 ').
	self deny: (ir includesSubstring: '@llvm.usub.sat.i64').

	optIr := self runOptO3OnIr: ir label: 'spur_len_sat'.
	optIr ifNotNil: [
		| badByteIdx badWordIdx goodByteIdx |
		"Verify LLVM 23 InstCombine canonicalizes umax + sub nuw nsw to @llvm.usub.sat.i64 with non-negative range!"
		self assert: (optIr includesSubstring: '@llvm.usub.sat.i64(').
		self assert: (optIr includesSubstring: 'range(i64 0, ').
		badByteIdx := optIr findString: '@eval_malformed_byte(' startingAt: 1.
		badWordIdx := optIr findString: '@eval_malformed_word(' startingAt: 1.
		goodByteIdx := optIr findString: '@eval_valid_byte(' startingAt: 1.
		self assert: badByteIdx > 0.
		self assert: badWordIdx > 0.
		self assert: goodByteIdx > 0.
		self assert: ((optIr copyFrom: badByteIdx to: ((badByteIdx + 120) min: optIr size)) includesSubstring: 'ret i64 0').
		self assert: ((optIr copyFrom: badWordIdx to: ((badWordIdx + 120) min: optIr size)) includesSubstring: 'ret i64 0').
		self assert: ((optIr copyFrom: goodByteIdx to: ((goodByteIdx + 120) min: optIr size)) includesSubstring: 'ret i64 13') ].

	"Live native ORC execution of malformed (ns = 0, odd = 7) and (ns = 0, odd = 1) headers via named primitive"
	(LLVMOrcEngine isAvailable and: [ engine isPrimitiveOverrideSupported ]) ifFalse: [ ^ self ].
	engine enable.
	primMod := LLVMModule named: 'pack3_live_spur_len_prim'.
	primMod declareFunction: 'llvmir_prim_arg_count' returnType: LLVMType i64 paramTypes: #(  ).
	primMod declareFunction: 'llvmir_prim_stack_value' returnType: LLVMType i64 paramTypes: { LLVMType i64 }.
	primMod declareFunction: 'llvmir_prim_pop_then_push' returnType: LLVMType void paramTypes: { LLVMType i64. LLVMType i64 }.
	primMod declareFunction: 'llvmir_prim_fail_for' returnType: LLVMType void paramTypes: { LLVMType i64 }.
	primFn := primMod
		          defineFunction: 'prim_pack3_spur_byte_len'
		          returnType: LLVMType void
		          paramTypes: #(  )
		          paramNames: #(  ).
	pb := LLVMIRBuilder new.
	pb positionAtEnd: (primFn appendBlock: 'entry').
	[
		| oddOop nsOop oddRaw nsRaw hdr64 len smi |
		oddOop := pb call: 'llvmir_prim_stack_value' returnType: LLVMType i64 args: { (LLVMValue i64: 0) }.
		nsOop := pb call: 'llvmir_prim_stack_value' returnType: LLVMType i64 args: { (LLVMValue i64: 1) }.
		oddRaw := pb ashr: oddOop by: (LLVMValue i64: 3).
		nsRaw := pb ashr: nsOop by: (LLVMValue i64: 3).
		hdr64 := pb shl: oddRaw by: (LLVMValue i64: 24).
		len := LLVMAOTRuntimeABI
			       emitSpurCollectionLengthForType: 'ByteArray'
			       header64: hdr64
			       numSlots: nsRaw
			       on: pb.
		smi := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: len on: pb.
		pb call: 'llvmir_prim_pop_then_push' returnType: LLVMType void args: { (LLVMValue i64: 3). smi }.
		pb retVoid ] value.
	primIr := primMod printIR.

	primCls := self newTempClassNamed: #LLVMPack3LiveSpurLenProbe slots: #(  ).
	primCls compile: 'evalByteLenNs: ns odd: odd
	<primitive: ''primPack3SpurByteLen'' module: ''LLVMPack3SyntheticLenMod''>
	^ -1'.
	override := engine
		            installNamedPrimitive: 'primPack3SpurByteLen'
		            module: 'LLVMPack3SyntheticLenMod'
		            ir: primIr
		            symbol: 'prim_pack3_spur_byte_len'
		            optLevel: 3.
	[
		| probe |
		probe := primCls new.
		self assert: (probe evalByteLenNs: 0 odd: 7) equals: 0.
		self assert: (probe evalByteLenNs: 0 odd: 1) equals: 0.
		self assert: (probe evalByteLenNs: 0 odd: 0) equals: 0.
		self assert: (probe evalByteLenNs: 1 odd: 7) equals: 1.
		self assert: (probe evalByteLenNs: 2 odd: 3) equals: 13.
		self assert: (probe evalByteLenNs: 320 odd: 4) equals: (320 * 8) - 4 ]
		ensure: [ override revert ]
]

{ #category : 'tests - workstream a' }
LLVMFrontendPerformancePackTest >> testWorkstreamASharedHelpersAcrossAllSixEmittersAndLlcAddressingMode [

	| cls colCm wordAtCm ksCm vecCm clusterHelperCls clusterCalleeCm clusterCallerCm clusterSendPc clusterSite clusterIr inlinerCls inlinerCm inlinerSendPc inlinerSite inlinerIr colIr wordAtIr ksIr vecIr doIr injectIr helperMod helperFn hb helperAsm wordAtAsm batchMethods targets |
	cls := self newTempClassNamed: #LLVMPack3WorkstreamAFixture slots: #(  ).
	colCm := cls compiler
		         source: 'exerciseCollections: arr bytes: ba str: bs words: wa f32: f32 f64: f64 idx: i
	| cl |
	ba at: i put: (ba at: i).
	bs at: i put: (bs at: i).
	wa at: i put: (wa at: i).
	f32 at: i put: (f32 at: i).
	f64 at: i put: (f64 at: i).
	arr at: i put: (arr at: i).
	cl := [ :a :b | a + b + ba size + wa size + bs size ].
	^ cl value: 1 value: 2';
		         compile.
	wordAtCm := cls compiler
		            source: 'wordAtFast: wa index: i
	<llvmAot>
	<llvmAotType: #wa as: #WordArray>
	<llvmAotType: #i as: #SmallInteger>
	^ wa at: i';
		            compile.
	ksCm := cls compiler
		        source: 'knownByteAndBasic: ba words: wa idx: i
	<llvmAot>
	<llvmAotType: #ba as: #ByteArray>
	<llvmAotType: #wa as: #WordArray>
	<llvmAotType: #i as: #SmallInteger>
	ba byteAt: i put: (ba byteAt: i).
	wa basicAt: i put: (wa basicAt: i).
	^ ba basicAt: i';
		        compile.
	vecCm := cls compiler
		         source: 'vecWordSum: wa
	<llvmAot>
	<llvmAotType: #wa as: #WordArray>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: wa size do: [ :i | s := s + (wa at: i) ].
	^ s';
		         compile.

	"1. CollectionAndClosureEmitter"
	colIr := (LLVMAOTSliceLowering lowerMethod: colCm) irString.
	wordAtIr := (LLVMAOTSliceLowering lowerMethod: wordAtCm) irString.
	self assert: (colIr includesSubstring: 'getelementptr inbounds nuw i8, ptr ').
	self assert: (colIr includesSubstring: 'getelementptr inbounds nuw i32, ptr ').
	self assert: (colIr includesSubstring: 'getelementptr inbounds nuw i64, ptr ').
	self assert: (colIr includesSubstring: 'getelementptr inbounds nuw float, ptr ').
	self assert: (colIr includesSubstring: 'getelementptr inbounds nuw double, ptr ').
	self assert: (colIr includesSubstring: '@llvm.umax.i64(').
	self assert: (colIr includesSubstring: '= sub nuw nsw i64 ').
	self assert: (colIr includesSubstring: '= sub nsw i64 ').
	self assert: (colIr includesSubstring: '= shl nuw nsw i64 ').
	self assert: (colIr includesSubstring: '= or disjoint i64 ').
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: colIr.

	"2. ClusterCompiler"
	clusterHelperCls := self newTempClassNamed: #LLVMPack3ClusterColHelper slots: #(  ).
	clusterHelperCls compile: 'firstAndSizeOf: seq ^ (seq at: 1) + seq size'.
	clusterCalleeCm := clusterHelperCls >> #firstAndSizeOf:.
	cls compile: 'callClusterOn: h seq: s ^ h firstAndSizeOf: s'.
	clusterCallerCm := cls >> #callClusterOn:seq:.
	clusterSendPc := self findSendPcOfSelector: #firstAndSizeOf: inMethod: clusterCallerCm.
	clusterSite := LLVMOrcPicSite fromPrimitiveTuple: {
			               clusterSendPc.
			               1.
			               1.
			               clusterHelperCls basicIdentityHash.
			               (LLVMAOTFrameModel headerOopForMethod: clusterCalleeCm).
			               (LLVMAOTRuntimeABI
				                fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: clusterCalleeCm)
				                bytecodes: (self extractBytecodesOf: clusterCalleeCm)).
			               (self extractBytecodesOf: clusterCalleeCm) size.
			               0.
			               (LLVMAOTRuntimeABI literalHashForMethod: clusterCalleeCm) }.
	clusterSite resolvedCalleeMethod: clusterCalleeCm.
	clusterIr := (LLVMAOTSliceLowering new
		              targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		              enableClusterInlining: true;
		              speculativeEpoch: 9;
		              picFeedback: (Dictionary new at: clusterSendPc put: clusterSite; yourself);
		              lowerMethod: clusterCallerCm) irString.
	self assert: (clusterIr includesSubstring: '@orc_cluster_').
	self assert: (clusterIr includesSubstring: 'getelementptr inbounds nuw ').
	self assert: (clusterIr includesSubstring: '@llvm.umax.i64(').
	self assert: (clusterIr includesSubstring: '= or disjoint i64 ').
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: clusterIr.

	"3. SpeculativeInliner (ByteString>>#= byte length + Smi tagging)"
	inlinerCls := self newTempClassNamed: #LLVMPack3InlinerProbe slots: #(  ).
	inlinerCls compile: 'eqStringsA: a b: b ^ (a = b) ifTrue: [ a identityHash ] ifFalse: [ 0 ]'.
	inlinerCm := inlinerCls >> #eqStringsA:b:.
	inlinerSendPc := self findSendPcOfSelector: #identityHash inMethod: inlinerCm.
	inlinerSite := LLVMOrcPicSite fromPrimitiveTuple: {
			               0. "special send = at first send pc"
			               1.
			               1.
			               ByteString basicIdentityHash.
			               0.
			               0.
			               0.
			               0.
			               0.
			               ByteString basicIdentityHash.
			               0.
			               1 }.
	[
		| eqPc strEqCm idCm idSite |
		eqPc := ((LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: inlinerCm)) instructions
			         detect: [ :ins | ins opcode = 102 ]) pc.
		strEqCm := ByteString lookupSelector: #=.
		idCm := ProtoObject >> #identityHash.
		inlinerSite := LLVMOrcPicSite fromPrimitiveTuple: {
				               eqPc. 1. 1. ByteString basicIdentityHash.
				               (LLVMAOTFrameModel headerOopForMethod: strEqCm).
				               0. 1. 0.
				               (LLVMAOTRuntimeABI literalHashForMethod: strEqCm).
				               ByteString basicIdentityHash. 0. 8 }.
		inlinerSite resolvedCalleeMethod: strEqCm.
		idSite := LLVMOrcPicSite fromPrimitiveTuple: {
				          inlinerSendPc. 0. 1. ByteString basicIdentityHash.
				          (LLVMAOTFrameModel headerOopForMethod: idCm).
				          0. 1. 0.
				          (LLVMAOTRuntimeABI literalHashForMethod: idCm) }.
		idSite resolvedCalleeMethod: idCm.
		inlinerIr := (LLVMAOTSliceLowering new
			              targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
			              speculativeEpoch: 11;
			              picFeedback: (Dictionary new
					               at: eqPc put: inlinerSite;
					               at: inlinerSendPc put: idSite;
					               yourself);
			              lowerMethod: inlinerCm) irString ] value.
	self assert: (inlinerIr includesSubstring: '@llvmir_simd_bytes_equal').
	self assert: (inlinerIr includesSubstring: '@llvm.umax.i64(').
	self assert: (inlinerIr includesSubstring: 'getelementptr inbounds nuw i8, ptr ').
	self assert: (inlinerIr includesSubstring: '= or disjoint i64 ').
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: inlinerIr.

	"4. KnownSendEmitter"
	ksIr := (LLVMAOTSliceLowering lowerMethod: ksCm) irString.
	self assert: (ksIr includesSubstring: 'ks_body').
	self assert: (ksIr includesSubstring: 'getelementptr inbounds nuw ').
	self assert: (ksIr includesSubstring: '@llvm.umax.i64(').
	self assert: (ksIr includesSubstring: '= sub nsw i64 ').
	self assert: (ksIr includesSubstring: '= or disjoint i64 ').
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: ksIr.

	"5. SpecializationAndVectorPass"
	vecIr := (LLVMAOTSliceLowering lowerMethod: vecCm) irString.
	self assert: (vecIr includesSubstring: 'llvm.loop.vectorize.enable').
	self assert: (vecIr includesSubstring: 'getelementptr inbounds nuw ').
	self assert: (vecIr includesSubstring: '@llvm.umax.i64(').
	self assert: (vecIr includesSubstring: '= or disjoint i64 ').
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: vecIr.

	"6. FastLoopEmitter"
	doIr := (LLVMAOTSliceLowering lowerMethod: (SequenceableCollection >> #do:)) irString.
	injectIr := (LLVMAOTSliceLowering lowerMethod: (Collection >> #inject:into:)) irString.
	self assert: (doIr includesSubstring: 'getelementptr inbounds nuw ').
	self assert: (doIr includesSubstring: '= or disjoint i64 ').
	self assert: (injectIr includesSubstring: 'getelementptr inbounds nuw ').
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: doIr.
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: injectIr.

	"7. x86-64 llc -O3 addressing-mode & disjoint-OR LEA folding"
	helperMod := LLVMModule named: 'pack3_llc_addr_mode'.
	helperMod targetTriple: 'x86_64-unknown-linux-gnu'.
	helperFn := helperMod
		            defineFunction: 'read_word_elem_0based'
		            returnType: LLVMType i64
		            paramTypes: { LLVMType ptr. LLVMType i64 }
		            paramNames: #( 'obj' 'idx0' ).
	hb := LLVMIRBuilder new.
	hb positionAtEnd: (helperFn appendBlock: 'entry').
	[
		| ep w z |
		ep := LLVMAOTRuntimeABI
			      emitSpurPayloadElementPtr: (helperFn argumentAt: 1)
			      elementType: LLVMType i32
			      index0: (helperFn argumentAt: 2)
			      on: hb.
		w := hb load: LLVMType i32 from: ep align: 4.
		z := hb zext: w to: LLVMType i64.
		hb ret: (LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: z on: hb) ] value.
	helperAsm := self
		             runLlcAsmOnIr: helperMod printIR
		             triple: 'x86_64-unknown-linux-gnu'
		             optFlag: '-O3'
		             label: 'helper_0based'.
	helperAsm ifNotNil: [
		self
			assert: ((helperAsm includesSubstring: '8(%') and: [ helperAsm includesSubstring: ',4)' ])
			description: 'Expected 8(%base,%idx0,4) indexed addressing in x86-64 llc -O3 output, got: ' , helperAsm.
		self
			assert: ((helperAsm includesSubstring: '1(,%') and: [ helperAsm includesSubstring: ',8)' ])
			description: 'Expected leaq 1(,%reg,8) Smi tagging in x86-64 llc -O3 output, got: ' , helperAsm ].

	wordAtAsm := self
		             runLlcAsmOnIr: wordAtIr
		             triple: 'x86_64-unknown-linux-gnu'
		             optFlag: '-O3'
		             label: 'word_at_1based'.
	wordAtAsm ifNotNil: [
		self
			assert: (((wordAtAsm includesSubstring: '4(%') or: [ wordAtAsm includesSubstring: '8(%' ])
					 and: [ wordAtAsm includesSubstring: ',4)' ])
			description: 'Expected folded scaled indexed load in lowered WordArray>>at:, got: ' , wordAtAsm ].

	"8. LLVMAOTProfileCompiler multi-method batch + LLVMIRVerifier 0-error validation across x86_64, aarch64, wasm64, and wasm64 address32"
	batchMethods := { colCm. wordAtCm. ksCm. vecCm. (SequenceableCollection >> #do:). (Collection >> #inject:into:) }.
	targets := {
		           { 'x86_64'. LLVMTargetLayout defaultNativeX86_64WithJIT }.
		           { 'aarch64'. LLVMTargetLayout defaultNativeAArch64LinuxWithJIT }.
		           { 'wasm64'. (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false) }.
		           { 'wasm64'. (LLVMTargetLayout defaultWasm64EmscriptenAddress32: true) } }.
	targets do: [ :pair |
		| batchIr errs |
		batchIr := LLVMAOTProfileCompiler compileMethods: batchMethods targetLayout: pair second.
		self
			assert: (self countOccurrencesOf: 'declare i64 @llvm.umax.i64(i64, i64)' in: batchIr)
			equals: 1.
		self assertNoNuwOnVmFpSpOrNegativeGepsInIr: batchIr.
		errs := (LLVMIRVerifier verifyPass3AotIr: batchIr target: pair first canonicalPath: nil) first.
		self
			assert: errs isEmpty
			description: 'LLVMIRVerifier errors on ' , pair first , ': ' , errs printString ]
]

{ #category : 'tests - workstream b1' }
LLVMFrontendPerformancePackTest >> testWorkstreamB1LazyMethodLiteralTbaaAcrossAllEmittersAndOptHoisting [

	| mod litTagId subCls superCls litAndAssocCm superCm ksCm vecLitCm clusterHelperCls clusterCalleeCm clusterCallerCm sendPc clusterSite assertLitAndPayload checker badIr hoistMod hoistFn hb mPtr arrPtr n loopBlk entryBlk exitBlk optHoistIr |
	"1. Lazy 5th TBAA leaf preserves 11-node baseline when tbaaSpurMethodLiteralId is uncalled"
	mod := LLVMModule named: 'pack3_lazy_tbaa'.
	mod ensureLikelyBranchWeightsId.
	mod ensureUnlikelyBranchWeightsId.
	mod ensureSpur64TbaaTree.
	self assert: mod metadataNodes size equals: 11.
	self deny: (mod printIR includesSubstring: 'spur_method_literal').

	litTagId := mod tbaaSpurMethodLiteralId.
	self assert: mod tbaaSpurMethodLiteralId equals: litTagId.
	self assert: mod metadataNodes size equals: 13.
	self assert: (mod printIR includesSubstring: '!{!"spur_method_literal", !2, i64 0}').
	self
		assert: {
				mod tbaaVmHotStateId.
				mod tbaaStackFrameId.
				mod tbaaSpurHeaderId.
				mod tbaaSpurPayloadId.
				mod tbaaSpurMethodLiteralId } asSet size
		equals: 5.

	"2. Retagging across all emitters while keeping Association value (+16) on spur_payload"
	superCls := self newTempClassNamed: #LLVMPack3SuperBase slots: #( iv ).
	superCls compile: 'baseVal ^ 10'.
	subCls := self newTempClassNamed: #LLVMPack3SuperSub superclass: superCls slots: #(  ).
	litAndAssocCm := subCls compiler
		                 source: 'pushLitAssocSendAndClosure: x
	| blk |
	blk := [ :y | y + x ].
	^ { #literalSymbol. Object. self baseVal. blk }';
		                 compile.
	superCm := subCls compiler
		           source: 'callSuperBase ^ super baseVal';
		           compile.
	ksCm := subCls compiler
		        source: 'knownSendSelLoad: ba
	<llvmAot>
	<llvmAotType: #ba as: #ByteArray>
	^ ba byteAt: 1';
		        compile.
	vecLitCm := subCls compiler
		            source: 'vecWithLargeLiteralBound: wa
	<llvmAot>
	<llvmAotType: #wa as: #WordArray>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: 100000 do: [ :i | s := s + (wa at: i) ].
	^ s';
		            compile.

	clusterHelperCls := self newTempClassNamed: #LLVMPack3ClusterLitHelper slots: #(  ).
	clusterHelperCls compile: 'litAndGlobal: x ^ (x == 100000) ifTrue: [ x == Array ] ifFalse: [ false ]'.
	clusterCalleeCm := clusterHelperCls >> #litAndGlobal:.
	subCls compile: 'invokeClusterLit: h arg: x ^ h litAndGlobal: x'.
	clusterCallerCm := subCls >> #invokeClusterLit:arg:.
	sendPc := self findSendPcOfSelector: #litAndGlobal: inMethod: clusterCallerCm.
	clusterSite := LLVMOrcPicSite fromPrimitiveTuple: {
			               sendPc. 1. 1. clusterHelperCls basicIdentityHash.
			               (LLVMAOTFrameModel headerOopForMethod: clusterCalleeCm).
			               (LLVMAOTRuntimeABI
				                fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: clusterCalleeCm)
				                bytecodes: (self extractBytecodesOf: clusterCalleeCm)).
			               (self extractBytecodesOf: clusterCalleeCm) size.
			               0.
			               (LLVMAOTRuntimeABI literalHashForMethod: clusterCalleeCm) }.
	clusterSite resolvedCalleeMethod: clusterCalleeCm.

	checker := LLVMIRMetadataAndIntrinsicsTest new.
	assertLitAndPayload := [ :ir :label |
		                       | tags litIds payIds hasLitLoad |
		                       tags := self tbaaTagIdsByLeafInIr: ir.
		                       litIds := tags at: 'spur_method_literal'.
		                       payIds := tags at: 'spur_payload'.
		                       self
			                       assert: litIds isNotEmpty
			                       description: 'Expected spur_method_literal TBAA tag in ' , label.
		                       hasLitLoad := ir lines anySatisfy: [ :ln |
			                                     (ln includesSubstring: '= load ') and: [
				                                     litIds anySatisfy: [ :id | ln includesSubstring: '!tbaa !' , id ] ] ].
		                       self
			                       assert: hasLitLoad
			                       description: 'Expected load tagged with spur_method_literal in ' , label.
		                       checker assertSoundInvariantLoadsInIr: ir expectMinCount: 3.
		                       { litIds. payIds } ].

	[
		| ir1 pair1 payIds1 litIds1 irSuper pairSuper irKs irVec irCluster pairCluster irInj irAdo pairAdo irKvd |
		ir1 := (LLVMAOTSliceLowering lowerMethod: litAndAssocCm) irString.
		pair1 := assertLitAndPayload value: ir1 value: 'SliceLowering+CollectionAndClosure+ArithmeticSend'.
		litIds1 := pair1 first.
		payIds1 := pair1 second.
		"Verify Association value load at offset 16 (lv_ok) uses spur_payload, NOT spur_method_literal, while cbPtr + 8 uses spur_method_literal"
		self assert: (ir1 lines anySatisfy: [ :ln |
			 (ln includesSubstring: 'getelementptr') and: [ ln includesSubstring: ', i64 16' ] ]).
		self assert: (ir1 lines anySatisfy: [ :ln |
			 (ln includesSubstring: '= load i64, ptr ') and: [
				 payIds1 anySatisfy: [ :pid | ln includesSubstring: '!tbaa !' , pid ] ] ]).

		irSuper := (LLVMAOTSliceLowering lowerMethod: superCm) irString.
		pairSuper := assertLitAndPayload value: irSuper value: 'SuperSend'.
		"In super send: defining class load from Association (+16 in sup_cl) must stay on spur_payload"
		self assert: (irSuper lines anySatisfy: [ :ln |
			 (ln includesSubstring: '= load i64, ptr ') and: [
				 pairSuper second anySatisfy: [ :pid | ln includesSubstring: '!tbaa !' , pid ] ] ]).

		irKs := (LLVMAOTSliceLowering lowerMethod: ksCm) irString.
		assertLitAndPayload value: irKs value: 'KnownSendEmitter'.

		irVec := (LLVMAOTSliceLowering lowerMethod: vecLitCm) irString.
		assertLitAndPayload value: irVec value: 'SpecializationAndVectorPass'.

		irCluster := (LLVMAOTSliceLowering new
			              targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
			              enableClusterInlining: true;
			              speculativeEpoch: 5;
			              picFeedback: (Dictionary new at: sendPc put: clusterSite; yourself);
			              lowerMethod: clusterCallerCm) irString.
		self assert: (irCluster includesSubstring: '@orc_cluster_').
		pairCluster := assertLitAndPayload value: irCluster value: 'ClusterCompiler'.
		"Cluster callee Association +16 load stays on spur_payload"
		self assert: (irCluster lines anySatisfy: [ :ln |
			 (ln includesSubstring: '= load i64, ptr ') and: [
				 pairCluster second anySatisfy: [ :pid | ln includesSubstring: '!tbaa !' , pid ] ] ]).

		irInj := (LLVMAOTSliceLowering lowerMethod: (Collection >> #inject:into:)) irString.
		assertLitAndPayload value: irInj value: 'FastLoop-inject:into:'.

		irAdo := (LLVMAOTSliceLowering lowerMethod: (Dictionary >> #associationsDo:)) irString.
		pairAdo := assertLitAndPayload value: irAdo value: 'FastLoop-associationsDo:'.

		irKvd := (LLVMAOTSliceLowering lowerMethod: (Dictionary >> #keysAndValuesDo:)) irString.
		assertLitAndPayload value: irKvd value: 'FastLoop-keysAndValuesDo:'.
		"Dictionary fast-loop Association value load (+16) stays on spur_payload"
		self assert: (irKvd lines anySatisfy: [ :ln |
			 (ln includesSubstring: '= load i64, ptr ') and: [
				 (self tbaaTagIdsByLeafInIr: irKvd at: 'spur_payload' ifAbsent: [ pairAdo second ])
					 anySatisfy: [ :pid | ln includesSubstring: '!tbaa !' , pid ] ] ]).

		"3. Forbidden !invariant.load check MUST reject !invariant.load on spur_method_literal"
		badIr := ir1
			         copyReplaceAll: '!tbaa !' , litIds1 anyOne
			         with: '!tbaa !' , litIds1 anyOne , ', !invariant.load !' , (LLVMAOTSliceLowering lowerMethod: litAndAssocCm) module ensureInvariantLoadId asString.
		self
			should: [ checker assertSoundInvariantLoadsInIr: badIr expectMinCount: 3 ]
			raise: TestFailure ] value.

	"4. opt -O3 LICM hoisting proof: spur_method_literal load hoists out of safepoint-free loop with spur_payload stores"
	hoistMod := LLVMModule named: 'pack3_tbaa_hoist'.
	hoistMod targetTriple: 'x86_64-unknown-linux-gnu'.
	hoistFn := hoistMod
		           defineFunction: 'hoist_method_lit_over_payload_stores'
		           returnType: LLVMType i64
		           paramTypes: { LLVMType ptr. LLVMType ptr. LLVMType i64 }
		           paramNames: #( 'methodPtr' 'arrPtr' 'n' ).
	mPtr := hoistFn argumentAt: 1.
	arrPtr := hoistFn argumentAt: 2.
	n := hoistFn argumentAt: 3.
	entryBlk := hoistFn appendBlock: 'entry'.
	loopBlk := hoistFn appendBlock: 'loop'.
	exitBlk := hoistFn appendBlock: 'exit'.
	hb := LLVMIRBuilder new.
	hb positionAtEnd: entryBlk.
	hb condBr: (hb icmp: #ugt lhs: n rhs: (LLVMValue i64: 0)) then: loopBlk else: exitBlk.

	hb positionAtEnd: loopBlk.
	[
		| iPhi litPtr litVal ep nextI |
		iPhi := hb phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> entryBlk. (LLVMValue register: 'ni' type: LLVMType i64) -> loopBlk }.
		litPtr := hb gepI8InboundsNuw: mPtr offset: 16.
		litVal := hb load: LLVMType i64 from: litPtr name: 'mlit' align: 8 tbaa: hoistMod tbaaSpurMethodLiteralId.
		ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: arrPtr elementType: LLVMType i64 index0: iPhi on: hb.
		hb store: litVal to: ep align: 8 tbaa: hoistMod tbaaSpurPayloadId.
		nextI := hb addNuwNsw: iPhi and: (LLVMValue i64: 1).
		loopBlk instructions
			at: 1
			put: iPhi irOperand , ' = phi i64 [ 0, %entry ], [ ' , nextI irOperand , ', %loop ]'.
		hb condBr: (hb icmp: #ult lhs: nextI rhs: n) then: loopBlk else: exitBlk.

		hb positionAtEnd: exitBlk.
		hb ret: (hb phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> entryBlk. litVal -> loopBlk }) ] value.

	optHoistIr := self runOptO3OnIr: hoistMod printIR label: 'tbaa_lit_hoist'.
	optHoistIr ifNotNil: [
		| loopPos loadPos |
		loopPos := optHoistIr findString: 'loop:' startingAt: 1.
		loadPos := optHoistIr findString: '= load i64, ptr ' startingAt: 1.
		self assert: loadPos > 0.
		self
			assert: (loopPos = 0 or: [ loadPos < loopPos ])
			description: 'Expected opt -O3 to hoist spur_method_literal load before loop containing spur_payload stores, got: ' , optHoistIr ]
]

{ #category : 'helpers' }
LLVMFrontendPerformancePackTest >> tbaaTagIdsByLeafInIr: irString at: leafName ifAbsent: absentBlock [

	^ (self tbaaTagIdsByLeafInIr: irString) at: leafName ifAbsent: absentBlock
]

{ #category : 'tests - workstream b2' }
LLVMFrontendPerformancePackTest >> testWorkstreamB2BecomeDetachesOnlyExpiredSlotsFromCompiledCallers [
	"A hot caller reaches native code through the caches of Pass 2 and of the methodCache. An unrelated
	 become: must remove a slot with folded literals from them, and must not remove any other slot."

	| cls inst folded plain callsOf |
	LLVMOrcEngine isAvailable ifFalse: [ ^ self ].
	engine enable.
	engine useSpeculativePicFeedback: false.
	cls := self newTempClassNamed: #LLVMPack3ExpiredSlotFixture slots: #(  ).
	cls
		compile: 'folded ^ 100000 + 0';
		compile: 'plain: x | s | s := 0. 1 to: 30 do: [ :i | s := s + (i bitAnd: x) ]. ^ s';
		compile: 'runFolded: n | r | 1 to: n do: [ :i | r := self folded ]. ^ r';
		compile: 'runPlain: n | r | 1 to: n do: [ :i | r := self plain: 15 ]. ^ r'.
	inst := cls new.
	engine foldImmediateLiterals: true.
	folded := engine compileAndInstall: cls >> #folded optLevel: 2.
	engine foldImmediateLiterals: false.
	plain := engine compileAndInstall: cls >> #plain: optLevel: 2.
	self assert: (folded flags bitAnd: 32) equals: 32.
	self assert: (plain flags bitAnd: 32) equals: 0.
	callsOf := [ :installed :block |
		| before |
		before := installed hits.
		block value.
		installed hits - before ].
	inst runFolded: 20000; runPlain: 20000.
	self assert: (callsOf value: folded value: [ inst runFolded: 1000 ]) > 900.
	self assert: (callsOf value: plain value: [ inst runPlain: 1000 ]) > 900.

	"Ordinary objects: the code of Pass 2 stays"
	Object new becomeForward: Object new.
	self assert: (callsOf value: folded value: [
			 self assert: (inst runFolded: 20000) equals: 100000 ]) equals: 0.
	self assert: (callsOf value: plain value: [ inst runPlain: 1000 ]) > 900.

	"A symbol: all code of Pass 2 goes"
	(ByteSymbol basicNew: 24) becomeForward: (ByteSymbol basicNew: 24).
	self assert: (callsOf value: folded value: [ inst runFolded: 1000 ]) equals: 0.
	self assert: (callsOf value: plain value: [ inst runPlain: 1000 ]) > 900
]

{ #category : 'tests - workstream b2' }
LLVMFrontendPerformancePackTest >> testWorkstreamB2DefaultFoldImmediateLiteralsFalseAndSurvivesBecome [

	| cls cm inst lowering freshEngine art ir im hitsBefore a b |
	lowering := LLVMAOTSliceLowering new.
	freshEngine := LLVMOrcEngine new.
	[
		self deny: lowering foldImmediateLiterals.
		self deny: freshEngine foldImmediateLiterals ]
		ensure: [ freshEngine uninstallSystemHooks ].

	cls := self newTempClassNamed: #LLVMPack3DefaultUnfoldedFixture slots: #(  ).
	cls compile: 'answerLargeSmi ^ 100000'.
	cm := cls >> #answerLargeSmi.

	art := LLVMAOTSliceLowering lowerMethod: cm.
	ir := art irString.
	self assert: (art flags bitAnd: 32) equals: 0.
	self deny: art isUffiStub.
	self assert: (ir includesSubstring: 'getelementptr inbounds').
	self assert: (ir includesSubstring: ', i64 16').

	LLVMOrcEngine isAvailable ifFalse: [ ^ self ].
	engine enable.
	self deny: engine foldImmediateLiterals.
	im := engine compileAndInstall: cm optLevel: 2.
	self assert: (im flags bitAnd: 32) equals: 0.
	self deny: im isUffiStub.

	inst := cls new.
	1 to: 5 do: [ :k | self assert: inst answerLargeSmi equals: 100000 ].
	hitsBefore := im hits.
	self assert: hitsBefore >= 5.

	"Unrelated become: MUST NOT deactivate or expire default non-folded ORC methods!"
	a := Object new.
	b := Object new.
	{ a } elementsForwardIdentityTo: { b }.

	self assert: im isValid.
	self assert: (engine isMethodInstalled: cm).
	1 to: 8 do: [ :k | self assert: (inst perform: #answerLargeSmi) equals: 100000 ].
	self
		assert: im hits > hitsBefore
		description: 'Default foldImmediateLiterals=false slot must keep accumulating hits after unrelated become:'
]

{ #category : 'tests - workstream b2' }
LLVMFrontendPerformancePackTest >> testWorkstreamB2OptInFoldImmediateLiteralsIRAndStaticBatchExclusion [

	| cls lambdaChar minValSrc maxValSrc src cm art ir mixedCm mixedArt mixedIr batchArt wasmArt bailSupArt bailPcArt tcCls libCls |
	lambdaChar := Character codePoint: 16r03BB.
	minValSrc := SmallInteger minVal printString.
	maxValSrc := SmallInteger maxVal printString.
	cls := self newTempClassNamed: #LLVMPack3OptInFoldFixture slots: #(  ).
	src := String streamContents: [ :s |
		       s
			       nextPutAll: 'allImmediates'; cr;
			       nextPutAll: '	| a b c d e f g |'; cr;
			       nextPutAll: '	a := '; nextPutAll: minValSrc; nextPut: $.; cr;
			       nextPutAll: '	b := '; nextPutAll: maxValSrc; nextPut: $.; cr;
			       nextPutAll: '	c := -420000.'; cr;
			       nextPutAll: '	d := $'; nextPut: lambdaChar; nextPut: $.; cr;
			       nextPutAll: '	e := 0.0.'; cr;
			       nextPutAll: '	f := -0.0.'; cr;
			       nextPutAll: '	g := 3.14.'; cr;
			       nextPutAll: '	^ a == b ifTrue: [ c ] ifFalse: [ g ]' ].
	cls compile: src.
	cm := cls >> #allImmediates.

	art := LLVMAOTSliceLowering new
		       foldImmediateLiterals: true;
		       lowerMethod: cm.
	ir := art irString.
	self assert: (art flags bitAnd: 32) equals: 32.
	self deny: art isUffiStub.
	self deny: (ir includesSubstring: '!llvmir.orc.uffi').
	"Zero %method literal loads in pure-immediate method!"
	self deny: (ir includesSubstring: 'spur_method_literal').
	0 to: cm numLiterals - 1 do: [ :li |
		self
			deny: (ir includesSubstring: 'getelementptr inbounds i8, ptr %i2p, i64 ' , (LLVMAOTFrameModel literalByteOffset: li) asString)
			description: 'Expected zero %method literal-slot load at index ' , li asString ].
	"Signed two''s-complement i64 constants for SmallInteger minVal (< 0), +0.0 (4), -0.0 (12), and $λ"
	self assert: (ir includesSubstring: 'store i64 -9223372036854775807,').
	self assert: (ir includesSubstring: 'store i64 9223372036854775801,').
	self assert: (ir includesSubstring: 'store i64 ' , (((16r03BB bitShift: 3) bitOr: 2) asString) , ',').
	self assert: (ir includesSubstring: 'store i64 4,').
	self assert: (ir includesSubstring: 'store i64 12,').
	self runOptO3OnIr: ir label: 'optin_fold_immediates'.

	"Mixed immediate + heap literal method: folds immediate (setting flag 32), loads heap literal via spur_method_literal"
	cls compile: 'mixedImmAndHeap ^ { 100000. #heapSymbolLiteral }'.
	mixedCm := cls >> #mixedImmAndHeap.
	mixedArt := LLVMAOTSliceLowering new
		            foldImmediateLiterals: true;
		            lowerMethod: mixedCm.
	mixedIr := mixedArt irString.
	self assert: (mixedArt flags bitAnd: 32) equals: 32.
	self deny: mixedArt isUffiStub.
	self assert: (mixedIr includesSubstring: 'store i64 800001,').
	self assert: (mixedIr includesSubstring: 'spur_method_literal').

	"Exclusions: staticBatchMode (LLVMAOTProfileCompiler), Wasm target, forceBailSupport, and forceBailAtPC MUST NOT fold or set flag 32"
	batchArt := LLVMAOTSliceLowering new
		            foldImmediateLiterals: true;
		            staticBatchMode: true;
		            lowerMethod: cm.
	self assert: (batchArt flags bitAnd: 32) equals: 0.
	self assert: (batchArt irString includesSubstring: 'spur_method_literal').
	self assert: (((LLVMAOTProfileCompiler new compileMethods: { cm }; compiledEntries) first at: #flags) bitAnd: 32) equals: 0.

	wasmArt := LLVMAOTSliceLowering new
		           targetLayout: (LLVMTargetLayout defaultWasm64EmscriptenAddress32: false);
		           foldImmediateLiterals: true;
		           lowerMethod: cm.
	self assert: (wasmArt flags bitAnd: 32) equals: 0.
	self assert: (wasmArt irString includesSubstring: 'spur_method_literal').

	bailSupArt := LLVMAOTSliceLowering new
		              foldImmediateLiterals: true;
		              forceBailSupport: true;
		              lowerMethod: cm.
	self assert: (bailSupArt flags bitAnd: 32) equals: 0.

	bailPcArt := LLVMAOTSliceLowering new
		             foldImmediateLiterals: true;
		             forceBailAtPC: 2;
		             lowerMethod: cm.
	self assert: (bailPcArt flags bitAnd: 32) equals: 0.

	"Verify LLVMUFFIStubCompiler sets isUffiStub == true when UnifiedFFI fixture is present"
	tcCls := Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ nil ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ nil ].
	(tcCls notNil and: [ libCls notNil ]) ifTrue: [
		| tc uffiArt |
		tc := tcCls new.
		tc ffiLibrary: libCls.
		[
			tc sum_int: 1 with: 2.
			(LLVMUFFIStubCompiler canCompileMethod: (tcCls >> #sum_int:with:)) ifTrue: [
				uffiArt := LLVMUFFIStubCompiler
					           compileMethod: (tcCls >> #sum_int:with:)
					           layout: LLVMTargetLayout defaultOffline
					           triple: 'x86_64-unknown-linux-gnu'
					           speculativeEpoch: nil
					           forceBailSupport: false.
				self assert: uffiArt isUffiStub.
				self assert: (uffiArt flags bitAnd: 32) equals: 32 ] ]
			ensure: [
				(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
					reg uniqueInstance reset ] ] ]
]

{ #category : 'tests - workstream b2' }
LLVMFrontendPerformancePackTest >> testWorkstreamB2LiveOrcTwinMethodsUffiSeparationTierUpAndObjectAtPutInvalidation [

	| clsA clsB lambdaChar instA instB mMin mMax mNeg mChar mPosZero mNegZero mPi mTwin1 mTwin2 mMut imTwin1 imTwin2 imWarm imMut upgradeSummary upgradedIm uffiIm tcCls libCls |
	LLVMOrcEngine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine enable.
	engine foldImmediateLiterals: true.
	engine useSpeculativePicFeedback: false.

	lambdaChar := Character codePoint: 16r03BB.
	clsA := self newTempClassNamed: #LLVMPack3LiveFoldA slots: #(  ).
	clsB := self newTempClassNamed: #LLVMPack3LiveFoldB slots: #(  ).

	clsA compile: 'retMinVal ^ ' , SmallInteger minVal printString.
	clsA compile: 'retMaxVal ^ ' , SmallInteger maxVal printString.
	clsA compile: 'retNeg ^ -42'.
	clsA compile: 'retLambda ^ $' , (String with: lambdaChar).
	clsA compile: 'retPosZero ^ 0.0'.
	clsA compile: 'retNegZero ^ -0.0'.
	clsA compile: 'retPi ^ 3.14'.
	clsA compile: 'twinConst ^ 100000'.
	clsB compile: 'twinConst ^ 200000'.
	clsA compile: 'warmUpgradeTarget: n
	| i s |
	i := 1.
	s := 0.
	[ i <= n ] whileTrue: [
		s := s + 100000.
		i := i + 1 ].
	^ s'.
	clsA compile: 'mutableConst ^ 100000'.

	mMin := clsA >> #retMinVal.
	mMax := clsA >> #retMaxVal.
	mNeg := clsA >> #retNeg.
	mChar := clsA >> #retLambda.
	mPosZero := clsA >> #retPosZero.
	mNegZero := clsA >> #retNegZero.
	mPi := clsA >> #retPi.
	mTwin1 := clsA >> #twinConst.
	mTwin2 := clsB >> #twinConst.
	mMut := clsA >> #mutableConst.

	"1. Boundary immediate values fold and execute with exact signed/IEEE-754 bit identity"
	{ mMin. mMax. mNeg. mChar. mPosZero. mNegZero. mPi } do: [ :m |
		| im |
		im := engine compileAndInstall: m optLevel: 2.
		self assert: (im flags bitAnd: 32) equals: 32.
		self deny: im isUffiStub ].

	instA := clsA new.
	instB := clsB new.
	self assert: instA retMinVal equals: SmallInteger minVal.
	self assert: instA retMaxVal equals: SmallInteger maxVal.
	self assert: instA retNeg equals: -42.
	self assert: instA retLambda equals: lambdaChar.
	self assert: instA retPosZero equals: 0.0.
	self assert: (LLVMAOTRuntimeABI smallFloat64OopFor: instA retPosZero) equals: 4.
	self assert: (LLVMAOTRuntimeABI smallFloat64OopFor: instA retNegZero) equals: 12.
	self assert: (instA retPosZero at: 1) equals: 0.
	self assert: (instA retNegZero at: 1) equals: 16r80000000.
	self assert: (instA retPi - 3.14) abs < 1e-12.

	"2. Twin-bytecode methods (identical headerOop, fnv1a64, bcLen) coexist simultaneously via LIT_KEYED"
	self assert: (engine methodKeyFor: mTwin1) equals: (engine methodKeyFor: mTwin2).
	self deny: (engine literalHashFor: mTwin1) = (engine literalHashFor: mTwin2).
	imTwin1 := engine compileAndInstall: mTwin1 optLevel: 2.
	imTwin2 := engine compileAndInstall: mTwin2 optLevel: 2.
	self assert: imTwin1 isValid.
	self assert: imTwin2 isValid.
	self deny: imTwin1 isUffiStub.
	self deny: imTwin2 isUffiStub.
	1 to: 6 do: [ :k |
		self assert: instA twinConst equals: 100000.
		self assert: instB twinConst equals: 200000 ].
	self assert: imTwin1 hits >= 6.
	self assert: imTwin2 hits >= 6.

	"3. retireInstalledUffiMethods retires real uFFI stubs (isUffiStub=true) while preserving folded Smalltalk methods (isUffiStub=false)!"
	uffiIm := nil.
	tcCls := Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ nil ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ nil ].
	(engine isUffiCalloutSupported and: [ tcCls notNil and: [ libCls notNil ] ]) ifTrue: [
		| tc |
		tc := tcCls new.
		tc ffiLibrary: libCls.
		tc sum_int: 3 with: 4.
		(LLVMUFFIStubCompiler canCompileMethod: (tcCls >> #sum_int:with:)) ifTrue: [
			uffiIm := engine compileAndInstallFFIMethod: (tcCls >> #sum_int:with:).
			self assert: uffiIm isUffiStub ] ].
	engine retireInstalledUffiMethods.
	uffiIm ifNotNil: [ self assert: uffiIm isRetired ].
	self assert: imTwin1 isValid.
	self assert: imTwin2 isValid.
	self assert: (engine isMethodInstalled: mTwin1).
	self assert: (engine isMethodInstalled: mTwin2).
	self assert: instA twinConst equals: 100000.
	self assert: instB twinConst equals: 200000.

	"4. -O1 warm folded method IS eligible for upgradeHotInstalledMethodsBudget:minHits: to -O3"
	imWarm := engine compileAndInstall: (clsA >> #warmUpgradeTarget:) optLevel: 1.
	self assert: imWarm unit optLevel equals: 1.
	self assert: (imWarm flags bitAnd: 32) equals: 32.
	self deny: imWarm isUffiStub.
	1 to: 10 do: [ :k | self assert: (instA warmUpgradeTarget: 3) equals: 300000 ].
	self assert: imWarm hits >= 10.
	upgradeSummary := engine upgradeHotInstalledMethodsBudget: 8 minHits: 5.
	self assert: (upgradeSummary at: #upgraded) >= 1.
	upgradedIm := (upgradeSummary at: #upgradedMethods)
		              detect: [ :im | im method == (clsA >> #warmUpgradeTarget:) ]
		              ifNone: [ nil ].
	self assert: upgradedIm notNil.
	self assert: upgradedIm unit optLevel equals: 3.
	self assert: (upgradedIm flags bitAnd: 32) equals: 32.
	self deny: upgradedIm isUffiStub.
	self assert: (instA warmUpgradeTarget: 4) equals: 400000.
	self assert: upgradedIm hits >= 1.

	"5. objectAt:put: mutating the folded literal invalidates subsequent sends cleanly"
	[
		imMut := engine compileAndInstall: mMut optLevel: 2.
		1 to: 5 do: [ :k | self assert: instA mutableConst equals: 100000 ].
		self assert: imMut hits >= 5.
		self assert: (mMut objectAt: 2) equals: 100000.
		mMut objectAt: 2 put: 777777.
		self assert: instA mutableConst equals: 777777.
		self assert: instA mutableConst equals: 777777 ]
		ensure: [
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - challenge hardening' }
LLVMFrontendPerformancePackTest >> testChallengeVector1VectorLoopMaxValPoisonAndSignedNegativeAccumulator [

	| cls maxCm negAccCm maxIr negAccIr wa inst |
	cls := self newTempClassNamed: #LLVMPack3ChallengeVec1Fixture slots: #(  ).
	cls compile: 'vecSizeOnlyAtMaxVal: wa start: start bound: n
	<llvmAot>
	<llvmAotType: #wa as: #WordArray>
	<llvmAotVectorize>
	| s i |
	s := 0.
	i := start.
	[ i <= n ] whileTrue: [
		s := s bitXor: wa size.
		i := i + 1 ].
	^ { i. s }'.
	maxCm := cls >> #vecSizeOnlyAtMaxVal:start:bound:.
	cls compile: 'vecSignedNegAccum: wa minus: wb init: s0
	<llvmAot>
	<llvmAotType: #wa as: #WordArray>
	<llvmAotType: #wb as: #WordArray>
	<llvmAotVectorize>
	| s |
	s := s0.
	1 to: wa size do: [ :i | s := s + ((wa at: i) - (wb at: i)) ].
	^ s'.
	negAccCm := cls >> #vecSignedNegAccum:minus:init:.

	maxIr := (LLVMAOTSliceLowering lowerMethod: maxCm) irString.
	negAccIr := (LLVMAOTSliceLowering lowerMethod: negAccCm) irString.
	self assert: (maxIr includesSubstring: 'llvm.loop.vectorize.enable') description: 'Expected maxIr to vectorize'.
	self assert: (negAccIr includesSubstring: 'llvm.loop.vectorize.enable') description: 'Expected negAccIr to vectorize'.
	"Signed reduction accumulator tagging MUST use shl nsw (not shl nuw) because s can be negative!"
	self assert: (negAccIr includesSubstring: '= shl nsw i64 ') description: 'Expected shl nsw on signed vec accumulator'.
	self runOptO3OnIr: maxIr label: 'challenge_vec_maxval'.
	self runOptO3OnIr: negAccIr label: 'challenge_vec_negacc'.

	LLVMOrcEngine isAvailable ifFalse: [ ^ self ].
	engine enable.
	engine compileAndInstall: maxCm optLevel: 3.
	engine compileAndInstall: negAccCm optLevel: 3.
	inst := cls new.
	wa := WordArray withAll: #( 10 20 30 40 ).
	self
		assert: (inst vecSignedNegAccum: wa minus: (WordArray withAll: #( 100 100 100 100 )) init: -500)
		equals: -500 + (10 - 100) + (20 - 100) + (30 - 100) + (40 - 100).
	self assert: (inst vecSizeOnlyAtMaxVal: wa start: 1 bound: 5) equals: { 6. 4 }.
	self
		assert: (inst vecSizeOnlyAtMaxVal: wa start: SmallInteger maxVal bound: SmallInteger maxVal)
		equals: { (SmallInteger maxVal + 1). 4 }
]

{ #category : 'tests - challenge hardening' }
LLVMFrontendPerformancePackTest >> testChallengeVector1ClusterNegativeImmediatesUseSignedTwosComplement [

	| cls clusterHelperCls clusterCalleeCm clusterCallerCm sendPc clusterSite clusterIr |
	cls := self newTempClassNamed: #LLVMPack3ChallengeClusterCaller slots: #(  ).
	clusterHelperCls := self newTempClassNamed: #LLVMPack3ChallengeClusterNegHelper slots: #(  ).
	clusterHelperCls compile: 'pickNegImm: sel
	sel == Array ifTrue: [ ^ ' , SmallInteger minVal printString , ' ].
	sel == Object ifTrue: [ ^ -420000 ].
	sel == ByteArray ifTrue: [ ^ -0.0 ].
	^ -3.14'.
	clusterCalleeCm := clusterHelperCls >> #pickNegImm:.
	cls compile: 'callPickNegOn: h sel: s ^ h pickNegImm: s'.
	clusterCallerCm := cls >> #callPickNegOn:sel:.
	sendPc := self findSendPcOfSelector: #pickNegImm: inMethod: clusterCallerCm.
	clusterSite := LLVMOrcPicSite fromPrimitiveTuple: {
			               sendPc.
			               1.
			               1.
			               clusterHelperCls basicIdentityHash.
			               (LLVMAOTFrameModel headerOopForMethod: clusterCalleeCm).
			               (LLVMAOTRuntimeABI
				                fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: clusterCalleeCm)
				                bytecodes: (self extractBytecodesOf: clusterCalleeCm)).
			               (self extractBytecodesOf: clusterCalleeCm) size.
			               0.
			               (LLVMAOTRuntimeABI literalHashForMethod: clusterCalleeCm) }.
	clusterSite resolvedCalleeMethod: clusterCalleeCm.
	clusterIr := (LLVMAOTSliceLowering new
		              targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		              enableClusterInlining: true;
		              speculativeEpoch: 17;
		              picFeedback: (Dictionary new at: sendPc put: clusterSite; yourself);
		              lowerMethod: clusterCallerCm) irString.
	self assert: (clusterIr includesSubstring: '@orc_cluster_').
	self
		assert: (clusterIr includesSubstring: 'store i64 -9223372036854775807,')
		description: 'ClusterCompiler must emit signed two''s-complement i64 for SmallInteger minVal (-9223372036854775807), not unsigned 9223372036854775809'.
	self
		assert: (clusterIr includesSubstring: 'store i64 -3359999,')
		description: 'ClusterCompiler must emit signed two''s-complement i64 for -420000 (-3359999), not unsigned 18446744073706191617'.
	self deny: (clusterIr includesSubstring: '9223372036854775809').
	self deny: (clusterIr includesSubstring: '18446744073706191617').
	self runOptO3OnIr: clusterIr label: 'challenge_cluster_neg_imm'
]

{ #category : 'tests - challenge hardening' }
LLVMFrontendPerformancePackTest >> testChallengeVector2WasmAddress32AndAddress64OptO3Verification [

	| cls colCm vecCm layout64 layout32 irCol64 irCol32 irVec64 irVec32 optCol64 optCol32 optVec64 optVec32 |
	cls := self newTempClassNamed: #LLVMPack3ChallengeWasmFixture slots: #(  ).
	colCm := cls compiler
		         source: 'wasmCollections: arr bytes: ba str: bs words: wa f32: f32 f64: f64 idx: i
	ba at: i put: (ba at: i).
	bs at: i put: (bs at: i).
	wa at: i put: (wa at: i).
	f32 at: i put: (f32 at: i).
	f64 at: i put: (f64 at: i).
	arr at: i put: (arr at: i).
	^ ba size + wa size + bs size + arr size';
		         compile.
	vecCm := cls compiler
		         source: 'wasmVecBytes: ba
	<llvmAot>
	<llvmAotType: #ba as: #ByteArray>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: ba size do: [ :i | s := s + (ba at: i) ].
	^ s';
		         compile.

	layout64 := LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: false address32: false.
	layout32 := LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: false address32: true.
	self deny: layout64 address32.
	self assert: layout32 address32.

	irCol64 := (LLVMAOTSliceLowering new targetLayout: layout64; lowerMethod: colCm) irString.
	irCol32 := (LLVMAOTSliceLowering new targetLayout: layout32; lowerMethod: colCm) irString.
	irVec64 := (LLVMAOTSliceLowering new targetLayout: layout64; lowerMethod: vecCm) irString.
	irVec32 := (LLVMAOTSliceLowering new targetLayout: layout32; lowerMethod: vecCm) irString.

	self assert: (irCol32 includesSubstring: 'trunc i64 ').
	self assert: (irCol32 includesSubstring: ' to i32').
	self assert: (irCol32 includesSubstring: 'getelementptr inbounds nuw ').
	self assert: (irVec32 includesSubstring: 'getelementptr inbounds nuw ').
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: irCol64.
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: irCol32.
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: irVec64.
	self assertNoNuwOnVmFpSpOrNegativeGepsInIr: irVec32.

	optCol64 := self runOptO3OnIr: irCol64 label: 'wasm64_col_addr64'.
	optCol32 := self runOptO3OnIr: irCol32 label: 'wasm64_col_addr32'.
	optVec64 := self runOptO3OnIr: irVec64 label: 'wasm64_vec_addr64'.
	optVec32 := self runOptO3OnIr: irVec32 label: 'wasm64_vec_addr32'.
	optCol32 ifNotNil: [
		self assert: (optCol64 includesSubstring: '@llvm.usub.sat.i64(').
		self assert: (optCol32 includesSubstring: '@llvm.usub.sat.i64(').
		self assert: (optVec64 includesSubstring: '@llvm.usub.sat.i64(').
		self assert: (optVec32 includesSubstring: '@llvm.usub.sat.i64(') ]
]

{ #category : 'tests - challenge hardening' }
LLVMFrontendPerformancePackTest >> testChallengeVector4SpecializationsPicFlags48BoxedFloatsAndAsyncDiskCache [

	| cls specCm specArt specIr floatMixCm floatMixSrc floatMixArt floatMixIr helperCls callerCm inst helper cacheDir asyncCm tcCls libCls |
	"1. ImmediateOopFor: MUST return nil for boxed IEEE-754 Floats (NaN, Infinity, -Infinity, 1e308, subnormal 1e-310)"
	self assert: (LLVMAOTRuntimeABI immediateOopFor: Float nan) isNil.
	self assert: (LLVMAOTRuntimeABI immediateOopFor: Float infinity) isNil.
	self assert: (LLVMAOTRuntimeABI immediateOopFor: Float negativeInfinity) isNil.
	self assert: (LLVMAOTRuntimeABI immediateOopFor: 1.0e308) isNil.
	self assert: (LLVMAOTRuntimeABI immediateOopFor: 1.0e-310) isNil.
	self assert: (LLVMAOTRuntimeABI immediateOopFor: 0.0) equals: 4.
	self assert: (LLVMAOTRuntimeABI immediateOopFor: -0.0) equals: 12.

	cls := self newTempClassNamed: #LLVMPack3ChallengeVec4Fixture slots: #(  ).

	"2. <llvmAotType:as:> specialized multi-variant lowering with foldImmediateLiterals: true"
	cls compile: 'specFoldedWordAt: seq idx: i
	<llvmAot>
	<llvmAotType: #seq as: #WordArray>
	<llvmAotType: #i as: #SmallInteger>
	^ (seq at: i) + 100000 + -420000'.
	specCm := cls >> #specFoldedWordAt:idx:.
	specArt := LLVMAOTSliceLowering new
		           foldImmediateLiterals: true;
		           lowerMethod: specCm.
	specIr := specArt irString.
	self assert: (specArt flags bitAnd: 32) equals: 32.
	self deny: specArt isUffiStub.
	self deny: (specIr includesSubstring: 'spur_method_literal').
	"Both generic variant 0 and specialized variant 1 fold 100000 -> 800001 and -420000 -> -3359999"
	self assert: (self countOccurrencesOf: 'store i64 800001,' in: specIr) >= 2.
	self assert: (self countOccurrencesOf: 'store i64 -3359999,' in: specIr) >= 2.
	self runOptO3OnIr: specIr label: 'challenge_spec_fold'.

	"3. Mixed SmallFloat64 (-0.0, 0.0) + SmallInteger (minVal, maxVal) + BoxedFloat64 (1.0e308, 1.0e-310, Float infinity, Float nan)"
	floatMixSrc := String streamContents: [ :s |
		               s
			               nextPutAll: 'mixedFloatsAndSmis: mode'; cr;
			               nextPutAll: '	mode == 1 ifTrue: [ ^ -0.0 ].'; cr;
			               nextPutAll: '	mode == 2 ifTrue: [ ^ 0.0 ].'; cr;
			               nextPutAll: '	mode == 3 ifTrue: [ ^ 1.0e308 ].'; cr;
			               nextPutAll: '	mode == 4 ifTrue: [ ^ 1.0e-310 ].'; cr;
			               nextPutAll: '	mode == 5 ifTrue: [ ^ '; nextPutAll: SmallInteger minVal printString; nextPutAll: ' ].'; cr;
			               nextPutAll: '	mode == 6 ifTrue: [ ^ '; nextPutAll: SmallInteger maxVal printString; nextPutAll: ' ].'; cr;
			               nextPutAll: '	mode == 7 ifTrue: [ ^ Float infinity ].'; cr;
			               nextPutAll: '	^ Float nan' ].
	cls compile: floatMixSrc.
	floatMixCm := cls >> #mixedFloatsAndSmis:.
	self assert: ((1 to: floatMixCm numLiterals) anySatisfy: [ :li | (floatMixCm literalAt: li) = 1.0e308 ]).
	floatMixArt := LLVMAOTSliceLowering new
		               foldImmediateLiterals: true;
		               lowerMethod: floatMixCm.
	floatMixIr := floatMixArt irString.
	self assert: (floatMixArt flags bitAnd: 32) equals: 32.
	self deny: floatMixArt isUffiStub.
	"Immediate literals folded inline while boxed heap Float literals (1.0e308, 1.0e-310) load via spur_method_literal"
	self assert: (floatMixIr includesSubstring: 'store i64 12,').
	self assert: (floatMixIr includesSubstring: 'store i64 4,').
	self assert: (floatMixIr includesSubstring: 'store i64 -9223372036854775807,').
	self assert: (floatMixIr includesSubstring: 'store i64 9223372036854775801,').
	self assert: (floatMixIr includesSubstring: 'spur_method_literal').
	self runOptO3OnIr: floatMixIr label: 'challenge_mixed_floats'.

	LLVMOrcEngine isAvailable ifFalse: [ ^ self ].
	engine enable.
	engine foldImmediateLiterals: true.
	engine useSpeculativePicFeedback: true.

	inst := cls new.
	engine compileAndInstall: specCm optLevel: 3.
	self assert: (inst specFoldedWordAt: (WordArray with: 42) idx: 1) equals: 42 + 100000 - 420000.
	self assert: (inst specFoldedWordAt: #( 99 ) idx: 1) equals: 99 + 100000 - 420000.

	" Also inject actual Float infinity and Float nan literals into a copy of floatMixCm to test non-Association boxed Float infinity/NaN directly in literal slots! "
	[
		| directFloatCm imMix rNegZero rPosZero rInf rNan |
		cls compile: 'directBoxedInfNan: mode
	mode == 1 ifTrue: [ ^ -0.0 ].
	mode == 2 ifTrue: [ ^ 0.0 ].
	mode == 3 ifTrue: [ ^ 1.0e308 ].
	mode == 4 ifTrue: [ ^ 1.0e-310 ].
	mode == 5 ifTrue: [ ^ ' , SmallInteger minVal printString , ' ].
	mode == 6 ifTrue: [ ^ ' , SmallInteger maxVal printString , ' ].
	mode == 7 ifTrue: [ ^ #placeholderInf ].
	^ #placeholderNan'.
		directFloatCm := cls >> #directBoxedInfNan:.
		1 to: directFloatCm numLiterals do: [ :li |
			(directFloatCm literalAt: li) == #placeholderInf ifTrue: [
				directFloatCm objectAt: li + 1 put: Float infinity ].
			(directFloatCm literalAt: li) == #placeholderNan ifTrue: [
				directFloatCm objectAt: li + 1 put: Float nan ] ].
		imMix := engine compileAndInstall: directFloatCm optLevel: 2.
		self assert: (imMix flags bitAnd: 32) equals: 32.
		self deny: imMix isUffiStub.
		rNegZero := inst directBoxedInfNan: 1.
		rPosZero := inst directBoxedInfNan: 2.
		self assert: (rNegZero at: 1) equals: 16r80000000.
		self assert: (rPosZero at: 1) equals: 0.
		self assert: (inst directBoxedInfNan: 3) equals: 1.0e308.
		self assert: (inst directBoxedInfNan: 4) equals: 1.0e-310.
		self assert: (inst directBoxedInfNan: 5) equals: SmallInteger minVal.
		self assert: (inst directBoxedInfNan: 6) equals: SmallInteger maxVal.
		rInf := inst directBoxedInfNan: 7.
		rNan := inst directBoxedInfNan: 8.
		self assert: (rInf isFloat and: [ rInf isInfinite and: [ rInf > 0 ] ]).
		self assert: (rNan isFloat and: [ rNan isNaN ]) ] value.

	"4. foldImmediateLiterals: true COMBINED with Pass 2 picFeedback / speculativeEpoch -> flags (16 | 32) = 48"
	helperCls := self newTempClassNamed: #LLVMPack3ChallengePicHelper slots: #( val ).
	helperCls compile: 'val: v val := v'.
	helperCls compile: 'valPlusTen ^ val + 10'.
	cls compile: 'specAndFoldedSend: h ^ h valPlusTen + 100000'.
	callerCm := cls >> #specAndFoldedSend:.
	helper := helperCls new val: 25.
	"Warm Pass 2 PICs before ORC compilation"
	1 to: 80 do: [ :k | self assert: (inst specAndFoldedSend: helper) equals: 100035 ].
	engine isTelemetrySupported ifTrue: [
		| im48 hitsBefore |
		im48 := engine compileAndInstall: callerCm optLevel: 3.
		self assert: im48 artifact usedSpeculation.
		self assert: (im48 flags bitAnd: 48) equals: 48.
		self deny: im48 isUffiStub.
		1 to: 6 do: [ :k | self assert: (inst specAndFoldedSend: helper) equals: 100035 ].
		hitsBefore := im48 hits.
		self assert: hitsBefore >= 6.
		engine retireInstalledUffiMethods.
		self assert: im48 isValid.
		self assert: (inst specAndFoldedSend: helper) equals: 100035.
		self assert: im48 hits > hitsBefore ].

	"5. compileAndInstallAsync: + persistent disk ObjectCache hit path preserving isUffiStub"
	cls compile: 'asyncCachedFolded: x ^ x + 333333'.
	asyncCm := cls >> #asyncCachedFolded:.
	cacheDir := FileLocator temp / ('llvm_pack3_objcache_' , UUID new asString36).
	tcCls := Smalltalk globals at: #TFUFFIBasicTypeMarshallingTest ifAbsent: [ nil ].
	libCls := Smalltalk globals at: #TFTestLibraryUsingSameThreadRunner ifAbsent: [ nil ].
	[
		| imAsync1 uffiMethod uffiIm1 hits0 imAsync2 uffiIm2 hitsAfter |
		engine isAsyncCompileSupported ifTrue: [
			engine enableDiskCacheIn: cacheDir fullName.
			engine clearDiskCache ].
		hits0 := (engine cacheStats at: #hits ifAbsent: [ 0 ]).

		imAsync1 := engine compileAndInstallAsync: asyncCm optLevel: 2.
		self assert: imAsync1 notNil.
		self assert: (imAsync1 flags bitAnd: 32) equals: 32.
		self deny: imAsync1 isUffiStub.
		self deny: imAsync1 unit isUffiStub.
		self assert: (inst asyncCachedFolded: 7) equals: 333340.

		uffiMethod := nil.
		uffiIm1 := nil.
		(engine isUffiCalloutSupported and: [ tcCls notNil and: [ libCls notNil ] ]) ifTrue: [
			| tc |
			tc := tcCls new.
			tc ffiLibrary: libCls.
			tc sum_int: 5 with: 6.
			(LLVMUFFIStubCompiler canCompileMethod: (tcCls >> #sum_int:with:)) ifTrue: [
				| uffiArt uffiUnit |
				uffiMethod := tcCls >> #sum_int:with:.
				uffiArt := engine
					           lowerMethod: uffiMethod
					           withPicFeedback: nil
					           speculativeEpoch: nil
					           layout: engine vmLayout
					           forceBailSupport: false
					           forceBailAtPC: nil
					           optLevel: 2.
				uffiUnit := engine
					            compileIRAsync: uffiArt irString
					            name: uffiArt functionName
					            optLevel: 2.
				self assert: uffiUnit isUffiStub.
				uffiIm1 := engine
					           registerUnit: uffiUnit
					           entry: 0
					           method: uffiMethod
					           flags: uffiArt flags
					           artifact: uffiArt.
				self assert: uffiIm1 isUffiStub ] ].

		"Retire all units and recompile via async path to hit persistent disk ObjectCache!"
		engine retireAll.
		engine reclaim.

		imAsync2 := engine compileAndInstallAsync: asyncCm optLevel: 2.
		self assert: imAsync2 notNil.
		self assert: (imAsync2 flags bitAnd: 32) equals: 32.
		self deny: imAsync2 isUffiStub.
		self deny: imAsync2 unit isUffiStub.
		self assert: (inst asyncCachedFolded: 9) equals: 333342.

		uffiMethod ifNotNil: [
			| uffiArt2 uffiUnit2 |
			uffiArt2 := engine
				            lowerMethod: uffiMethod
				            withPicFeedback: nil
				            speculativeEpoch: nil
				            layout: engine vmLayout
				            forceBailSupport: false
				            forceBailAtPC: nil
				            optLevel: 2.
			uffiUnit2 := engine
				             compileIRAsync: uffiArt2 irString
				             name: uffiArt2 functionName
				             optLevel: 2.
			self assert: uffiUnit2 isUffiStub.
			uffiIm2 := engine
				           registerUnit: uffiUnit2
				           entry: 0
				           method: uffiMethod
				           flags: uffiArt2 flags
				           artifact: nil.
			self assert: uffiIm2 isUffiStub ].

		engine isAsyncCompileSupported ifTrue: [
			hitsAfter := engine cacheStats at: #hits ifAbsent: [ 0 ].
			self
				assert: hitsAfter > hits0
				description: 'Expected persistent disk ObjectCache hit on async recompilation' ].

		engine retireInstalledUffiMethods.
		uffiIm2 ifNotNil: [ self assert: uffiIm2 isRetired ].
		self assert: imAsync2 isValid.
		self assert: (inst asyncCachedFolded: 11) equals: 333344 ]
		ensure: [
			[ engine clearDiskCache ] on: Error do: [ :ignore | ].
			[ engine disableDiskCache ] on: Error do: [ :ignore | ].
			[ cacheDir ensureDeleteAll ] on: Error do: [ :ignore | ].
			(Smalltalk globals at: #FFIMethodRegistry ifAbsent: [ nil ]) ifNotNil: [ :reg |
				reg uniqueInstance reset ] ]
]

{ #category : 'tests - turn 2 review hardening' }
LLVMFrontendPerformancePackTest >> testTurn2ReviewM1Path1AsyncCompileObjectAtPutRaceAndTwinProtection [

	| cls twinCls m tw litIdx inst twinInst doneSem asyncIm |
	LLVMOrcEngine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine enable.
	engine disableDiskCache.
	engine foldImmediateLiterals: true.
	engine useSpeculativePicFeedback: false.

	cls := self newTempClassNamed: #LLVMPack3M1AsyncRaceA slots: #(  ).
	twinCls := self newTempClassNamed: #LLVMPack3M1AsyncRaceB slots: #(  ).
	cls compile: 'raceConst
	| s i |
	s := 100000.
	i := 1.
	[ i <= 4 ] whileTrue: [
		s := (s bitXor: i) bitXor: i.
		i := i + 1 ].
	^ s'.
	twinCls compile: 'raceConst
	| s i |
	s := 777777.
	i := 1.
	[ i <= 4 ] whileTrue: [
		s := (s bitXor: i) bitXor: i.
		i := i + 1 ].
	^ s'.
	m := cls >> #raceConst.
	tw := twinCls >> #raceConst.
	self assert: (engine methodKeyFor: m) equals: (engine methodKeyFor: tw).
	self deny: (engine literalHashFor: m) = (engine literalHashFor: tw).
	litIdx := (1 to: m numLiterals) detect: [ :li | (m literalAt: li) == 100000 ].
	self assert: (m objectAt: litIdx + 1) equals: 100000.

	doneSem := Semaphore new.
	asyncIm := nil.
	[
		[ asyncIm := engine compileAndInstallAsync: m optLevel: 3 ]
			ensure: [ doneSem signal ] ] forkAt: Processor activePriority + 1.

	"Priority + 1 lowered m with 100000 and yielded waiting on off-thread -O3 compile; mutate literal in place before registration."
	m objectAt: litIdx + 1 put: 777777.
	self
		assert: (doneSem waitTimeoutMilliseconds: 15000) not
		description: 'Timed out waiting for compileAndInstallAsync: in M1 Path 1'.

	inst := cls new.
	twinInst := twinCls new.
	1 to: 5 do: [ :k |
		self assert: inst raceConst equals: 777777.
		self assert: twinInst raceConst equals: 777777 ].
	asyncIm ifNotNil: [
		self assert: asyncIm isValid.
		self assert: (asyncIm flags bitAnd: 32) equals: 32 ]
]

{ #category : 'tests - turn 2 review hardening' }
LLVMFrontendPerformancePackTest >> testTurn2ReviewM1Path2AsyncTierUpObjectAtPutRaceAndTwinProtection [

	| cls twinCls m tw litIdx inst twinInst imWarm doneSem upgradeSummary |
	LLVMOrcEngine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine enable.
	engine disableDiskCache.
	engine foldImmediateLiterals: true.
	engine useSpeculativePicFeedback: false.

	cls := self newTempClassNamed: #LLVMPack3M1TierUpRaceA slots: #(  ).
	twinCls := self newTempClassNamed: #LLVMPack3M1TierUpRaceB slots: #(  ).
	cls compile: 'tierRaceConst
	| s i |
	s := 100000.
	i := 1.
	[ i <= 4 ] whileTrue: [
		s := (s bitXor: i) bitXor: i.
		i := i + 1 ].
	^ s'.
	twinCls compile: 'tierRaceConst
	| s i |
	s := 777777.
	i := 1.
	[ i <= 4 ] whileTrue: [
		s := (s bitXor: i) bitXor: i.
		i := i + 1 ].
	^ s'.
	m := cls >> #tierRaceConst.
	tw := twinCls >> #tierRaceConst.
	self assert: (engine methodKeyFor: m) equals: (engine methodKeyFor: tw).
	litIdx := (1 to: m numLiterals) detect: [ :li | (m literalAt: li) == 100000 ].

	inst := cls new.
	twinInst := twinCls new.
	imWarm := engine compileAndInstall: m optLevel: 1.
	self assert: imWarm unit optLevel equals: 1.
	1 to: 10 do: [ :k | self assert: inst tierRaceConst equals: 100000 ].
	self assert: imWarm hits >= 10.

	engine useAsyncCompile: true.
	doneSem := Semaphore new.
	upgradeSummary := nil.
	[
		[ upgradeSummary := engine upgradeHotInstalledMethodsBudget: 8 minHits: 5 ]
			ensure: [ doneSem signal ] ] forkAt: Processor activePriority + 1.

	"Mutate 100000 -> 777777 while async -O3 tier-up compile is in flight."
	m objectAt: litIdx + 1 put: 777777.
	self
		assert: (doneSem waitTimeoutMilliseconds: 15000) not
		description: 'Timed out waiting for upgradeHotInstalledMethodsBudget:minHits: in M1 Path 2'.
	self assert: upgradeSummary notNil.

	1 to: 5 do: [ :k |
		self assert: inst tierRaceConst equals: 777777.
		self assert: twinInst tierRaceConst equals: 777777 ]
]

{ #category : 'tests - turn 2 review hardening' }
LLVMFrontendPerformancePackTest >> testTurn2ReviewM1Path3TwoStepRegisterRejectsStaleFoldedArtifact [

	| cls twinCls m tw litIdx unfoldedArt origHash art unit inst twinInst |
	cls := self newTempClassNamed: #LLVMPack3M1TwoStepA slots: #(  ).
	twinCls := self newTempClassNamed: #LLVMPack3M1TwoStepB slots: #(  ).
	cls compile: 'twoStepConst ^ 100000'.
	twinCls compile: 'twoStepConst ^ 777777'.
	m := cls >> #twoStepConst.
	tw := twinCls >> #twoStepConst.
	litIdx := (1 to: m numLiterals) detect: [ :li | (m literalAt: li) == 100000 ].
	self assert: litIdx + 1 equals: 2.

	unfoldedArt := LLVMAOTSliceLowering new
		               foldImmediateLiterals: false;
		               lowerMethod: m.
	origHash := LLVMAOTRuntimeABI literalHashForMethod: m.
	art := LLVMAOTSliceLowering new
		       targetLayout: (LLVMOrcEngine isAvailable
				        ifTrue: [ engine vmLayout ]
				        ifFalse: [ LLVMTargetLayout defaultOffline ]);
		       foldImmediateLiterals: true;
		       lowerMethod: m.

	LLVMOrcEngine isAvailable ifTrue: [
		engine enable.
		m objectAt: litIdx + 1 put: 777777.
		unit := engine
			        compileIR: art irString
			        name: art functionName
			        optLevel: 2.
		self
			should: [
				engine
					registerUnit: unit
					entry: 0
					method: m
					flags: art flags
					artifact: art ]
			raise: LLVMOrcError.
		self assert: unit isRetired description: 'Rejected stale single-method unit must be retired cleanly'.
		inst := cls new.
		twinInst := twinCls new.
		1 to: 5 do: [ :k |
			self assert: inst twoStepConst equals: 777777.
			self assert: twinInst twoStepConst equals: 777777 ] ].

	self deny: unfoldedArt usedLiteralKeying.
	self assert: unfoldedArt expectedLiteralHash isNil.
	self assert: art usedLiteralKeying.
	self assert: art expectedLiteralHash equals: origHash
]

{ #category : 'tests - turn 2 review hardening' }
LLVMFrontendPerformancePackTest >> testTurn2ReviewL2LiveUpgradeNilIsUffiStubFallback [

	| freshArt freshUnit cls cm fakeUffiUnit fakeFoldedUnit preUpgradeUffi preUpgradeNonUffi im |
	freshArt := LLVMAOTCompiledArtifact new.
	self assert: (freshArt instVarNamed: #isUffiStub) == false.
	self deny: freshArt isUffiStub.

	freshUnit := LLVMOrcCodeUnit new.
	self assert: freshUnit isUffiStubOrNil == false.
	self deny: freshUnit isUffiStub.

	cls := self newTempClassNamed: #LLVMPack3L2FallbackFixture slots: #(  ).
	cls compile: 'foldedConst ^ 100000'.
	cm := cls >> #foldedConst.

	"Offline simulation of pre-upgrade instances whose new isUffiStub slot is nil"
	fakeUffiUnit := LLVMOrcCodeUnit engine: engine handle: 999901 name: 'pre_upgrade_uffi' optLevel: 2.
	preUpgradeUffi := LLVMOrcInstalledMethod
		                  engine: engine
		                  unit: fakeUffiUnit
		                  slotHandle: 999901
		                  method: cm
		                  entryIndex: 0
		                  flags: 36
		                  artifact: nil.
	self assert: (preUpgradeUffi instVarNamed: #isUffiStub) == false.
	preUpgradeUffi instVarNamed: #isUffiStub put: nil.
	fakeUffiUnit instVarNamed: #isUffiStub put: nil.
	self assert: fakeUffiUnit isUffiStubOrNil isNil.
	self
		assert: preUpgradeUffi isUffiStub
		description: 'Pre-upgrade slot with nil isUffiStub on both slot and unit must fall back to (flags bitAnd: 32) ~= 0'.

	fakeUffiUnit instVarNamed: #isUffiStub put: false.
	self
		deny: preUpgradeUffi isUffiStub
		description: 'Slot with nil isUffiStub must consult unit isUffiStubOrNil when non-nil'.

	fakeFoldedUnit := LLVMOrcCodeUnit engine: engine handle: 999902 name: 'pre_upgrade_std' optLevel: 2.
	preUpgradeNonUffi := LLVMOrcInstalledMethod
		                     engine: engine
		                     unit: fakeFoldedUnit
		                     slotHandle: 999902
		                     method: cm
		                     entryIndex: 0
		                     flags: 4
		                     artifact: nil.
	preUpgradeNonUffi instVarNamed: #isUffiStub put: nil.
	fakeFoldedUnit instVarNamed: #isUffiStub put: nil.
	self deny: preUpgradeNonUffi isUffiStub.

	LLVMOrcEngine isAvailable ifFalse: [ ^ self ].
	engine enable.
	engine foldImmediateLiterals: true.
	im := engine compileAndInstall: cm optLevel: 2.
	self assert: (im flags bitAnd: 32) equals: 32.
	self assert: (im instVarNamed: #isUffiStub) == false.
	self deny: im isUffiStub.
	[
		im instVarNamed: #isUffiStub put: nil.
		im unit instVarNamed: #isUffiStub put: nil.
		self assert: im isUffiStub ]
		ensure: [
			im unit isUffiStub: false.
			im isUffiStub: false ].
	self deny: im isUffiStub
]

{ #category : 'tests - turn 2 review hardening' }
LLVMFrontendPerformancePackTest >> testTurn2ReviewL3NormalizeKnownSendOverrideNumericSymbolAndInvalidKeys [

	| cls cm byteAtIdx byteAtKeySym lowering pass norm ir |
	cls := self newTempClassNamed: #LLVMPack3L3KnownSendFixture slots: #(  ).
	cls compile: 'manyLiterals: ba idx: i
	<llvmAot>
	<llvmAotType: #ba as: #ByteArray>
	<llvmAotType: #i as: #SmallInteger>
	| a b c d |
	a := #litZero.
	b := #litOne.
	c := #litTwo.
	d := ba byteAt: i.
	^ { a. b. c. d }'.
	cm := cls >> #manyLiterals:idx:.
	self assert: cm numLiterals - 2 >= 4.
	byteAtIdx := (cm literals indexOf: #byteAt:) - 1.
	self assert: byteAtIdx >= 3.
	byteAtKeySym := byteAtIdx asString asSymbol.

	lowering := LLVMAOTSliceLowering new.
	lowering instVarNamed: #method put: cm.
	pass := LLVMAOTSpecializationAndVectorPass on: lowering.
	norm := pass normalizeKnownSendOverride: (Dictionary new
			         at: byteAtKeySym put: #byteAt:;
			         at: '1' put: #basicAt:;
			         at: 2 put: #min:;
			         at: 'bad' put: #max:;
			         at: #'at:' put: #sqrt;
			         at: #'' put: #squared;
			         at: '' put: #asFloat;
			         at: true put: #bitXor:;
			         yourself).
	self assert: (norm includesKey: byteAtIdx) description: 'Numeric Symbol key must normalize to its 0-based literal index'.
	self assert: (norm at: byteAtIdx) equals: { #byteAt:. 0. 1 }.
	self assert: (norm includesKey: 1) description: 'Numeric String ''1'' must normalize to index 1'.
	self assert: (norm at: 1) equals: { #basicAt:. 1. 1 }.
	self assert: (norm includesKey: 2) description: 'Integer 2 must normalize to index 2'.
	self assert: (norm at: 2) equals: { #min:. 5. 1 }.
	self assert: norm size equals: 3.

	"End-to-end lowering with numeric Symbol and non-digit Symbol override keys"
	ir := (LLVMAOTSliceLowering new
		       knownSendMapOverride: (Dictionary new
				        at: byteAtKeySym put: #byteAt:;
				        at: #'at:' put: #sqrt;
				        at: 'bad' put: #max:;
				        yourself);
		       lowerMethod: cm) irString.
	self assert: (ir includesSubstring: 'ks_body')
]

{ #category : 'tests - turn 2 review hardening' }
LLVMFrontendPerformancePackTest >> testTurn2ReviewL4SharedDisjointNoWrapTaggingAtRemainingSixSites [

	| inlCalleeCls inlCallerCls inlCalleeCm inlCallerCm inlSendPc inlSite inlIr clCalleeCls clCallerCls clCalleeCm clCallerCm clSendPc absPc clSite absSite clIr extractBlockLines inst inlHelper clHelper |
	extractBlockLines := [ :ir :blockPrefix |
		                     | lines collecting out |
		                     lines := ir lines.
		                     collecting := false.
		                     out := OrderedCollection new.
		                     lines do: [ :raw |
			                     | ln |
			                     ln := raw trimBoth.
			                     (ln endsWith: ':')
				                     ifTrue: [ collecting := ln beginsWith: blockPrefix ]
				                     ifFalse: [ collecting ifTrue: [ out add: ln ] ] ].
		                     out asArray ].

	"1. SpeculativeInliner 3 sites: inl_mdok (// and \\), inl_bsnok (bitShift: < 0), inl_bspok2 (bitShift: >= 0)"
	inlCalleeCls := self newTempClassNamed: #LLVMPack3L4InlCallee slots: #(  ).
	inlCallerCls := self newTempClassNamed: #LLVMPack3L4InlCaller slots: #(  ).
	inlCalleeCls compile: 'divModShiftA: a b: b s: s ^ ((a // b) + (a \\ b)) + (a bitShift: s)'.
	inlCalleeCm := inlCalleeCls >> #divModShiftA:b:s:.
	inlCallerCls compile: 'callInlOn: h a: a b: b s: s ^ h divModShiftA: a b: b s: s'.
	inlCallerCm := inlCallerCls >> #callInlOn:a:b:s:.
	inlSendPc := self findSendPcOfSelector: #divModShiftA:b:s: inMethod: inlCallerCm.
	inlSite := LLVMOrcPicSite fromPrimitiveTuple: {
			           inlSendPc.
			           3.
			           1.
			           inlCalleeCls basicIdentityHash.
			           (LLVMAOTFrameModel headerOopForMethod: inlCalleeCm).
			           (LLVMAOTRuntimeABI
				            fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: inlCalleeCm)
				            bytecodes: (self extractBytecodesOf: inlCalleeCm)).
			           (self extractBytecodesOf: inlCalleeCm) size.
			           0.
			           (LLVMAOTRuntimeABI literalHashForMethod: inlCalleeCm) }.
	inlSite resolvedCalleeMethod: inlCalleeCm.
	inlIr := (LLVMAOTSliceLowering new
		          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		          enableClusterInlining: false;
		          speculativeEpoch: 21;
		          picFeedback: (Dictionary new at: inlSendPc put: inlSite; yourself);
		          lowerMethod: inlCallerCm) irString.

	[
		| mdLines bsnLines bspLines |
		mdLines := extractBlockLines value: inlIr value: 'inl_mdok'.
		bsnLines := extractBlockLines value: inlIr value: 'inl_bsnok'.
		bspLines := extractBlockLines value: inlIr value: 'inl_bspok2'.
		self assert: mdLines isNotEmpty.
		self assert: bsnLines isNotEmpty.
		self assert: bspLines isNotEmpty.
		"inl_mdok: non-negative [0, 2^60 - 1] -> shl nuw nsw + or disjoint"
		self assert: (mdLines anySatisfy: [ :ln | ln includesSubstring: '= shl nuw nsw i64 ' ]).
		self assert: (mdLines anySatisfy: [ :ln | (ln includesSubstring: '= or disjoint i64 ') and: [ ln endsWith: ', 1' ] ]).
		self deny: (mdLines anySatisfy: [ :ln | (ln includesSubstring: '= or i64 ') and: [ ln endsWith: ', 1' ] ]).
		"inl_bsnok & inl_bspok2: signed 61-bit -> shl nsw (NO nuw!) + or disjoint"
		self assert: (bsnLines anySatisfy: [ :ln | ln includesSubstring: '= shl nsw i64 ' ]).
		self deny: (bsnLines anySatisfy: [ :ln | ln includesSubstring: '= shl nuw' ]).
		self assert: (bsnLines anySatisfy: [ :ln | (ln includesSubstring: '= or disjoint i64 ') and: [ ln endsWith: ', 1' ] ]).
		self assert: (bspLines anySatisfy: [ :ln | ln includesSubstring: '= shl nsw i64 ' ]).
		self deny: (bspLines anySatisfy: [ :ln | ln includesSubstring: '= shl nuw' ]).
		self assert: (bspLines anySatisfy: [ :ln | (ln includesSubstring: '= or disjoint i64 ') and: [ ln endsWith: ', 1' ] ]) ] value.
	self runOptO3OnIr: inlIr label: 'l4_spec_inliner_tagging'.

	"2. ClusterCompiler 3 sites: cdiv_ok (// and \\), cbsh_ok (bitShift:), cabs_ok_ (abs)"
	clCalleeCls := self newTempClassNamed: #LLVMPack3L4ClusterCallee slots: #(  ).
	clCallerCls := self newTempClassNamed: #LLVMPack3L4ClusterCaller slots: #(  ).
	clCalleeCls compile: 'clusterDivModShiftAbsA: a b: b s: s ^ ((a // b) + (a \\ b)) + (a bitShift: s) + a abs'.
	clCalleeCm := clCalleeCls >> #clusterDivModShiftAbsA:b:s:.
	clCallerCls compile: 'callClusterOn: h a: a b: b s: s ^ h clusterDivModShiftAbsA: a b: b s: s'.
	clCallerCm := clCallerCls >> #callClusterOn:a:b:s:.
	clSendPc := self findSendPcOfSelector: #clusterDivModShiftAbsA:b:s: inMethod: clCallerCm.
	absPc := self findSendPcOfSelector: #abs inMethod: clCalleeCm.
	clSite := LLVMOrcPicSite fromPrimitiveTuple: {
			          clSendPc.
			          3.
			          1.
			          clCalleeCls basicIdentityHash.
			          (LLVMAOTFrameModel headerOopForMethod: clCalleeCm).
			          (LLVMAOTRuntimeABI
				           fnv1a64ForHeaderOop: (LLVMAOTFrameModel headerOopForMethod: clCalleeCm)
				           bytecodes: (self extractBytecodesOf: clCalleeCm)).
			          (self extractBytecodesOf: clCalleeCm) size.
			          0.
			          (LLVMAOTRuntimeABI literalHashForMethod: clCalleeCm) }.
	clSite resolvedCalleeMethod: clCalleeCm.
	absSite := LLVMOrcPicSite fromPrimitiveTuple: {
			           absPc. 0. 1. 1. "SmallInteger classIndex = 1"
			           (LLVMAOTFrameModel headerOopForMethod: (SmallInteger lookupSelector: #abs)).
			           0. 1. 0. 0 }.
	clIr := (LLVMAOTSliceLowering new
		         targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		         enableClusterInlining: true;
		         speculativeEpoch: 23;
		         picFeedback: (Dictionary new at: clSendPc put: clSite; yourself);
		         picResolverBlock: [ :cm |
			         cm == clCalleeCm
				         ifTrue: [ Dictionary new at: absPc put: absSite; yourself ]
				         ifFalse: [ nil ] ];
		         lowerMethod: clCallerCm) irString.
	self assert: (clIr includesSubstring: '@orc_cluster_').

	[
		| cdivLines cbshLines cabsLines |
		cdivLines := extractBlockLines value: clIr value: 'cdiv_ok'.
		cbshLines := extractBlockLines value: clIr value: 'cbsh_ok'.
		cabsLines := extractBlockLines value: clIr value: 'cabs_ok_'.
		self assert: cdivLines isNotEmpty.
		self assert: cbshLines isNotEmpty.
		self assert: cabsLines isNotEmpty.
		"cdiv_ok & cabs_ok_: non-negative [0, 2^60 - 1] -> shl nuw nsw + or disjoint"
		self assert: (cdivLines anySatisfy: [ :ln | ln includesSubstring: '= shl nuw nsw i64 ' ]).
		self assert: (cdivLines anySatisfy: [ :ln | (ln includesSubstring: '= or disjoint i64 ') and: [ ln endsWith: ', 1' ] ]).
		self assert: (cabsLines anySatisfy: [ :ln | ln includesSubstring: '= shl nuw nsw i64 ' ]).
		self assert: (cabsLines anySatisfy: [ :ln | (ln includesSubstring: '= or disjoint i64 ') and: [ ln endsWith: ', 1' ] ]).
		"cbsh_ok: signed 61-bit -> shl nsw (NO nuw!) + or disjoint"
		self assert: (cbshLines anySatisfy: [ :ln | ln includesSubstring: '= shl nsw i64 ' ]).
		self deny: (cbshLines anySatisfy: [ :ln | (ln includesSubstring: '= shl nuw' ) ]).
		self assert: (cbshLines anySatisfy: [ :ln | (ln includesSubstring: '= or disjoint i64 ') and: [ ln endsWith: ', 1' ] ]) ] value.
	self runOptO3OnIr: clIr label: 'l4_cluster_tagging'.

	"3. Live ORC execution with negative and boundary SmallIntegers (verifying signed bitShift: has zero nuw poison!)"
	(LLVMOrcEngine isAvailable and: [ engine isTelemetrySupported ]) ifFalse: [ ^ self ].
	engine enable.
	inlHelper := inlCalleeCls new.
	clHelper := clCalleeCls new.
	inst := clCallerCls new.
	1 to: 80 do: [ :k |
		self assert: (inlCallerCls new callInlOn: inlHelper a: 17 b: 5 s: -2) equals: (17 // 5) + (17 \\ 5) + (17 bitShift: -2).
		self assert: (inst callClusterOn: clHelper a: -17 b: 5 s: 3) equals: (-17 // 5) + (-17 \\ 5) + (-17 bitShift: 3) + -17 abs ].
	engine compileAndInstall: inlCallerCm optLevel: 3.
	engine compileAndInstall: clCallerCm optLevel: 3.
	self assert: (inlCallerCls new callInlOn: inlHelper a: 17 b: 5 s: -2) equals: 3 + 2 + 4.
	self assert: (inlCallerCls new callInlOn: inlHelper a: 17 b: 5 s: 3) equals: 3 + 2 + 136.
	self assert: (inlCallerCls new callInlOn: inlHelper a: -17 b: 5 s: -2) equals: (-17 // 5) + (-17 \\ 5) + (-17 bitShift: -2).
	self assert: (inlCallerCls new callInlOn: inlHelper a: -17 b: 5 s: 3) equals: (-17 // 5) + (-17 \\ 5) + (-17 bitShift: 3).
	self assert: (inst callClusterOn: clHelper a: 17 b: 5 s: 3) equals: 3 + 2 + 136 + 17.
	self assert: (inst callClusterOn: clHelper a: 17 b: 5 s: -2) equals: 3 + 2 + 4 + 17.
	self assert: (inst callClusterOn: clHelper a: -17 b: 5 s: 3) equals: (-17 // 5) + (-17 \\ 5) + (-17 bitShift: 3) + 17.
	self assert: (inst callClusterOn: clHelper a: SmallInteger minVal b: 5 s: -1) equals: (SmallInteger minVal // 5) + (SmallInteger minVal \\ 5) + (SmallInteger minVal bitShift: -1) + SmallInteger minVal abs
]

{ #category : 'tests - turn 3 review hardening' }
LLVMFrontendPerformancePackTest >> testTurn3ReviewM1bHigherPriorityPreemptionDuringRegistration [

	| cls probeCls m l6Cm probe defaultMArt defaultL6Art l6CallsOnDefault foldedL6Art |
	cls := self newTempClassNamed: #LLVMPack3M1bPreemptFixture slots: #(  ).
	probeCls := self newTempClassNamed: #LLVMPack3L6HashProbe slots: #( basicSizeCalls ).
	probeCls compile: 'basicSizeCalls ^ basicSizeCalls ifNil: [ 0 ]'.
	probeCls compile: 'basicSize
	basicSizeCalls := (basicSizeCalls ifNil: [ 0 ]) + 1.
	^ super basicSize'.

	cls compile: 'nn
	| v |
	v := 100000.
	#placeholderBytes.
	^ { v }'.
	m := cls >> #nn.
	self assert: (m objectAt: 2) equals: 100000.
	m objectAt: 3 put: (ByteArray new: 4096 withAll: 42).

	cls compile: 'l6ProbeMethod
	#placeholderProbe.
	^ 100000'.
	l6Cm := cls >> #l6ProbeMethod.
	probe := probeCls new.
	l6Cm objectAt: 2 put: probe.

	defaultMArt := LLVMAOTSliceLowering lowerMethod: m.
	defaultL6Art := LLVMAOTSliceLowering lowerMethod: l6Cm.
	l6CallsOnDefault := probe basicSizeCalls.

	LLVMOrcEngine isAvailable ifTrue: [
		| t warmT0 estMs |
		engine enable.
		engine disableDiskCache.
		engine foldImmediateLiterals: true.
		engine useSpeculativePicFeedback: false.
		t := cls new.

		warmT0 := Time millisecondClockValue.
		1 to: 2 do: [ :w |
			m objectAt: 2 put: 90000 + w.
			engine compileAndInstall: m optLevel: 0 ].
		estMs := (((Time millisecondClockValue - warmT0) // 2) max: 2) min: 25.

		1 to: 160 do: [ :iter |
			| v minDelay span delayMs doneSem mutProc iterT0 iterElapsed allCurrent |
			v := 100000 + (iter * 10).
			m objectAt: 2 put: v.
			minDelay := (estMs - 2) max: 1.
			span := ((estMs + 1) - minDelay + 1) max: 2.
			delayMs := iter \\ 5 = 0
				           ifTrue: [ ((iter // 5) \\ (estMs + 2)) + 1 ]
				           ifFalse: [ minDelay + ((iter - 1) \\ span) ].
			doneSem := Semaphore new.
			mutProc := [
				           [
					           (Delay forMilliseconds: delayMs) wait.
					           m objectAt: 2 put: v + 1 ]
					           ensure: [ doneSem signal ] ] newProcess.
			mutProc priority: Processor activePriority + 10.
			iterT0 := Time millisecondClockValue.
			[
				mutProc resume.
				engine compileAndInstall: m optLevel: 0.
				self
					assert: (doneSem waitTimeoutMilliseconds: 5000) not
					description: 'Timed out waiting for high-priority mutator process' ]
				ensure: [
					[ mutProc terminate ] on: Error do: [ :ignore | ] ].
			iterElapsed := Time millisecondClockValue - iterT0.
			(iterElapsed between: 2 and: estMs + 4) ifTrue: [
				estMs := ((estMs * 3) + iterElapsed) // 4 max: 2 ].
			allCurrent := (1 to: 4) allSatisfy: [ :i | t nn first = (v + 1) ].
			self
				assert: allCurrent
				description:
					'M1b TOCTOU: higher-priority preemption during registration installed stale folded literal on iter '
					, iter asString , ' (delayMs=' , delayMs asString , ', got '
					, t nn first printString , ', expected ' , (v + 1) printString
					, ', L6 default basicSizeCalls=' , l6CallsOnDefault asString , ')' ] ].

	self assert: defaultMArt expectedLiteralHash isNil.
	self deny: defaultMArt usedLiteralKeying.
	self assert: defaultL6Art expectedLiteralHash isNil.
	self deny: defaultL6Art usedLiteralKeying.
	self
		assert: l6CallsOnDefault = 0
		description:
			'L6: LLVMAOTSliceLowering lowerMethod: with default foldImmediateLiterals == false must not call literalHashForMethod:'.
	foldedL6Art := LLVMAOTSliceLowering new
		               foldImmediateLiterals: true;
		               lowerMethod: l6Cm.
	self assert: foldedL6Art usedLiteralKeying.
	self assert: foldedL6Art expectedLiteralHash notNil.
	self assert: probe basicSizeCalls >= 2
]

{ #category : 'tests - vector loops' }
LLVMFrontendPerformancePackTest >> testVectorLoopKeepsLimitOfReassignedTemp [
	"The limit temp is assigned in the loop, so its size must be read again in each iteration."

	| cls bytes ir |
	cls := self newTempClassNamed: #LLVMVecStaleLimitFixture slots: #(  ).
	cls compile: 'sum: x with: y
	<llvmAot>
	<llvmAotVectorize>
	<llvmAotType: #x as: #ByteArray>
	<llvmAotType: #y as: #ByteArray>
	| a s i |
	a := x. s := 0. i := 1.
	[ i <= a size ] whileTrue: [ a := y. s := s + (y at: i). i := i + 1 ].
	^ s'.
	cls compile: 'control: x with: y
	<llvmAot>
	<llvmAotVectorize>
	<llvmAotType: #x as: #ByteArray>
	<llvmAotType: #y as: #ByteArray>
	| a s i |
	a := x. s := 0. i := 1.
	[ i <= a size ] whileTrue: [ s := s + (y at: i). i := i + 1 ].
	^ s'.
	ir := (LLVMAOTSliceLowering lowerMethod: cls >> #sum:with: layout: LLVMTargetLayout defaultOffline) irString.
	self deny: (ir includesSubstring: '_vec_olatch').
	ir := (LLVMAOTSliceLowering lowerMethod: cls >> #control:with: layout: LLVMTargetLayout defaultOffline) irString.
	self assert: (ir includesSubstring: '_vec_olatch').
	LLVMOrcEngine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine enable.
	engine compileAndInstall: cls >> #sum:with:.
	bytes := [ :n | ByteArray new: n withAll: 1 ].
	5 timesRepeat: [
		self assert: (cls new sum: (bytes value: 3) with: (bytes value: 1000)) equals: 1000.
		self assert: (cls new sum: (bytes value: 1000) with: (bytes value: 3)) equals: 3 ]
]

{ #category : 'tests - vector loops' }
LLVMFrontendPerformancePackTest >> testVectorLoopReturnsToVectorCodeAfterEvent [
	"After an event between two chunks the loop goes back to the vector preheader, not to the scalar loop."

	| cls ir lines first branch |
	cls := self newTempClassNamed: #LLVMVecEventFixture slots: #(  ).
	cls compile: 'sum: x
	<llvmAot>
	<llvmAotVectorize>
	<llvmAotType: #x as: #ByteArray>
	| s i |
	s := 0. i := 1.
	[ i <= x size ] whileTrue: [ s := s + (x at: i). i := i + 1 ].
	^ s'.
	ir := (LLVMAOTSliceLowering lowerMethod: cls >> #sum: layout: LLVMTargetLayout defaultOffline) irString.
	lines := ir lines.
	first := lines findFirst: [ :line | line endsWith: '_vec_ev_stay:' ].
	self assert: first > 0.
	branch := (lines allButFirst: first) detect: [ :line | line trimBoth beginsWith: 'br ' ].
	[ branch trimBoth beginsWith: 'br i1' ] whileTrue: [
		self deny: (branch includesSubstring: '_scalar').
		first := lines indexOf: branch startingAt: first + 1.
		branch := (lines allButFirst: first) detect: [ :line | line trimBoth beginsWith: 'br ' ] ].
	self deny: (branch includesSubstring: '_scalar')
]

{ #category : 'tests - vector loops' }
LLVMFrontendPerformancePackTest >> testVectorLoopWithSharedSubexpressionsCompilesInTime [
	"Each temp is used twice, so the expression is a graph with 2^40 paths. The analysis must visit each node once."

	| cls source ms artifact |
	cls := self newTempClassNamed: #LLVMVecSharedExprFixture slots: #(  ).
	source := String streamContents: [ :s |
		          s nextPutAll: 'chain: x
	<llvmAot>
	<llvmAotVectorize>
	<llvmAotType: #x as: #ByteArray>
	| s i t |
	s := 0. i := 1.
	[ i <= x size ] whileTrue: [
		t := x at: i.
'.
		          40 timesRepeat: [ s nextPutAll: '		t := (t bitAnd: 127) bitXor: (t bitOr: 1).'; lf ].
		          s nextPutAll: '		s := s + t. i := i + 1 ].
	^ s' ].
	cls compile: source.
	ms := Time millisecondsToRun: [
		      artifact := LLVMAOTSliceLowering
			                  lowerMethod: cls >> #chain:
			                  layout: LLVMTargetLayout defaultOffline ].
	self assert: ms < 20000.
	self assert: artifact irString notEmpty
]

{ #category : 'tests - sends' }
LLVMFrontendPerformancePackTest >> testRawGlobalLinesRegisterTheirNames [
	"A raw global line and a later declaration of the same name must give one definition."

	| module ir |
	module := LLVMModule named: 'raw_globals'.
	module addRawGlobalLine: '@llvmir_aot_ksel = external global [16 x i64], align 8'.
	module addRawGlobalLine: '@llvmir_aot_ksel = external global [16 x i64], align 8'.
	ir := module printIR.
	self assert: (ir lines count: [ :line | line beginsWith: '@llvmir_aot_ksel = ' ]) equals: 1
]

{ #category : 'tests - decoding' }
LLVMFrontendPerformancePackTest >> testPushCharacterIsExtendedByExtendB [
	"Bytecode 233 takes its high byte from Extend B (225). The image compiler uses literals, so the test writes the bytecodes."

	| cls method code ins |
	ins := (LLVMSistaDecoder decodeBytecodes: #[ 225 1 233 44 92 ]) byPc at: 0.
	self assert: ins charCode equals: 300.
	ins := (LLVMSistaDecoder decodeBytecodes: #[ 225 255 232 44 92 ]) byPc at: 0.
	self assert: ins pushIntegerValue equals: -212.
	self
		should: [ LLVMSistaDecoder decodeBytecodes: #[ 225 255 233 44 92 ] ]
		raise: LLVMOrcUnsupportedMethod.

	cls := self newTempClassNamed: #LLVMPushCharFixture slots: #(  ).
	cls compile: 'character ^ 200 + 1 + 1'.
	cls compile: 'loop: n
	| r |
	1 to: n do: [ :i | r := self character ].
	^ r'.
	method := cls >> #character.
	code := #[ 225 1 233 44 92 ].
	self assert: method endPC - method initialPC + 1 >= code size.
	code withIndexDo: [ :byte :i | method at: method initialPC + i - 1 put: byte ].
	method flushCache.
	self assert: (cls new loop: 2000) equals: (Character value: 300).
	LLVMOrcEngine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine enable.
	engine compileAndInstall: method.
	self assert: (cls new loop: 10) equals: (Character value: 300)
]

{ #category : 'tests' }
LLVMFrontendPerformancePackTest >> testLeafPrimitivesSentFromNativeCode [
	"`class` is answered by the send probe, other primitives without allocation by a short path in the VM. All must answer and fail as in the interpreter."

	| cls sources inputs ir expected |
	cls := self newTempClassNamed: #LLVMLeafPrimFixture slots: #( x ).
	sources := {
		           (#opClass: -> 'class').
		           (#opSize: -> 'basicSize').
		           (#opHash: -> 'identityHash').
		           (#opTruncated: -> 'truncated').
		           (#opInteger: -> 'asInteger').
		           (#opCharacter: -> 'asCharacter') }.
	sources do: [ :each | cls compile: each key , ' x ^ x ' , each value ].
	inputs := {
		          5. -3. 0. SmallInteger maxVal. SmallInteger maxVal + 1. 1114111. 1 << 30.
		          2.5. -2.5. 1.0e17. 1.0e300. 1.0e-300. Float nan. Float infinity. (1 / 3).
		          $a. (Character value: 300). nil. true. Object. Object class. Object new.
		          'abc'. #abc. 'abc' asWideString. #( 1 2 ). (Array new: 300). #[ 1 2 3 ]. (1 to: 3).
		          (WordArray new: 3). (DoubleByteArray new: 5). (OrderedCollection new). (Bag new).
		          (Object >> #printString). [ :a | a ]. thisContext. (3 @ 4). Smalltalk. cls new }.
	expected := sources collect: [ :each |
		            inputs collect: [ :in | [ cls new perform: each key with: in ] on: Error do: [ :e | e class ] ] ].
	ir := (LLVMAOTSliceLowering lowerMethod: cls >> #opClass: layout: LLVMTargetLayout defaultOffline) irString.
	self assert: (ir includesSubstring: 'do_class').
	LLVMOrcEngine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	engine enable.
	sources withIndexDo: [ :each :i |
		| installed |
		installed := engine compileAndInstall: cls >> each key.
		3 timesRepeat: [
			inputs withIndexDo: [ :in :k |
				| result |
				result := [ cls new perform: each key with: in ] on: Error do: [ :e | e class ].
				self assert: result equals: ((expected at: i) at: k) ] ].
		self assert: installed hits > 0 ]
]

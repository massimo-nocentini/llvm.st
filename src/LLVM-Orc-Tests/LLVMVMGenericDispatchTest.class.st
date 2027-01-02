"
I verify VM-native multiple dispatch (`LLVMGenericDispatch`, `LLVMDispatchPredicate`, `LLVMGenericDecisionTreeCompiler`, `LLVMOrcPicSite` V4, `LLVMOrcEngine` ABI v4, and `LLVMAOTSpeculativeInliner` caller-side multi-arg loop devirtualization):

- Spur64 11-slot descriptor layout (`magic = 16r47445631`, stub `literalAt: 1` named primitive, `literalAt: 2` descriptor) and zero-wrapper normal Smalltalk message sends;
- `#symmetric` (Julia dominance + `LLVMAmbiguousMethodError`) vs `#clos` (left-to-right), `whenExact:` vs `when:`, `LLVMNoApplicableMethodError`, `fallback:`, and `<multiMethod:...>` pragmas;
- O(1) DFS `preorderTable` subclass intervals and automatic refresh + epoch invalidation on mid-session dynamic subclass creation;
- O(1) `Trait` bitset tables (`traitTables`) across direct users, transitive trait users, and subclasses (`class > trait > wildcard`);
- All 8 composable Spur64 shape/value predicates (`byteSizeAtLeast:`, `byteSizeLessThan:`, `slotSizeAtLeast:`, `slotSizeLessThan:`, `smiBetween:and:`, `equals:`, `nonEmpty`, `&` flattening & depth <= 4 validation);
- `callNextMethod` chaining + `LLVMNoNextMethodError`;
- Zero stub frame (`thisContext sender method`), moving GC stress, Pass 2 multi-arg PIC surfacing, LLVM 23 `opt -O3` / `llc` decision-tree & caller-devirtualization IR verification, and live ORC ABI v4 direct leaf (`orcDirectHits`) + indexed (`orcIndexHits`) execution.
"
Class {
	#name : 'LLVMVMGenericDispatchTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'temporaryClasses',
		'temporaryTraits',
		'definedGenerics',
		'wasEnabled',
		'wasAutoCompile',
		'wasAutoTierUp',
		'wasAutoCompileOnIdle',
		'wasUseSpeculative'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> bang [

	^ String with: $!
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> discoverToolEnvVar: envVarName fallbackName: toolName [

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
LLVMVMGenericDispatchTest >> extractBytecodesOf: aCompiledMethod [

	| start end bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bytes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> findSendPcOfSelector: aSelector inMethod: aCompiledMethod [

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
LLVMVMGenericDispatchTest >> newStaleDispatchEntry [

	| host |
	host := self newTempClassNamed: #LLVMGDStaleHost superclass: Object slots: #(  ).
	self trackGeneric: #staleEval: on: host.
	LLVMGenericDispatch
		for: #staleEval:
		on: host
		whenExact: { host. SmallInteger }
		compile: 'staleEval: x ^ x + 3'.
	^ LLVMGenericDispatch entryFor: #staleEval: on: host
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> newStubDispatchEngineClass [
	"An engine without plugin, that logs what it gets and can run a block while a dispatcher is built or installed"

	| stubEngineClass |
	stubEngineClass := self
		                   newTempClassNamed: #LLVMGDStaleEngine
		                   superclass: LLVMOrcEngine
		                   slots: #( #log #whileBuilding #whileInstalling ).
	stubEngineClass
		compile: 'log ^ log ifNil: [ log := OrderedCollection new ]';
		compile: 'whileBuilding: aBlock whileBuilding := aBlock';
		compile: 'whileInstalling: aBlock whileInstalling := aBlock';
		compile: 'isGenericDispatcherSupported ^ true';
		compile: 'isEnabled ^ true';
		compile: 'vmLayout
	whileBuilding value.
	^ LLVMTargetLayout defaultOffline';
		compile: 'installGenericDispatcherId: id epoch: epoch ir: ir symbol: symbol optLevel: optLevel
	whileInstalling value.
	^ #unit';
		compile: 'retireCodeUnit: aUnit self log add: #retired -> aUnit';
		compile: 'uninstallGenericDispatcherId: id self log add: #uninstalled -> id'.
	^ stubEngineClass
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> newTempClassNamed: aSymbol superclass: aSuperclass slots: aSlotNamesArray [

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
LLVMVMGenericDispatchTest >> newTempClassNamed: aSymbol superclass: aSuperclass traits: aTraitComposition slots: aSlotNamesArray [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		[ old removeFromSystem ] on: Error do: [ :ignore | ] ].
	cls := (aSuperclass << aSymbol
		        traits: aTraitComposition;
		        slots: aSlotNamesArray;
		        package: 'LLVM-Orc-Tests-Temp') install.
	temporaryClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> newTempTraitNamed: aSymbol [

	| tr |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		[ old removeFromSystem ] on: Error do: [ :ignore | ] ].
	tr := (Trait << aSymbol
		       package: 'LLVM-Orc-Tests-Temp') install.
	temporaryTraits add: tr.
	^ tr
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ libC uniqueInstance system: aCommandString
]

{ #category : 'running' }
LLVMVMGenericDispatchTest >> setUp [

	super setUp.
	temporaryClasses := OrderedCollection new.
	temporaryTraits := OrderedCollection new.
	definedGenerics := OrderedCollection new.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isAvailable and: [ engine isEnabled ].
	wasAutoCompile := engine autoCompilePragmas.
	wasAutoTierUp := engine autoTierUp.
	wasAutoCompileOnIdle := engine isAutoCompileOnIdleEnabled.
	wasUseSpeculative := engine useSpeculativePicFeedback.
	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	engine autoCompilePragmas: false.
	engine autoTierUp: false.
	engine useSpeculativePicFeedback: true
]

{ #category : 'running' }
LLVMVMGenericDispatchTest >> tearDown [

	[ engine disableAutoCompileOnIdle ] on: Error do: [ :ignore | ].
	definedGenerics ifNotNil: [
		definedGenerics reverseDo: [ :pair |
			[ LLVMGenericDispatch undefine: pair value on: pair key ]
				on: Error
				do: [ :ignore | ] ] ].
	temporaryClasses ifNotNil: [
		temporaryClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				[ cls removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].
	temporaryTraits ifNotNil: [
		temporaryTraits reverseDo: [ :tr |
			(Smalltalk globals at: tr name ifAbsent: [ nil ]) == tr ifTrue: [
				[ tr removeFromSystem ] on: Error do: [ :ignore | ] ] ] ].
	engine autoCompilePragmas: wasAutoCompile == true.
	engine autoTierUp: wasAutoTierUp == true.
	engine useSpeculativePicFeedback: wasUseSpeculative == true.
	LLVMOrcEngine isAvailable ifTrue: [
		[ engine uninstallAllGenericDispatchers ] on: Error do: [ :ignore | ].
		[ engine retireAll ] on: Error do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		[ engine enable: wasEnabled == true ] on: Error do: [ :ignore | ] ].
	wasAutoCompileOnIdle == true ifTrue: [
		[ engine enableAutoCompileOnIdle ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'tests -predicates' }
LLVMVMGenericDispatchTest >> testAllEightDispatchPredicatesFlatteningDepthAndSpecificity [

	| host pByteGe pByteLt pSlotGe pSlotLt pSmi pEqSym pEqNil pNonEmpty compound deep5 obj |
	host := self newTempClassNamed: #LLVMGDPredHost superclass: Object slots: #(  ).
	self trackGeneric: #classifyArg: on: host.

	pByteGe := LLVMDispatchPredicate arg: 1 byteSizeAtLeast: 8.
	pByteLt := LLVMDispatchPredicate arg: 1 byteSizeLessThan: 4.
	pSlotGe := LLVMDispatchPredicate arg: 1 slotSizeAtLeast: 3.
	pSlotLt := LLVMDispatchPredicate arg: 1 slotSizeLessThan: 2.
	pSmi := LLVMDispatchPredicate arg: 1 smiBetween: -5 and: 10.
	pEqSym := LLVMDispatchPredicate arg: 1 equals: #magic.
	pEqNil := LLVMDispatchPredicate arg: 1 equals: nil.
	pNonEmpty := (LLVMDispatchPredicate arg: 1) nonEmpty.

	self assert: pByteGe asSpecArray equals: #( 1 1 8 ).
	self assert: pByteLt asSpecArray equals: #( 2 1 4 ).
	self assert: pSlotGe asSpecArray equals: #( 3 1 3 ).
	self assert: pSlotLt asSpecArray equals: #( 4 1 2 ).
	self assert: pSmi asSpecArray equals: #( 5 1 -5 10 ).
	self assert: pEqSym asSpecArray equals: #( 6 1 #magic ).
	self assert: pNonEmpty asSpecArray equals: #( 7 1 ).
	self assert: (LLVMDispatchPredicate argNonEmpty: 1) asSpecArray equals: #( 7 1 ).

	"Nested & flattens cleanly into a single top-level AND_ALL #(8 #(...)) of depth 2"
	compound := (pNonEmpty & pByteGe) & (LLVMDispatchPredicate arg: 1 byteSizeLessThan: 16).
	self assert: compound asSpecArray first equals: 8.
	self assert: compound asSpecArray second size equals: 3.
	self assert: compound depth equals: 2.
	self assert: compound specificityWeight equals: 1 + 2 + 2.
	self assert: (compound printString includesSubstring: 'arg[1] nonEmpty').
	self assert: (compound printString includesSubstring: 'byteSize >= 8').

	"Explicit nesting depth > 4 raises LLVMGenericDispatchError"
	deep5 := { 8. { { 8. { { 8. { { 8. { #( 7 0 ) } } } } } } } }.
	self should: [ LLVMDispatchPredicate fromSpec: deep5 ] raise: LLVMGenericDispatchError.

	LLVMGenericDispatch define: #classifyArg: on: host policy: #symmetric.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. ByteArray }
		where: pByteLt
		compile: 'classifyArg: x ^ #tinyBytes'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. ByteArray }
		where: pByteGe
		compile: 'classifyArg: x ^ #atLeast8Bytes'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. ByteArray }
		where: compound
		compile: 'classifyArg: x ^ #compound8To15Bytes'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. Array }
		where: pSlotGe
		compile: 'classifyArg: x ^ #arrayGe3'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. Array }
		where: pSlotLt
		compile: 'classifyArg: x ^ #arrayLt2'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. WordArray }
		where: pNonEmpty
		compile: 'classifyArg: x ^ #nonEmptyWords'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. SmallInteger }
		where: pSmi
		compile: 'classifyArg: x ^ #smiInRange'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. SmallInteger }
		where: (LLVMDispatchPredicate arg: 1 equals: 7)
		compile: 'classifyArg: x ^ #exactSeven'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. nil }
		where: pEqSym
		compile: 'classifyArg: x ^ #magicSymbol'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. nil }
		where: pEqNil
		compile: 'classifyArg: x ^ #nilArg'.
	LLVMGenericDispatch
		for: #classifyArg:
		on: host
		when: { host. nil }
		compile: 'classifyArg: x ^ #wildcard'.

	obj := host new.
	self assert: (obj classifyArg: #[ 1 2 ]) equals: #tinyBytes.
	"8..15 bytes matches BOTH pByteGe (weight 2) and compound (weight 5); compound wins!"
	self assert: (obj classifyArg: (ByteArray new: 12)) equals: #compound8To15Bytes.
	"20 bytes matches only pByteGe"
	self assert: (obj classifyArg: (ByteArray new: 20)) equals: #atLeast8Bytes.
	self assert: (obj classifyArg: #( a b c d )) equals: #arrayGe3.
	self assert: (obj classifyArg: #( a )) equals: #arrayLt2.
	self assert: (obj classifyArg: (WordArray with: 42)) equals: #nonEmptyWords.
	self assert: (obj classifyArg: WordArray new) equals: #wildcard.
	"7 matches BOTH smiBetween:-5 and: 10 (weight 3) and equals: 7 (weight 4); equals: 7 wins!"
	self assert: (obj classifyArg: 7) equals: #exactSeven.
	self assert: (obj classifyArg: -5) equals: #smiInRange.
	self assert: (obj classifyArg: 99) equals: #wildcard.
	self assert: (obj classifyArg: #magic) equals: #magicSymbol.
	self assert: (obj classifyArg: nil) equals: #nilArg
]

{ #category : 'tests - chaining' }
LLVMVMGenericDispatchTest >> testCallNextMethodChainingAndNoNextMethodError [

	| base mid leaf leafObj |
	base := self newTempClassNamed: #LLVMGDNextBase superclass: Object slots: #(  ).
	mid := self newTempClassNamed: #LLVMGDNextMid superclass: base slots: #(  ).
	leaf := self newTempClassNamed: #LLVMGDNextLeaf superclass: mid slots: #(  ).
	self trackGeneric: #traceChain: on: base.
	self trackGeneric: #endOfChain on: base.

	"Outside any generic call, callNextMethod signals LLVMNoNextMethodError (ec = 104)"
	self
		should: [ LLVMGenericDispatch callNextMethod ]
		raise: LLVMNoNextMethodError
		withExceptionDo: [ :ex | self assert: ex errorCode equals: 104 ].

	LLVMGenericDispatch define: #traceChain: on: base policy: #symmetric.
	LLVMGenericDispatch
		for: #traceChain:
		on: base
		when: { base. Object }
		compile: 'traceChain: tag ^ { #base. tag }'.
	LLVMGenericDispatch
		for: #traceChain:
		on: base
		when: { mid. Integer }
		compile: 'traceChain: tag ^ { #mid } , LLVMGenericDispatch callNextMethod'.
	LLVMGenericDispatch
		for: #traceChain:
		on: base
		when: { leaf. SmallInteger }
		compile: 'traceChain: tag ^ { #leaf } , LLVMGenericDispatch callNextMethod'.

	leafObj := leaf new.
	self assert: (leafObj traceChain: 42) equals: #( #leaf #mid #base 42 ).
	self assert: (mid new traceChain: 42) equals: #( #mid #base 42 ).

	"callNextMethodWithArguments: forwards explicit replacement arguments down the chain"
	self trackGeneric: #scaleChain: on: base.
	LLVMGenericDispatch
		for: #scaleChain:
		on: base
		when: { base. Integer }
		compile: 'scaleChain: n ^ n * 10'.
	LLVMGenericDispatch
		for: #scaleChain:
		on: base
		when: { leaf. SmallInteger }
		compile: 'scaleChain: n ^ 1 + (LLVMGenericDispatch callNextMethodWithArguments: { self. n + 5 })'.
	self assert: (leafObj scaleChain: 3) equals: 81.

	"End-of-chain callNextMethod inside least-specific method raises LLVMNoNextMethodError"
	LLVMGenericDispatch
		for: #endOfChain
		on: base
		when: { base }
		compile: 'endOfChain ^ LLVMGenericDispatch callNextMethod'.
	self
		should: [ leafObj endOfChain ]
		raise: LLVMNoNextMethodError
		withExceptionDo: [ :ex | self assert: ex errorCode equals: 104 ]
]

{ #category : 'tests - devirtualization' }
LLVMVMGenericDispatchTest >> testCallerSideLoopDevirtualizationEmitsMultiArgGuardsAndInlinesTarget [

	| shape circle rect callerCls stub calleeCm callerCm sendPc shapeCi circleCi rectCi litHash genericMonoSite predSite polyArgSite picMap lowering artifact ir optIr |
	shape := self newTempClassNamed: #LLVMGDDevirtShape superclass: Object slots: #(  ).
	circle := self newTempClassNamed: #LLVMGDDevirtCircle superclass: shape slots: #( #radius ).
	rect := self newTempClassNamed: #LLVMGDDevirtRect superclass: shape slots: #( #width ).
	callerCls := self newTempClassNamed: #LLVMGDDevirtCaller superclass: Object slots: #(  ).
	self trackGeneric: #scaleWith: on: shape.
	self trackGeneric: #blendWith:factor: on: shape.

	circle compile: 'radius: r radius := r'.
	rect compile: 'width: w width := w'.

	LLVMGenericDispatch
		for: #scaleWith:
		on: shape
		when: { circle. SmallInteger }
		compile: 'scaleWith: k ^ radius * k + 1'.
	LLVMGenericDispatch
		for: #scaleWith:
		on: shape
		when: { rect. SmallInteger }
		compile: 'scaleWith: k ^ width + k'.

	stub := shape >> #scaleWith:.
	calleeCm := ((LLVMGenericDispatch descriptorFor: #scaleWith: on: shape) at: 5) first at: 6.
	litHash := engine literalHashFor: calleeCm.

	"Uninstalled target CompiledMethod from when:compile: MUST resolve cleanly via engine key lookup!"
	shapeCi := LLVMGenericDispatch classTagForClass: shape.
	circleCi := LLVMGenericDispatch classTagForClass: circle.
	rectCi := LLVMGenericDispatch classTagForClass: rect.
	self assert: shapeCi > 7.
	self
		assert: (engine
				 resolveCompiledMethodForHeader: ((engine methodKeyFor: calleeCm) at: 1)
				 hash: ((engine methodKeyFor: calleeCm) at: 2)
				 bcLen: ((engine methodKeyFor: calleeCm) at: 3)
				 litHash: litHash)
		identicalTo: calleeCm.

	callerCls compile: 'sumScaled: aShape count: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + (aShape scaleWith: i).
		i := i + 1 ].
	^ acc'.
	callerCm := callerCls >> #sumScaled:count:.
	sendPc := self findSendPcOfSelector: #scaleWith: inMethod: callerCm.

	"1. Generic monomorphic V4 PIC site (picFlags = 4 (generic) | 8 (arg0_mono) = 12)"
	genericMonoSite := LLVMOrcPicSite fromPrimitiveTuple: {
			                   sendPc.
			                   1.
			                   1.
			                   circleCi.
			                   ((engine methodKeyFor: calleeCm) at: 1).
			                   ((engine methodKeyFor: calleeCm) at: 2).
			                   ((engine methodKeyFor: calleeCm) at: 3).
			                   0.
			                   litHash.
			                   1.
			                   0.
			                   12 }.
	self assert: genericMonoSite isGenericDispatch.
	self assert: genericMonoSite isArg0Monomorphic.
	self deny: genericMonoSite isPredicated.
	self assert: genericMonoSite rcvrClassName equals: 'LLVMGDDevirtCircle'.
	self assert: genericMonoSite arg0ClassName equals: 'SmallInteger'.
	self assert: (genericMonoSite resolveCalleeUsing: engine) identicalTo: calleeCm.

	picMap := Dictionary new
		          at: sendPc put: genericMonoSite;
		          yourself.
	lowering := LLVMAOTSliceLowering new
		            targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		            picFeedback: picMap;
		            speculativeEpoch: 77;
		            yourself.
	artifact := lowering lowerMethod: callerCm.
	ir := artifact irString.

	self assert: artifact usedSpeculation.
	self assert: (ir includesSubstring: self bang , 'llvmir.aot.speculative').
	self assert: (ir includesSubstring: 'spec_arg0').
	self assert: (ir includesSubstring: 'spec_inl').
	self assert: (ir includesSubstring: ', ' , circleCi asString).
	self assert: (ir includesSubstring: '@llvm.smul.with.overflow.i64').

	optIr := self
		         verifyIRWithOptAndLlcIfAvailable: ir
		         triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		         label: 'caller_generic_devirt_1arg'.
	optIr ifNotNil: [
		self assert: (optIr includesSubstring: 'define ') ].

	"2. Predicated generic PIC site (picFlags = 4 | 8 | 32 = 44) MUST NOT devirtualize without predicate!"
	predSite := LLVMOrcPicSite fromPrimitiveTuple: {
			            sendPc. 1. 1. circleCi.
			            ((engine methodKeyFor: calleeCm) at: 1).
			            ((engine methodKeyFor: calleeCm) at: 2).
			            ((engine methodKeyFor: calleeCm) at: 3).
			            0. litHash. 1. 0. 44 }.
	self assert: predSite isPredicated.
	self deny: (LLVMAOTSpeculativeInliner satisfiesMultiArgGuardsForSite: predSite nargs: 1).

	"3. Polymorphic arg0 on generic PIC site (picFlags = 4, arg0ClassIdx = 0) MUST NOT devirtualize!"
	polyArgSite := LLVMOrcPicSite fromPrimitiveTuple: {
			               sendPc. 1. 1. circleCi.
			               ((engine methodKeyFor: calleeCm) at: 1).
			               ((engine methodKeyFor: calleeCm) at: 2).
			               ((engine methodKeyFor: calleeCm) at: 3).
			               0. litHash. 0. 0. 4 }.
	self deny: (LLVMAOTSpeculativeInliner satisfiesMultiArgGuardsForSite: polyArgSite nargs: 1).

	"4. 2-arg generic send (arity = 3) with heap arg0 (rectCi) + SmallInteger arg1 (1) emits BOTH spec_arg0 and spec_arg1!"
	LLVMGenericDispatch
		for: #blendWith:factor:
		on: shape
		when: { circle. rect. SmallInteger }
		compile: 'blendWith: r factor: k ^ radius + k'.
	callerCls compile: 'run2Arg: aShape other: bShape factor: k
	^ aShape blendWith: bShape factor: k'.
	[
	| cm2 callee2 pc2 site2 art2 ir2 |
	cm2 := callerCls >> #run2Arg:other:factor:.
	callee2 := ((LLVMGenericDispatch descriptorFor: #blendWith:factor: on: shape) at: 5) first at: 6.
	pc2 := self findSendPcOfSelector: #blendWith:factor: inMethod: cm2.
	site2 := LLVMOrcPicSite fromPrimitiveTuple: {
			         pc2. 2. 1. circleCi.
			         ((engine methodKeyFor: callee2) at: 1).
			         ((engine methodKeyFor: callee2) at: 2).
			         ((engine methodKeyFor: callee2) at: 3).
			         0. (engine literalHashFor: callee2).
			         rectCi. 1. 28 }.
	site2 resolvedCalleeMethod: callee2.
	self assert: site2 isGenericDispatch.
	self assert: site2 isArg0Monomorphic.
	self assert: site2 isArg1Monomorphic.
	self assert: site2 arg0ClassName equals: 'LLVMGDDevirtRect'.
	self assert: site2 arg1ClassName equals: 'SmallInteger'.
	art2 := (LLVMAOTSliceLowering new
		         targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		         picFeedback: (Dictionary new at: pc2 put: site2; yourself);
		         speculativeEpoch: 88;
		         yourself) lowerMethod: cm2.
	ir2 := art2 irString.
	self assert: art2 usedSpeculation.
	self assert: (ir2 includesSubstring: 'spec_arg0').
	self assert: (ir2 includesSubstring: 'spec_arg1').
	self assert: (ir2 includesSubstring: ', ' , rectCi asString).
	self
		verifyIRWithOptAndLlcIfAvailable: ir2
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'caller_generic_devirt_2arg' ] value.

	self assert: (LLVMGenericDispatch isGenericStub: stub)
]

{ #category : 'tests - ir compilation' }
LLVMVMGenericDispatchTest >> testDecisionTreeCompilerEmitsValidLLVM23IRForSwitchPreorderTraitsPredicatesAndLeafInlining [

	| tr shape circle rect entry ir |
	tr := self newTempTraitNamed: #LLVMGDIRTrait.
	shape := self newTempClassNamed: #LLVMGDIRShape superclass: Object slots: #( #tag ).
	circle := self newTempClassNamed: #LLVMGDIRCircle superclass: shape slots: #( #radius ).
	rect := self
		        newTempClassNamed: #LLVMGDIRRect
		        superclass: shape
		        traits: tr
		        slots: #( #width ).
	self trackGeneric: #computeIR: on: shape.

	shape compile: 'complexLoop: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s'.

	LLVMGenericDispatch define: #computeIR: on: shape policy: #symmetric.
	"1. All-exact rule with pure leaf target -> switch i64 + inline leaf body + ret i32 1"
	LLVMGenericDispatch
		for: #computeIR:
		on: shape
		whenExact: { circle. SmallInteger }
		compile: 'computeIR: k ^ radius + k + 5'.
	"2. Subclass preorder interval rule with complex loop target -> desc+48 preorder load + ret i32 2"
	LLVMGenericDispatch
		for: #computeIR:
		on: shape
		when: { shape. SmallInteger }
		where: (LLVMDispatchPredicate arg: 1 smiBetween: 1 and: 100)
		method: (shape >> #complexLoop:).
	"3. Trait rule + compound byte/slot/symbol predicates -> desc+56 trait bitset + zero raw GC pointers"
	LLVMGenericDispatch
		for: #computeIR:
		on: shape
		when: { tr. ByteArray }
		where: (((LLVMDispatchPredicate arg: 1) nonEmpty)
				 & (LLVMDispatchPredicate arg: 1 byteSizeAtLeast: 4))
		compile: 'computeIR: bytes ^ tag'.
	LLVMGenericDispatch
		for: #computeIR:
		on: shape
		when: { shape. Array }
		where: (LLVMDispatchPredicate arg: 1 slotSizeLessThan: 8)
		compile: 'computeIR: arr ^ 77'.
	LLVMGenericDispatch
		for: #computeIR:
		on: shape
		when: { shape. nil }
		where: (LLVMDispatchPredicate arg: 1 equals: #specialKey)
		compile: 'computeIR: sym ^ 99'.
	"4. Incomparable symmetric pair to exercise compile-time conflict-peer ambiguity guard"
	LLVMGenericDispatch
		for: #computeIR:
		on: shape
		when: { circle. Number }
		compile: 'computeIR: n ^ 1'.
	LLVMGenericDispatch
		for: #computeIR:
		on: shape
		when: { shape. Float }
		compile: 'computeIR: n ^ 2'.

	entry := LLVMGenericDispatch entryFor: #computeIR: on: shape.
	ir := entry buildDecisionTreeIR.

	self assert: (ir includesSubstring: 'define i32 @llvm_gd_').
	self assert: (ir includesSubstring: '(ptr %vm, ptr %sp, i32 %nargs, ptr %out_val, i64 %desc) nounwind').
	self assert: (ir includesSubstring: 'switch i64').
	self assert: (ir includesSubstring: 'i64 48').
	self assert: (ir includesSubstring: 'i64 56').
	self assert: (ir includesSubstring: 'icmp ule i32').
	self assert: (ir includesSubstring: 'ret i32 1').
	self assert: (ir includesSubstring: 'ret i32 2').
	self assert: (ir includesSubstring: 'ret i32 0').
	self assert: (ir includesSubstring: self bang , 'tbaa').
	self assert: (ir includesSubstring: self bang , 'prof').
	self assert: (ir includesSubstring: 'Spur64 TBAA').

	self
		verifyIRWithOptAndLlcIfAvailable: ir
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'decision_tree_full'.
	self assert: rect notNil
]

{ #category : 'tests - core' }
LLVMVMGenericDispatchTest >> testDescriptorLayoutStubLiteralsAndPragmaRegistration [

	| base subA subB stub lit1 desc count a b |
	base := self newTempClassNamed: #LLVMGDLayoutBase superclass: Object slots: #( #v ).
	subA := self newTempClassNamed: #LLVMGDLayoutSubA superclass: base slots: #(  ).
	subB := self newTempClassNamed: #LLVMGDLayoutSubB superclass: base slots: #(  ).
	self trackGeneric: #interact: on: base.
	self trackGeneric: #unaryKind on: base.
	self trackGeneric: #<=> on: base.

	base compile: 'v: x v := x'.
	base compile: 'v ^ v'.

	subA compile: 'mmInteractAWithB: other
	<multiMethod: #interact: on: #LLVMGDLayoutBase types: #(#LLVMGDLayoutSubA #LLVMGDLayoutSubB)>
	^ v + (other v * 10)'.
	subB compile: 'mmInteractExactBWithB: other
	<multiMethod: #interact: on: #LLVMGDLayoutBase types: #(#LLVMGDLayoutSubB #LLVMGDLayoutSubB) exact: true>
	^ (v * 100) + other v'.
	base compile: 'mmInteractFallback: other
	<multiMethodFallback: #interact: on: #LLVMGDLayoutBase>
	^ -1'.

	count := LLVMGenericDispatch registerPragmasIn: base.
	count := count + (LLVMGenericDispatch registerPragmasIn: subA).
	count := count + (LLVMGenericDispatch registerPragmasIn: subB).
	self assert: count equals: 3.

	stub := base >> #interact:.
	self assert: (LLVMGenericDispatch isGenericStub: stub).
	self deny: (LLVMGenericDispatch isGenericStub: (base >> #v)).

	lit1 := stub literalAt: 1.
	self assert: lit1 isArray.
	self assert: (lit1 at: 1) asString equals: 'GenericDispatchVM'.
	self assert: (lit1 at: 2) asString equals: 'primitiveMultiDispatch'.

	desc := stub literalAt: 2.
	self assert: desc identicalTo: (LLVMGenericDispatch descriptorFor: #interact: on: base).
	self assert: desc size equals: 11.
	self assert: (desc at: 1) equals: 16r47445631.
	self assert: (desc at: 2) equals: 2.
	self assert: ((desc at: 4) isKindOf: SmallInteger).
	self assert: (desc at: 4) >= 1.
	self assert: (desc at: 5) size equals: 2.
	self assert: ((desc at: 6) isKindOf: WordArray).
	self assert: (desc at: 8) identicalTo: #interact:.
	self assert: (desc at: 9) identicalTo: base.
	self assert: (desc at: 10) identicalTo: (base >> #mmInteractFallback:).
	self assert: ((desc at: 11) between: 1 and: 65535).

	a := subA new v: 3; yourself.
	b := subB new v: 7; yourself.
	self assert: (a interact: b) equals: 73.
	self assert: (b interact: b) equals: 707.
	self assert: (b interact: a) equals: -1.

	"Unary and binary generic selectors also compile and dispatch cleanly without wrappers"
	LLVMGenericDispatch
		for: #unaryKind
		on: base
		when: { subA }
		compile: 'unaryKind ^ #isSubA'.
	LLVMGenericDispatch
		for: #<=>
		on: base
		when: { subA. subB }
		compile: '<=> other ^ v - other v'.
	self assert: a unaryKind equals: #isSubA.
	self assert: (a <=> b) equals: -4
]

{ #category : 'tests - hierarchy' }
LLVMVMGenericDispatchTest >> testDynamicSubclassCreationRefreshesPreorderTableAndInvalidatesEpoch [

	| shape circle entry epBefore preBefore startShapeBefore spanShapeBefore dynSub anonSub |
	shape := self newTempClassNamed: #LLVMGDDynShape superclass: Object slots: #(  ).
	circle := self newTempClassNamed: #LLVMGDDynCircle superclass: shape slots: #(  ).
	self trackGeneric: #describePair: on: shape.

	LLVMGenericDispatch
		for: #describePair:
		on: shape
		when: { shape. shape }
		compile: 'describePair: other ^ #shapeShape'.
	LLVMGenericDispatch
		for: #describePair:
		on: shape
		when: { circle. shape }
		compile: 'describePair: other ^ #circleShape'.

	entry := LLVMGenericDispatch entryFor: #describePair: on: shape.
	entry buildDecisionTreeIR.
	epBefore := entry epoch.
	preBefore := entry descriptor at: 6.
	startShapeBefore := ((entry rules first at: 3) at: 1).
	spanShapeBefore := ((entry rules first at: 4) at: 1).
	self assert: startShapeBefore > 0.
	self assert: spanShapeBefore >= 1.

	"Dynamically install a brand-new named subclass mid-session -> SystemAnnouncer auto-refreshes!"
	dynSub := self newTempClassNamed: #LLVMGDDynTriangle superclass: shape slots: #(  ).
	self assert: entry epoch > epBefore.
	self deny: (entry descriptor at: 6) == preBefore.
	self assert: ((entry rules first at: 4) at: 1) > spanShapeBefore.

	self assert: (dynSub new describePair: circle new) equals: #shapeShape.
	self assert: (circle new describePair: dynSub new) equals: #circleShape.

	"Unregistered anonymous subclass also resolves accurately via unmapped superclass-walk fallback!"
	anonSub := dynSub newAnonymousSubclass.
	self assert: (anonSub new describePair: dynSub new) equals: #shapeShape.
	self assert: (circle new describePair: anonSub new) equals: #circleShape
]

{ #category : 'tests - live' }
LLVMVMGenericDispatchTest >> testLiveOrcDecisionTreeDirectLeafAndIndexedExecutionAndCallerDevirtualization [

	| shape circle rect callerCls c r caller statsBefore directBefore indexBefore compiled callerCm installed picProfile genericSite |
	(LLVMGenericDispatch isVMPrimitiveAvailable and: [ engine isGenericDispatcherSupported ])
		ifFalse: [
			self skip: 'Running VM lacks GenericDispatchVM or LLVMOrcPlugin ABI v4' ].

	engine enable.
	shape := self newTempClassNamed: #LLVMGDLiveShape superclass: Object slots: #(  ).
	circle := self newTempClassNamed: #LLVMGDLiveCircle superclass: shape slots: #( #radius ).
	rect := self newTempClassNamed: #LLVMGDLiveRect superclass: shape slots: #( #width ).
	callerCls := self newTempClassNamed: #LLVMGDLiveCaller superclass: Object slots: #(  ).
	self trackGeneric: #evalOn: on: shape.
	self trackGeneric: #fastScale: on: shape.

	circle compile: 'radius: v radius := v'.
	rect compile: 'width: v width := v'.
	rect compile: 'complexEval: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + width + i.
		i := i + 1 ].
	^ acc'.

	"1. evalOn: has a pure-leaf arm (Circle -> ORC return=1 direct!) and a loop arm (Rect -> ORC return=2 index!)"
	LLVMGenericDispatch
		for: #evalOn:
		on: shape
		whenExact: { circle. SmallInteger }
		compile: 'evalOn: x ^ radius * x + 2'.
	LLVMGenericDispatch
		for: #evalOn:
		on: shape
		when: { rect. SmallInteger }
		method: (rect >> #complexEval:).

	c := circle new radius: 5; yourself.
	r := rect new width: 10; yourself.

	compiled := LLVMGenericDispatch compileNativeDispatcherFor: #evalOn: on: shape.
	self assert: compiled.
	self assert: (LLVMGenericDispatch entryFor: #evalOn: on: shape) isCompiledForCurrentEpoch.

	statsBefore := engine genericDispatchStats.
	directBefore := statsBefore at: #orcDirectHits.
	indexBefore := statsBefore at: #orcIndexHits.

	1 to: 20 do: [ :i |
		self assert: (c evalOn: i) equals: 5 * i + 2.
		self assert: (r evalOn: 4) equals: 50 ].

	self assert: (engine genericDispatchStats at: #orcDirectHits) > directBefore.
	self assert: (engine genericDispatchStats at: #orcIndexHits) > indexBefore.

	"2. Pass 2 multi-arg PIC surfacing + live caller-side loop devirtualization!"
	LLVMGenericDispatch
		for: #fastScale:
		on: shape
		when: { circle. SmallInteger }
		compile: 'fastScale: x ^ radius + x'.
	LLVMGenericDispatch
		for: #fastScale:
		on: shape
		when: { rect. SmallInteger }
		compile: 'fastScale: x ^ (width * 10) + x'.

	callerCls compile: 'normalHelper: x ^ x + 1'.
	callerCls compile: 'hotGenericLoop: aShape n: n
	<llvmJit: #eager>
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + (aShape fastScale: i) + (self normalHelper: i).
		i := i + 1 ].
	^ acc'.

	caller := callerCls new.
	callerCm := callerCls >> #hotGenericLoop:n:.
	engine resetTelemetry.
	1 to: 80 do: [ :iter |
		self assert: (caller hotGenericLoop: c n: 50) equals: 2850 ].

	engine isTelemetrySupported ifTrue: [
		| normalSite loweredArt |
		picProfile := engine picProfileFor: callerCm.
		genericSite := (picProfile at: #sites)
			               detect: [ :s | s isGenericDispatch ]
			               ifNone: [ nil ].
		self assert: genericSite notNil.
		self assert: genericSite isArg0Monomorphic.
		self assert: genericSite arg0ClassIdx equals: 1.
		self assert: (genericSite resolveCalleeUsing: engine) notNil.
		normalSite := (picProfile at: #sites)
			              detect: [ :s | s isGenericDispatch not and: [ s nargs = 1 and: [ s isMonomorphic ] ] ]
			              ifNone: [ nil ].
		self assert: normalSite notNil.
		self assert: normalSite arg0ClassIdx equals: 1.

		loweredArt := engine lowerMethod: callerCm withPicFeedback: picProfile.
		self assert: loweredArt usedSpeculation.
		self assert: (loweredArt irString includesSubstring: 'spec_arg0').
		self assert: (loweredArt irString includesSubstring: 'spec_inl') ].

	installed := engine compileAndInstall: callerCm.
	self assert: installed notNil.
	self assert: (caller hotGenericLoop: c n: 50) equals: 2850.
	"Polymorphic fallback when called with Rect instead of Circle produces exact result!"
	self assert: (caller hotGenericLoop: r n: 10) equals: 1120.

	"Async native dispatcher compilation helper also installs cleanly off the caller process"
	self assert: (LLVMGenericDispatch compileNativeDispatcherAsyncFor: #fastScale: on: shape).
	self assert:
		((LLVMGenericDispatch entryFor: #fastScale: on: shape)
			 awaitAsyncNativeDispatcherTimeoutMs: 5000).
	self assert: (c fastScale: 12) equals: 17.
	self assert: (r fastScale: 12) equals: 112
]

{ #category : 'tests - gc & frames' }
LLVMVMGenericDispatchTest >> testMovingGCStressAndZeroStubFrameWhenVMPrimitivePresent [

	| host sub callerCls inst caller targetCm stub |
	host := self newTempClassNamed: #LLVMGDGCHost superclass: Object slots: #( #seed ).
	sub := self newTempClassNamed: #LLVMGDGCSub superclass: host slots: #(  ).
	callerCls := self newTempClassNamed: #LLVMGDGCCaller superclass: Object slots: #(  ).
	self trackGeneric: #senderProbe: on: host.
	self trackGeneric: #gcMix:tag: on: host.

	host compile: 'seed: s seed := s'.
	sub compile: 'probeTarget: x ^ thisContext sender method'.
	targetCm := sub >> #probeTarget:.

	LLVMGenericDispatch
		for: #senderProbe:
		on: host
		when: { sub. SmallInteger }
		method: targetCm.
	callerCls compile: 'invokeProbeOn: anObj ^ anObj senderProbe: 42'.

	inst := sub new seed: 9; yourself.
	caller := callerCls new.
	stub := host >> #senderProbe:.

	LLVMGenericDispatch isVMPrimitiveAvailable ifTrue: [
		"Zero stub frame: targetMethod sees callerCls>>#invokeProbeOn: directly as sender!"
		self
			assert: (caller invokeProbeOn: inst)
			identicalTo: (callerCls >> #invokeProbeOn:).
		self deny: (caller invokeProbeOn: inst) == stub ].

	LLVMGenericDispatch
		for: #gcMix:tag:
		on: host
		when: { sub. ByteString. nil }
		where: (((LLVMDispatchPredicate arg: 1) nonEmpty)
				 & (LLVMDispatchPredicate arg: 2 equals: #keepAliveSym))
		compile: 'gcMix: s tag: t ^ seed + s size'.
	LLVMGenericDispatch compileNativeDispatcherFor: #gcMix:tag: on: host.

	5 timesRepeat: [
		Smalltalk garbageCollect.
		self assert: (inst gcMix: 'hello' tag: #keepAliveSym) equals: 14 ]
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testStaleNativeDispatcherRetiresOnlyItsOwnUnit [
	"When the rules change while a dispatcher is compiled, its code is useless. Retire that code, but do not uninstall the dispatcher id, which can have newer code by then."

	| stubEngineClass entry |
	stubEngineClass := self newStubDispatchEngineClass.
	entry := self newStaleDispatchEntry.
	#( false true ) do: [ :isAsync |
		| stubEngine |
		stubEngine := stubEngineClass new.
		stubEngine whileInstalling: [ entry rebuildDescriptorAndBumpEpoch: false ].
		entry engine: stubEngine.
		self
			assert: (entry compileNativeDispatcherOptLevel: 2 async: isAsync)
			equals: isAsync.
		isAsync ifTrue: [
			| deadline |
			deadline := Time millisecondClockValue + 5000.
			[ stubEngine log isEmpty and: [ Time millisecondClockValue < deadline ] ] whileTrue: [
				(Delay forMilliseconds: 5) wait ] ].
		self assert: stubEngine log asArray equals: { #retired -> #unit }.
		self assert: entry orcUnit isNil.
		self deny: entry isCompiledForCurrentEpoch ]
]

{ #category : 'tests - specificity' }
LLVMVMGenericDispatchTest >> testSymmetricVsClosAmbiguityExactClassFallbackAndResolveQueries [

	| host a b stub symRes allRes |
	host := self newTempClassNamed: #LLVMGDSpecHost superclass: Object slots: #(  ).
	a := self newTempClassNamed: #LLVMGDSpecA superclass: host slots: #(  ).
	b := self newTempClassNamed: #LLVMGDSpecB superclass: a slots: #(  ).
	self trackGeneric: #pairOp: on: host.
	self trackGeneric: #exactCheck on: host.

	"1. Symmetric mode detects incomparable (Integer, Number) vs (Number, Integer) tie on (3, 4)"
	LLVMGenericDispatch define: #pairOp: on: host policy: #symmetric.
	LLVMGenericDispatch
		for: #pairOp:
		on: host
		when: { host. Integer }
		compile: 'pairOp: x ^ #hostInt'.
	LLVMGenericDispatch
		for: #pairOp:
		on: host
		when: { a. Number }
		compile: 'pairOp: x ^ #aNum'.

	stub := host >> #pairOp:.
	self assert: (host new pairOp: 5) equals: #hostInt.
	self assert: (a new pairOp: 2.5) equals: #aNum.

	"On (a new, 5), both (host, Integer) and (a, Number) match and neither dominates!"
	self assert: (LLVMGenericDispatch resolveStub: stub withArguments: { a new. 5 }) equals: #ambiguous.
	self
		should: [ a new pairOp: 5 ]
		raise: LLVMAmbiguousMethodError
		withExceptionDo: [ :ex | self assert: ex errorCode equals: 102 ].

	"Unmatched argument without fallback raises LLVMNoApplicableMethodError (ec = 101)"
	self assert: (LLVMGenericDispatch resolveStub: stub withArguments: { host new. 'str' }) isNil.
	self
		should: [ host new pairOp: 'str' ]
		raise: LLVMNoApplicableMethodError
		withExceptionDo: [ :ex | self assert: ex errorCode equals: 101 ].

	"Switching policy to #clos resolves left-to-right: position 0 (a < host) wins!"
	LLVMGenericDispatch define: #pairOp: on: host policy: #clos.
	self assert: (a new pairOp: 5) equals: #aNum.
	allRes := LLVMGenericDispatch resolveAllStub: stub withArguments: { a new. 5 }.
	self assert: allRes size equals: 2.

	"Switching back to #symmetric and adding tie-breaker (a, Integer) resolves uniquely; removing it restores ambiguity"
	LLVMGenericDispatch define: #pairOp: on: host policy: #symmetric.
	LLVMGenericDispatch
		for: #pairOp:
		on: host
		when: { a. Integer }
		compile: 'pairOp: x ^ #aIntTieBreaker'.
	self assert: (a new pairOp: 5) equals: #aIntTieBreaker.
	symRes := LLVMGenericDispatch resolveStub: stub withArguments: { a new. 5 }.
	self assert: symRes isCompiledMethod.

	self assert: (LLVMGenericDispatch removeSignature: { a. Integer } from: #pairOp: on: host).
	self should: [ a new pairOp: 5 ] raise: LLVMAmbiguousMethodError.

	"Fallback catches unmatched calls cleanly when installed"
	LLVMGenericDispatch for: #pairOp: on: host fallbackCompile: 'pairOp: x ^ #caughtByFallback'.
	self assert: (host new pairOp: 'str') equals: #caughtByFallback.

	"2. whenExact: strictly beats subclass when: on exact class a, while subclass b skips whenExact: and hits when:!"
	LLVMGenericDispatch
		for: #exactCheck
		on: host
		when: { a }
		compile: 'exactCheck ^ #subclassA'.
	LLVMGenericDispatch
		for: #exactCheck
		on: host
		whenExact: { a }
		compile: 'exactCheck ^ #exactA'.
	self assert: a new exactCheck equals: #exactA.
	self assert: b new exactCheck equals: #subclassA
]

{ #category : 'tests - traits' }
LLVMVMGenericDispatchTest >> testTraitBitsetDispatchSubclassesAndClassBeatsTraitBeatsWildcard [

	| tRenderable tSubTrait tOther base widget subWidget subTraitUser dualUser plain |
	tRenderable := self newTempTraitNamed: #LLVMGDTRenderable.
	tSubTrait := self newTempTraitNamed: #LLVMGDTSubRenderable.
	tOther := self newTempTraitNamed: #LLVMGDTOther.
	"Compose tSubTrait from tRenderable to verify transitive trait users"
	tSubTrait := (Trait << #LLVMGDTSubRenderable
		              traits: tRenderable;
		              package: 'LLVM-Orc-Tests-Temp') install.

	base := self newTempClassNamed: #LLVMGDTraitBase superclass: Object slots: #(  ).
	widget := self
		          newTempClassNamed: #LLVMGDTraitWidget
		          superclass: base
		          traits: tRenderable
		          slots: #(  ).
	subWidget := self newTempClassNamed: #LLVMGDTraitSubWidget superclass: widget slots: #(  ).
	subTraitUser := self
		                newTempClassNamed: #LLVMGDTraitTransitive
		                superclass: base
		                traits: tSubTrait
		                slots: #(  ).
	dualUser := self
		            newTempClassNamed: #LLVMGDTraitDual
		            superclass: base
		            traits: tRenderable + tOther
		            slots: #(  ).
	plain := self newTempClassNamed: #LLVMGDTraitPlain superclass: base slots: #(  ).
	self trackGeneric: #renderMode on: base.
	self trackGeneric: #traitTie on: base.

	LLVMGenericDispatch define: #renderMode on: base policy: #symmetric.
	LLVMGenericDispatch
		for: #renderMode
		on: base
		when: { nil }
		compile: 'renderMode ^ #wildcard'.
	LLVMGenericDispatch
		for: #renderMode
		on: base
		when: { tRenderable }
		compile: 'renderMode ^ #traitRenderable'.
	LLVMGenericDispatch
		for: #renderMode
		on: base
		when: { subWidget }
		compile: 'renderMode ^ #classSubWidget'.

	"Direct trait user beats wildcard"
	self assert: widget new renderMode equals: #traitRenderable.
	"Transitive trait user matches trait bitset"
	self assert: subTraitUser new renderMode equals: #traitRenderable.
	"Concrete class rule strictly beats trait rule on subclass of trait user!"
	self assert: subWidget new renderMode equals: #classSubWidget.
	"Non-user falls through to wildcard"
	self assert: plain new renderMode equals: #wildcard.

	"Two distinct traits without a class tie-breaker signal LLVMAmbiguousMethodError on dualUser"
	LLVMGenericDispatch
		for: #traitTie
		on: base
		when: { tRenderable }
		compile: 'traitTie ^ #r1'.
	LLVMGenericDispatch
		for: #traitTie
		on: base
		when: { tOther }
		compile: 'traitTie ^ #r2'.
	self should: [ dualUser new traitTie ] raise: LLVMAmbiguousMethodError
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testC1AndH5RejectForeignMethodClassGenericStubsAndCompiledBlocks [

	| shape ship asteroid unrelated otherStub blk s a |
	shape := self newTempClassNamed: #LLVMGDC1Shape superclass: Object slots: #( #tag ).
	ship := self newTempClassNamed: #LLVMGDC1Ship superclass: shape slots: #( #shipHp ).
	asteroid := self
		            newTempClassNamed: #LLVMGDC1Asteroid
		            superclass: shape
		            slots: #( #asteroidMass ).
	unrelated := self
		             newTempClassNamed: #LLVMGDC1Unrelated
		             superclass: Object
		             slots: #( #secret ).
	self trackGeneric: #collide: on: shape.
	self trackGeneric: #otherGen: on: shape.
	self trackGeneric: #nextGuard: on: shape.

	ship compile: 'shipHp: v shipHp := v'.
	asteroid compile: 'asteroidMass: v asteroidMass := v'.
	asteroid compile: 'foreignCollide: x ^ asteroidMass'.
	unrelated compile: 'unrelatedOp: x ^ secret'.

	LLVMGenericDispatch define: #collide: on: shape.
	LLVMGenericDispatch
		for: #otherGen:
		on: shape
		when: { shape. Object }
		compile: 'otherGen: x ^ 1'.
	otherStub := shape >> #otherGen:.

	"1. C1: Foreign methodClass rejected on method: (Ship does not includeBehavior: Asteroid)"
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				when: { ship. asteroid }
				method: (asteroid >> #foreignCollide:) ]
		raise: LLVMGenericDispatchError.

	"2. C1: Wildcard receiver constraint requires ownerClass includesBehavior: cm methodClass"
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				when: { nil. ship }
				method: (asteroid >> #foreignCollide:) ]
		raise: LLVMGenericDispatchError.

	"3. C1: Foreign methodClass rejected on fallback:"
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				fallback: (asteroid >> #foreignCollide:) ]
		raise: LLVMGenericDispatchError.
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				fallback: (unrelated >> #unrelatedOp:) ]
		raise: LLVMGenericDispatchError.

	"4. C1: Foreign methodClass in <multiMethod:...> pragma rejected by registerPragmasIn:"
	asteroid compile: 'badPragmaWildcard: s
	<multiMethod: #collide: on: #LLVMGDC1Shape types: #(#* #LLVMGDC1Ship)>
	^ asteroidMass'.
	self
		should: [ LLVMGenericDispatch registerPragmasIn: asteroid ]
		raise: LLVMGenericDispatchError.
	asteroid removeSelector: #badPragmaWildcard:.

	"5. H5: CompiledBlock rejected as target and fallback"
	blk := [ :x | x + 1 ] compiledBlock.
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				when: { shape. Object }
				method: blk ]
		raise: LLVMGenericDispatchError.
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				fallback: blk ]
		raise: LLVMGenericDispatchError.

	"6. H5: Generic stub rejected as target and fallback"
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				when: { shape. Object }
				method: otherStub ]
		raise: LLVMGenericDispatchError.
	self
		should: [
			LLVMGenericDispatch
				for: #collide:
				on: shape
				fallback: (shape >> #collide:) ]
		raise: LLVMGenericDispatchError.

	"7. C1: Replacement receiver of incompatible class in callNextMethodWithArguments: rejected with ec = 103"
	LLVMGenericDispatch
		for: #nextGuard:
		on: shape
		when: { nil. Integer }
		compile: 'nextGuard: n ^ tag + n'.
	LLVMGenericDispatch
		for: #nextGuard:
		on: shape
		when: { ship. SmallInteger }
		compile:
			'nextGuard: n ^ LLVMGenericDispatch callNextMethodWithArguments: { LLVMGDC1Unrelated new. n }'.
	s := ship new shipHp: 10; yourself.
	a := asteroid new asteroidMass: 20; yourself.
	self assert: a notNil.
	self
		should: [ s nextGuard: 5 ]
		raise: LLVMGenericDispatchError
		withExceptionDo: [ :ex | self assert: ex errorCode equals: 103 ]
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testH1ExactSwitchGroupOverlapAndAmbiguityRepro [

	| host clsA clsB stub entry ir anonArg instA instB |
	host := self newTempClassNamed: #LLVMGDH1Host superclass: Object slots: #(  ).
	clsA := self newTempClassNamed: #LLVMGDH1A superclass: host slots: #( #baseVal ).
	clsB := self newTempClassNamed: #LLVMGDH1B superclass: host slots: #( #bVal ).
	self trackGeneric: #h1Op: on: host.

	clsA compile: 'baseVal: v baseVal := v'.
	clsB compile: 'bVal: v bVal := v'.

	LLVMGenericDispatch define: #h1Op: on: host policy: #symmetric.
	"Exact Opus H1 repro: R1 (0..10, hint 3), R2 (5..20, hint 3), R3 (unpredicated, hint 0) on same exact key"
	LLVMGenericDispatch
		for: #h1Op:
		on: host
		whenExact: { clsA. SmallInteger }
		where: (LLVMDispatchPredicate arg: 1 smiBetween: 0 and: 10)
		compile: 'h1Op: x ^ baseVal + 100 + x'.
	LLVMGenericDispatch
		for: #h1Op:
		on: host
		whenExact: { clsA. SmallInteger }
		where: (LLVMDispatchPredicate arg: 1 smiBetween: 5 and: 20)
		compile: 'h1Op: x ^ baseVal + 200 + x'.
	LLVMGenericDispatch
		for: #h1Op:
		on: host
		whenExact: { clsA. SmallInteger }
		compile: 'h1Op: x ^ baseVal + 300 + x'.
	"Separate unconflicted exact group { clsB. SmallInteger } + subclass rule { host. Object }"
	LLVMGenericDispatch
		for: #h1Op:
		on: host
		whenExact: { clsB. SmallInteger }
		compile: 'h1Op: x ^ bVal + x'.
	LLVMGenericDispatch
		for: #h1Op:
		on: host
		when: { host. Object }
		compile: 'h1Op: x ^ -1'.

	stub := host >> #h1Op:.
	entry := LLVMGenericDispatch entryFor: #h1Op: on: host.
	ir := entry buildDecisionTreeIR.
	self
		verifyIRWithOptAndLlcIfAvailable: ir
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'h1_exact_group_soundness'.

	instA := clsA new baseVal: 1000; yourself.
	instB := clsB new bVal: 50; yourself.

	"1. Pure query resolveStub: & M2 resolveAllStub: tie rejection"
	self
		assert: (LLVMGenericDispatch resolveStub: stub withArguments: { instA. 2 })
		identicalTo: (entry rules first at: 6).
	self
		assert: (LLVMGenericDispatch resolveStub: stub withArguments: { instA. 15 })
		identicalTo: (entry rules second at: 6).
	self
		assert: (LLVMGenericDispatch resolveStub: stub withArguments: { instA. 25 })
		identicalTo: (entry rules third at: 6).
	self
		assert: (LLVMGenericDispatch resolveStub: stub withArguments: { instA. 7 })
		equals: #ambiguous.
	self
		should: [ LLVMGenericDispatch resolveAllStub: stub withArguments: { instA. 7 } ]
		raise: LLVMAmbiguousMethodError
		withExceptionDo: [ :ex | self assert: ex errorCode equals: 102 ].

	"2. Runtime execution before ORC compilation"
	self assert: (instA h1Op: 2) equals: 1102.
	self assert: (instA h1Op: 15) equals: 1215.
	self assert: (instA h1Op: 25) equals: 1325.
	self
		should: [ instA h1Op: 7 ]
		raise: LLVMAmbiguousMethodError
		withExceptionDo: [ :ex | self assert: ex errorCode equals: 102 ].

	"3. Live native ORC decision tree must produce 100% identical results & ambiguities!"
	(LLVMGenericDispatch isVMPrimitiveAvailable and: [ engine isGenericDispatcherSupported ])
		ifTrue: [
			| hitsBefore |
			engine enable.
			self assert: (LLVMGenericDispatch compileNativeDispatcherFor: #h1Op: on: host).
			self assert: entry isCompiledForCurrentEpoch.
			self assert: (instA h1Op: 2) equals: 1102.
			self assert: (instA h1Op: 15) equals: 1215.
			self assert: (instA h1Op: 25) equals: 1325.
			self
				should: [ instA h1Op: 7 ]
				raise: LLVMAmbiguousMethodError
				withExceptionDo: [ :ex | self assert: ex errorCode equals: 102 ].

			"Unconflicted { clsB. SmallInteger } still hits in switch i64 with direct leaf return=1"
			hitsBefore := engine genericDispatchStats at: #orcDirectHits.
			self assert: (instB h1Op: 9) equals: 59.
			self assert: (engine genericDispatchStats at: #orcDirectHits) > hitsBefore.

			"Unmapped anonymous argument on { host. Object } resolves accurately without breaking exact hits"
			anonArg := Object newAnonymousSubclass new.
			self assert: (instA h1Op: anonArg) equals: -1.
			self assert: (instB h1Op: 11) equals: 61 ]
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testH2NativeDecisionTreeSurvivesFlushCacheUnrelatedMethodCompileAndUsesUniqueSymbols [

	| host unrelated entry ir1 sym1 ir2 sym2 inst hitsAfterFlush |
	host := self newTempClassNamed: #LLVMGDH2Host superclass: Object slots: #( #k ).
	unrelated := self newTempClassNamed: #LLVMGDH2Unrelated superclass: Object slots: #(  ).
	self trackGeneric: #h2Eval: on: host.

	host compile: 'k: v k := v'.
	LLVMGenericDispatch
		for: #h2Eval:
		on: host
		whenExact: { host. SmallInteger }
		compile: 'h2Eval: x ^ k * x + 3'.

	entry := LLVMGenericDispatch entryFor: #h2Eval: on: host.
	ir1 := entry buildDecisionTreeIR.
	sym1 := entry compiledSymbolName.
	ir2 := entry buildDecisionTreeIR.
	sym2 := entry compiledSymbolName.

	"No global aotEpoch load in decision tree IR, and every IR build gets a unique _u<seq> symbol"
	self deny: sym1 = sym2.
	self assert: (sym1 includesSubstring: '_u').
	self assert: (sym2 includesSubstring: '_u').
	self deny: (ir2 includesSubstring: 'vm_hot_state_aot_epoch').
	self
		verifyIRWithOptAndLlcIfAvailable: ir2
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'h2_desc_only_epoch_guard'.

	(LLVMGenericDispatch isVMPrimitiveAvailable and: [ engine isGenericDispatcherSupported ])
		ifFalse: [ ^ self ].

	engine enable.
	inst := host new k: 7; yourself.
	self assert: (LLVMGenericDispatch compileNativeDispatcherFor: #h2Eval: on: host).
	self assert: entry isCompiledForCurrentEpoch.

	"Flush generic/VM caches AND compile an unrelated method (bumping VM aotEpoch if applicable)"
	LLVMGenericDispatch flushCache.
	unrelated compile: 'unrelatedWork: a ^ a + 42'.
	LLVMGenericDispatch flushCache.

	self assert: entry isCompiledForCurrentEpoch.
	hitsAfterFlush := engine genericDispatchStats at: #orcDirectHits.
	1 to: 10 do: [ :i |
		self assert: (inst h2Eval: i) equals: 7 * i + 3 ].
	self assert: (engine genericDispatchStats at: #orcDirectHits) >= (hitsAfterFlush + 10)
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testH3H6AndM7FourArgGenericPicPredicatedSiblingBlocksDevirtAndNoSingleSampleNormalArgGuards [

	| shape circle rect callerCls circleCi callerH3Cm h3Pc calleeUnpred fakeUnpredSite artH3 normalCm normalPc normalHelperCm normalSite artNormal pass specs a b |
	shape := self newTempClassNamed: #LLVMGDH3Shape superclass: Object slots: #(  ).
	circle := self newTempClassNamed: #LLVMGDH3Circle superclass: shape slots: #( #radius ).
	rect := self newTempClassNamed: #LLVMGDH3Rect superclass: shape slots: #( #width ).
	callerCls := self newTempClassNamed: #LLVMGDH3Caller superclass: Object slots: #(  ).
	self trackGeneric: #h3Scale: on: shape.
	self trackGeneric: #quadBlend:b:c:d: on: shape.

	circle compile: 'radius: r radius := r'.
	rect compile: 'width: w width := w'.

	"1. H3: Predicated sibling on (=circle, =SmallInteger) MUST block caller-side devirtualization even if PIC bit5 was 0!"
	LLVMGenericDispatch
		for: #h3Scale:
		on: shape
		whenExact: { circle. SmallInteger }
		compile: 'h3Scale: x ^ radius + x'.
	calleeUnpred := ((LLVMGenericDispatch descriptorFor: #h3Scale: on: shape) at: 5) first at: 6.
	LLVMGenericDispatch
		for: #h3Scale:
		on: shape
		whenExact: { circle. SmallInteger }
		where: (LLVMDispatchPredicate arg: 1 smiBetween: 0 and: 10)
		compile: 'h3Scale: x ^ (radius * 100) + x'.

	callerCls compile: 'callH3: s arg: x ^ s h3Scale: x'.
	callerH3Cm := callerCls >> #callH3:arg:.
	h3Pc := self findSendPcOfSelector: #h3Scale: inMethod: callerH3Cm.
	circleCi := LLVMGenericDispatch classTagForClass: circle.

	"picFlags = 12 (generic=4 | arg0_mono=8, bit5 predicated=0!)"
	fakeUnpredSite := LLVMOrcPicSite fromPrimitiveTuple: {
			                  h3Pc. 1. 1. circleCi.
			                  ((engine methodKeyFor: calleeUnpred) at: 1).
			                  ((engine methodKeyFor: calleeUnpred) at: 2).
			                  ((engine methodKeyFor: calleeUnpred) at: 3).
			                  0. (engine literalHashFor: calleeUnpred).
			                  1. 0. 12 }.
	fakeUnpredSite resolvedCalleeMethod: calleeUnpred.
	self deny: fakeUnpredSite isPredicated.
	self deny:
		(LLVMAOTSpeculativeInliner
			 satisfiesMultiArgGuardsForSite: fakeUnpredSite
			 nargs: 1
			 selector: #h3Scale:).
	artH3 := (LLVMAOTSliceLowering new
		          targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		          picFeedback: (Dictionary new at: h3Pc put: fakeUnpredSite; yourself);
		          speculativeEpoch: 91;
		          yourself) lowerMethod: callerH3Cm.
	self deny: artH3 usedSpeculation.
	self deny: (artH3 irString includesSubstring: 'spec_inl').

	"2. M7: Non-generic 1-arg monomorphic send MUST NOT emit single-sample spec_arg0 guard or infer caller arg type!"
	callerCls compile: 'leafHelper: x ^ x'.
	callerCls compile: 'callNormal: x ^ self leafHelper: x'.
	normalHelperCm := callerCls >> #leafHelper:.
	normalCm := callerCls >> #callNormal:.
	normalPc := self findSendPcOfSelector: #leafHelper: inMethod: normalCm.
	"picFlags = 8 (arg0_mono=8, non-generic!)"
	normalSite := LLVMOrcPicSite fromPrimitiveTuple: {
			              normalPc. 1. 1. (LLVMGenericDispatch classTagForClass: callerCls).
			              ((engine methodKeyFor: normalHelperCm) at: 1).
			              ((engine methodKeyFor: normalHelperCm) at: 2).
			              ((engine methodKeyFor: normalHelperCm) at: 3).
			              0. (engine literalHashFor: normalHelperCm).
			              1. 0. 8 }.
	normalSite resolvedCalleeMethod: normalHelperCm.
	artNormal := (LLVMAOTSliceLowering new
		              targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT;
		              picFeedback: (Dictionary new at: normalPc put: normalSite; yourself);
		              speculativeEpoch: 92;
		              yourself) lowerMethod: normalCm.
	self assert: artNormal usedSpeculation.
	self assert: (artNormal irString includesSubstring: 'spec_inl').
	self deny: (artNormal irString includesSubstring: 'spec_arg0').

	pass := LLVMAOTSpecializationAndVectorPass new
		        lowering: (LLVMAOTSliceLowering new
				         picFeedback: (Dictionary new at: normalPc put: normalSite; yourself);
				         yourself);
		        yourself.
	pass lowering instVarNamed: #method put: normalCm.
	pass lowering
		instVarNamed: #decoder
		put: (LLVMSistaDecoder decodeBytecodes: (self extractBytecodesOf: normalCm)).
	pass lowering instVarNamed: #numArgs put: 1.
	pass lowering instVarNamed: #numTemps put: normalCm numTemps.
	specs := pass inferPicSpecializations.
	self assert: specs isEmpty.

	"3. H6: 4-arg generic (arity = 5) dispatches accurately, stays ineligible for <=2-arg caller devirt, and stays POLY in V4 PIC"
	LLVMGenericDispatch
		for: #quadBlend:b:c:d:
		on: shape
		when: { circle. SmallInteger. SmallInteger. SmallInteger. SmallInteger }
		compile: 'quadBlend: x1 b: x2 c: x3 d: x4 ^ radius + x1 + x2 + x3 + x4'.
	LLVMGenericDispatch
		for: #quadBlend:b:c:d:
		on: shape
		when: { rect. SmallInteger. SmallInteger. SmallInteger. SmallInteger }
		compile: 'quadBlend: x1 b: x2 c: x3 d: x4 ^ (width * 10) + x1 + x2 + x3 + x4'.

	a := circle new radius: 100; yourself.
	b := rect new width: 20; yourself.
	self assert: (a quadBlend: 1 b: 2 c: 3 d: 4) equals: 110.
	self assert: (b quadBlend: 1 b: 2 c: 3 d: 4) equals: 210.

	callerCls compile: 'runQuadLoop: s n: n
	| acc i |
	acc := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		acc := acc + (s quadBlend: i b: 1 c: 2 d: 3).
		i := i + 1 ].
	^ acc'.
	(LLVMGenericDispatch isVMPrimitiveAvailable and: [
		 engine isAvailable and: [ engine isTelemetrySupported ] ]) ifTrue: [
		| quadCaller prof quadSite |
		engine enable.
		quadCaller := callerCls >> #runQuadLoop:n:.
		1 to: 60 do: [ :iter |
			self assert: (callerCls new runQuadLoop: a n: 10) equals: 1115 ].
		prof := engine picProfileFor: quadCaller.
		quadSite := (prof at: #sites)
			            detect: [ :st | st nargs = 4 ]
			            ifNone: [ nil ].
		quadSite ifNotNil: [
			self deny: quadSite isMonomorphic.
			quadSite isPopulated ifTrue: [ self assert: quadSite isPolymorphic ] ] ]
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testH4AndM5PreserveRestorePreExistingMethodGeneratedStubMetadataAndHandEditDetach [

	| host origCm inst stub |
	"Include ivars named ec, gdDesc, gdArg1 to verify generated stub __gd* temps never clash!"
	host := self
		        newTempClassNamed: #LLVMGDH4Host
		        superclass: Object
		        slots: #( #ec #gdDesc #gdArg1 #v ).
	self trackGeneric: #computeVal: on: host.

	host compile: 'v: x v := x'.
	host
		compile: 'computeVal: x ^ v + 100 + x'
		classified: #'custom-domain-ops'.
	origCm := host >> #computeVal:.
	inst := host new v: 7; yourself.

	"Warm up normal MethodCache with pre-existing method"
	1 to: 5 do: [ :i | self assert: (inst computeVal: 5) equals: 112 ].

	"1. Installing generic preserves pre-existing method, flushes cache, and marks stub with <llvmGeneratedGenericStub>"
	LLVMGenericDispatch
		for: #computeVal:
		on: host
		when: { host. SmallInteger }
		compile: 'computeVal: x ^ v * x'.
	stub := host >> #computeVal:.
	self assert: (LLVMGenericDispatch isGenericStub: stub).
	self assert: (stub hasPragmaNamed: #llvmGeneratedGenericStub).
	self assert: stub protocolName equals: #'generic-dispatch-generated'.
	self assert: (inst computeVal: 5) equals: 35.

	"2. undefine:on: restores exact original CompiledMethod + protocol and flushes cache!"
	self assert: (LLVMGenericDispatch undefine: #computeVal: on: host).
	self assert: (host >> #computeVal:) identicalTo: origCm.
	self assert: (host >> #computeVal:) protocolName equals: #'custom-domain-ops'.
	self assert: (inst computeVal: 5) equals: 112.

	"3. Re-install generic, then simulate user hand-editing ownerClass>>selector -> detaches without clobbering!"
	LLVMGenericDispatch
		for: #computeVal:
		on: host
		when: { host. SmallInteger }
		compile: 'computeVal: x ^ v * 10 + x'.
	self assert: (inst computeVal: 5) equals: 75.

	host compile: 'computeVal: x ^ 999 + x'.
	self assert: (LLVMGenericDispatch entryFor: #computeVal: on: host) isNil.
	self assert: (inst computeVal: 5) equals: 1004.

	"Subsequent hierarchy change MUST NOT overwrite user's hand-edited method!"
	self newTempClassNamed: #LLVMGDH4Sub superclass: host slots: #(  ).
	self assert: (inst computeVal: 5) equals: 1004
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testM1M3M4M6AndLowsTraitAnonFallbackHooksDedupeRefreshAndProxySafety [

	| ann subsBefore tr base widget anonTraitSub preBefore s1 s2 p1 p2 entry pres symBefore epBefore proxyCls proxyInst |
	"1. M3: Calling startUp: true multiple times never duplicates SystemAnnouncer subscriptions"
	LLVMGenericDispatch installSystemHooks.
	ann := SystemAnnouncer uniqueInstance.
	subsBefore := ann numberOfSubscriptions.
	LLVMGenericDispatch startUp: true.
	LLVMGenericDispatch startUp: true.
	LLVMGenericDispatch startUp: true.
	self assert: ann numberOfSubscriptions equals: subsBefore.

	"2. M1: Unregistered anonymous subclass of a Trait user matches trait rules in Smalltalk fallback, and DTC emits ret i32 0 miss fallback for unmapped/out-of-bounds trait tags"
	tr := self newTempTraitNamed: #LLVMGDM1Trait.
	base := self newTempClassNamed: #LLVMGDM1Base superclass: Object slots: #(  ).
	widget := self
		          newTempClassNamed: #LLVMGDM1Widget
		          superclass: base
		          traits: tr
		          slots: #(  ).
	self trackGeneric: #m1Kind on: base.
	LLVMGenericDispatch
		for: #m1Kind
		on: base
		when: { nil }
		compile: 'm1Kind ^ #wildcard'.
	LLVMGenericDispatch
		for: #m1Kind
		on: base
		when: { tr }
		compile: 'm1Kind ^ #traitHit'.
	self assert: widget new m1Kind equals: #traitHit.
	anonTraitSub := widget newAnonymousSubclass.
	self
		assert: (LLVMGenericDispatch
				 resolveAllMethodsForDescriptor: (LLVMGenericDispatch descriptorFor: #m1Kind on: base)
				 arguments: { anonTraitSub new }) size
		equals: 2.
	self
		assert: (LLVMGenericDispatch
				 fallbackForDescriptor: (LLVMGenericDispatch descriptorFor: #m1Kind on: base)
				 errorCode: nil
				 receiver: anonTraitSub new
				 arguments: #(  ))
		equals: #traitHit.
	self
		verifyIRWithOptAndLlcIfAvailable: (LLVMGenericDispatch entryFor: #m1Kind on: base) previewDecisionTreeIR
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'm1_trait_unmapped_guard'.

	"3. M4: Read-only classForClassIndex: on unknown index never clears or rebuilds SharedPreorderTable"
	preBefore := LLVMGenericDispatch preorderTable.
	self assert: (LLVMGenericDispatch classForClassIndex: 3999999) isNil.
	self assert: LLVMGenericDispatch preorderTable identicalTo: preBefore.

	"4. M6: Editing or removing a target CompiledMethod registered via method: refreshes/detaches and updates O(1) TargetMethodSet"
	self trackGeneric: #m6Hook: on: base.
	base compile: 'm6Target: x ^ x + 10'.
	LLVMGenericDispatch
		for: #m6Hook:
		on: base
		when: { base. SmallInteger }
		method: (base >> #m6Target:).
	self assert: (LLVMGenericDispatch isActiveTargetMethod: (base >> #m6Target:)).
	self assert: (base new m6Hook: 5) equals: 15.

	base compile: 'm6Target: x ^ x + 500'.
	self assert: (LLVMGenericDispatch isActiveTargetMethod: (base >> #m6Target:)).
	self assert: (base new m6Hook: 5) equals: 505.

	base removeSelector: #m6Target:.
	self assert: (LLVMGenericDispatch entryFor: #m6Hook: on: base) rules isEmpty.
	self should: [ base new m6Hook: 5 ] raise: LLVMNoApplicableMethodError.

	"5. LOW: VALUE_EQ deduplication uses == (not =) and respects specificityWeight: + & weight preservation"
	self trackGeneric: #eqProbe: on: base.
	s1 := String with: $k with: $1.
	s2 := String with: $k with: $1.
	self assert: s1 = s2.
	self deny: s1 == s2.
	LLVMGenericDispatch
		for: #eqProbe:
		on: base
		when: { base. String }
		where: (LLVMDispatchPredicate arg: 1 equals: s1)
		compile: 'eqProbe: s ^ #firstInstance'.
	LLVMGenericDispatch
		for: #eqProbe:
		on: base
		when: { base. String }
		where: (LLVMDispatchPredicate arg: 1 equals: s2)
		compile: 'eqProbe: s ^ #secondInstance'.
	self assert: (base new eqProbe: s1) equals: #firstInstance.
	self assert: (base new eqProbe: s2) equals: #secondInstance.

	p1 := (LLVMDispatchPredicate argNonEmpty: 1)
		      specificityWeight: 12;
		      yourself.
	p2 := LLVMDispatchPredicate arg: 1 byteSizeAtLeast: 2.
	self assert: (p1 & p2) specificityWeight equals: 14.

	"6. LOW: previewDecisionTreeIR & LLVMGenericDispatchPresenter (when loaded) are strictly read-only"
	entry := LLVMGenericDispatch entryFor: #eqProbe: on: base.
	symBefore := entry compiledSymbolName.
	epBefore := entry compiledAotEpoch.
	self assert: (entry previewDecisionTreeIR includesSubstring: 'define i32 @llvm_gd_').
	self assert: entry compiledSymbolName equals: symBefore.
	self assert: entry compiledAotEpoch equals: epBefore.
	Smalltalk globals
		at: #LLVMGenericDispatchPresenter
		ifPresent: [ :presCls |
			pres := presCls onMethod: (base >> #eqProbe:).
			self assert: (pres irText text asString includesSubstring: 'define i32 @llvm_gd_').
			self assert: entry compiledSymbolName equals: symBefore.
			self assert: entry compiledAotEpoch equals: epBefore ].

	"7. LOW: ProtoObject proxy without #class or #isKindOf: dispatches and evaluates predicates without DNU"
	proxyCls := ProtoObject newAnonymousSubclass.
	proxyCls compile: 'doesNotUnderstand: aMessage Error signal: ''Unexpected send to proxy: '' , aMessage selector asString'.
	proxyInst := proxyCls basicNew.
	self trackGeneric: #proxyCheck: on: base.
	LLVMGenericDispatch
		for: #proxyCheck:
		on: base
		when: { base. nil }
		where: (LLVMDispatchPredicate arg: 1 equals: proxyInst)
		compile: 'proxyCheck: p ^ #matchedExactProxy'.
	LLVMGenericDispatch
		for: #proxyCheck:
		on: base
		when: { base. nil }
		compile: 'proxyCheck: p ^ #wildcardProxy'.
	self assert: (base new proxyCheck: proxyInst) equals: #matchedExactProxy.
	self assert: (base new proxyCheck: proxyCls basicNew) equals: #wildcardProxy
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testM8LexicalHomeCallNextMethodAcrossBlocksSharedTargetCloningGCAndDeepRecursion [

	| base mid leaf helperCls leafObj helper sharedCm |
	base := self newTempClassNamed: #LLVMGDM8Base superclass: Object slots: #(  ).
	mid := self newTempClassNamed: #LLVMGDM8Mid superclass: base slots: #(  ).
	leaf := self newTempClassNamed: #LLVMGDM8Leaf superclass: mid slots: #(  ).
	helperCls := self newTempClassNamed: #LLVMGDM8Helper superclass: Object slots: #(  ).
	self trackGeneric: #outerOp:withHelper: on: base.
	self trackGeneric: #innerEval: on: helperCls.
	self trackGeneric: #sharedOne: on: base.
	self trackGeneric: #sharedTwo: on: base.
	self trackGeneric: #deepRec: on: base.

	"1. Block [ LLVMGenericDispatch callNextMethod ] created in Generic A (outerOp:withHelper:) and evaluated inside Generic B (innerEval:) MUST invoke Generic A's next method with Generic A's args!"
	LLVMGenericDispatch
		for: #innerEval:
		on: helperCls
		when: { Object. Object }
		compile: 'innerEval: blk ^ #unreachableInnerBase'.
	LLVMGenericDispatch
		for: #innerEval:
		on: helperCls
		when: { helperCls. Object }
		compile: 'innerEval: blk ^ { #innerBefore } , blk value , { #innerAfter }'.

	LLVMGenericDispatch
		for: #outerOp:withHelper:
		on: base
		when: { base. Integer. Object }
		compile: 'outerOp: n withHelper: h ^ { #outerBase. n }'.
	LLVMGenericDispatch
		for: #outerOp:withHelper:
		on: base
		when: { mid. Integer. Object }
		compile: 'outerOp: n withHelper: h
	Smalltalk garbageCollect.
	^ { #outerMid } , (h innerEval: [ LLVMGenericDispatch callNextMethod ])'.
	LLVMGenericDispatch
		for: #outerOp:withHelper:
		on: base
		when: { leaf. SmallInteger. Object }
		compile: 'outerOp: n withHelper: h
	^ { #outerLeaf } , (h innerEval: [ LLVMGenericDispatch callNextMethod ])'.

	leafObj := leaf new.
	helper := helperCls new.
	self
		assert: (leafObj outerOp: 77 withHelper: helper)
		equals: #( #outerLeaf #innerBefore #outerMid #innerBefore #outerBase 77 #innerAfter #innerAfter ).

	"2. Shared CompiledMethod registered into two different generics is cloned cleanly so callNextMethod resolves unambiguously in both!"
	mid compile: 'sharedNextBridge: x ^ 1000 + LLVMGenericDispatch callNextMethod'.
	sharedCm := mid >> #sharedNextBridge:.
	LLVMGenericDispatch
		for: #sharedOne:
		on: base
		when: { base. Integer }
		compile: 'sharedOne: x ^ x + 1'.
	LLVMGenericDispatch
		for: #sharedOne:
		on: base
		when: { mid. SmallInteger }
		method: sharedCm.

	LLVMGenericDispatch
		for: #sharedTwo:
		on: base
		when: { base. Integer }
		compile: 'sharedTwo: x ^ x * 10'.
	LLVMGenericDispatch
		for: #sharedTwo:
		on: base
		when: { mid. SmallInteger }
		method: sharedCm.

	self assert: (mid new sharedOne: 5) equals: 1006.
	self assert: (mid new sharedTwo: 5) equals: 1050.

	"3. Deep recursion (80 levels) with callNextMethod + mid-recursion GC"
	LLVMGenericDispatch
		for: #deepRec:
		on: base
		when: { base. Integer }
		compile: 'deepRec: n
	n <= 0 ifTrue: [ ^ 0 ].
	n = 40 ifTrue: [ Smalltalk garbageCollect ].
	^ 1 + (self deepRec: n - 1)'.
	LLVMGenericDispatch
		for: #deepRec:
		on: base
		when: { leaf. SmallInteger }
		compile: 'deepRec: n ^ 10 + LLVMGenericDispatch callNextMethod'.

	self assert: (leafObj deepRec: 80) equals: 890
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> trackGeneric: aSelector on: anOwnerClass [

	definedGenerics add: anOwnerClass -> aSelector asSymbol
]

{ #category : 'helpers' }
LLVMVMGenericDispatchTest >> verifyIRWithOptAndLlcIfAvailable: irString triples: triplesArray label: labelString [

	| optBin llcBin tmpDir llFile optFile errFile rc |
	optBin := self discoverToolEnvVar: 'LLVMIR_OPT' fallbackName: 'opt'.
	llcBin := self discoverToolEnvVar: 'LLVMIR_LLC' fallbackName: 'llc'.
	optBin ifNil: [ ^ nil ].

	tmpDir := FileLocator temp / ('llvm_gd_test_' , labelString , '_' , UUID new asString36).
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

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testTraitRulesFollowClassChangesWhileTheHierarchyIsDirty [
	"No query of LLVMGenericDispatch between the class changes: that would clean the hierarchy."

	| trait base first second sub changed removed index bitIsSet |
	trait := self newTempTraitNamed: #LLVMGDTDirtyTrait.
	base := self newTempClassNamed: #LLVMGDTDirtyBase superclass: Object slots: #(  ).
	changed := self newTempClassNamed: #LLVMGDTDirtyChanged superclass: base slots: #(  ).
	removed := self
		           newTempClassNamed: #LLVMGDTDirtyRemoved
		           superclass: base
		           traits: trait
		           slots: #(  ).
	self trackGeneric: #dirtyMode on: base.
	LLVMGenericDispatch define: #dirtyMode on: base policy: #symmetric.
	LLVMGenericDispatch
		for: #dirtyMode
		on: base
		when: { nil }
		compile: 'dirtyMode ^ #wildcard'.
	LLVMGenericDispatch
		for: #dirtyMode
		on: base
		when: { trait }
		compile: 'dirtyMode ^ #trait'.
	self assert: removed new dirtyMode equals: #trait.
	self assert: changed new dirtyMode equals: #wildcard.

	first := self
		         newTempClassNamed: #LLVMGDTDirtyFirst
		         superclass: base
		         traits: trait
		         slots: #(  ).
	second := self
		          newTempClassNamed: #LLVMGDTDirtySecond
		          superclass: base
		          traits: trait
		          slots: #(  ).
	sub := self newTempClassNamed: #LLVMGDTDirtySub superclass: second slots: #(  ).
	self assert: first new dirtyMode equals: #trait.
	self assert: second new dirtyMode equals: #trait.
	self assert: sub new dirtyMode equals: #trait.

	"The trait is added to and removed from a class that exists"
	(base << #LLVMGDTDirtyChanged
		 traits: trait;
		 slots: #(  );
		 package: 'LLVM-Orc-Tests-Temp') install.
	self assert: changed new dirtyMode equals: #trait.
	"After a full GC, the compiled code of the stock VM can still find the old traitComposition of a class that was redefined. Then the class builder does not remove the class from the users of the trait."
	Smalltalk garbageCollect.
	(base << #LLVMGDTDirtyChanged
		 slots: #(  );
		 package: 'LLVM-Orc-Tests-Temp') install.
	self assert: changed new dirtyMode equals: #wildcard.

	"The classIndex of a removed class may be used again"
	index := removed basicIdentityHash.
	bitIsSet := [
	            | bits |
	            bits := ((LLVMGenericDispatch entryFor: #dirtyMode on: base) descriptor at: 7) first.
	            (bits at: (index bitShift: -3) + 1 ifAbsent: [ 0 ]) anyMask: (1 bitShift: (index bitAnd: 7)) ].
	self assert: bitIsSet value.
	removed removeFromSystem.
	self deny: bitIsSet value
]

{ #category : 'tests - traits' }
LLVMVMGenericDispatchTest >> testTraitUserWithoutTheTraitIsNotInTheBitset [
	"The users of a trait are only a hint, a class can stay there after it lost the trait"

	| trait user sub other bitset hasBit |
	trait := self newTempTraitNamed: #LLVMGDTUsersTrait.
	user := self newTempClassNamed: #LLVMGDTUsersUser superclass: Object traits: trait slots: #(  ).
	sub := self newTempClassNamed: #LLVMGDTUsersSub superclass: user slots: #(  ).
	other := self newTempClassNamed: #LLVMGDTUsersOther superclass: Object slots: #(  ).
	trait users add: other.
	bitset := LLVMGenericDispatch buildTraitBitsetFor: trait.
	hasBit := [ :class |
	          | index |
	          index := LLVMGenericDispatch classTagForClass: class.
	          (bitset at: (index bitShift: -3) + 1 ifAbsent: [ 0 ]) anyMask: (1 bitShift: (index bitAnd: 7)) ].
	self assert: (hasBit value: user).
	self assert: (hasBit value: sub).
	self deny: (hasBit value: other)
]

{ #category : 'tests - regressions' }
LLVMVMGenericDispatchTest >> testStaleNativeDispatcherIsNotInstalled [
	"When the rules change before the install, the code for the old rules must not reach the VM"

	| stubEngine entry installs |
	stubEngine := self newStubDispatchEngineClass new.
	entry := self newStaleDispatchEntry.
	installs := 0.
	stubEngine
		whileBuilding: [ entry rebuildDescriptorAndBumpEpoch: false ];
		whileInstalling: [ installs := installs + 1 ].
	entry engine: stubEngine.
	self deny: (entry compileNativeDispatcherOptLevel: 2 async: false).
	self assert: installs equals: 0.

	stubEngine whileBuilding: nil.
	self assert: (entry compileNativeDispatcherOptLevel: 2 async: false).
	self assert: installs equals: 1
]

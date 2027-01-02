"
I test `LLVMCallCCPlugin` (`<llvmCallCC>`):

- opt-in `<llvmCallCC>` pragma activation (no-op without `<llvmCallCC>`);
- zero-closure, zero-send structured control-flow lowering of lexically non-escaping `[ :k | ... ] callcc` expressions (`value:`, `value`, `cull:`, and unused `k`);
- statement position, value/expression position (`10 + ([ :k | ... ] callcc)`), and multiple/nested `callcc` sites (including cross-level `kOuter value:` from inside an inner lowered `callcc`);
- sub-expression abort semantics (`nil + (k value: 3)` without `MessageNotUnderstood`, strict Smalltalk left-to-right evaluation order with side effects, aborted assignment RHS, aborted `^ (k value: ...)` return operand, dynamic arrays, cascades);
- loops (`whileTrue:`, `whileFalse:`, `whileTrue` with `k` in condition block, `to:do:`, `to:by:do:` with literal & dynamic negative/positive steps, `timesRepeat:`), conditionals (`ifTrue:`, `ifFalse:`, `ifNil:`, `ifNotNil:`, `and:`, `or:`), temporary reset across outer loop iterations, and variable shadowing;
- soundness fallback to runtime `BlockClosure>>#callcc` (`Delimcc`) whenever `k` escapes or crosses a non-inlined closure (`do:`, `ensure:`, `on:do:`) or `body` references `thisContext`;
- composition with `<llvmInlineSelf:>`, `<llvmTailRecursive>`, and `<llvmAot>` (`LLVMAOTEligibility`, `LLVMAOTSliceLowering`, `LLVMAOTProfileCompiler`, and `LLVMIRVerifier` across `x86_64` and `wasm64`);
- compile-time error diagnostics (`Duplicate <llvmCallCC> pragma`, primitive rejection, `failBlock:`, `permitFaulty:`).
"
Class {
	#name : 'LLVMCallCCPluginTest',
	#superclass : 'TestCase',
	#instVars : [
		'previouslyInstalledPlugins',
		'anonymousClasses',
		'temporaryGlobalClasses'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'helpers' }
LLVMCallCCPluginTest >> assertZeroClosureLoweringOf: aCompiledMethod [

	| dec |
	dec := LLVMSistaDecoder decodeMethod: aCompiledMethod.
	self deny: dec usesClosures.
	self deny: dec usesRemoteTemps.
	self deny: (aCompiledMethod messages includes: #callcc).
	self deny: (self compiledBlocksIn: aCompiledMethod) isNotEmpty
]

{ #category : 'helpers' }
LLVMCallCCPluginTest >> collectCompiledBlocksIn: aCompiledCode into: aCollection visited: visitedSet [

	(aCompiledCode isNil or: [ visitedSet includes: aCompiledCode ]) ifTrue: [ ^ self ].
	visitedSet add: aCompiledCode.
	aCompiledCode literals do: [ :lit |
		| cb |
		cb := lit isCompiledBlock
			      ifTrue: [ lit ]
			      ifFalse: [
				      (lit isClosure and: [ lit respondsTo: #compiledBlock ])
					      ifTrue: [ lit compiledBlock ]
					      ifFalse: [ nil ] ].
		cb ifNotNil: [
			(aCollection includes: cb) ifFalse: [ aCollection add: cb ].
			self collectCompiledBlocksIn: cb into: aCollection visited: visitedSet ] ]
]

{ #category : 'helpers' }
LLVMCallCCPluginTest >> compiledBlocksIn: aCompiledCode [

	| blocks |
	blocks := OrderedCollection new.
	self collectCompiledBlocksIn: aCompiledCode into: blocks visited: IdentitySet new.
	^ blocks
]

{ #category : 'helpers' }
LLVMCallCCPluginTest >> compile: aSource in: aClass [

	| cm |
	cm := LLVMCompiler compile: aSource in: aClass.
	aClass addSelectorSilently: cm selector withMethod: cm.
	^ cm
]

{ #category : 'helpers' }
LLVMCallCCPluginTest >> newAnonymousSubclassOf: aSuperclass [

	| cls |
	cls := aSuperclass newAnonymousSubclass.
	anonymousClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMCallCCPluginTest >> newNamedSubclassOf: aSuperclass named: aSymbol instVarNames: ivarNames classVarNames: cvarNames [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol
		        slots: ivarNames;
		        sharedVariables: cvarNames;
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMCallCCPluginTest >> skipUnlessCallCCRuns [
	"The compiler plugin needs no delimcc.st, but a #callcc that it leaves alone does when it runs. The checks of the compiled code before this one have been made."

	(BlockClosure canUnderstand: #callcc) ifFalse: [ self skip: '#callcc is from delimcc.st, which is not loaded' ]
]

{ #category : 'running' }
LLVMCallCCPluginTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	anonymousClasses := OrderedCollection new.
	temporaryGlobalClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMCallCCPluginTest >> tearDown [

	temporaryGlobalClasses ifNotNil: [
		temporaryGlobalClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryGlobalClasses := nil.
	LLVMCompiler uninstall.
	previouslyInstalledPlugins ifNotNil: [
		previouslyInstalledPlugins do: #install ].
	previouslyInstalledPlugins := nil.
	anonymousClasses := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testAddPluginAfterSemanticAnalysisAlsoWorks [

	| cls cm |
	cls := self newAnonymousSubclassOf: Object.
	cm := cls compiler
		      addPlugin: LLVMCallCCPlugin;
		      source: 'clampDouble: x
	<llvmCallCC>
	^ [ :k |
		x < 0 ifTrue: [ k value: 0 ].
		x * 2 ] callcc';
		      compile.
	cls addSelectorSilently: #clampDouble: withMethod: cm.
	self assertZeroClosureLoweringOf: cm.
	self assert: (cls new clampDouble: -4) equals: 0.
	self assert: (cls new clampDouble: 9) equals: 18
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testCompileErrorOnDuplicatePragmaAndPrimitiveMethod [

	| cls errClass failedResult faultyMethod |
	cls := self newAnonymousSubclassOf: Object.
	errClass := LLVMPragmaPlugin compileErrorClass.

	self
		should: [
			LLVMCallCCPlugin
				compile: 'dup: x
	<llvmCallCC>
	<llvmCallCC>
	^ [ :k | k value: x ] callcc'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMCallCCPlugin
				compile: 'primAdd: x
	<primitive: 1>
	<llvmCallCC>
	^ [ :k | k value: x ] callcc'
				in: cls ]
		raise: errClass.

	failedResult := cls compiler
		                addParsePlugin: LLVMCallCCPlugin;
		                requestor: OCMockRequestor new;
		                failBlock: [ :notice | #failed -> notice ];
		                source: 'dupFailBlock: x
	<llvmCallCC>
	<llvmCallCC>
	^ x';
		                compile.
	self assert: failedResult key equals: #failed.
	self assert: (failedResult value messageText includesSubstring: 'Duplicate <llvmCallCC> pragma').

	faultyMethod := cls compiler
		                addParsePlugin: LLVMCallCCPlugin;
		                permitFaulty: true;
		                source: 'dupFaulty: x
	<llvmCallCC>
	<llvmCallCC>
	^ x';
		                compile.
	self assert: faultyMethod isCompiledMethod
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testCompositionWithTailRecursionAndInlineSelf [

	| cls cmInline cmTail obj |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'stepValue: x
	^ x * 3 + 1'
		in: cls.
	cmInline := self
		            compile: 'computeWithHelper: x
	<llvmInlineSelf: #(stepValue:) mode: #unchecked>
	<llvmCallCC>
	^ 10 + ([ :k |
		| v |
		v := self stepValue: x.
		v > 50 ifTrue: [ k value: 50 ].
		v ] callcc)'
		            in: cls.
	cmTail := self
		          compile: 'sumBounded: n cap: cap acc: acc
	<llvmTailRecursive: #unchecked>
	<llvmCallCC>
	| nextAcc |
	n = 0 ifTrue: [ ^ acc ].
	nextAcc := [ :k |
		acc + n > cap ifTrue: [ k value: cap ].
		acc + n ] callcc.
	nextAcc = cap ifTrue: [ ^ cap ].
	^ self sumBounded: n - 1 cap: cap acc: nextAcc'
		          in: cls.

	self assertZeroClosureLoweringOf: cmInline.
	self deny: (cmInline messages includes: #stepValue:).
	self assertZeroClosureLoweringOf: cmTail.
	self deny: (cmTail messages includes: #sumBounded:cap:acc:).

	obj := cls new.
	self assert: (obj computeWithHelper: 5) equals: 26.
	self assert: (obj computeWithHelper: 20) equals: 60.
	self assert: (obj sumBounded: 50000 cap: 100000000000 acc: 0) equals: 1250025000.
	self assert: (obj sumBounded: 50000 cap: 1000 acc: 0) equals: 1000
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testDynamicArrayAndCascadeWithEarlyExit [

	| cls obj cmArr cmCas log |
	cls := self newAnonymousSubclassOf: Object.
	cls addInstVarNamed: #log.
	self compile: 'log: aCollection log := aCollection' in: cls.
	self compile: 'record: tag value: val log add: tag. ^ val' in: cls.

	cmArr := self
		         compile: 'arrayExit: flag
	<llvmCallCC>
	^ [ :k |
		{
			self record: #first value: 10.
			flag ifTrue: [ k value: #abortedArray ] ifFalse: [ self record: #second value: 20 ].
			self record: #third value: 30 } ] callcc'
		         in: cls.
	cmCas := self
		         compile: 'cascadeExit: abortOnSecond
	<llvmCallCC>
	| out |
	out := WriteStream on: String new.
	^ [ :k |
		(self record: #rcvr value: out)
			nextPut: $a;
			nextPut: (abortOnSecond ifTrue: [ k value: out contents ] ifFalse: [ $b ]);
			nextPut: $c;
			contents ] callcc'
		         in: cls.

	self assertZeroClosureLoweringOf: cmArr.
	self assertZeroClosureLoweringOf: cmCas.

	obj := cls new.
	log := OrderedCollection new.
	obj log: log.
	self assert: (obj arrayExit: true) equals: #abortedArray.
	self assert: log asArray equals: #( #first ).

	log := OrderedCollection new.
	obj log: log.
	self assert: (obj arrayExit: false) equals: #( 10 20 30 ).
	self assert: log asArray equals: #( #first #second #third ).

	log := OrderedCollection new.
	obj log: log.
	self assert: (obj cascadeExit: true) equals: 'a'.
	self assert: log asArray equals: #( #rcvr ).

	log := OrderedCollection new.
	obj log: log.
	self assert: (obj cascadeExit: false) equals: 'abc'.
	self assert: log asArray equals: #( #rcvr )
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testEscapingContinuationFallsBackToRuntimeDelimcc [
	"Whenever k escapes (assigned, returned, passed as argument) or crosses a non-inlined closure (do:, ensure:, on:do:), LLVMCallCCPlugin preserves the runtime #callcc send while still lowering any inner eligible callcc."

	| cls obj cmLoop cmReturn cmArg cmDo cmEnsure cmOnDo cmNonLitBranch cmMixed log callccSendCount |
	cls := self newAnonymousSubclassOf: Object.
	self compile: 'identity: x ^ x' in: cls.

	cmLoop := self
		          compile: 'reentrantCounter
	<llvmCallCC>
	^ [
		| m kc |
		m := [ :k | kc := k. 0 ] callcc.
		m < 3 ifTrue: [ kc value: m + 1 ].
		m ] reset'
		          in: cls.
	cmReturn := self
		            compile: 'returnK
	<llvmCallCC>
	^ [
		| v |
		v := [ :k | k ] callcc.
		v isNumber ifTrue: [ v * 10 ] ifFalse: [ v value: 7 ] ] reset'
		            in: cls.
	cmArg := self
		         compile: 'passKAsArg
	<llvmCallCC>
	^ [ :k | (self identity: k) value: 91 ] callcc'
		         in: cls.
	cmDo := self
		        compile: 'firstNegativeIn: items
	<llvmCallCC>
	^ [ :k |
		items do: [ :x | x < 0 ifTrue: [ k value: x ] ].
		0 ] callcc'
		        in: cls.
	cmEnsure := self
		            compile: 'withEnsureLog: aLog
	<llvmCallCC>
	^ [ :k |
		[ k value: #exited ] ensure: [ aLog add: #unwound ] ] callcc'
		            in: cls.
	cmOnDo := self
		          compile: 'withExceptionHandler
	<llvmCallCC>
	^ [ :k |
		[ Error signal: ''boom'' ] on: Error do: [ :e | k value: #recovered ] ] callcc'
		          in: cls.
	cmNonLitBranch := self
		                  compile: 'nonLiteralIfFalseBranch: flag fallback: aBlock
	<llvmCallCC>
	^ [ :k |
		flag ifTrue: [ k value: #early ] ifFalse: aBlock ] callcc'
		                  in: cls.
	cmMixed := self
		           compile: 'outerEscapesInnerLowers
	<llvmCallCC>
	^ [
		| saved v |
		v := [ :kOuter |
			saved := kOuter.
			[ :kInner | kInner value: 10 ] callcc ] callcc.
		v = 10 ifTrue: [ saved value: 42 ] ifFalse: [ v ] ] reset'
		           in: cls.

	self assert: (cmLoop messages includes: #callcc).
	self assert: (cmReturn messages includes: #callcc).
	self assert: (cmArg messages includes: #callcc).
	self assert: (cmDo messages includes: #callcc).
	self assert: (cmEnsure messages includes: #callcc).
	self assert: (cmOnDo messages includes: #callcc).
	self assert: (cmNonLitBranch messages includes: #callcc).

	"In cmMixed, outer callcc escapes (1 #callcc send inside the #reset block; 2 CompiledBlocks total: #reset + :kOuter) while inner :kInner callcc was completely lowered inline"
	self assert: (self compiledBlocksIn: cmMixed) size equals: 2.
	callccSendCount := ({ cmMixed } , (self compiledBlocksIn: cmMixed)) count: [ :code |
		                   code literals includes: #callcc ].
	self assert: callccSendCount equals: 1.

	self skipUnlessCallCCRuns.
	obj := cls new.
	self assert: obj reentrantCounter equals: 3.
	self assert: obj returnK equals: 70.
	self assert: obj passKAsArg equals: 91.
	self assert: (obj firstNegativeIn: #( 4 2 -9 5 -1 )) equals: -9.
	self assert: (obj firstNegativeIn: #( 1 2 3 )) equals: 0.
	log := OrderedCollection new.
	self assert: (obj withEnsureLog: log) equals: #exited.
	self assert: log asArray equals: #( #unwound ).
	self assert: obj withExceptionHandler equals: #recovered.
	self assert: (obj nonLiteralIfFalseBranch: true fallback: [ #late ]) equals: #early.
	self assert: (obj nonLiteralIfFalseBranch: false fallback: [ #late ]) equals: #late.
	self assert: obj outerEscapesInnerLowers equals: 42
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testGlobalInstallUninstallAndDiscoveryAPIs [

	| cls methods summary |
	self assert: (LLVMCompiler plugins includes: LLVMCallCCPlugin).
	self deny: LLVMCallCCPlugin isInstalled.

	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMCallCCRecompileFixture
		       instVarNames: #(  )
		       classVarNames: #(  ).
	cls compile: 'early: x
	<llvmCallCC>
	^ [ :k | x < 0 ifTrue: [ k value: -1 ]. x + 1 ] callcc'.
	cls compile: 'plain: x ^ x + 1'.

	"Compiled while uninstalled -> still has #callcc send"
	self assert: ((cls >> #early:) messages includes: #callcc).

	methods := LLVMCompiler callCCAnnotatedMethods.
	self assert: (methods includes: (cls >> #early:)).
	self deny: (methods includes: (cls >> #plain:)).

	LLVMCallCCPlugin install.
	self assert: LLVMCallCCPlugin isInstalled.
	self assertZeroClosureLoweringOf: (cls >> #early:).
	self assert: (cls new early: -3) equals: -1.
	self assert: (cls new early: 10) equals: 11.

	summary := LLVMCompiler coBootstrapSummary.
	self assert: (summary at: #callCCMethodCount) >= 1.

	LLVMCallCCPlugin uninstall.
	self deny: LLVMCallCCPlugin isInstalled.
	self assert: ((cls >> #early:) messages includes: #callcc).
	self skipUnlessCallCCRuns.
	self assert: (cls new early: -3) equals: -1
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testIfNilIfNotNilAndShortCircuitAndOr [

	| cls obj cmNil cmBool |
	cls := self newAnonymousSubclassOf: Object.
	cmNil := self
		         compile: 'nilDispatch: a with: b
	<llvmCallCC>
	| first second |
	first := [ :k |
		(a ifNil: [ k value: -10 ]) + 1 ] callcc.
	second := [ :k |
		b ifNotNil: [ :v | v < 0 ifTrue: [ k value: v * 10 ]. v + 5 ] ifNil: [ 0 ] ] callcc.
	^ first + second'
		         in: cls.
	cmBool := self
		          compile: 'boolShortCircuit: a with: b
	<llvmCallCC>
	| p q |
	p := [ :k | (a > 0 and: [ b < 0 ifTrue: [ k value: #negB ]. b > 10 ]) ifTrue: [ 1 ] ifFalse: [ 0 ] ] callcc.
	p == #negB ifTrue: [ ^ #negB ].
	q := [ :k | (a > 100 or: [ b = 0 ifTrue: [ k value: #zeroB ]. b = 5 ]) ifTrue: [ 10 ] ifFalse: [ 20 ] ] callcc.
	q == #zeroB ifTrue: [ ^ #zeroB ].
	^ { p. q }'
		          in: cls.

	self assertZeroClosureLoweringOf: cmNil.
	self assertZeroClosureLoweringOf: cmBool.

	obj := cls new.
	self assert: (obj nilDispatch: nil with: 3) equals: -2.
	self assert: (obj nilDispatch: 4 with: -3) equals: -25.
	self assert: (obj nilDispatch: 4 with: nil) equals: 5.
	self assert: (obj nilDispatch: 4 with: 3) equals: 13.

	self assert: (obj boolShortCircuit: 5 with: -1) equals: #negB.
	self assert: (obj boolShortCircuit: -5 with: -1) equals: #( 0 20 ).
	self assert: (obj boolShortCircuit: 5 with: 0) equals: #zeroB.
	self assert: (obj boolShortCircuit: 200 with: 0) equals: #( 0 10 ).
	self assert: (obj boolShortCircuit: 5 with: 12) equals: #( 1 20 ).
	self assert: (obj boolShortCircuit: 5 with: 5) equals: #( 0 10 )
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testLeftToRightEvaluationOrderAndSideEffects [

	| cls obj cmBin cmKw cmNestedK cmAssign log |
	cls := self newAnonymousSubclassOf: Object.
	cls addInstVarNamed: #log.
	cls addInstVarNamed: #state.
	self compile: 'log: aCollection log := aCollection' in: cls.
	self compile: 'state ^ state' in: cls.
	self compile: 'record: tag value: val log add: tag. ^ val' in: cls.
	self compile: 'combineA: a b: b c: c log add: #calledCombine. ^ a + b + c' in: cls.

	cmBin := self
		         compile: 'binaryOrder
	<llvmCallCC>
	^ [ :k | (self record: #a value: 10) + (k value: 42) + (self record: #b value: 20) ] callcc'
		         in: cls.
	cmKw := self
		        compile: 'keywordOrder
	<llvmCallCC>
	^ [ :k |
		self
			combineA: (self record: #a value: 1)
			b: (k value: 77)
			c: (self record: #c value: 3) ] callcc'
		        in: cls.
	cmNestedK := self
		             compile: 'nestedKInArgument
	<llvmCallCC>
	^ [ :k |
		k value: ((self record: #inner value: 10) + (k value: 55) + (self record: #skipped value: 20)) ] callcc'
		             in: cls.
	cmAssign := self
		            compile: 'abortedAssignmentRhs
	<llvmCallCC>
	state := #before.
	^ [ :k |
		state := 1 + (k value: 88).
		#after ] callcc'
		            in: cls.

	self assertZeroClosureLoweringOf: cmBin.
	self assertZeroClosureLoweringOf: cmKw.
	self assertZeroClosureLoweringOf: cmNestedK.
	self assertZeroClosureLoweringOf: cmAssign.

	obj := cls new.
	log := OrderedCollection new.
	obj log: log.
	self assert: obj binaryOrder equals: 42.
	self assert: log asArray equals: #( #a ).

	log := OrderedCollection new.
	obj log: log.
	self assert: obj keywordOrder equals: 77.
	self assert: log asArray equals: #( #a ).

	log := OrderedCollection new.
	obj log: log.
	self assert: obj nestedKInArgument equals: 55.
	self assert: log asArray equals: #( #inner ).

	self assert: obj abortedAssignmentRhs equals: 88.
	self assert: obj state equals: #before
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testMethodReturnInsideCallCCAndAbortedReturnOperand [

	| cls obj cmDirect cmAbortedRet |
	cls := self newAnonymousSubclassOf: Object.
	cmDirect := self
		            compile: 'returnOrExit: x
	<llvmCallCC>
	^ 10 + ([ :k |
		x < 0 ifTrue: [ ^ -999 ].
		x = 0 ifTrue: [ k value: 5 ].
		x * 2 ] callcc)'
		            in: cls.
	cmAbortedRet := self
		                compile: 'abortedReturn: flag
	<llvmCallCC>
	| a |
	a := [ :k | ^ (flag ifTrue: [ k value: 5 ] ifFalse: [ 7 ]) ] callcc.
	^ a + 100'
		                in: cls.

	self assertZeroClosureLoweringOf: cmDirect.
	self assertZeroClosureLoweringOf: cmAbortedRet.
	self assert: (LLVMCompiler aotEligibilityFor: cmDirect) isEligible.
	self assert: (LLVMCompiler aotEligibilityFor: cmAbortedRet) isEligible.

	obj := cls new.
	self assert: (obj returnOrExit: -3) equals: -999.
	self assert: (obj returnOrExit: 0) equals: 15.
	self assert: (obj returnOrExit: 6) equals: 22.

	"In Smalltalk, evaluating `k value: 5` inside `^ (k value: 5)` exits callcc BEFORE `^` executes!"
	self assert: (obj abortedReturn: true) equals: 105.
	self assert: (obj abortedReturn: false) equals: 7
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testNestedCallCCInnerAndCrossLevelOuterExit [

	| cls obj cm |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'nestedMode: mode value: x
	<llvmCallCC>
	^ [ :kOuter |
		100 + ([ :kInner |
			mode == #outer ifTrue: [ kOuter value: -1 ].
			mode == #inner ifTrue: [ kInner value: 5 ].
			x * 2 ] callcc) ] callcc'
		      in: cls.

	self assertZeroClosureLoweringOf: cm.
	obj := cls new.
	self assert: (obj nestedMode: #outer value: 10) equals: -1.
	self assert: (obj nestedMode: #inner value: 10) equals: 105.
	self assert: (obj nestedMode: #normal value: 10) equals: 120
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testNonOptInMethodLeavesCallCCSendUntouched [

	| cls cm dec |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'plainCallCC: x
	^ [ :k | x < 0 ifTrue: [ k value: -1 ]. x + 1 ] callcc'
		      in: cls.
	dec := LLVMSistaDecoder decodeMethod: cm.
	self assert: dec usesClosures.
	self assert: (cm messages includes: #callcc).
	self skipUnlessCallCCRuns.
	self assert: (cls new plainCallCC: -5) equals: -1.
	self assert: (cls new plainCallCC: 5) equals: 6
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testPass3AOTEligibilitySliceLoweringAndLLVMIRVerifier [

	| cls cm report artifact sliceIr x64Ir wasmIr x64Errors wasmErrors obj |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTCallCCKernelFixture
		       instVarNames: #(  )
		       classVarNames: #(  ).
	cm := self
		      compile: 'searchAndScore: bytes target: target
	<llvmAot>
	<llvmAotType: #bytes as: #ByteArray>
	<llvmAotType: #target as: #SmallInteger>
	<llvmCallCC>
	| idx bonus |
	idx := [ :k |
		1 to: bytes size do: [ :i |
			(bytes at: i) = target ifTrue: [ k value: i ] ].
		-1 ] callcc.
	idx < 0 ifTrue: [ ^ -1 ].
	bonus := 100 + ([ :k2 |
		idx = 1 ifTrue: [ k2 value: 50 ].
		idx * 3 ] callcc).
	^ idx * 1000 + bonus'
		      in: cls.

	self assertZeroClosureLoweringOf: cm.
	report := LLVMCompiler aotEligibilityFor: cm.
	self assert: report isEligible description: report reasons printString.
	self deny: report hasWarnings.
	self assert: report hasBackwardJump.

	artifact := LLVMAOTSliceLowering lowerMethod: cm.
	sliceIr := artifact irString.
	self assert: (sliceIr includesSubstring: 'phi ').
	self assert: (sliceIr includesSubstring: 'br ').
	self deny: (sliceIr includesSubstring: '@llvmir_rt_aot_full_closure').

	x64Ir := LLVMAOTProfileCompiler
		         compileMethods: { cm }
		         targetLayout: LLVMTargetLayout defaultNativeX86_64LinuxWithJIT.
	x64Errors := (LLVMIRVerifier verifyPass3AotIr: x64Ir target: 'x86_64' canonicalPath: nil) first.
	self assert: x64Errors isEmpty description: x64Errors printString.

	wasmIr := LLVMAOTProfileCompiler
		          compileMethods: { cm }
		          targetLayout: (LLVMTargetLayout forArch: #wasm64 os: #emscripten withJIT: false address32: true).
	wasmErrors := (LLVMIRVerifier verifyPass3AotIr: wasmIr target: 'wasm64' canonicalPath: nil) first.
	self assert: wasmErrors isEmpty description: wasmErrors printString.

	obj := cls new.
	self assert: (obj searchAndScore: #[ 9 4 7 4 ] target: 9) equals: 1150.
	self assert: (obj searchAndScore: #[ 9 4 7 4 ] target: 7) equals: 3109.
	self assert: (obj searchAndScore: #[ 9 4 7 4 ] target: 99) equals: -1
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testPerIterationClosureCaptureInsideLoweredLoopAndClassSide [
	"Non-k closures inside a lowered to:do: loop must capture each iteration's distinct loop variable binding, and class-side <llvmCallCC> methods lower cleanly."

	| cls cmCapture cmClassSide |
	cls := self newAnonymousSubclassOf: Object.
	cmCapture := self
		             compile: 'captureUntilThree
	<llvmCallCC>
	| closures |
	closures := OrderedCollection new.
	^ [ :k |
		1 to: 5 do: [ :i |
			| doubled |
			doubled := i * 2.
			closures add: [ i * 10 + doubled ].
			i = 3 ifTrue: [ k value: (closures collect: #value) asArray ] ].
		#(  ) ] callcc'
		             in: cls.
	cmClassSide := self
		               compile: 'classClamp: x
	<llvmCallCC>
	^ [ :k |
		x < 0 ifTrue: [ k value: 0 ].
		x > 100 ifTrue: [ k value: 100 ].
		x ] callcc'
		               in: cls class.

	self deny: (cmCapture messages includes: #callcc).
	self assert: (cls new captureUntilThree) equals: #( 12 24 36 ).

	self assertZeroClosureLoweringOf: cmClassSide.
	self assert: (cls classClamp: -9) equals: 0.
	self assert: (cls classClamp: 42) equals: 42.
	self assert: (cls classClamp: 250) equals: 100
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testSimpleEarlyExitAndNormalFallthroughZeroClosures [

	| cls cm obj |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'earlyOrDouble: x
	<llvmCallCC>
	^ [ :k |
		x < 0 ifTrue: [ k value: -1 ].
		x * 2 ] callcc'
		      in: cls.
	self assertZeroClosureLoweringOf: cm.
	obj := cls new.
	self assert: (obj earlyOrDouble: -5) equals: -1.
	self assert: (obj earlyOrDouble: 0) equals: 0.
	self assert: (obj earlyOrDouble: 7) equals: 14
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testSubExpressionAbortsSendNilPlusKValue [
	"[ :k | nil + (k value: 3) ] callcc MUST answer 3 without ever sending #+ to nil!"

	| cls cm |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'nilPlusExit
	<llvmCallCC>
	^ [ :k | nil + (k value: 3) ] callcc'
		      in: cls.
	self assertZeroClosureLoweringOf: cm.
	self assert: cls new nilPlusExit equals: 3
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testTemporariesResetAcrossOuterLoopIterations [

	| cls cm |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'sumWithFreshTemps: n
	<llvmCallCC>
	| sum |
	sum := 0.
	1 to: n do: [ :iter |
		sum := sum + ([ :k |
			| local |
			iter even ifTrue: [ local := iter * 10 ].
			local ifNil: [ k value: 1 ].
			local + 1 ] callcc) ].
	^ sum'
		      in: cls.
	self assertZeroClosureLoweringOf: cm.
	"iter=1 -> 1; iter=2 -> 21; iter=3 -> local MUST reset to nil -> 1; iter=4 -> 41 => 64"
	self assert: (cls new sumWithFreshTemps: 4) equals: 64
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testThisContextInsideCallCCBodyPreservesRuntimeCallCC [

	| cls cm obj |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'mixedThisContext: x
	<llvmCallCC>
	| a b |
	a := [ :k |
		thisContext selector == #mixedThisContext: ifTrue: [ k value: 10 ].
		0 ] callcc.
	b := [ :k2 |
		x < 0 ifTrue: [ k2 value: 20 ].
		x ] callcc.
	^ a + b'
		      in: cls.
	"First callcc uses thisContext so its #callcc send is preserved; second callcc is lowered"
	self assert: (cm messages includes: #callcc).
	self assert: (self compiledBlocksIn: cm) size equals: 1.
	self skipUnlessCallCCRuns.
	obj := cls new.
	self assert: (obj mixedThisContext: -5) equals: 30.
	self assert: (obj mixedThisContext: 7) equals: 17
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testToDoAndToByDoAndTimesRepeatLoops [

	| cls obj cmToDo cmToByNeg cmToByDyn cmTimes cmLoopVal |
	cls := self newAnonymousSubclassOf: Object.
	cmToDo := self
		          compile: 'findDivisibleFrom: a to: b byDivisor: d
	<llvmCallCC>
	| visited |
	visited := 0.
	^ {
		[ :k |
			a to: b do: [ :i |
				i \\ d = 0 ifTrue: [ k value: i ].
				visited := visited + 1 ].
			-1 ] callcc.
		visited }'
		          in: cls.
	cmToByNeg := self
		             compile: 'reverseScanFrom: high to: low stopAt: target
	<llvmCallCC>
	| acc |
	acc := OrderedCollection new.
	^ {
		[ :k |
			high to: low by: -2 do: [ :i |
				i = target ifTrue: [ k value: #hit ].
				acc add: i ].
			#miss ] callcc.
		acc asArray }'
		             in: cls.
	cmToByDyn := self
		             compile: 'dynamicStepFrom: a to: b step: s target: t
	<llvmCallCC>
	^ [ :k |
		a to: b by: s do: [ :i |
			i = t ifTrue: [ k value: i * 100 ] ].
		0 ] callcc'
		             in: cls.
	cmTimes := self
		           compile: 'timesRepeatLimit: n cutAt: cut
	<llvmCallCC>
	| count |
	count := 0.
	^ [ :k |
		n timesRepeat: [
			count := count + 1.
			count = cut ifTrue: [ k value: count * 10 ] ].
		count ] callcc'
		           in: cls.
	cmLoopVal := self
		             compile: 'loopsInValuePosition: abortFlag
	<llvmCallCC>
	| v1 v2 |
	v1 := 10 + ([ :k | 5 to: 7 do: [ :i | abortFlag ifTrue: [ k value: 90 ] ] ] callcc).
	v2 := 10 + ([ :k | 3 timesRepeat: [ abortFlag ifTrue: [ k value: 80 ] ] ] callcc).
	^ { v1. v2 }'
		             in: cls.

	self assertZeroClosureLoweringOf: cmToDo.
	self assertZeroClosureLoweringOf: cmToByNeg.
	self assertZeroClosureLoweringOf: cmToByDyn.
	self assertZeroClosureLoweringOf: cmTimes.
	self assertZeroClosureLoweringOf: cmLoopVal.

	obj := cls new.
	self assert: (obj findDivisibleFrom: 1 to: 10 byDivisor: 4) equals: #( 4 3 ).
	self assert: (obj findDivisibleFrom: 1 to: 3 byDivisor: 9) equals: #( -1 3 ).
	self assert: (obj reverseScanFrom: 10 to: 2 stopAt: 6) equals: #( #hit #( 10 8 ) ).
	self assert: (obj reverseScanFrom: 10 to: 2 stopAt: 5) equals: #( #miss #( 10 8 6 4 2 ) ).
	self assert: (obj dynamicStepFrom: 1 to: 10 step: 3 target: 7) equals: 700.
	self assert: (obj dynamicStepFrom: 10 to: 1 step: -3 target: 4) equals: 400.
	self assert: (obj dynamicStepFrom: 1 to: 10 step: 3 target: 8) equals: 0.
	self assert: (obj timesRepeatLimit: 10 cutAt: 4) equals: 40.
	self assert: (obj timesRepeatLimit: 5 cutAt: 99) equals: 5.
	self assert: (obj loopsInValuePosition: false) equals: #( 15 13 ).
	self assert: (obj loopsInValuePosition: true) equals: #( 100 90 )
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testUnusedContinuationSingleMultiAndEmptyBody [

	| cls cm obj |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'unusedForms: x
	<llvmCallCC>
	| empty single multi |
	empty := [ :k | ] callcc.
	single := [ :k | x + 5 ] callcc.
	multi := 10 + ([ :k |
		| tmp |
		tmp := x * 2.
		tmp + 1 ] callcc).
	^ { empty. single. multi }'
		      in: cls.
	self assertZeroClosureLoweringOf: cm.
	obj := cls new.
	self assert: (obj unusedForms: 4) equals: #( nil 9 19 )
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testValuePositionArithmeticAndChainedCallCC [

	| cls cm obj |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'combineX: x y: y
	<llvmCallCC>
	^ 10
		+ ([ :k |
			x < 0 ifTrue: [ k value: -1 ].
			x * 2 ] callcc)
		+ ([ :k2 |
			y = 0 ifTrue: [ k2 value: 100 ].
			y * 3 ] callcc)'
		      in: cls.
	self assertZeroClosureLoweringOf: cm.
	obj := cls new.
	self assert: (obj combineX: -5 y: 0) equals: 109.
	self assert: (obj combineX: 4 y: 0) equals: 118.
	self assert: (obj combineX: -5 y: 2) equals: 15.
	self assert: (obj combineX: 4 y: 2) equals: 24
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testVariableShadowingOfContinuationNameAndLocals [

	| pool cls cmShadow cmPool |
	cls := self newAnonymousSubclassOf: Object.
	cmShadow := self
		            compile: 'shadowingTest: x
	<llvmCallCC>
	| outer res |
	outer := 100.
	res := [ :k |
		| outer sum |
		outer := 7.
		sum := (#( 1 2 3 ) collect: [ :k | k * 10 ]) sum.
		x < 0 ifTrue: [ k value: outer ].
		sum + outer + x ] callcc.
	^ outer * 1000 + res'
		            in: cls.
	"Outer callcc is lowered (zero #callcc send), while #collect: block remains a single clean block"
	self deny: (cmShadow messages includes: #callcc).
	self assert: (cls new shadowingTest: -1) equals: 100007.
	self assert: (cls new shadowingTest: 5) equals: 100072.

	pool := self
		        newNamedSubclassOf: SharedPool
		        named: #LLVMCallCCSharedPoolFixture
		        instVarNames: #(  )
		        classVarNames: #( #__cc_done #__cc_res ).
	pool classVarNamed: #__cc_done put: 300.
	pool classVarNamed: #__cc_res put: 700.

	(Smalltalk globals at: #LLVMCallCCPoolUserFixture ifAbsent: [ nil ])
		ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << #LLVMCallCCPoolUserFixture
		        sharedPools: { pool };
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.

	cmPool := self
		          compile: 'poolCollision: x
	<llvmCallCC>
	^ [ :k |
		x < 0 ifTrue: [ k value: __cc_done ].
		__cc_res + x ] callcc'
		          in: cls.
	self assertZeroClosureLoweringOf: cmPool.
	self assert: (cls new poolCollision: -1) equals: 300.
	self assert: (cls new poolCollision: 5) equals: 705
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testWhileTrueAndWhileFalseLoopsWithEarlyExit [

	| cls obj cmWhileTrue cmWhileFalse cmCondExit |
	cls := self newAnonymousSubclassOf: Object.
	cmWhileTrue := self
		               compile: 'whileTrueScan: limit cut: cut
	<llvmCallCC>
	| i sum |
	i := 0.
	sum := 0.
	^ {
		[ :k |
			[ i < limit ] whileTrue: [
				i := i + 1.
				i = cut ifTrue: [ k value: #cut ].
				sum := sum + i ].
			#done ] callcc.
		sum }'
		               in: cls.
	cmWhileFalse := self
		                compile: 'whileFalseScan: limit cut: cut
	<llvmCallCC>
	| i sum |
	i := 0.
	sum := 0.
	^ {
		[ :k |
			[ i >= limit ] whileFalse: [
				i := i + 1.
				i = cut ifTrue: [ k value: #cutFalse ].
				sum := sum + i ].
			#doneFalse ] callcc.
		sum }'
		                in: cls.
	cmCondExit := self
		              compile: 'whileConditionExitsAt: cut limit: limit
	<llvmCallCC>
	| step bodyRuns |
	step := 0.
	bodyRuns := 0.
	^ {
		[ :k |
			[
				step := step + 1.
				step = cut ifTrue: [ k value: #condExited ].
				step <= limit ] whileTrue: [
				bodyRuns := bodyRuns + 1 ].
			#finished ] callcc.
		bodyRuns }'
		              in: cls.

	self assertZeroClosureLoweringOf: cmWhileTrue.
	self assertZeroClosureLoweringOf: cmWhileFalse.
	self assertZeroClosureLoweringOf: cmCondExit.

	obj := cls new.
	self assert: (obj whileTrueScan: 5 cut: 3) equals: #( #cut 3 ).
	self assert: (obj whileTrueScan: 4 cut: 99) equals: #( #done 10 ).
	self assert: (obj whileFalseScan: 5 cut: 4) equals: #( #cutFalse 6 ).
	self assert: (obj whileFalseScan: 4 cut: 99) equals: #( #doneFalse 10 ).
	self assert: (obj whileConditionExitsAt: 3 limit: 5) equals: #( #condExited 2 ).
	self assert: (obj whileConditionExitsAt: 99 limit: 4) equals: #( #finished 4 )
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testAdversarialLoopHeaderEvaluatedOnceShadowingAndLoopTempReset [

	| cls obj cmBounds cmFallthrough cmShadow cmCondLoopTemp log |
	cls := self newAnonymousSubclassOf: Object.
	cls addInstVarNamed: #log.
	self compile: 'log: aCollection log := aCollection' in: cls.
	self compile: 'mark: tag answer: val log add: tag. ^ val' in: cls.

	cmBounds := self
		            compile: 'singleEvalBoundsCutAt: cut
	<llvmCallCC>
	| acc |
	acc := OrderedCollection new.
	^ {
		[ :k |
			(self mark: #start answer: 1)
				to: (self mark: #stop answer: 9)
				by: (self mark: #step answer: 2)
				do: [ :i |
					i = cut ifTrue: [ k value: i * 10 ].
					acc add: i ].
			-1 ] callcc.
		acc asArray }'
		            in: cls.

	cmFallthrough := self
		                 compile: 'loopLastStatementValues: n
	<llvmCallCC>
	| i rWhile rToDo rToBy rTimes |
	i := 0.
	rWhile := [ :k |
		[ i < n ] whileTrue: [
			i < 0 ifTrue: [ k value: #never ].
			i := i + 1 ] ] callcc.
	rToDo := [ :k |
		5 to: 7 do: [ :j | j < 0 ifTrue: [ k value: #never ] ] ] callcc.
	rToBy := [ :k |
		9 to: 3 by: -3 do: [ :j | j < 0 ifTrue: [ k value: #never ] ] ] callcc.
	rTimes := [ :k |
		4 timesRepeat: [ n < 0 ifTrue: [ k value: #never ] ] ] callcc.
	^ { rWhile. rToDo. rToBy. rTimes. i }'
		                 in: cls.

	cmShadow := self
		            compile: 'shadowContinuationAndMethodArg: x maybe: maybeVal
	<llvmCallCC>
	| a b |
	a := [ :k |
		| outerLocal |
		outerLocal := x + 10.
		x > 0
			ifTrue: [
				| k |
				k := outerLocal * 2.
				k ]
			ifFalse: [ k value: outerLocal ] ] callcc.
	b := [ :x |
		maybeVal ifNil: [ x value: 77 ].
		maybeVal ifNotNil: [ :x | x + 5 ] ] callcc.
	^ { x. a. b }'
		            in: cls.

	cmCondLoopTemp := self
		                  compile: 'loopCondTempResetAcrossOuterIterations
	<llvmCallCC>
	| out |
	out := OrderedCollection new.
	1 to: 3 do: [ :iter |
		out add: ([ :k |
			iter < 0 ifTrue: [ k value: -1 ].
			[
				| condLocal |
				iter = 1 ifTrue: [ condLocal := 99 ].
				out add: condLocal.
				false ] whileTrue.
			iter * 10 ] callcc) ].
	^ out asArray'
		                  in: cls.

	self assertZeroClosureLoweringOf: cmBounds.
	self assertZeroClosureLoweringOf: cmFallthrough.
	self assertZeroClosureLoweringOf: cmShadow.
	self assertZeroClosureLoweringOf: cmCondLoopTemp.

	obj := cls new.
	log := OrderedCollection new.
	obj log: log.
	self assert: (obj singleEvalBoundsCutAt: 5) equals: #( 50 #( 1 3 ) ).
	self assert: log asArray equals: #( #start #stop #step ).

	log := OrderedCollection new.
	obj log: log.
	self assert: (obj singleEvalBoundsCutAt: 99) equals: #( -1 #( 1 3 5 7 9 ) ).
	self assert: log asArray equals: #( #start #stop #step ).

	self assert: (obj loopLastStatementValues: 3) equals: #( nil 5 9 4 3 ).

	self assert: (obj shadowContinuationAndMethodArg: 4 maybe: 20) equals: #( 4 28 25 ).
	self assert: (obj shadowContinuationAndMethodArg: -3 maybe: nil) equals: #( -3 7 77 ).

	self
		assert: obj loopCondTempResetAcrossOuterIterations
		equals: #( 99 10 nil 20 nil 30 )
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testZeroArgValueAndCullForms [

	| cls cm obj |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'dispatchForm: mode
	<llvmCallCC>
	^ [ :k |
		mode == #zeroArg ifTrue: [ k value ].
		mode == #cull ifTrue: [ k cull: 99 ].
		mode == #valueColon ifTrue: [ k value: 77 ].
		123 ] callcc'
		      in: cls.
	self assertZeroClosureLoweringOf: cm.
	obj := cls new.
	self assert: (obj dispatchForm: #zeroArg) isNil.
	self assert: (obj dispatchForm: #cull) equals: 99.
	self assert: (obj dispatchForm: #valueColon) equals: 77.
	self assert: (obj dispatchForm: #fallthrough) equals: 123
]

{ #category : 'tests' }
LLVMCallCCPluginTest >> testConditionalBlockTemporariesResetOncePerSite [
	"A temporary of an inlined conditional block starts as nil each time the callcc runs, but keeps its value while a loop in the body enters the block again, whether the body uses the continuation or not. The expected values are those of the block when it is really evaluated."

	| cls cm |
	cls := self newAnonymousSubclassOf: Object.
	cm := self compile: 'usedK: n
	<llvmCallCC>
	| l |
	l := OrderedCollection new.
	1 to: 2 do: [ :j |
		[ :k |
			1 to: 3 do: [ :i |
				i > 0 ifTrue: [ | t |
					l add: t.
					t := i * j.
					t = n ifTrue: [ k value: nil ] ] ] ] callcc ].
	^ l asArray' in: cls.
	self assertZeroClosureLoweringOf: cm.
	self assert: (cls new usedK: 9) equals: #( nil 1 2 nil 2 4 ).
	self assert: (cls new usedK: 2) equals: #( nil 1 nil ).

	cm := self compile: 'unusedK
	<llvmCallCC>
	| l |
	l := OrderedCollection new.
	1 to: 2 do: [ :j |
		[ :k | 1 to: 3 do: [ :i | i > 0 ifTrue: [ | t | l add: t. t := i * j ] ] ] callcc ].
	^ l asArray' in: cls.
	self assertZeroClosureLoweringOf: cm.
	self assert: cls new unusedK equals: #( nil 1 2 nil 2 4 ).

	"Opal makes a closure of a loop body when the step is not a literal, so each iteration is a new activation"
	cm := self compile: 'closureLoop: n step: s
	<llvmCallCC>
	| l |
	l := OrderedCollection new.
	[ :k |
		1 to: 2 by: s do: [ :i |
			1 to: 2 do: [ :j |
				j > 0 ifTrue: [ | t |
					l add: t.
					t := i * j.
					t = n ifTrue: [ k value: nil ] ] ] ] ] callcc.
	^ l asArray' in: cls.
	self assertZeroClosureLoweringOf: cm.
	self assert: (cls new closureLoop: 9 step: 1) equals: #( nil 1 nil 2 )
]

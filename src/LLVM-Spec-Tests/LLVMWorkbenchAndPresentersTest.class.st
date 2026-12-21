Class {
	#name : 'LLVMWorkbenchAndPresentersTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Spec-Tests',
	#package : 'LLVM-Spec-Tests'
}

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testCompiledMethodInspectorExtensionsBuildPresenters [

	| builder irPres diagPres |
	builder := SpPresenter new.
	irPres := (SmallInteger >> #gcd:) inspectionLLVMSistaIR: builder.
	self assert: (irPres isKindOf: LLVMCompiledMethodIRPresenter).
	self assert: (irPres irText text asString includesSubstring: 'define ').

	diagPres := (SmallInteger >> #gcd:) inspectionLLVMOrcDiagnostics: builder.
	self assert: (diagPres isKindOf: LLVMCompiledMethodDiagnosticsPresenter).
	self assert: diagPres diagnosticsTable items notEmpty.

	"Primitive method also opens cleanly with decoded bytecode rows"
	self
		shouldnt: [
			| primIR |
			primIR := (SmallInteger >> #+) inspectionLLVMSistaIR: builder.
			self assert: primIR model bytecodeRows notEmpty.
			(SmallInteger >> #+) inspectionLLVMOrcDiagnostics: builder ]
		raise: Error
]

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testWorkbenchInstantiatesParsesSafelyAndRunsABBenchmark [

	| wb res |
	wb := LLVMWorkbenchPresenter new.
	self assert: (wb parseMethodReference: 'SmallInteger>>#gcd:') equals: (SmallInteger >> #gcd:).
	self
		assert: (wb parseMethodReference: 'LLVMCompiler class>>#isInstalled')
		equals: (LLVMCompiler class >> #isInstalled).
	self assert: (wb parseMethodReference: 'NoSuchClass>>#foo') isNil.
	"Non-Behavior global (e.g. Transcript) returns nil instead of DNU"
	self assert: (wb parseMethodReference: 'Transcript>>#show:') isNil.

	self shouldnt: [ wb focusOnMethod: (SmallInteger >> #gcd:) ] raise: Error.
	self shouldnt: [ wb refreshAll ] raise: Error.
	res := wb runABBenchmarkSync.
	self assert: (res at: #pass2Result) equals: 21.
	self assert: (res at: #resultsMatch)
]

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testAsyncBenchmarkErrorDoesNotRaiseBlockCannotReturn [

	| wb |
	wb := LLVMWorkbenchPresenter new.
	(wb instVarNamed: #benchCodeText) text: '1 / 0'.
	(wb instVarNamed: #benchIterationsInput) text: '5'.
	wb runABBenchmark.
	100 milliSeconds wait.
	World doOneCycleNow.
	self assert: ((wb instVarNamed: #statusBar) label includesSubstring: 'Benchmark error:')
]

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testFormatSpeedupDeltaPercentSignsAndLabels [

	| wb |
	wb := LLVMWorkbenchPresenter new.
	self
		assert: (wb formatSpeedup: 1.85 deltaPercent: -45.94)
		equals: '1.850x (-45.9% time, faster)'.
	self
		assert: (wb formatSpeedup: 0.746 deltaPercent: 34.12)
		equals: '0.746x (+34.1% time, slower)'.
	self
		assert: (wb formatSpeedup: 1.0 deltaPercent: 0.01)
		equals: '1.000x (0.0% tie)'
]

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testIRTextDisablesWordWrapAndGalleryExamplesLowerCleanly [

	| builder irPres inst clampModel fmaModel dotModel specModel dotVal |
	builder := SpPresenter new.
	irPres := (SmallInteger >> #gcd:) inspectionLLVMSistaIR: builder.
	self deny: irPres irText isWrapWord.

	inst := LLVMXRayExamples defaultInstance.
	self assert: (inst sumTo: 100) equals: 5050.
	self assert: (inst fib: 10) equals: 55.
	self assert: (inst clampBranchless: 42 to: 1023) equals: 6.
	self assert: (inst clampBranchless: 1023 to: 42) equals: 10.
	self assert: (inst fmaFast: 1.5 b: 2.5 c: 3.5) equals: 7.25.
	self assert: (inst speculativeBitLoop: 10) equals: 29.
	dotVal := inst
		          f64DotFast: LLVMXRayExamples sampleFloat64ArrayA
		          with: LLVMXRayExamples sampleFloat64ArrayB.
	self assert: (dotVal - 716.8768) abs < 1.0e-6.

	clampModel := LLVMXRayModel forMethod: (LLVMXRayExamples >> #clampBranchless:to:).
	self assert: clampModel isEligible.
	self assert: (clampModel irString includesSubstring: '@llvm.smin.i64').
	self assert: (clampModel irString includesSubstring: '@llvm.smax.i64').
	self assert: (clampModel irString includesSubstring: '!unpredictable').
	self assert: (clampModel irString includesSubstring: '@llvm.assume').

	fmaModel := LLVMXRayModel forMethod: (LLVMXRayExamples >> #fmaFast:b:c:).
	self assert: fmaModel isEligible.
	self assert: (fmaModel irString includesSubstring: 'reassoc contract').

	dotModel := LLVMXRayModel forMethod: (LLVMXRayExamples >> #f64DotFast:with:).
	self assert: dotModel isEligible.
	self assert: (dotModel irString includesSubstring: 'reassoc contract').

	specModel := LLVMXRayModel forMethod: (LLVMXRayExamples >> #speculativeBitLoop:).
	self assert: specModel isEligible.
	self assert: (specModel irString includesSubstring: '@llvm.assume')
]

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testLLVMIRTextStylerHighlightsAllTokenKinds [

	| sample lightText darkText idx colorAt |
	sample := '; ModuleID = ''demo''' , String lf
	          , 'target triple = "x86_64-unknown-linux-gnu"' , String lf
	          , 'define i64 @orc_demo(ptr %vm, i64 %a) {' , String lf
	          , 'entry:' , String lf
	          , '  %sroa.rc.15.ox = alloca i64, align 8' , String lf
	          , '  call preserve_mostcc void @llvmir_rt_aot_events(ptr %vm), !tbaa !1' , String lf
	          , '  ret i64 42' , String lf
	          , '}'.
	lightText := LLVMIRTextStyler style: sample palette: LLVMIRTextStyler lightPalette.
	darkText := LLVMIRTextStyler style: sample palette: LLVMIRTextStyler darkPalette.
	self assert: lightText asString equals: sample.
	self assert: darkText asString equals: sample.

	colorAt := [ :txt :needle |
		idx := txt asString findString: needle startingAt: 1.
		self assert: idx > 0.
		(txt attributesAt: idx)
			detect: [ :attr | attr isKindOf: TextColor ]
			ifNone: [ nil ] ].

	self assert: (colorAt value: lightText value: '; ModuleID') color equals: (LLVMIRTextStyler lightPalette at: #comment) first.
	self assert: (colorAt value: lightText value: '"x86_64-unknown-linux-gnu"') color equals: (LLVMIRTextStyler lightPalette at: #string) first.
	self assert: (colorAt value: lightText value: 'define') color equals: (LLVMIRTextStyler lightPalette at: #keyword) first.
	self assert: (colorAt value: lightText value: 'i64') color equals: (LLVMIRTextStyler lightPalette at: #type) first.
	self assert: (colorAt value: lightText value: '@orc_demo') color equals: (LLVMIRTextStyler lightPalette at: #global) first.
	self assert: (colorAt value: lightText value: '%sroa.rc.15.ox') color equals: (LLVMIRTextStyler lightPalette at: #local) first.
	self assert: (colorAt value: lightText value: 'entry:') color equals: (LLVMIRTextStyler lightPalette at: #label) first.
	self assert: (colorAt value: lightText value: 'preserve_mostcc') color equals: (LLVMIRTextStyler lightPalette at: #attribute) first.
	self assert: (colorAt value: lightText value: '!tbaa') color equals: (LLVMIRTextStyler lightPalette at: #metadata) first.
	self assert: (colorAt value: lightText value: '42') color equals: (LLVMIRTextStyler lightPalette at: #number) first.
	self assert: (colorAt value: darkText value: 'alloca') color equals: (LLVMIRTextStyler darkPalette at: #keyword) first
]

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testConsistentSyntaxHighlightingAcrossAllLLVMPresenters [

	| builder irPres wb benchCode gf gfPres ov ovPres |
	builder := SpPresenter new.
	irPres := (SmallInteger >> #gcd:) inspectionLLVMSistaIR: builder.
	self assert: (irPres irText isKindOf: SpCodePresenter).
	self deny: irPres irText isWrapWord.
	self assert: ((irPres irText text runs values anySatisfy: [ :attrs |
			 attrs anySatisfy: [ :a | a isKindOf: TextColor ] ])).

	wb := LLVMWorkbenchPresenter new.
	benchCode := wb instVarNamed: #benchCodeText.
	self assert: (benchCode isKindOf: SpCodePresenter).
	self assert: ((wb instVarNamed: #headerLabel) label includesSubstring: 'Installed:').
	self assert: ((wb instVarNamed: #headerLabel) label includesSubstring: 'Prim Overrides:').

	gf := LLVMGenericFunction named: #stylerTest arity: 2.
	gf when: { SmallInteger. SmallInteger } do: [ :a :b | a + b ].
	gfPres := gf inspectionLLVMIR: builder.
	self assert: (gfPres isKindOf: SpCodePresenter).
	self deny: gfPres isWrapWord.
	self assert: (gfPres text asString includesSubstring: '; Not compiled yet').

	ov := LLVMOrcPrimitiveOverride
		      engine: LLVMOrcEngine default
		      unit: nil
		      numbered: 599
		      symbol: 'demo_sym'
		      ir: 'define i64 @demo_sym() { entry: ret i64 1 }'.
	ovPres := ov inspectionLLVMIR: builder.
	self assert: (ovPres isKindOf: SpCodePresenter).
	self deny: ovPres isWrapWord.
	self assert: (ovPres text runs values anySatisfy: [ :attrs |
			 attrs anySatisfy: [ :a | a isKindOf: TextColor ] ])
]

{ #category : 'tests' }
LLVMWorkbenchAndPresentersTest >> testGenericDispatchInspectorExtensionAndMultiArgPicBadges [

	| anon entry stub normalCm builder gdPres model v4Site rows |
	anon := Object newAnonymousSubclass.
	[
		entry := LLVMGenericDispatch
			         for: #xrayGenericOp:
			         on: anon
			         whenExact: { anon. SmallInteger }
			         compile: 'xrayGenericOp: x ^ x + 1'.
		stub := anon >> #xrayGenericOp:.
		normalCm := SmallInteger >> #gcd:.
		builder := SpPresenter new.

		self assert: entry compiledSymbolName isNil.
		self assert: (normalCm inspectionGenericDispatch: builder) isNil.
		gdPres := stub inspectionGenericDispatch: builder.
		self assert: (gdPres isKindOf: LLVMGenericDispatchPresenter).
		self assert: gdPres rulesTable items size equals: 1.
		self assert: gdPres statsTable items notEmpty.
		self assert: (gdPres irText text asString includesSubstring: 'define i32 @llvm_gd_').
		"Viewing in presenter MUST NOT mutate compiledSymbolName or compiledAotEpoch"
		self assert: entry compiledSymbolName isNil.
		self assert: entry compiledAotEpoch equals: 0.

		model := LLVMXRayModel forMethod: normalCm.
		v4Site := LLVMOrcPicSite fromPrimitiveTuple:
			          #( 0 2 1 1 0 0 0 0 0 1 50 28 ).
		model instVarNamed: #picProfile put: (Dictionary new
				 at: #aotEpoch put: 1;
				 at: #sites put: { v4Site };
				 at: #monoCount put: 1;
				 at: #polyCount put: 0;
				 at: #emptyCount put: 0;
				 yourself).
		rows := model picSiteRows.
		self assert: rows size equals: 1.
		self assert: (rows first at: #isGenericDispatch).
		self assert: ((rows first at: #stateDisplay) includesSubstring: '[Generic]').
		self assert: ((rows first at: #calleeDisplay) includesSubstring: '[Generic]').
		self assert: ((rows first at: #argClassesDisplay) includesSubstring: 'SmallInteger') ]
		ensure: [
			[ LLVMGenericDispatch undefine: #xrayGenericOp: on: anon ]
				on: Error
				do: [ :ignore | ] ]
]

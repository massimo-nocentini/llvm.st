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

"
I verify Track 4B.1 escape-analyzed `<llvmStackAlloc: #(Point Rectangle)>` SROA in Pass 3 AOT and live `LLVMOrcEngine`:
1. Pragma validation via `LLVMAOTPragmaPlugin`;
2. Zero-allocation SROA lowering of non-escaping `Point` and `Rectangle` computations;
3. Sound rejection of escaping and bailout-live allocations;
4. Live native ORC execution parity (including LargeInteger overflow and invalid-coord bailouts).
"
Class {
	#name : 'LLVMStackAllocSROATest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'wasEnabled',
		'testClass'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMStackAllocSROATest >> setUp [

	super setUp.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isAvailable
		              ifTrue: [ engine isEnabled ]
		              ifFalse: [ false ].
	engine isAvailable ifTrue: [ engine enable ].
	testClass := Object newAnonymousSubclass.
	testClass compile: 'pointLoopSum: n
	<llvmStackAlloc: #(Point)>
	| i sum p a b |
	sum := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		p := i @ (i + 1).
		a := p x.
		b := p y.
		sum := sum + a + b.
		i := i + 1 ].
	^ sum'.
	testClass compile: 'rectPerimeter: n
	<llvmStackAlloc: #(Point Rectangle)>
	| i sum r l t ri bo ox cy |
	sum := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		r := (0 @ 0) corner: (10 @ 20).
		l := r left.
		t := r top.
		ri := r right.
		bo := r bottom.
		ox := r origin x.
		cy := r corner y.
		sum := sum + (ri - l) + (bo - t) + ox + cy.
		i := i + 1 ].
	^ sum'.
	testClass compile: 'escapingPoint: x y: y
	<llvmStackAlloc: #(Point)>
	| p |
	p := x @ y.
	^ p'.
	testClass compile: 'bailoutLivePoint: x y: y
	<llvmStackAlloc: #(Point)>
	| p s |
	p := x @ y.
	s := x + y.
	^ p x + p y + s'
]

{ #category : 'running' }
LLVMStackAllocSROATest >> tearDown [

	engine isAvailable ifTrue: [
		[ engine retireAll ] on: Error do: [ :ignore | ].
		wasEnabled
			ifTrue: [ [ engine enable ] on: Error do: [ :ignore | ] ]
			ifFalse: [ [ engine disable ] on: Error do: [ :ignore | ] ] ].
	super tearDown
]

{ #category : 'tests' }
LLVMStackAllocSROATest >> testBailoutLivePointConservativelyDisqualified [

	| m artifact |
	m := testClass >> #bailoutLivePoint:y:.
	artifact := LLVMAOTSliceLowering lowerMethod: m layout: LLVMTargetLayout defaultOffline.
	"p is live across s := x + y (which may overflow-bail), so SROA must conservatively decline!"
	self deny: (artifact irString includesSubstring: 'sroa.pt.').
	self assert: (artifact irString includesSubstring: 'mp_chk').

	engine isAvailable ifTrue: [
		| obj installed |
		obj := testClass new.
		installed := engine compileAndInstall: m optLevel: 2.
		[
			self assert: (obj bailoutLivePoint: 10 y: 20) equals: 60.
			"SmallInteger overflow on x + y must still bail cleanly and compute exact LargePositiveInteger!"
			self
				assert: (obj bailoutLivePoint: SmallInteger maxVal y: 1)
				equals: (SmallInteger maxVal + 1) * 2 ]
			ensure: [ installed retire ] ]
]

{ #category : 'tests' }
LLVMStackAllocSROATest >> testEscapingPointFallsBackToHeapAllocation [

	| m artifact |
	m := testClass >> #escapingPoint:y:.
	artifact := LLVMAOTSliceLowering lowerMethod: m layout: LLVMTargetLayout defaultOffline.
	self deny: (artifact irString includesSubstring: 'sroa.pt.').
	self assert: (artifact irString includesSubstring: 'mp_chk').

	engine isAvailable ifTrue: [
		| obj installed pt |
		obj := testClass new.
		installed := engine compileAndInstall: m optLevel: 2.
		[
			pt := obj escapingPoint: 3 y: 4.
			self assert: pt class equals: Point.
			self assert: pt equals: 3 @ 4 ]
			ensure: [ installed retire ] ]
]

{ #category : 'private' }
LLVMStackAllocSROATest >> methodIrFor: anArtifact [

	| ir startIdx endIdx |
	ir := anArtifact irString.
	startIdx := ir findString: 'define i64 @' , anArtifact functionName startingAt: 1.
	self assert: startIdx > 0.
	endIdx := ir findString: String lf , '}' startingAt: startIdx.
	self assert: endIdx > startIdx.
	^ ir copyFrom: startIdx to: endIdx + 1
]

{ #category : 'tests' }
LLVMStackAllocSROATest >> testNonEscapingPointLoopSroaAndLiveOrc [

	| m artifact fnIr expected |
	m := testClass >> #pointLoopSum:.
	artifact := LLVMAOTSliceLowering lowerMethod: m layout: LLVMTargetLayout defaultOffline.
	fnIr := self methodIrFor: artifact.
	self assert: (fnIr includesSubstring: 'sroa.pt.').
	"Zero Eden heap allocation or heap Point coord load in the lowered method!"
	self deny: (fnIr includesSubstring: 'mp_chk').
	self deny: (fnIr includesSubstring: 'px_chk').

	expected := (1 to: 100) sum: [ :i | i + (i + 1) ].
	self assert: (testClass new pointLoopSum: 100) equals: expected.

	engine isAvailable ifTrue: [
		| obj installed |
		obj := testClass new.
		installed := engine compileAndInstall: m optLevel: 2.
		[
			self assert: (obj pointLoopSum: 100) equals: expected.
			self assert: installed hits >= 1 ]
			ensure: [ installed retire ] ]
]

{ #category : 'tests' }
LLVMStackAllocSROATest >> testNonEscapingRectangleSroaAndLiveOrc [

	| m artifact fnIr |
	m := testClass >> #rectPerimeter:.
	artifact := LLVMAOTSliceLowering lowerMethod: m layout: LLVMTargetLayout defaultOffline.
	fnIr := self methodIrFor: artifact.
	self assert: (fnIr includesSubstring: 'sroa.pt.').
	self assert: (fnIr includesSubstring: 'sroa.rc.').
	self deny: (fnIr includesSubstring: 'mp_chk').
	self deny: (fnIr includesSubstring: 'px_chk').

	self assert: (testClass new rectPerimeter: 10) equals: 500.

	engine isAvailable ifTrue: [
		| obj installed |
		obj := testClass new.
		installed := engine compileAndInstall: m optLevel: 2.
		[
			self assert: (obj rectPerimeter: 50) equals: 2500.
			self assert: installed hits >= 1 ]
			ensure: [ installed retire ] ]
]

{ #category : 'tests' }
LLVMStackAllocSROATest >> testStackAllocPragmaValidation [

	| m |
	m := testClass >> #rectPerimeter:.
	self
		assert: (LLVMAOTPragmaPlugin stackAllocClassesForMethod: m)
		equals: #( #Point #Rectangle ).
	self
		should: [
			LLVMCompiler
				compile: 'badStackAlloc
	<llvmStackAlloc: #(Object)>
	^ 1'
				in: testClass ]
		raise: Error
]

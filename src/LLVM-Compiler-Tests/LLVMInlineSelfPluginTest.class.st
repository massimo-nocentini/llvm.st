"
I test `LLVMInlineSelfPlugin` (`<llvmInlineSelf:>` and `<llvmInlineSelf:mode:>`) and `LLVMCompiler>>#inlineSelfAnnotatedMethods`:

- basic inlining (0-arg, 1-arg, 2-arg, statement, assignment, return, expression/argument positions, inside `to:do:` and `whileTrue:` loops, class-side methods, `addPlugin:` post-semantic-analysis);
- exact bytecode checks (zero closure allocation, zero self-send of inlined helpers in `#unchecked` and inside `#checked` fast path);
- per-iteration helper temp reset to `nil` inside loops;
- left-to-right single evaluation of side-effecting arguments on both `#checked` hit and subclass-override fallback;
- return rewriting (final `^ expr`, implicit `self`, chained guard clauses `ifTrue:`, `ifFalse:`, `ifNil:`, `ifNotNil:`, 2-branch conditionals);
- transitive inlining up to depth 3 and direct/indirect cycle rejection;
- composition with `<llvmTailRecursive>`, `<llvmAot>`, and `<llvmJit:>` / `<llvmJitNoOSR>`;
- strict compile-time validation of every refusal case via Opal error notices (`failBlock:`, `permitFaulty:`);
- polymorphism (`#checked` exact class, overriding subclass, non-overriding subclass, anonymous subclass);
- automatic `SystemAnnouncer` dependency tracking and graceful `#unchecked` fallback on subclass override without raising inside announcement handlers;
- seeded randomized equivalence between plain and inlined methods;
- call-site source interval preservation on inlined AST nodes.
"
Class {
	#name : 'LLVMInlineSelfPluginTest',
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
LLVMInlineSelfPluginTest >> captureTranscriptDuring: aBlock [
	"Evaluate aBlock while redirecting Smalltalk globals>>#Transcript to a fresh ThreadSafeTranscript and answer the captured text"

	| oldTranscript capture |
	oldTranscript := Smalltalk globals at: #Transcript.
	capture := ThreadSafeTranscript new.
	[
		Smalltalk globals at: #Transcript put: capture.
		aBlock value.
		capture stepGlobal.
		^ capture contents ]
		ensure: [ Smalltalk globals at: #Transcript put: oldTranscript ]
]

{ #category : 'helpers' }
LLVMInlineSelfPluginTest >> compile: aSource in: aClass [

	| cm |
	cm := LLVMInlineSelfPlugin compile: aSource in: aClass.
	aClass addSelectorSilently: cm selector withMethod: cm.
	^ cm
]

{ #category : 'helpers' }
LLVMInlineSelfPluginTest >> hasAnyClosureBytecode: aCompiledMethod [

	| sym |
	(aCompiledMethod literals anySatisfy: [ :lit |
		 (lit isKindOf: BlockClosure) or: [
			 (lit isKindOf: CompiledCode) and: [ lit isCompiledMethod not ] ] ])
		ifTrue: [ ^ true ].
	sym := aCompiledMethod symbolic.
	^ (sym includesSubstring: 'fullClosure') or: [
		  (sym includesSubstring: 'FullClosure') or: [
			  (sym includesSubstring: 'cleanClosure') or: [
				  sym includesSubstring: 'CleanClosure' ] ] ]
]

{ #category : 'helpers' }
LLVMInlineSelfPluginTest >> methodOrBlocks: aCompiledCode includesLiteral: aLiteral [

	(aCompiledCode literals includes: aLiteral) ifTrue: [ ^ true ].
	^ aCompiledCode literals anySatisfy: [ :lit |
		  ((lit isKindOf: CompiledCode) and: [
			   self methodOrBlocks: lit includesLiteral: aLiteral ]) or: [
			  (lit isKindOf: BlockClosure) and: [
				  lit compiledBlock notNil and: [
					  self methodOrBlocks: lit compiledBlock includesLiteral: aLiteral ] ] ] ]
]

{ #category : 'helpers' }
LLVMInlineSelfPluginTest >> newAnonymousSubclassOf: aSuperclass [

	| cls |
	cls := aSuperclass newAnonymousSubclass.
	anonymousClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMInlineSelfPluginTest >> newNamedSubclassOf: aSuperclass named: aSymbol [

	^ self
		  newNamedSubclassOf: aSuperclass
		  named: aSymbol
		  instVarNames: #(  )
		  classVarNames: #(  )
]

{ #category : 'helpers' }
LLVMInlineSelfPluginTest >> newNamedSubclassOf: aSuperclass named: aSymbol instVarNames: ivarNames classVarNames: cvarNames [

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
LLVMInlineSelfPluginTest >> newNamedTrait: aSymbol [

	| tr |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	tr := (Trait << aSymbol package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: tr.
	^ tr
]

{ #category : 'running' }
LLVMInlineSelfPluginTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	LLVMInlineSelfPlugin clearDependencies.
	anonymousClasses := OrderedCollection new.
	temporaryGlobalClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMInlineSelfPluginTest >> tearDown [

	temporaryGlobalClasses ifNotNil: [
		temporaryGlobalClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryGlobalClasses := nil.
	LLVMCompiler uninstall.
	LLVMInlineSelfPlugin clearDependencies.
	previouslyInstalledPlugins ifNotNil: [
		previouslyInstalledPlugins do: #install ].
	previouslyInstalledPlugins := nil.
	anonymousClasses := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testAddPluginAfterSemanticAnalysisAlsoWorks [

	| cls cm |
	cls := self newNamedSubclassOf: Object named: #LLVMInlPostSemFixture.
	cls compile: 'double: x ^ x * 2'.
	cm := cls compiler
		      addPlugin: LLVMInlineSelfPlugin;
		      source: 'quad: x
	<llvmInlineSelf: #(double:) mode: #unchecked>
	^ (self double: x) + (self double: x)';
		      compile.
	cls addSelectorSilently: #quad: withMethod: cm.
	self assert: (cls new quad: 7) equals: 28.
	self deny: (self hasAnyClosureBytecode: cm).
	self deny: (cm literals includes: #double:)
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testBasicInliningAndZeroClosureBytecode [
	"0-arg, 1-arg, 2-arg helpers in statement, assignment, return, expression, to:do:, and whileTrue: positions compile with zero closures and no helper sends in #unchecked mode"

	| cls obj cmStmt cmExpr cmLoop cmWhile cmChecked |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMInlBasicFixture
		       instVarNames: #( #acc )
		       classVarNames: #(  ).
	cls compile: 'initAcc acc := 0'.
	cls compile: 'acc ^ acc'.
	cls compile: 'zeroArg ^ 7'.
	cls compile: 'addToAcc: x acc := acc + x'.
	cls compile: 'mix: a with: b ^ (a * 3) + b'.

	cmStmt := self
		          compile: 'runStmt: n
	<llvmInlineSelf: #(addToAcc:) mode: #unchecked>
	self addToAcc: n.
	self addToAcc: n + 1.
	^ acc'
		          in: cls.
	cmExpr := self
		          compile: 'runExpr: x with: y
	<llvmInlineSelf: #(#zeroArg #mix:with:) mode: #unchecked>
	^ self zeroArg + (self mix: x with: y)'
		          in: cls.
	cmLoop := self
		          compile: 'sumTo: n
	<llvmInlineSelf: #(mix:with:) mode: #unchecked>
	| s |
	s := 0.
	1 to: n do: [ :i | s := s + (self mix: i with: 1) ].
	^ s'
		          in: cls.
	cmWhile := self
		           compile: 'sumWhile: n
	<llvmInlineSelf: #(mix:with:) mode: #unchecked>
	| i s |
	i := 1.
	s := 0.
	[ i <= n ] whileTrue: [
		s := self mix: s with: i.
		i := i + 1 ].
	^ s'
		           in: cls.
	cmChecked := self
		             compile: 'checkedLoop: n
	<llvmInlineSelf: #(mix:with:)>
	| s |
	s := 0.
	1 to: n do: [ :i | s := s + (self mix: i with: 1) ].
	^ s'
		             in: cls.

	obj := cls new.
	obj initAcc.
	self assert: (obj runStmt: 10) equals: 21.
	self assert: (obj runExpr: 4 with: 5) equals: 24.
	self assert: (obj sumTo: 10) equals: 175.
	self assert: (obj sumWhile: 4) equals: 58.
	self assert: (obj checkedLoop: 10) equals: 175.

	"Bytecode checks: zero closures in every method; zero helper send literals in #unchecked; only fallback send + class== check in #checked"
	{ cmStmt. cmExpr. cmLoop. cmWhile. cmChecked } do: [ :cm |
		self deny: (self hasAnyClosureBytecode: cm) ].
	self deny: (cmStmt literals includes: #addToAcc:).
	self deny: (cmExpr literals includes: #zeroArg).
	self deny: (cmExpr literals includes: #mix:with:).
	self deny: (cmLoop literals includes: #mix:with:).
	self deny: (cmWhile literals includes: #mix:with:).
	"In #checked mode, the fallback branch contains exactly one send to #mix:with: and the guard checks `self class == DefiningClass`"
	self assert: (cmChecked literals includes: #mix:with:).
	self assert: (cmChecked symbolic includesSubstring: 'send: class').
	self assert: (cmChecked symbolic includesSubstring: 'send: ==').
	self
		assert: (cmChecked symbolic lines count: [ :line | line includesSubstring: 'send: mix:with:' ])
		equals: 1
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testClassSideAndUnusedSelector [

	| cls cmClass cmUnused |
	cls := self newNamedSubclassOf: Object named: #LLVMInlClassSideFixture.
	cls class compile: 'bump: x ^ x + 1'.
	cmClass := self
		           compile: 'compute: x
	<llvmInlineSelf: #(bump:) mode: #unchecked>
	^ (self bump: x) * 2'
		           in: cls class.
	self assert: (cls compute: 20) equals: 42.
	self deny: (self hasAnyClosureBytecode: cmClass).
	self deny: (cmClass literals includes: #bump:).

	"Valid listed selector that is never sent to self compiles cleanly without error"
	cls compile: 'unusedHelper ^ 99'.
	cmUnused := self
		            compile: 'noCall: x
	<llvmInlineSelf: #(unusedHelper)>
	^ x + 1'
		            in: cls.
	self assert: (cls new noCall: 41) equals: 42
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testCompositionWithTailRecursiveAotAndJitPragmas [
	"Priority 110 runs before LLVMTailRecursionPlugin (100), LLVMAOTPragmaPlugin (90), and LLVMJitPragmaPlugin (85)"

	| cls cm obj |
	LLVMCompiler install.
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMInlComposeFixture
		       instVarNames: #( #ticks )
		       classVarNames: #(  ).
	cls compile: 'resetTicks ticks := 0'.
	cls compile: 'ticks ^ ticks'.
	cls compile: 'stepVal: x ^ x * 2 + 1'.
	cls compile: 'bumpTick ticks := ticks + 1'.

	cls compile: 'tailSum: n acc: acc
	<llvmInlineSelf: #(stepVal: bumpTick) mode: #unchecked>
	<llvmTailRecursive: #unchecked>
	<llvmAot>
	<llvmJit: #eager>
	<llvmJitNoOSR>
	n = 0 ifTrue: [ ^ acc ].
	self bumpTick.
	^ self tailSum: n - 1 acc: acc + (self stepVal: n)'.

	cm := cls >> #tailSum:acc:.
	self deny: (self hasAnyClosureBytecode: cm).
	self deny: (cm literals includes: #stepVal:).
	self deny: (cm literals includes: #bumpTick).
	self deny: (cm literals includes: #tailSum:acc:).

	obj := cls new.
	obj resetTicks.
	"Sum_{k=1..50000} (2k + 1) = 50000*50001 + 50000 = 2500100000"
	self assert: (obj tailSum: 50000 acc: 0) equals: 2500100000.
	self assert: obj ticks equals: 50000.

	self assert: (LLVMCompiler inlineSelfAnnotatedMethods includes: cm).
	self assert: (LLVMCompiler aotAnnotatedMethods includes: cm).
	self assert: (LLVMCompiler jitAnnotatedMethods includes: cm).
	self assert: (LLVMCompiler aotEligibilityFor: cm) isEligible
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testDependencyTrackingHelperEditAndUncheckedSubclassFallback [
	"Editing a helper or transitive helper automatically recompiles callers; adding a subclass override for an #unchecked caller gracefully recompiles without raising inside the announcement handler"

	| base sub mid |
	LLVMCompiler install.
	self assert: LLVMInlineSelfPlugin isSubscribed.

	base := self newNamedSubclassOf: Object named: #LLVMInlDepBase.
	mid := self newNamedSubclassOf: base named: #LLVMInlDepMid.
	sub := self newNamedSubclassOf: mid named: #LLVMInlDepSub.

	base compile: 'leaf: x ^ x + 1'.
	base compile: 'middle: x
	<llvmInlineSelf: #(leaf:) mode: #unchecked>
	^ (self leaf: x) * 2'.
	base compile: 'checkedCaller: x
	<llvmInlineSelf: #(middle:)>
	^ self middle: x'.
	base compile: 'uncheckedCaller: x
	<llvmInlineSelf: #(leaf:) mode: #unchecked>
	^ self leaf: x'.
	sub compile: 'subCaller: x
	<llvmInlineSelf: #(leaf:) mode: #unchecked>
	^ self leaf: x'.

	self assert: (base new checkedCaller: 5) equals: 12.
	self assert: (base new uncheckedCaller: 5) equals: 6.
	self assert: (sub new subCaller: 5) equals: 6.
	self deny: ((base >> #uncheckedCaller:) literals includes: #leaf:).

	"1. Modifying leaf: automatically recompiles direct AND transitive callers"
	base compile: 'leaf: x ^ x + 10'.
	self assert: (base new uncheckedCaller: 5) equals: 15.
	self assert: (base new checkedCaller: 5) equals: 30.
	self assert: (sub new subCaller: 5) equals: 15.

	"2. Adding an override on intermediate class `mid` recompiles `sub>>subCaller:`"
	mid compile: 'leaf: x ^ x * 100'.
	self assert: (sub new subCaller: 5) equals: 500.
	"AND `base>>uncheckedCaller:` MUST NOT raise during `mid compile:` — instead it gracefully fell back to dynamic send!"
	self assert: (base new uncheckedCaller: 5) equals: 15.
	self assert: (mid new uncheckedCaller: 5) equals: 500.
	self assert: ((base >> #uncheckedCaller:) literals includes: #leaf:).

	"3. Removing the override on `mid` automatically restores #unchecked inlining on `base>>uncheckedCaller:`!"
	mid removeSelector: #leaf:.
	self assert: (base new uncheckedCaller: 5) equals: 15.
	self deny: ((base >> #uncheckedCaller:) literals includes: #leaf:).
	self assert: (sub new subCaller: 5) equals: 15.

	"4. Removing <llvmInlineSelf:> from caller unregisters its dependencies"
	base compile: 'uncheckedCaller: x ^ self leaf: x'.
	self deny: ((LLVMInlineSelfPlugin dependentsOfSelector: #leaf:) includes: base -> #uncheckedCaller:).

	"5. Removing a helper while callers still depend on it falls back cleanly without raising inside MethodRemoved"
	base removeSelector: #leaf:.
	self assert: ((base >> #middle:) literals includes: #leaf:).

	"6. Uninstalling unsubscribes and clears dependencies"
	LLVMCompiler uninstall.
	self deny: LLVMInlineSelfPlugin isSubscribed.
	self assert: (LLVMInlineSelfPlugin dependentsOfSelector: #leaf:) isEmpty
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testEscapingClosureNestedCallsAndTempCollisionAvoidance [
	"Test escaping closures inside inlined helpers in a loop, nested calls `self outer: (self inner: x)`, multiple copies in one expression, and collision avoidance with caller temps named `__inl1_*`"

	| cls obj blocks |
	cls := self newNamedSubclassOf: Object named: #LLVMInlClosureNestFixture.
	cls compile: 'makePairBlock: x
	| doubled |
	doubled := x * 2.
	^ [ x -> doubled ]'.
	cls compile: 'inner: a
	| t |
	t := a + 1.
	^ t * 3'.
	cls compile: 'outer: a
	| t |
	t := a + 2.
	^ t * 5'.

	self
		compile: 'collectBlocks: n
	<llvmInlineSelf: #(makePairBlock:) mode: #unchecked>
	| out |
	out := OrderedCollection new.
	1 to: n do: [ :i | out add: (self makePairBlock: i) ].
	^ out'
		in: cls.
	self
		compile: 'nestedAndCollision: x
	<llvmInlineSelf: #(inner: outer:) mode: #unchecked>
	| __inl1_a __inl1_t |
	__inl1_a := 100.
	__inl1_t := 200.
	^ __inl1_a + __inl1_t + (self outer: (self inner: x)) + (self inner: x + 1)'
		in: cls.

	obj := cls new.
	blocks := obj collectBlocks: 4.
	self
		assert: (blocks collect: #value) asArray
		equals: { 1 -> 2. 2 -> 4. 3 -> 6. 4 -> 8 }.
	"inner(2) = 9, outer(9) = 55, inner(3) = 12; 100 + 200 + 55 + 12 = 367"
	self assert: (obj nestedAndCollision: 2) equals: 367.
	self deny: ((cls >> #nestedAndCollision:) literals includes: #inner:).
	self deny: ((cls >> #nestedAndCollision:) literals includes: #outer:).
	self deny: (self hasAnyClosureBytecode: cls >> #nestedAndCollision:)
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testFreshNameIsNotInUseAndIsThenReserved [

	| plugin used |
	plugin := LLVMInlineSelfPlugin new.
	used := Set withAll: #( #__t_x #__t_x_2 ).
	self assert: (plugin freshName: '__t_y' notIn: used) equals: '__t_y'.
	self assert: (plugin freshName: '__t_y' notIn: used) equals: '__t_y_2'.
	self assert: (plugin freshName: '__t_x' notIn: used) equals: '__t_x_3'.
	self assert: used equals: (Set withAll: #( #__t_x #__t_x_2 #__t_x_3 #__t_y #__t_y_2 ))
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testLeftToRightSingleEvaluationOfArguments [
	"Side-effecting arguments must be evaluated left-to-right and exactly once on both #checked exact-class hit and #checked subclass-override miss"

	| base sub log |
	base := self newNamedSubclassOf: Object named: #LLVMInlEvalBase.
	sub := self newNamedSubclassOf: base named: #LLVMInlEvalSub.

	base compile: 'combine: a with: b ^ a * 10 + b'.
	sub compile: 'combine: a with: b ^ a * 100 + b'.
	self
		compile: 'evalOrder: aLog
	<llvmInlineSelf: #(combine:with:)>
	^ self
		  combine: (aLog add: #first; size)
		  with: (aLog add: #second; size)'
		in: base.

	"Exact class (#checked fast path)"
	log := OrderedCollection new.
	self assert: (base new evalOrder: log) equals: 12.
	self assert: log asArray equals: #( #first #second ).

	"Overriding subclass (#checked fallback path — args must NOT be re-evaluated!)"
	log := OrderedCollection new.
	self assert: (sub new evalOrder: log) equals: 102.
	self assert: log asArray equals: #( #first #second )
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testPerIterationTempResetToNilInsideLoop [
	"Helper local temporaries MUST be explicitly reset to nil on every call so copies inside a loop never retain stale values from prior iterations"

	| cls |
	cls := self newNamedSubclassOf: Object named: #LLVMInlTempResetFixture.
	cls compile: 'maybeKeep: flag val: v
	| tmp |
	flag ifTrue: [ tmp := v ].
	^ tmp'.
	self
		compile: 'runLoop: pairs
	<llvmInlineSelf: #(maybeKeep:val:) mode: #unchecked>
	| out |
	out := OrderedCollection new.
	pairs do: [ :p | out add: (self maybeKeep: p key val: p value) ].
	^ out asArray'
		in: cls.
	self
		compile: 'runToDo
	<llvmInlineSelf: #(maybeKeep:val:) mode: #unchecked>
	| out |
	out := Array new: 4.
	1 to: 4 do: [ :i |
		out at: i put: (self maybeKeep: i odd val: i * 10) ].
	^ out'
		in: cls.

	self
		assert: (cls new runLoop: { true -> 10. false -> 20. true -> 30. false -> 40 })
		equals: #( 10 nil 30 nil ).
	self assert: cls new runToDo equals: #( 10 nil 30 nil )
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testPolymorphismCheckedUncheckedAndAnonymousSubclasses [
	"#checked falls back dynamically on overriding subclasses and works safely on non-overriding and anonymous subclasses"

	| base subOverride subInherit anon anonSub |
	base := self newNamedSubclassOf: Object named: #LLVMInlPolyBase.
	subOverride := self newNamedSubclassOf: base named: #LLVMInlPolyOverride.
	subInherit := self newNamedSubclassOf: base named: #LLVMInlPolyInherit.

	base compile: 'factor ^ 2'.
	subOverride compile: 'factor ^ 10'.
	self
		compile: 'scale: x
	<llvmInlineSelf: #(factor) mode: #checked>
	^ x * self factor'
		in: base.

	self assert: (base new scale: 5) equals: 10.
	self assert: (subInherit new scale: 5) equals: 10.
	self assert: (subOverride new scale: 5) equals: 50.

	"Anonymous subclass + sub-subclass of anonymous class"
	anon := self newAnonymousSubclassOf: Object.
	anon compile: 'delta ^ 3'.
	self
		compile: 'addDelta: x
	<llvmInlineSelf: #(delta)>
	^ x + self delta'
		in: anon.
	anonSub := self newAnonymousSubclassOf: anon.
	anonSub compile: 'delta ^ 30'.

	self assert: (anon new addDelta: 7) equals: 10.
	self assert: (anonSub new addDelta: 7) equals: 37
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testRandomizedEquivalencePlainVsInlined [
	"Seeded randomized equivalence test comparing plain, #checked, and #unchecked implementations across diverse inputs"

	| cls rng obj |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMInlRandFixture
		       instVarNames: #( #bias )
		       classVarNames: #(  ).
	cls compile: 'bias: b bias := b'.
	cls compile: 'clamp: x
	x < 0 ifTrue: [ ^ 0 ].
	x > 50 ifTrue: [ ^ 50 ].
	^ x'.
	cls compile: 'transform: x with: y
	| t |
	x even ifTrue: [ t := x // 2 ].
	t ifNil: [ ^ (self clamp: x + y) + bias ].
	^ (self clamp: t - y) + bias'.

	cls compile: 'plainRun: arr
	| s |
	s := 0.
	1 to: arr size by: 2 do: [ :i |
		s := s + (self transform: (arr at: i) with: (arr at: i + 1)) ].
	^ s'.
	self
		compile: 'checkedRun: arr
	<llvmInlineSelf: #(transform:with: clamp:) mode: #checked>
	| s |
	s := 0.
	1 to: arr size by: 2 do: [ :i |
		s := s + (self transform: (arr at: i) with: (arr at: i + 1)) ].
	^ s'
		in: cls.
	self
		compile: 'uncheckedRun: arr
	<llvmInlineSelf: #(transform:with: clamp:) mode: #unchecked>
	| s |
	s := 0.
	1 to: arr size by: 2 do: [ :i |
		s := s + (self transform: (arr at: i) with: (arr at: i + 1)) ].
	^ s'
		in: cls.

	self deny: (self hasAnyClosureBytecode: cls >> #checkedRun:).
	self deny: (self hasAnyClosureBytecode: cls >> #uncheckedRun:).
	self deny: ((cls >> #uncheckedRun:) literals includes: #transform:with:).
	self deny: ((cls >> #uncheckedRun:) literals includes: #clamp:).

	rng := Random seed: 424242.
	obj := cls new.
	30 timesRepeat: [
		| arr expected |
		obj bias: (rng nextInteger: 21) - 10.
		arr := (1 to: 20) collect: [ :i | (rng nextInteger: 120) - 40 ].
		expected := obj plainRun: arr.
		self assert: (obj checkedRun: arr) equals: expected.
		self assert: (obj uncheckedRun: arr) equals: expected ]
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testRefusalBindingMismatchAndCallerLocalShadowing [
	"Non-local variable binding mismatch (subclass classVar or ivar shadowing superclass global/classVar) and caller local shadowing must be rejected"

	| base sub subIvarShadow errClass |
	errClass := LLVMPragmaPlugin compileErrorClass.
	base := self
		        newNamedSubclassOf: Object
		        named: #LLVMInlBindBase
		        instVarNames: #( #iv )
		        classVarNames: #(  ).
	sub := self
		       newNamedSubclassOf: base
		       named: #LLVMInlBindSub
		       instVarNames: #( #extra )
		       classVarNames: #( #Float ).
	subIvarShadow := self
		                 newNamedSubclassOf: base
		                 named: #LLVMInlBindSubIvar
		                 instVarNames: #( #Float )
		                 classVarNames: #(  ).

	base compile: 'readGlobal ^ Float'.
	base compile: 'readIv ^ iv'.
	base compile: 'setIv: v iv := v'.

	"1. Subclass defines a classVar Float shadowing Base's global Float -> binding mismatch!"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'badClassVarShadow
	<llvmInlineSelf: #(readGlobal)>
	^ self readGlobal'
				in: sub ]
		raise: errClass.

	"2. Subclass defines an ivar Float shadowing Base's global Float -> binding mismatch!"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'badIvarShadow
	<llvmInlineSelf: #(readGlobal)>
	^ self readGlobal'
				in: subIvarShadow ]
		raise: errClass.

	"3. Caller has a local block argument shadowing helper's ivar `iv` -> rejected!"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'badLocalShadow
	<llvmInlineSelf: #(readIv)>
	^ [ :iv | self readIv ] value: 99'
				in: base ]
		raise: errClass.

	"4. Inherited ivar with identical binding in subclass is allowed!"
	self
		compile: 'goodInheritedIv
	<llvmInlineSelf: #(readIv) mode: #unchecked>
	^ self readIv'
		in: sub.
	self assert: (sub new setIv: 123; goodInheritedIv) equals: 123
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testRefusalHelperConstraints [
	"Reject primitive, no source code, thisContext, super, non-local ^, ^ in loops, <llvmTailRecursive> helper, complex mid-body ^, and cascades on self"

	| base cls errClass noSrcCm |
	errClass := LLVMPragmaPlugin compileErrorClass.
	base := self newNamedSubclassOf: Object named: #LLVMInlRefusalBase.
	cls := self newNamedSubclassOf: base named: #LLVMInlRefusalSub.

	base compile: 'baseOp ^ 1'.
	cls compile: 'primHelper: x
	<primitive: 1>
	^ x'.
	cls compile: 'ctxHelper ^ thisContext selector'.
	cls compile: 'superHelper ^ super baseOp + 1'.
	cls compile: 'nonLocalReturnHelper: col
	col do: [ :each | each > 0 ifTrue: [ ^ each ] ].
	^ 0'.
	cls compile: 'loopWhileTrueHelper: n
	| i |
	i := 0.
	[ i < n ] whileTrue: [
		i = 3 ifTrue: [ ^ i ].
		i := i + 1 ].
	^ i'.
	cls compile: 'loopWhileFalseHelper: n
	| i |
	i := 0.
	[ i >= n ] whileFalse: [
		i = 3 ifTrue: [ ^ i ].
		i := i + 1 ].
	^ i'.
	cls compile: 'loopWhileTrue0Helper
	[ true ifTrue: [ ^ 1 ]. false ] whileTrue.
	^ 0'.
	cls compile: 'loopWhileFalse0Helper
	[ true ifTrue: [ ^ 1 ]. true ] whileFalse.
	^ 0'.
	cls compile: 'loopToDoHelper: n
	1 to: n do: [ :i | i = 3 ifTrue: [ ^ i ] ].
	^ 0'.
	cls compile: 'loopToByDoHelper: n
	1 to: n by: 2 do: [ :i | i = 3 ifTrue: [ ^ i ] ].
	^ 0'.
	cls compile: 'loopTimesRepeatHelper: n
	n timesRepeat: [ ^ 1 ].
	^ 0'.
	cls compile: 'loopRepeatHelper: flag
	[ flag ifTrue: [ ^ 1 ] ] repeat.
	^ 0'.
	cls compile: 'tailRecHelper: n
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ 0 ].
	^ self tailRecHelper: n - 1'.
	cls compile: 'complexMidReturn: a with: b
	a ifTrue: [
		b ifTrue: [ ^ 1 ].
		a not ].
	^ 2'.
	cls compile: 'okA: x ^ x + 1'.
	cls compile: 'okB: x ^ x + 2'.

	"Create a compiled method without source code (sourcePointer = 0 and no #source property)"
	noSrcCm := cls compiler source: 'noSrcHelper ^ 1'; compile.
	noSrcCm removeProperty: #source.
	cls addSelectorSilently: #noSrcHelper withMethod: noSrcCm.
	self deny: (cls >> #noSrcHelper) hasSourceCode.

	#( #primHelper: #noSrcHelper #ctxHelper #superHelper #nonLocalReturnHelper:
	   #loopWhileTrueHelper: #loopWhileFalseHelper: #loopWhileTrue0Helper #loopWhileFalse0Helper
	   #loopToDoHelper: #loopToByDoHelper: #loopTimesRepeatHelper: #loopRepeatHelper: #tailRecHelper: )
		do: [ :badSel |
			self
				should: [
					LLVMInlineSelfPlugin
						compile: 'caller
	<llvmInlineSelf: #(' , badSel , ')>
	^ 1'
						in: cls ]
				raise: errClass ].

	"Complex mid-body return rejected when called"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'callComplex: a with: b
	<llvmInlineSelf: #(complexMidReturn:with:)>
	^ self complexMidReturn: a with: b'
				in: cls ]
		raise: errClass.

	"Cascade on self containing a listed selector is rejected"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'callCascade
	<llvmInlineSelf: #(okA: okB:)>
	^ self okA: 1; okB: 2'
				in: cls ]
		raise: errClass
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testRefusalPragmaValidationTraitsUncheckedAndNotices [
	"Reject invalid/empty/non-symbol/duplicate selector lists, invalid/string/capitalized modes, duplicate pragmas, unknown selectors, #unchecked with existing subclass override, traits, and classless methods; verify failBlock: and permitFaulty:"

	| base sub tr errClass failedResult faultyMethod |
	errClass := LLVMPragmaPlugin compileErrorClass.
	base := self newNamedSubclassOf: Object named: #LLVMInlPragmaBase.
	sub := self newNamedSubclassOf: base named: #LLVMInlPragmaSub.
	tr := self newNamedTrait: #LLVMInlRefusalTrait.

	base compile: 'ok ^ 1'.
	base compile: 'overridden ^ 1'.
	sub compile: 'overridden ^ 2'.
	tr compile: 'trHelper ^ 1'.

	"Duplicate pragmas"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'dup
	<llvmInlineSelf: #(ok)>
	<llvmInlineSelf: #(ok)>
	^ self ok'
				in: base ]
		raise: errClass.

	"Empty selector list, non-array, byte array, non-symbol element, duplicate selector"
	#(
		'<llvmInlineSelf: #()>'
		'<llvmInlineSelf: #ok>'
		'<llvmInlineSelf: #[1 2]>'
		'<llvmInlineSelf: #(''ok'')>'
		'<llvmInlineSelf: #(1)>'
		'<llvmInlineSelf: #(ok ok)>'
		'<llvmInlineSelf: #(ok) mode: #fast>'
		'<llvmInlineSelf: #(ok) mode: ''checked''>'
		'<llvmInlineSelf: #(ok) mode: #Checked>'
		'<llvmInlineSelf: #(doesNotExist)>'
		'<llvmInlineSelf: #(overridden) mode: #unchecked>'
	) do: [ :pragmaSrc |
		self
			should: [
				LLVMInlineSelfPlugin
					compile: 'badMethod
	' , pragmaSrc , '
	^ 1'
					in: base ]
			raise: errClass ].

	"Trait method rejected"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'trCaller
	<llvmInlineSelf: #(trHelper)>
	^ self trHelper'
				in: tr ]
		raise: errClass.

	"Classless method rejected (since build 355 of Pharo 15 already by OpalCompiler, which asks the class for its package)"
	self
		should: [
			OpalCompiler new
				addParsePlugin: LLVMInlineSelfPlugin;
				class: nil;
				source: 'orphan
	<llvmInlineSelf: #(ok)>
	^ 1';
				compile ]
		raise: errClass , MessageNotUnderstood.

	"Opal failBlock: and permitFaulty: honored"
	failedResult := base compiler
		                addParsePlugin: LLVMInlineSelfPlugin;
		                requestor: OCMockRequestor new;
		                failBlock: [ :notice | #failed -> notice ];
		                source: 'badMode
	<llvmInlineSelf: #(ok) mode: #bogus>
	^ self ok';
		                compile.
	self assert: failedResult key equals: #failed.
	self assert: (failedResult value messageText includesSubstring: '#bogus').

	faultyMethod := base compiler
		                addParsePlugin: LLVMInlineSelfPlugin;
		                permitFaulty: true;
		                source: 'badMode
	<llvmInlineSelf: #(ok) mode: #bogus>
	^ self ok';
		                compile.
	self assert: faultyMethod isCompiledMethod.
	self assert: (LLVMInlineSelfPlugin inlineSelfSpecForMethod: faultyMethod) isNil
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testReturnRewritingGuardClausesAndImplicitSelf [
	"Test final ^ expr, implicit self, guard clauses ifTrue:/ifFalse:/ifNil:/ifNotNil:, and 2-branch conditionals"

	| cls obj |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMInlReturnFixture
		       instVarNames: #( #state )
		       classVarNames: #(  ).
	cls compile: 'state ^ state'.
	cls compile: 'setState: v state := v'.
	cls compile: 'guardIfTrue: x
	x < 0 ifTrue: [ ^ 0 ].
	x > 10 ifTrue: [ ^ 10 ].
	^ x'.
	cls compile: 'guardIfFalse: x
	x > 0 ifFalse: [ ^ -1 ].
	^ x * 2'.
	cls compile: 'guardIfNil: x
	x ifNil: [ ^ #missing ].
	^ x + 1'.
	cls compile: 'guardIfNotNil: x
	x ifNotNil: [ :v | ^ v * 10 ].
	^ 0'.
	cls compile: 'twoBranchRet: x
	x > 0
		ifTrue: [ ^ x ]
		ifFalse: [ ^ 0 - x ]'.
	cls compile: 'twoBranchHalfRet: x
	x < 0
		ifTrue: [ ^ 0 ]
		ifFalse: [ state := x ].
	^ state + 1'.
	cls compile: 'guardThenImplicitSelf: x
	x ifNil: [ ^ nil ].
	state := x'.

	self
		compile: 'callAll: x
	<llvmInlineSelf: #(setState: guardIfTrue: guardIfFalse: guardIfNil: guardIfNotNil: twoBranchRet: twoBranchHalfRet: guardThenImplicitSelf:) mode: #unchecked>
	| r1 r2 r3 r4 r5 r6 r7 r8 |
	r1 := self setState: 5.
	r2 := self guardIfTrue: x.
	r3 := self guardIfFalse: x.
	r4 := self guardIfNil: x.
	r5 := self guardIfNotNil: x.
	r6 := self twoBranchRet: x.
	r7 := self twoBranchHalfRet: x.
	r8 := self guardThenImplicitSelf: x.
	^ { r1 == self. r2. r3. r4. r5. r6. r7. r8 == self }'
		in: cls.

	self deny: (self hasAnyClosureBytecode: cls >> #callAll:).
	obj := cls new.
	self assert: (obj callAll: -3) equals: #( true 0 -1 -2 -30 3 0 true ).
	self assert: (obj callAll: 4) equals: #( true 4 8 5 40 4 5 true ).
	self assert: (obj callAll: 99) equals: #( true 10 198 100 990 99 100 true ).

	"Also test nil input on ifNil:/ifNotNil:/guardThenImplicitSelf:"
	self
		compile: 'callNilGuards: x
	<llvmInlineSelf: #(guardIfNil: guardIfNotNil: guardThenImplicitSelf:) mode: #unchecked>
	^ { self guardIfNil: x. self guardIfNotNil: x. self guardThenImplicitSelf: x }'
		in: cls.
	self assert: (obj callNilGuards: nil) equals: #( #missing 0 nil ).
	self assert: (obj callNilGuards: 7) equals: { 8. 70. obj }
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testSourceIntervalPreservedAtCallSite [
	"All synthesized/cloned AST nodes produced by inlining must carry the call site's source interval, not bogus offsets from the helper's source"

	| cls origAst callSiteInterval transformedAst |
	cls := self newNamedSubclassOf: Object named: #LLVMInlSourceIntervalFixture.
	cls compile: 'longHelperNameWithPadding: a
	"A very long comment so helper AST offsets are much larger than caller source size: 01234567890123456789012345678901234567890123456789"
	| tempVal |
	tempVal := a + 1.
	^ tempVal * 2'.

	origAst := cls compiler
		           source: 'f: x
	<llvmInlineSelf: #(longHelperNameWithPadding:)>
	^ self longHelperNameWithPadding: x';
		           parse.
	callSiteInterval := origAst body statements first value sourceInterval.

	transformedAst := cls compiler
		                  addParsePlugin: LLVMInlineSelfPlugin;
		                  source: 'f: x
	<llvmInlineSelf: #(longHelperNameWithPadding:)>
	^ self longHelperNameWithPadding: x';
		                  parse.

	transformedAst body statements do: [ :stmt |
		stmt nodesDo: [ :node |
			| iv |
			iv := node sourceInterval.
			self assert: iv first >= 1.
			self assert: iv last <= origAst source size.
			(node isVariable and: [ node name beginsWith: '__inl' ]) ifTrue: [
				self assert: iv equals: callSiteInterval ] ] ]
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testTransitiveInliningDepth3AndCycleRejection [
	"Transitive inlining expands up to depth 3, stops cleanly at depth 4, and rejects direct & indirect cycles"

	| cls errClass cmDepth3 cmDepth4 |
	errClass := LLVMPragmaPlugin compileErrorClass.
	cls := self newNamedSubclassOf: Object named: #LLVMInlTransitiveFixture.

	cls compile: 'd4: x ^ x + 1000'.
	cls compile: 'd3: x
	<llvmInlineSelf: #(d4:) mode: #unchecked>
	^ (self d4: x) + 100'.
	cls compile: 'd2: x
	<llvmInlineSelf: #(d3:) mode: #unchecked>
	^ (self d3: x) + 10'.
	cls compile: 'd1: x
	<llvmInlineSelf: #(d2:) mode: #unchecked>
	^ (self d2: x) + 1'.

	"Depth 3: caller -> d2 (depth 1) -> d3 (depth 2) -> d4 (depth 3): all 3 inlined!"
	cmDepth3 := self
		            compile: 'runDepth3: x
	<llvmInlineSelf: #(d2:) mode: #unchecked>
	^ self d2: x'
		            in: cls.
	self assert: (cls new runDepth3: 5) equals: 1115.
	self deny: (self hasAnyClosureBytecode: cmDepth3).
	self deny: (cmDepth3 literals includes: #d2:).
	self deny: (cmDepth3 literals includes: #d3:).
	self deny: (cmDepth3 literals includes: #d4:).

	"Depth 4: caller -> d1 (1) -> d2 (2) -> d3 (3) -> d4 stays as normal send (not expanded past depth 3)!"
	cmDepth4 := self
		            compile: 'runDepth4: x
	<llvmInlineSelf: #(d1:) mode: #unchecked>
	^ self d1: x'
		            in: cls.
	self assert: (cls new runDepth4: 5) equals: 1116.
	self deny: (cmDepth4 literals includes: #d1:).
	self deny: (cmDepth4 literals includes: #d2:).
	self deny: (cmDepth4 literals includes: #d3:).
	self assert: (cmDepth4 literals includes: #d4:).

	"Direct cycle rejected"
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'selfCycle: x
	<llvmInlineSelf: #(selfCycle:)>
	^ self selfCycle: x'
				in: cls ]
		raise: errClass.

	"Indirect 2-step cycle rejected"
	cls compile: 'cycB: x ^ self cycA: x'.
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'cycA: x
	<llvmInlineSelf: #(cycB:)>
	^ self cycB: x'
				in: cls ]
		raise: errClass.

	"Indirect 3-step cycle rejected"
	cls compile: 'cyc3: x ^ self cyc1: x'.
	cls compile: 'cyc2: x
	<llvmInlineSelf: #(cyc3:)>
	^ self cyc3: x'.
	self
		should: [
			LLVMInlineSelfPlugin
				compile: 'cyc1: x
	<llvmInlineSelf: #(cyc2:)>
	^ self cyc2: x'
				in: cls ]
		raise: errClass
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testImplicitSelfReturnInBlocksAndTransitiveInlining [
	"Regression C1: an implicit-self helper as the last statement of an inlined or real block, or transitively inlined as the last statement of an outer helper, MUST return self rather than the value of its preceding statement"

	| cls obj |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMInlImplicitSelfBlockFixture
		       instVarNames: #( #log )
		       classVarNames: #(  ).
	cls compile: 'resetLog log := OrderedCollection new'.
	cls compile: 'log ^ log'.
	cls compile: 'touch: x log add: x'.
	cls compile: 'outer: x ^ self touch: x'.

	self
		compile: 'ifTrueChecked: flag
	<llvmInlineSelf: #(touch:) mode: #checked>
	^ flag ifTrue: [ self touch: 1 ] ifFalse: [ nil ]'
		in: cls.
	self
		compile: 'ifTrueUnchecked: flag
	<llvmInlineSelf: #(touch:) mode: #unchecked>
	^ flag ifTrue: [ self touch: 1 ] ifFalse: [ nil ]'
		in: cls.
	self
		compile: 'collectChecked: coll
	<llvmInlineSelf: #(touch:) mode: #checked>
	^ coll collect: [ :e | self touch: e ]'
		in: cls.
	self
		compile: 'collectUnchecked: coll
	<llvmInlineSelf: #(touch:) mode: #unchecked>
	^ coll collect: [ :e | self touch: e ]'
		in: cls.
	self
		compile: 'transitiveChecked: x
	<llvmInlineSelf: #(outer: touch:) mode: #checked>
	^ self outer: x'
		in: cls.
	self
		compile: 'transitiveUnchecked: x
	<llvmInlineSelf: #(outer: touch:) mode: #unchecked>
	^ self outer: x'
		in: cls.
	self
		compile: 'multiStmtBlock: x
	<llvmInlineSelf: #(touch:) mode: #unchecked>
	^ true ifTrue: [ self touch: x. self touch: x + 1 ]'
		in: cls.

	obj := cls new.
	"Verify helpers were actually inlined (not left as uninlined sends)"
	self deny: (self methodOrBlocks: cls >> #ifTrueUnchecked: includesLiteral: #touch:).
	self assert: (self methodOrBlocks: cls >> #ifTrueUnchecked: includesLiteral: #add:).
	self deny: (self hasAnyClosureBytecode: cls >> #ifTrueUnchecked:).
	self assert: (self methodOrBlocks: cls >> #ifTrueChecked: includesLiteral: #add:).
	self deny: (self methodOrBlocks: cls >> #collectUnchecked: includesLiteral: #touch:).
	self assert: (self methodOrBlocks: cls >> #collectUnchecked: includesLiteral: #add:).
	self assert: (self methodOrBlocks: cls >> #collectChecked: includesLiteral: #add:).
	self deny: (self methodOrBlocks: cls >> #transitiveUnchecked: includesLiteral: #outer:).
	self deny: (self methodOrBlocks: cls >> #transitiveUnchecked: includesLiteral: #touch:).
	self assert: (self methodOrBlocks: cls >> #transitiveUnchecked: includesLiteral: #add:).
	self deny: (self hasAnyClosureBytecode: cls >> #transitiveUnchecked:).
	self assert: (self methodOrBlocks: cls >> #transitiveChecked: includesLiteral: #add:).
	self deny: (self methodOrBlocks: cls >> #multiStmtBlock: includesLiteral: #touch:).
	self assert: (self methodOrBlocks: cls >> #multiStmtBlock: includesLiteral: #add:).
	self deny: (self hasAnyClosureBytecode: cls >> #multiStmtBlock:).

	obj resetLog.
	self assert: (obj ifTrueChecked: true) == obj.
	self assert: (obj ifTrueChecked: false) isNil.
	self assert: obj log asArray equals: #( 1 ).

	obj resetLog.
	self assert: (obj ifTrueUnchecked: true) == obj.
	self assert: (obj ifTrueUnchecked: false) isNil.
	self assert: obj log asArray equals: #( 1 ).

	obj resetLog.
	self assert: ((obj collectChecked: #( 10 20 30 )) allSatisfy: [ :e | e == obj ]).
	self assert: obj log asArray equals: #( 10 20 30 ).

	obj resetLog.
	self assert: ((obj collectUnchecked: #( 10 20 30 )) allSatisfy: [ :e | e == obj ]).
	self assert: obj log asArray equals: #( 10 20 30 ).

	obj resetLog.
	self assert: (obj transitiveChecked: 5) == obj.
	self assert: obj log asArray equals: #( 5 ).

	obj resetLog.
	self assert: (obj transitiveUnchecked: 5) == obj.
	self assert: obj log asArray equals: #( 5 ).

	obj resetLog.
	self assert: (obj multiStmtBlock: 7) == obj.
	self assert: obj log asArray equals: #( 7 8 )
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testPerClassConfigureCompilerTracksDependenciesAndClassLifecycle [
	"Regression M1 & M2: per-class LLVMCompiler configureCompiler: automatically subscribes to SystemAnnouncer, tracks edits, survives announcer resets, handles ClassModifiedClassDefinition reparenting, prunes on ClassRemoved, and never retains anonymous classes"

	| cls other anon |
	self deny: LLVMInlineSelfPlugin isInstalled.
	self deny: LLVMInlineSelfPlugin isSubscribed.

	cls := self newNamedSubclassOf: Object named: #LLVMInlPerClassFixture.
	cls class compile: 'compiler
	^ LLVMCompiler configureCompiler: super compiler'.

	cls compile: 'helper: x ^ x + 1'.
	cls compile: 'caller: x
	<llvmInlineSelf: #(helper:) mode: #unchecked>
	^ self helper: x'.

	self assert: LLVMInlineSelfPlugin isSubscribed.
	self assert: (cls new caller: 5) equals: 6.
	self deny: ((cls >> #caller:) literals includes: #helper:).
	self assert: ((LLVMInlineSelfPlugin dependentsOfSelector: #helper:) includes: cls -> #caller:).

	"Editing helper: automatically recompiles caller: even without global LLVMCompiler install"
	cls compile: 'helper: x ^ x + 50'.
	self assert: (cls new caller: 5) equals: 55.
	self deny: ((cls >> #caller:) literals includes: #helper:).

	"If SystemAnnouncer loses the subscription, isSubscribed reflects reality and next compile re-subscribes"
	SystemAnnouncer uniqueInstance unsubscribe: LLVMInlineSelfPlugin.
	self deny: LLVMInlineSelfPlugin isSubscribed.
	cls compile: 'caller: x
	<llvmInlineSelf: #(helper:) mode: #unchecked>
	^ self helper: x'.
	self assert: LLVMInlineSelfPlugin isSubscribed.

	"M2: Reparenting an existing class with a conflicting override under cls triggers ClassModifiedClassDefinition and gracefully falls back"
	other := self newNamedSubclassOf: Object named: #LLVMInlReparentSub.
	other compile: 'helper: x ^ x * 1000'.
	other := (cls << #LLVMInlReparentSub package: 'LLVM-Compiler-Tests-Temp') install.
	self assert: (cls new caller: 5) equals: 55.
	self assert: (other new caller: 5) equals: 5000.
	self assert: ((cls >> #caller:) literals includes: #helper:).

	"Removing the conflicting subclass and removing cls prunes cls from the dependency registry"
	other removeFromSystem.
	cls removeFromSystem.
	self deny: ((LLVMInlineSelfPlugin dependentsOfSelector: #helper:) anySatisfy: [ :assoc |
			 assoc key == cls ]).

	"Anonymous classes are never retained in the dependency registry"
	anon := self newAnonymousSubclassOf: Object.
	anon compile: 'anonHelper: x ^ x + 1'.
	self
		compile: 'anonCaller: x
	<llvmInlineSelf: #(anonHelper:) mode: #unchecked>
	^ self anonHelper: x'
		in: anon.
	self assert: (anon new anonCaller: 4) equals: 5.
	self assert: (LLVMInlineSelfPlugin dependentsOfSelector: #anonHelper:) isEmpty
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testRecursiveAndForkedBlocksDoNotShareHoistedTemps [
	"Regression C2: hoisted __inlK_* temps for call sites inside real (non-inlined) blocks MUST be declared inside the enclosing real block's own scope, never hoisted to method scope where recursive or concurrently forked activations would share a temp vector and clobber each other"

	| cls obj fibAst fibBlock |
	cls := self newNamedSubclassOf: Object named: #LLVMInlRealBlockScopeFixture.
	cls compile: 'add: a to: b
	| sum |
	sum := a + b.
	^ sum'.
	cls compile: 'yieldCompute: x
	| t |
	t := x * 10.
	Processor yield.
	^ t + x'.

	self
		compile: 'fibUnchecked: n
	<llvmInlineSelf: #(add:to:) mode: #unchecked>
	| fib |
	fib := [ :k |
		k <= 1
			ifTrue: [ k ]
			ifFalse: [ self add: (fib value: k - 1) to: (fib value: k - 2) ] ].
	^ fib value: n'
		in: cls.
	self
		compile: 'fibChecked: n
	<llvmInlineSelf: #(add:to:) mode: #checked>
	| fib |
	fib := [ :k |
		k <= 1
			ifTrue: [ k ]
			ifFalse: [ self add: (fib value: k - 1) to: (fib value: k - 2) ] ].
	^ fib value: n'
		in: cls.
	self
		compile: 'forkedUnchecked: count
	<llvmInlineSelf: #(yieldCompute:) mode: #unchecked>
	| results sem |
	results := Array new: count.
	sem := Semaphore new.
	1 to: count do: [ :i |
		| idx |
		idx := i.
		[
			results at: idx put: (self yieldCompute: idx).
			sem signal ] fork ].
	count timesRepeat: [ sem wait ].
	^ results'
		in: cls.
	self
		compile: 'forkedChecked: count
	<llvmInlineSelf: #(yieldCompute:) mode: #checked>
	| results sem |
	results := Array new: count.
	sem := Semaphore new.
	1 to: count do: [ :i |
		| idx |
		idx := i.
		[
			results at: idx put: (self yieldCompute: idx).
			sem signal ] fork ].
	count timesRepeat: [ sem wait ].
	^ results'
		in: cls.

	"Verify helpers were actually inlined and hoisted __inl* temps live in the enclosing real block (NOT method scope)"
	self deny: (self methodOrBlocks: cls >> #fibUnchecked: includesLiteral: #add:to:).
	self deny: (self methodOrBlocks: cls >> #forkedUnchecked: includesLiteral: #yieldCompute:).
	self assert: (self methodOrBlocks: cls >> #forkedUnchecked: includesLiteral: #yield).
	fibAst := cls compiler
		          addParsePlugin: LLVMInlineSelfPlugin;
		          source: (cls >> #fibUnchecked:) sourceCode;
		          parse.
	self assert: fibAst body temporaryNames asArray equals: #( #fib ).
	fibBlock := fibAst body statements first value.
	self assert: fibBlock isBlock.
	self assert: (fibBlock body temporaryNames anySatisfy: [ :name | name beginsWith: '__inl' ]).

	obj := cls new.
	self assert: (obj fibUnchecked: 10) equals: 55.
	self assert: (obj fibChecked: 10) equals: 55.
	self assert: (obj forkedUnchecked: 8) equals: #( 11 22 33 44 55 66 77 88 ).
	self assert: (obj forkedChecked: 8) equals: #( 11 22 33 44 55 66 77 88 )
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testRecompileInlineSelfMethodsMaterializesInliningAndRespectsDependencyOrder [
	"LLVMCompiler recompileInlineSelfMethodsInClass:/InPackage:/all materialize inlining for methods compiled before LLVMCompiler install (or before their helpers existed in a vanilla load) in dependency-safe order, updating bytecodes and preserving exact runtime results"

	| cls tr recompiled beforeCaller afterCaller beforeClass afterClass pkgRecompiled sysRecompiled |
	self deny: LLVMCompiler isInstalled.
	cls := self newNamedSubclassOf: Object named: #LLVMInlPostLoadFixture.
	tr := self newNamedTrait: #LLVMInlPostLoadTrait.

	"Simulate vanilla alphabetical Tonel load BEFORE LLVMCompiler install: callers compiled BEFORE their helpers!"
	cls compile: 'calculateScore: x
	<llvmInlineSelf: #(midTransform:) mode: #unchecked>
	^ (self midTransform: x) + 100'.
	cls compile: 'midTransform: x
	<llvmInlineSelf: #(zLeafHelper:) mode: #unchecked>
	^ (self zLeafHelper: x) * 3'.
	cls compile: 'zLeafHelper: x
	^ x + 2'.
	cls class compile: 'classCaller: x
	<llvmInlineSelf: #(zClassHelper:) mode: #unchecked>
	^ (self zClassHelper: x) * 10'.
	cls class compile: 'zClassHelper: x
	^ x + 5'.

	beforeCaller := cls >> #calculateScore:.
	beforeClass := cls class >> #classCaller:.
	"Before recompiling: plain dynamic sends (not yet inlined)"
	self assert: (beforeCaller literals includes: #midTransform:).
	self assert: (beforeClass literals includes: #zClassHelper:).
	self assert: (cls new calculateScore: 4) equals: 118.
	self assert: (cls classCaller: 4) equals: 90.

	"1. Per-class post-load recompile works WITHOUT global LLVMCompiler install and orders helpers before callers"
	recompiled := LLVMCompiler recompileInlineSelfMethodsInClass: cls.
	self assert: recompiled size equals: 3.
	self
		assert: (recompiled indexOf: (cls >> #midTransform:))
			< (recompiled indexOf: (cls >> #calculateScore:)).
	afterCaller := cls >> #calculateScore:.
	afterClass := cls class >> #classCaller:.
	self deny: afterCaller == beforeCaller.
	self deny: afterClass == beforeClass.
	self deny: (afterCaller literals includes: #midTransform:).
	self deny: (afterCaller literals includes: #zLeafHelper:).
	self deny: (self hasAnyClosureBytecode: afterCaller).
	self deny: (afterClass literals includes: #zClassHelper:).
	self deny: (self hasAnyClosureBytecode: afterClass).
	self assert: (cls new calculateScore: 4) equals: 118.
	self assert: (cls classCaller: 4) equals: 90.
	self assert: afterCaller hasSourceCode.

	"2. Per-package post-load recompile (String and Symbol names) and error on unknown package"
	cls compile: 'calculateScore: x
	<llvmInlineSelf: #(midTransform:) mode: #unchecked>
	^ (self midTransform: x) + 100'.
	self assert: ((cls >> #calculateScore:) literals includes: #midTransform:).
	pkgRecompiled := LLVMCompiler recompileInlineSelfMethodsInPackage: 'LLVM-Compiler-Tests-Temp'.
	self assert: (pkgRecompiled includes: (cls >> #calculateScore:)).
	self deny: ((cls >> #calculateScore:) literals includes: #midTransform:).
	self deny: ((cls >> #calculateScore:) literals includes: #zLeafHelper:).
	self assert: (cls new calculateScore: 4) equals: 118.

	pkgRecompiled := LLVMCompiler recompileInlineSelfMethodsInPackage: #'LLVM-Compiler-Tests-Temp'.
	self assert: (pkgRecompiled includes: (cls >> #calculateScore:)).
	self
		should: [ LLVMCompiler recompileInlineSelfMethodsInPackage: 'NoSuchLLVMPackage_999999' ]
		raise: Error.

	"3. System-wide recompileInlineSelfMethods works and nil/trait are safe no-ops"
	cls compile: 'calculateScore: x
	<llvmInlineSelf: #(midTransform:) mode: #unchecked>
	^ (self midTransform: x) + 100'.
	self assert: ((cls >> #calculateScore:) literals includes: #midTransform:).
	sysRecompiled := LLVMCompiler recompileInlineSelfMethods.
	self assert: (sysRecompiled includes: (cls >> #calculateScore:)).
	self deny: ((cls >> #calculateScore:) literals includes: #midTransform:).
	self assert: (cls new calculateScore: 4) equals: 118.
	self assert: (LLVMCompiler recompileInlineSelfMethodsInClass: nil) isEmpty.
	self assert: (LLVMCompiler recompileInlineSelfMethodsInClass: tr) isEmpty
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testLiveCalleeEditRecompilesUncheckedCallersWithoutStaleCopies [
	"Live callee edits (MethodModified) automatically recompile #unchecked callers — both after global LLVMCompiler install and after per-class LLVMCompiler recompileInlineSelfMethodsInClass: — eliminating stale inlined copies"

	| cls |
	self deny: LLVMCompiler isInstalled.
	cls := self newNamedSubclassOf: Object named: #LLVMInlLiveEditUncheckedFixture.
	cls compile: 'lowercaseCodePoint: cp
	(cp >= 65 and: [ cp <= 90 ]) ifTrue: [ ^ cp + 32 ].
	^ cp'.
	cls compile: 'scoreCodePoint: cp
	<llvmInlineSelf: #(lowercaseCodePoint:) mode: #unchecked>
	^ (self lowercaseCodePoint: cp) + 1'.

	"Materialize inlining via per-class helper (without global LLVMCompiler install)"
	LLVMCompiler recompileInlineSelfMethodsInClass: cls.
	self assert: LLVMInlineSelfPlugin isSubscribed.
	self deny: ((cls >> #scoreCodePoint:) literals includes: #lowercaseCodePoint:).
	self assert: (cls new scoreCodePoint: 65) equals: 98.

	"Live edit of callee via MethodModified MUST automatically recompile #unchecked caller with zero stale copy"
	cls compile: 'lowercaseCodePoint: cp
	(cp >= 65 and: [ cp <= 90 ]) ifTrue: [ ^ cp + 100 ].
	^ cp'.
	self deny: ((cls >> #scoreCodePoint:) literals includes: #lowercaseCodePoint:).
	self assert: (cls new scoreCodePoint: 65) equals: 166.

	"Also verify under global LLVMCompiler install"
	LLVMCompiler install.
	cls compile: 'lowercaseCodePoint: cp
	^ cp * 2'.
	self deny: ((cls >> #scoreCodePoint:) literals includes: #lowercaseCodePoint:).
	self assert: (cls new scoreCodePoint: 65) equals: 131
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testAlphabeticalLoadWithPermitFaultyRegistersPendingDependencyAndAutoRecompiles [
	"Simulates Monticello/Tonel alphabetical package loading (delayAnnouncementsAfter: + permitFaulty: true): when calculateScore: is compiled before lowercaseCodePoint: exists, a pending dependency is registered so MethodAdded automatically materializes inlining once lowercaseCodePoint: loads, while strict compilation still signals compileErrorClass"

	| cls errClass |
	errClass := LLVMPragmaPlugin compileErrorClass.
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMInlAlphaLoadFixture.

	"Strict compilation (permitFaulty: false) with missing helper MUST still signal compileErrorClass"
	self
		should: [
			cls compile: 'strictMissing: cp
	<llvmInlineSelf: #(doesNotExistYet:) mode: #unchecked>
	^ self doesNotExistYet: cp' ]
		raise: errClass.

	"Simulate Monticello/Tonel alphabetical load: caller before helper inside delayAnnouncementsAfter: with permitFaulty: true"
	SystemAnnouncer uniqueInstance delayAnnouncementsAfter: [
		| callerCompiler callerMethod |
		callerCompiler := cls compiler
			                  permitFaulty: true;
			                  source: 'calculateScore: cp
	<llvmInlineSelf: #(lowercaseCodePoint:) mode: #unchecked>
	^ (self lowercaseCodePoint: cp) + 1'.
		(callerCompiler respondsTo: #install)
			ifTrue: [ callerCompiler install ]
			ifFalse: [
				callerMethod := callerCompiler compile.
				cls addSelectorSilently: #calculateScore: withMethod: callerMethod ].

		"While lowercaseCodePoint: does not exist yet, calculateScore: is still uninlined"
		self assert: ((cls >> #calculateScore:) literals includes: #lowercaseCodePoint:).

		cls compile: 'lowercaseCodePoint: cp
	(cp >= 65 and: [ cp <= 90 ]) ifTrue: [ ^ cp + 32 ].
	^ cp' ].

	"Once delayed MethodAdded announcements fire, calculateScore: was automatically recompiled with inlining!"
	self deny: ((cls >> #calculateScore:) literals includes: #lowercaseCodePoint:).
	self deny: (self hasAnyClosureBytecode: cls >> #calculateScore:).
	self assert: (cls new calculateScore: 65) equals: 98.
	self assert: (cls new calculateScore: 97) equals: 98
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testFailedStrictCompileDoesNotClobberExistingDependencies [
	"When a class already has a working installed caller depending on #helperA:, a failed strict compile (permitFaulty: false) referencing #missingHelper: must raise compileErrorClass WITHOUT clobbering the existing #helperA: dependency registration"

	| cls errClass |
	errClass := LLVMPragmaPlugin compileErrorClass.
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMInlNoClobberFixture.

	cls compile: 'helperA: x ^ x + 1'.
	cls compile: 'caller: x
	<llvmInlineSelf: #(helperA:) mode: #unchecked>
	^ self helperA: x'.

	self assert: (cls new caller: 5) equals: 6.
	self deny: ((cls >> #caller:) literals includes: #helperA:).
	self assert: ((LLVMInlineSelfPlugin dependentsOfSelector: #helperA:) includes: cls -> #caller:).

	"Attempt failed strict compile via explicit permitFaulty: false"
	self
		should: [
			cls compiler
				permitFaulty: false;
				source: 'caller: x
	<llvmInlineSelf: #(missingHelper:) mode: #unchecked>
	^ self missingHelper: x';
				compile ]
		raise: errClass.

	"Attempt failed strict compile via Behavior>>#compile:"
	self
		should: [
			cls compile: 'caller: x
	<llvmInlineSelf: #(missingHelper:) mode: #unchecked>
	^ self missingHelper: x' ]
		raise: errClass.

	"Existing dependency on #helperA: MUST remain intact and #missingHelper: must not have replaced it"
	self assert: ((LLVMInlineSelfPlugin dependentsOfSelector: #helperA:) includes: cls -> #caller:).
	self deny: ((LLVMInlineSelfPlugin dependentsOfSelector: #missingHelper:) includes: cls -> #caller:).

	"Modifying #helperA: MUST still trigger automatic recompilation of #caller:"
	cls compile: 'helperA: x ^ x + 100'.
	self deny: ((cls >> #caller:) literals includes: #helperA:).
	self assert: (cls new caller: 5) equals: 105
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testMultiHelperAlphabeticalLoadSkipsSpuriousFallbackUntilLastHelperArrives [
	"When a caller with <llvmInlineSelf: #(helperA: helperB:)> is loaded with permitFaulty: true before either helper exists, installing #helperA: alone must NOT trigger strict recompile, bypass, or a spurious Transcript fallback warning; once #helperB: arrives, #caller: automatically recompiles with BOTH helpers inlined and zero warnings. Removing a helper afterwards still invalidates and falls back cleanly."

	| cls initialMethod log |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMInlMultiHelperAlphaFixture.

	log := self captureTranscriptDuring: [
		| callerCompiler callerMethod |
		callerCompiler := cls compiler
			                  permitFaulty: true;
			                  source: 'caller: x
	<llvmInlineSelf: #(helperA: helperB:) mode: #unchecked>
	^ self helperB: (self helperA: x)'.
		(callerCompiler respondsTo: #install)
			ifTrue: [ callerCompiler install ]
			ifFalse: [
				callerMethod := callerCompiler compile.
				cls addSelectorSilently: #caller: withMethod: callerMethod ].

		initialMethod := cls >> #caller:.
		self assert: (initialMethod literals includes: #helperA:).
		self assert: (initialMethod literals includes: #helperB:).
		self assert: ((LLVMInlineSelfPlugin dependentsOfSelector: #helperA:) includes: cls -> #caller:).
		self assert: ((LLVMInlineSelfPlugin dependentsOfSelector: #helperB:) includes: cls -> #caller:).

		"Install first helper (#helperA:): #helperB: is still missing, so no fallback warning and no premature bypass/recompile"
		cls compile: 'helperA: x ^ x + 1'.
		self assert: (cls >> #caller:) == initialMethod.
		self deny: (LLVMInlineSelfPlugin isBypassedCaller: #caller: in: cls).
		self assert: ((LLVMInlineSelfPlugin dependentsOfSelector: #helperA:) includes: cls -> #caller:).
		self assert: ((LLVMInlineSelfPlugin dependentsOfSelector: #helperB:) includes: cls -> #caller:).

		"Install last missing helper (#helperB:): now all helpers exist, so #caller: recompiles with BOTH helpers inlined!"
		cls compile: 'helperB: x ^ x * 10' ].

	self deny: (log includesSubstring: '[LLVMInlineSelfPlugin] Recompiling').
	self deny: (cls >> #caller:) == initialMethod.
	self deny: ((cls >> #caller:) literals includes: #helperA:).
	self deny: ((cls >> #caller:) literals includes: #helperB:).
	self deny: (self hasAnyClosureBytecode: cls >> #caller:).
	self assert: (cls new caller: 5) equals: 60.

	"Removing a helper afterwards (isRemoval = true) MUST still invalidate stale inlined code and fall back cleanly"
	log := self captureTranscriptDuring: [ cls removeSelector: #helperA: ].
	self assert: (log includesSubstring: '[LLVMInlineSelfPlugin] Recompiling').
	self assert: ((cls >> #caller:) literals includes: #helperA:)
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testConditionalBlockTempsOfHelperResetOncePerCall [
	"A temporary of an inlined conditional block of the helper starts as nil in each call, but keeps its value while a loop of the same call enters the block again"

	| plain |
	plain := self newAnonymousSubclassOf: Object.
	#( #checked #unchecked ) do: [ :mode |
		| opt |
		opt := self newAnonymousSubclassOf: Object.
		{
			'classify: x
	x > 0 ifTrue: [ | r | x odd ifTrue: [ r := x ]. ^ r ].
	^ #neg'.
			'loop: x log: l
	1 to: 3 do: [ :i | i > 0 ifTrue: [ | t | l add: t. t := i * x ] ]'.
			'outer: x log: l
	<llvmInlineSelf: #(loop:log:)>
	x odd ifTrue: [ | t | l add: t. t := x. self loop: x log: l ]'.
			'callLoop: n
	<llvmInlineSelf: #(classify: loop:log: outer:log:) mode: #' , mode , '>
	| l |
	l := OrderedCollection new.
	1 to: n do: [ :i |
		l add: (self classify: i).
		self loop: i log: l.
		self outer: i log: l ].
	^ l asArray' } do: [ :source |
			plain compile: source.
			self compile: source in: opt ].
		self
			assert: (plain new callLoop: 2)
			equals: #( 1 nil 1 2 nil nil 1 2 nil nil 2 4 ).
		self assert: (opt new callLoop: 2) equals: (plain new callLoop: 2).
		self deny: (self hasAnyClosureBytecode: opt >> #callLoop:) ]
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testTraitHelperChangesRecompileCallers [
	"The system announces a change of a trait method for the trait only, and before the users of the trait have the new method. The caller is in a subclass of a class that gets the helper through two traits."

	| inner outer other base cls check |
	LLVMInlineSelfPlugin install.
	inner := self newNamedTrait: #TLLVMInlInnerTemp.
	inner compile: 'helper: x ^ x + 1'.
	other := self newNamedTrait: #TLLVMInlOtherTemp.
	other compile: 'helper: x ^ x + 20'.
	outer := self newNamedTrait: #TLLVMInlOuterTemp.
	outer := (Trait << #TLLVMInlOuterTemp traits: inner; package: 'LLVM-Compiler-Tests-Temp') install.
	base := self newNamedSubclassOf: Object named: #LLVMInlTraitUserTemp.
	base := (Object << #LLVMInlTraitUserTemp
		         traits: outer @ { (#aliased: -> #helper:) };
		         package: 'LLVM-Compiler-Tests-Temp') install.
	cls := self newNamedSubclassOf: base named: #LLVMInlTraitCallerTemp.
	cls compile: 'caller: x
	<llvmInlineSelf: #(helper:)>
	^ self helper: x'.
	cls compile: 'aliasCaller: x
	<llvmInlineSelf: #(aliased:) mode: #unchecked>
	^ self aliased: x'.
	inner classSide compile: 'classHelper ^ 1'.
	base class compile: 'classCaller
	<llvmInlineSelf: #(classHelper)>
	^ self classHelper'.

	check := [ :expected |
	         self assert: (cls new helper: 1) equals: expected.
	         self assert: (cls new caller: 1) equals: expected.
	         self assert: (cls new aliased: 1) equals: expected.
	         self assert: (cls new aliasCaller: 1) equals: expected.
	         self deny: ((cls >> #aliasCaller:) literals includes: #aliased:) ].
	check value: 2.
	inner compile: 'helper: x ^ x + 100'.
	check value: 101.
	outer compile: 'helper: x ^ x + 5000'.
	check value: 5001.
	outer removeSelector: #helper:.
	check value: 101.

	"Another composition of a trait"
	outer := (Trait << #TLLVMInlOuterTemp traits: other; package: 'LLVM-Compiler-Tests-Temp') install.
	check value: 21.
	outer := (Trait << #TLLVMInlOuterTemp traits: inner; package: 'LLVM-Compiler-Tests-Temp') install.
	check value: 101.

	self assert: base classCaller equals: 1.
	inner classSide compile: 'classHelper ^ 2'.
	self assert: base classCaller equals: 2.

	"Removed: the plain send finds no method, as without inlining"
	self captureTranscriptDuring: [ inner removeSelector: #helper: ].
	self should: [ cls new helper: 1 ] raise: MessageNotUnderstood.
	self should: [ cls new caller: 1 ] raise: MessageNotUnderstood.
	self should: [ cls new aliasCaller: 1 ] raise: MessageNotUnderstood.
	inner compile: 'helper: x ^ x + 7'.
	check value: 8
]

{ #category : 'tests' }
LLVMInlineSelfPluginTest >> testRefusalGeneratorAndCallCCHelpers [
	"The body of such a helper means nothing without the plugin of its own pragma"

	| cls source |
	cls := self newAnonymousSubclassOf: Object.
	{ 'numbers: n
	<llvmGenerator>
	1 to: n do: [ :i | self yield: i ]'.
	'sign: n
	<llvmCallCC>
	^ [ :k | n > 0 ifTrue: [ k value: #positive ]. #other ] callcc' } do: [ :each |
		| cm |
		cm := LLVMCompiler compile: each in: cls.
		cls addSelectorSilently: cm selector withMethod: cm ].

	source := [ :pragmas :selector |
	          'caller: n
	' , pragmas , '
	^ self ' , selector , ' n' ].
	{ '<llvmInlineSelf: #(numbers:)>' -> 'numbers:'.
	'<llvmInlineSelf: #(numbers:)> <llvmGenerator>' -> 'numbers:'.
	'<llvmInlineSelf: #(sign:) mode: #unchecked>' -> 'sign:' } do: [ :each |
		self
			should: [ LLVMCompiler compile: (source value: each key value: each value) in: cls ]
			raise: LLVMPragmaPlugin compileErrorClass ].

	"With the pragma in the caller too, call/cc is lowered after inlining"
	#( '<llvmInlineSelf: #(sign:)> <llvmCallCC>'
	   '<llvmCallCC> <llvmInlineSelf: #(sign:) mode: #unchecked>' ) do: [ :pragmas |
		| cm |
		cm := LLVMCompiler compile: (source value: pragmas value: 'sign:') in: cls.
		cls addSelectorSilently: cm selector withMethod: cm.
		self deny: (cm messages includes: #callcc).
		self assert: (cls new caller: 1) equals: #positive.
		self assert: (cls new caller: 0) equals: #other ]
]

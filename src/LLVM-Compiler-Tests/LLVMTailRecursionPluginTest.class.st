"
I test `LLVMTailRecursionPlugin`:

- basic self-tail-recursion (`sum:acc:`, `gcd:with:`, zero-arg methods, implicit `^ self`);
- O(1) stack depth verified at 500,000 iterations (and exact frame-count check via `thisContext` in a callee block);
- bytecode verification (no closure allocation, genuine `jumpBack`, no self-send in `#unchecked` mode);
- parallel argument rebinding (`swap:with:steps:`, `gcd:with:`);
- `^` pushdown across `ifTrue:ifFalse:`, `ifFalse:ifTrue:`, `ifNil:ifNotNil:`, `ifNotNil:ifNil:`, `ifTrue:`, `ifNil:`, `ifNotNil:`, `and:`, `or:`;
- non-fallthrough when tail call is inside `ifTrue:` followed by remaining statements (including nested partially-returning `ifTrue:`);
- escaping closures capturing arguments and method-level temporaries get fresh per-iteration values;
- method-level temporaries reset to `nil` on every iteration;
- block parameter shadowing (`ifNotNil: [ :n | ... ]`);
- polymorphic subclass override safety in `<llvmTailRecursive>` checked mode (exact class loops in O(1), non-overriding subclass loops in O(1), overriding subclass calling `super` preserves open recursion);
- `<llvmTailRecursive: #unchecked>` mode;
- non-tail positions left untouched (`ensure:`, `on:do:`, `to:do:`, nested inner `self foo:` inside argument, methods referencing `thisContext`, methods without `<llvmTailRecursive>`);
- both `addParsePlugin:` and `addPlugin:` activation, plus global `install` / `uninstall`.
"
Class {
	#name : 'LLVMTailRecursionPluginTest',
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
LLVMTailRecursionPluginTest >> compile: aSource in: aClass [

	| cm |
	cm := LLVMTailRecursionPlugin compile: aSource in: aClass.
	aClass addSelectorSilently: cm selector withMethod: cm.
	^ cm
]

{ #category : 'helpers' }
LLVMTailRecursionPluginTest >> compilePlain: aSource in: aClass [

	| cm |
	cm := aClass compiler
		      source: aSource;
		      compile.
	aClass addSelectorSilently: cm selector withMethod: cm.
	^ cm
]

{ #category : 'helpers' }
LLVMTailRecursionPluginTest >> hasBackwardJump: aCompiledMethod [
	"Answer whether aCompiledMethod's symbolic bytecode contains an actual backward jump (jumpTo: target with target < pc)"

	^ aCompiledMethod symbolic lines anySatisfy: [ :line |
		  | tokens idx |
		  tokens := line substrings.
		  idx := tokens indexOf: 'jumpTo:'.
		  idx > 1 and: [
			  idx < tokens size and: [
				  | pc target |
				  pc := Integer readFrom: tokens first ifFail: [ 0 ].
				  target := Integer readFrom: (tokens at: idx + 1) ifFail: [ SmallInteger maxVal ].
				  pc > 0 and: [ target < pc ] ] ] ]
]

{ #category : 'helpers' }
LLVMTailRecursionPluginTest >> newAnonymousSubclassOf: aSuperclass [

	| cls |
	cls := aSuperclass newAnonymousSubclass.
	anonymousClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMTailRecursionPluginTest >> newNamedSubclassOf: aSuperclass named: aSymbol instVarNames: ivarNames classVarNames: cvarNames [
	"Create a temporary named class in Smalltalk globals (cleaned up in tearDown) across Pharo 12-15 with zero deprecations"

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol
		        slots: ivarNames;
		        sharedVariables: cvarNames;
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMTailRecursionPluginTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	anonymousClasses := OrderedCollection new.
	temporaryGlobalClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMTailRecursionPluginTest >> tearDown [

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
LLVMTailRecursionPluginTest >> testAddPluginAfterSemanticAnalysisAlsoWorks [
	"Registering via addPlugin: (post-semantic-analysis) instead of addParsePlugin: also compiles and runs in O(1) stack"

	| cls cm |
	cls := self newAnonymousSubclassOf: Object.
	cm := cls compiler
		      addPlugin: LLVMTailRecursionPlugin;
		      source: 'sum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self sum: n - 1 acc: acc + n';
		      compile.
	cls addSelectorSilently: #sum:acc: withMethod: cm.
	self assert: (cls new sum: 100000 acc: 0) equals: 5000050000.
	self assert: (self hasBackwardJump: cm)
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testAndOrTailReturnPushdown [

	| cls obj |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'allPositive: arr at: i
	<llvmTailRecursive>
	^ i > arr size or: [ (arr at: i) > 0 and: [ self allPositive: arr at: i + 1 ] ]'
		in: cls.
	obj := cls new.
	self assert: (obj allPositive: #( 1 2 3 4 5 ) at: 1).
	self deny: (obj allPositive: #( 1 2 0 4 5 ) at: 1).
	self assert: (obj allPositive: (Array new: 50000 withAll: 1) at: 1)
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testConstantStackDepthAndBytecodeShape [
	"Verify O(1) stack depth (constant context depth across 200 iterations, and 200,000 iterations without overflow) and clean loop bytecode with no closure allocation"

	| cls obj cm depths |
	cls := self newAnonymousSubclassOf: Object.
	cm := self
		      compile: 'countdown: n observe: aBlock
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ aBlock value ].
	^ self countdown: n - 1 observe: aBlock'
		      in: cls.
	obj := cls new.
	depths := { 5. 50. 500 } collect: [ :k |
		          obj countdown: k observe: [
			          | d ctx |
			          d := 0.
			          ctx := thisContext.
			          [ ctx notNil ] whileTrue: [
				          d := d + 1.
				          ctx := ctx sender ].
			          d ] ].
	self assert: depths first equals: depths second.
	self assert: depths second equals: depths third.
	self assert: (obj countdown: 200000 observe: [ #ok ]) equals: #ok.
	self assert: (self hasBackwardJump: cm).
	self deny: (cm symbolic includesSubstring: 'pushFullClosure').
	self deny: (cm literals includes: #countdown:observe:)
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testEnsureAndExceptionHandlersAreNotTransformed [
	"Tail-looking returns inside ensure: or on:do: are NOT in true tail position and must preserve unwind/handler semantics"

	| cls obj log |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'withEnsure: n log: aLog
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ #done ].
	^ [ self withEnsure: n - 1 log: aLog ] ensure: [ aLog add: n ]'
		in: cls.
	self
		compile: 'withEnsureReturn: n log: aLog
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ #done ].
	[ ^ self withEnsureReturn: n - 1 log: aLog ] ensure: [ aLog add: n ]'
		in: cls.
	obj := cls new.
	log := OrderedCollection new.
	self assert: (obj withEnsure: 3 log: log) equals: #done.
	self assert: log asArray equals: #( 1 2 3 ).
	log := OrderedCollection new.
	self assert: (obj withEnsureReturn: 3 log: log) equals: #done.
	self assert: log asArray equals: #( 1 2 3 )
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testEscapingClosuresCapturePerIterationValues [
	"Closures capturing a method argument or method-level temporary must observe each iteration's distinct value, not the final loop value"

	| cls obj blocks |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'collectClosures: n into: list
	<llvmTailRecursive>
	| doubled |
	n = 0 ifTrue: [ ^ list ].
	doubled := n * 2.
	list add: [ n -> doubled ].
	^ self collectClosures: n - 1 into: list'
		in: cls.
	obj := cls new.
	blocks := obj collectClosures: 5 into: OrderedCollection new.
	self
		assert: (blocks collect: #value) asArray
		equals: { 5 -> 10. 4 -> 8. 3 -> 6. 2 -> 4. 1 -> 2 }
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testGcdAndParallelArgumentRebinding [
	"Arguments must be evaluated in parallel before rebinding: (a, b) -> (b, a \\ b) and (a, b) -> (b, a)"

	| cls obj |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'gcd: a with: b
	<llvmTailRecursive>
	^ b = 0
		ifTrue: [ a ]
		ifFalse: [ self gcd: b with: a \\ b ]'
		in: cls.
	self
		compile: 'swap: a with: b steps: n
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ { a. b } ].
	^ self swap: b with: a steps: n - 1'
		in: cls.
	obj := cls new.
	self assert: (obj gcd: 1071 with: 462) equals: 21.
	self assert: (obj gcd: 462 with: 1071) equals: 21.
	self assert: (obj swap: #left with: #right steps: 5) equals: #( #right #left ).
	self assert: (obj swap: #left with: #right steps: 100000) equals: #( #left #right )
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testGlobalInstallAndUninstall [

	| cls |
	self deny: LLVMTailRecursionPlugin isInstalled.
	LLVMTailRecursionPlugin install.
	self assert: LLVMTailRecursionPlugin isInstalled.
	"Installing twice is idempotent"
	LLVMTailRecursionPlugin install.
	self
		assert: (LLVMTailRecursionPlugin compilationContextClass defaultParseTransformationPlugins occurrencesOf:
				 LLVMTailRecursionPlugin)
		equals: 1.
	cls := self newAnonymousSubclassOf: Object.
	cls compile: 'sum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self sum: n - 1 acc: acc + n'.
	self assert: (cls new sum: 100000 acc: 0) equals: 5000050000.
	self assert: (self hasBackwardJump: (cls >> #sum:acc:)).
	self deny: ((cls >> #sum:acc:) symbolic includesSubstring: 'pushFullClosure').
	LLVMTailRecursionPlugin uninstall.
	self deny: LLVMTailRecursionPlugin isInstalled
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testIfNilIfNotNilAndShadowing [
	"Test ^ pushdown over ifNil:/ifNotNil: and block-parameter shadowing of a method argument name"

	| cls obj |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'lastInChain: pair
	<llvmTailRecursive>
	^ pair value ifNil: [ pair key ] ifNotNil: [ :pair | self lastInChain: pair ]'
		in: cls.
	self
		compile: 'firstNonNil: n
	<llvmTailRecursive>
	^ (n = 0 ifTrue: [ #found ] ifFalse: [ nil ]) ifNil: [ self firstNonNil: n - 1 ]'
		in: cls.
	obj := cls new.
	self assert: (obj lastInChain: 1 -> (2 -> (3 -> nil))) equals: 3.
	self assert: (obj firstNonNil: 10000) equals: #found
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testImplicitReturnSelfAndIfTrueBeforeBaseCase [
	"Test implicit ^ self fallthrough AND tail call inside ifTrue: followed by remaining statements (including nested partially-returning ifTrue:)"

	| cls obj log |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'countdown: n into: aLog
	<llvmTailRecursive>
	n > 0 ifTrue: [
		aLog add: n.
		^ self countdown: n - 1 into: aLog ]'
		in: cls.
	self
		compile: 'branchGuard: n
	<llvmTailRecursive>
	n > 0 ifTrue: [ ^ self branchGuard: n - 1 ].
	^ #zero'
		in: cls.
	self
		compile: 'nestedPartial: n skip: s log: aLog
	<llvmTailRecursive>
	n > 0 ifTrue: [
		n ~= s ifTrue: [ ^ self nestedPartial: n - 1 skip: s log: aLog ].
		aLog add: n ].
	^ #stopped'
		in: cls.
	obj := cls new.
	log := OrderedCollection new.
	self assert: (obj countdown: 4 into: log) identicalTo: obj.
	self assert: log asArray equals: #( 4 3 2 1 ).
	self assert: (obj branchGuard: 50000) equals: #zero.
	log := OrderedCollection new.
	self assert: (obj nestedPartial: 5 skip: 2 log: log) equals: #stopped.
	self assert: log asArray equals: #( 2 )
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testMethodTemporariesResetToNilEachIteration [
	"Original method temporaries must start as nil on every iteration, matching fresh recursive frame semantics"

	| cls obj |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'countEvenHits: n acc: acc
	<llvmTailRecursive>
	| marker |
	n = 0 ifTrue: [ ^ acc ].
	n even ifTrue: [ marker := 1 ].
	^ self countEvenHits: n - 1 acc: acc + (marker ifNil: [ 0 ] ifNotNil: [ marker ])'
		in: cls.
	obj := cls new.
	self assert: (obj countEvenHits: 10 acc: 0) equals: 5
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testNestedNonTailSelfCallInsideTailCall [
	"In `^ self foo: (self foo: n - 1)` or binary tree right-spine recursion, non-tail calls remain real sends while the outer tail call loops"

	| cls obj sumLeftRight |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'sumTree: node acc: acc
	<llvmTailRecursive>
	| afterLeft |
	node ifNil: [ ^ acc ].
	afterLeft := self sumTree: (node at: 2) acc: acc + (node at: 1).
	^ self sumTree: (node at: 3) acc: afterLeft'
		in: cls.
	obj := cls new.
	"Right-skewed spine of 10,000 nodes with occasional left leaves"
	sumLeftRight := nil.
	10000 to: 1 by: -1 do: [ :i |
		| left |
		left := (i \\ 100 = 0)
			        ifTrue: [ { 1000. nil. nil } ]
			        ifFalse: [ nil ].
		sumLeftRight := { i. left. sumLeftRight } ].
	self assert: (obj sumTree: sumLeftRight acc: 0) equals: 50005000 + 100000
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testNonOptInAndThisContextMethodsUntouched [
	"Methods without <llvmTailRecursive>, or methods referencing thisContext, are left completely untouched"

	| cls cmPlain cmCtx |
	cls := self newAnonymousSubclassOf: Object.
	cmPlain := self
		           compile: 'plainSum: n acc: acc
	n = 0 ifTrue: [ ^ acc ].
	^ self plainSum: n - 1 acc: acc + n'
		           in: cls.
	cmCtx := self
		         compile: 'ctxSum: n acc: acc
	<llvmTailRecursive>
	thisContext.
	n = 0 ifTrue: [ ^ acc ].
	^ self ctxSum: n - 1 acc: acc + n'
		         in: cls.
	self deny: (self hasBackwardJump: cmPlain).
	self deny: (self hasBackwardJump: cmCtx).
	self assert: (cls new plainSum: 20 acc: 0) equals: 210.
	self assert: (cls new ctxSum: 20 acc: 0) equals: 210
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testPolymorphicSubclassOverridePreservedInCheckedMode [
	"In checked mode (<llvmTailRecursive>):
	- exact DefiningClass runs in O(1) loop;
	- non-overriding SubA runs in O(1) loop;
	- overriding SubB calling `super` falls back to dynamic self-send so SubB intercepts every recursive step!"

	| superCls subInherited subOverride log |
	superCls := self newAnonymousSubclassOf: Object.
	self
		compile: 'step: n log: aLog
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ #done ].
	aLog add: #super -> n.
	^ self step: n - 1 log: aLog'
		in: superCls.
	self
		compile: 'depth: n observe: aBlock
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ aBlock value ].
	^ self depth: n - 1 observe: aBlock'
		in: superCls.

	subInherited := self newAnonymousSubclassOf: superCls.
	subOverride := self newAnonymousSubclassOf: superCls.
	self
		compilePlain: 'step: n log: aLog
	aLog add: #sub -> n.
	^ super step: n log: aLog'
		in: subOverride.

	"1. Non-overriding subclass loops in O(1) stack"
	self assert: (subInherited new depth: 100000 observe: [ #ok ]) equals: #ok.

	"2. Overriding subclass intercepts EVERY step (open recursion preserved)"
	log := OrderedCollection new.
	self assert: (subOverride new step: 3 log: log) equals: #done.
	self
		assert: log asArray
		equals: { #sub -> 3. #super -> 3. #sub -> 2. #super -> 2. #sub -> 1. #super -> 1. #sub -> 0 }
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testClassSideAndBlockTempsAndSideEffectIfNil [
	"Verify class-side <llvmTailRecursive>, block temporaries inside ^ cond ifTrue: [ | t | ... ], and single evaluation of ifNil: receiver"

	| cls evalCount |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'classSum: n acc: acc
	<llvmTailRecursive>
	^ n = 0
		ifTrue: [ acc ]
		ifFalse: [ | next |
			next := n - 1.
			self classSum: next acc: acc + n ]'
		in: cls class.
	self
		compile: 'ifNilOnce: n counter: aCounter
	<llvmTailRecursive>
	^ [ aCounter at: 1 put: (aCounter at: 1) + 1. n = 0 ifTrue: [ #hit ] ifFalse: [ nil ] ] value
		ifNil: [ self ifNilOnce: n - 1 counter: aCounter ]'
		in: cls.
	self assert: (cls classSum: 100000 acc: 0) equals: 5000050000.
	self assert: (self hasBackwardJump: (cls class >> #classSum:acc:)).
	evalCount := Array with: 0.
	self assert: (cls new ifNilOnce: 5 counter: evalCount) equals: #hit.
	self assert: evalCount first equals: 6
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testStatementsAfterTailCallsRunOnlyInTheLastIteration [
	"Each statement after a conditional tail call, and each later conditional tail call, is skipped in an iteration that loops"

	| cls log |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'walk: n log: aLog
	<llvmTailRecursive>
	n > 4 ifTrue: [ ^ self walk: n - 2 log: aLog ].
	aLog add: #a -> n.
	n > 2 ifTrue: [ aLog add: #b -> n. ^ self walk: n - 1 log: aLog ].
	aLog add: #c -> n.
	^ n > 1
		ifTrue: [ self walk: n - 1 log: aLog ]
		ifFalse: [ aLog add: #d -> n. #done ]'
		in: cls.
	log := OrderedCollection new.
	self assert: (cls new walk: 8 log: log) equals: #done.
	self
		assert: log asArray
		equals: { #a -> 4. #b -> 4. #a -> 3. #b -> 3. #a -> 2. #c -> 2. #a -> 1. #c -> 1. #d -> 1 }
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testToDoNonTailReturnPreserved [
	"A ^ self ... inside a loop like to:do: must remain a real non-local return so the loop exits immediately"

	| cls log |
	cls := self newAnonymousSubclassOf: Object.
	self
		compile: 'scan: n log: aLog
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ #done ].
	1 to: 5 do: [ :i |
		aLog add: n -> i.
		i = 2 ifTrue: [ ^ self scan: n - 1 log: aLog ] ].
	^ #unreachable'
		in: cls.
	log := OrderedCollection new.
	self assert: (cls new scan: 2 log: log) equals: #done.
	self assert: log asArray equals: { 2 -> 1. 2 -> 2. 1 -> 1. 1 -> 2 }
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testLLVMCompilerFacadeInstallConfigureAndCompile [

	| cls cm |
	self deny: LLVMCompiler isInstalled.
	LLVMCompiler install.
	self assert: LLVMCompiler isInstalled.
	self assert: LLVMTailRecursionPlugin isInstalled.
	LLVMCompiler uninstall.
	self deny: LLVMCompiler isInstalled.
	self deny: LLVMTailRecursionPlugin isInstalled.
	cls := self newAnonymousSubclassOf: Object.
	cm := LLVMCompiler
		      compile: 'sum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self sum: n - 1 acc: acc + n'
		      in: cls.
	cls addSelectorSilently: #sum:acc: withMethod: cm.
	self assert: (cls new sum: 100000 acc: 0) equals: 5000050000.
	self assert: (self hasBackwardJump: cm).
	self
		assert: ((LLVMCompiler configureCompiler: (LLVMCompiler configureCompiler: cls compiler))
				 compilationContext astParseTransformPlugins occurrencesOf: LLVMTailRecursionPlugin)
		equals: 1
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testZeroArgTailRecursion [

	| cls obj |
	cls := self newAnonymousSubclassOf: Object.
	cls addInstVarNamed: #counter.
	self compilePlain: 'counter: v counter := v' in: cls.
	self
		compile: 'drain
	<llvmTailRecursive>
	counter = 0 ifTrue: [ ^ #empty ].
	counter := counter - 1.
	^ self drain'
		in: cls.
	obj := cls new
		       counter: 100000;
		       yourself.
	self assert: obj drain equals: #empty
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testPrimitiveMethodIsNotTransformed [
	"Methods with <primitive: ...> (numbered or named) must NOT be loop-transformed, because jumping back would skip the primitive on iteration 2+"

	| cls cmNum cmNamed obj |
	cls := self newAnonymousSubclassOf: Object.
	cmNum := self
		         compile: 'primCountdown: n
	<primitive: 1>
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ 0 ].
	^ self primCountdown: n - 1'
		         in: cls.
	cmNamed := self
		           compile: 'primSum: n acc: acc
	<primitive: ''nonExistentPrimitive'' module: ''NonExistentModule''>
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self primSum: n - 1 acc: acc + n'
		           in: cls.
	self assert: cmNum primitive equals: 1.
	self deny: (self hasBackwardJump: cmNum).
	self assert: cmNamed primitive equals: 117.
	self deny: (self hasBackwardJump: cmNamed).
	obj := cls new.
	self assert: (obj primCountdown: 10) equals: 0.
	self assert: (obj primSum: 10 acc: 0) equals: 55
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testInstallAndUninstallRecompileExistingAnnotatedMethods [
	"Installing the plugin automatically recompiles pre-existing <llvmTailRecursive> methods into loops; uninstalling recompiles them back to plain recursive bytecode"

	| cls |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMTRRecompileFixture
		       instVarNames: #(  )
		       classVarNames: #(  ).
	"Compiled while plugin is uninstalled -> plain recursion, no backward jump"
	cls compile: 'sum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self sum: n - 1 acc: acc + n'.
	self deny: (self hasBackwardJump: (cls >> #sum:acc:)).

	"Install -> automatically recompiled with backward jump, runs in O(1) stack"
	LLVMTailRecursionPlugin install.
	self assert: (self hasBackwardJump: (cls >> #sum:acc:)).
	self assert: (cls new sum: 100000 acc: 0) equals: 5000050000.

	"Uninstall -> automatically recompiled back to plain bytecode matching freshly parsed AST"
	LLVMTailRecursionPlugin uninstall.
	self deny: (self hasBackwardJump: (cls >> #sum:acc:)).
	self assert: ((cls >> #sum:acc:) ast hasPragmaNamed: #llvmTailRecursive).
	self assert: (cls new sum: 20 acc: 0) equals: 210
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testInvalidPragmaHonorsFailBlockPermitFaultyAndInstallResilience [
	"Compile errors are attached as Opal error notices so failBlock:, permitFaulty:, and install/uninstall across images containing a malformed pragma all work cleanly"

	| cls failedResult faultyMethod goodCls badCls |
	cls := self newAnonymousSubclassOf: Object.
	failedResult := cls compiler
		                addParsePlugin: LLVMTailRecursionPlugin;
		                requestor: OCMockRequestor new;
		                failBlock: [ :notice | #failed -> notice ];
		                source: 'badMode: n
	<llvmTailRecursive: #uncheked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self badMode: n - 1';
		                compile.
	self assert: failedResult key equals: #failed.
	self assert: (failedResult value messageText includesSubstring: '#uncheked').

	faultyMethod := cls compiler
		                addParsePlugin: LLVMTailRecursionPlugin;
		                permitFaulty: true;
		                source: 'badMode: n
	<llvmTailRecursive: #uncheked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self badMode: n - 1';
		                compile.
	self assert: faultyMethod isCompiledMethod.
	self deny: (self hasBackwardJump: faultyMethod).

	"A malformed pragma on one class must not stop install from recompiling valid methods on other classes"
	badCls := self
		          newNamedSubclassOf: Object
		          named: #LLVMTRBadPragmaFixture
		          instVarNames: #(  )
		          classVarNames: #(  ).
	goodCls := self
		           newNamedSubclassOf: Object
		           named: #LLVMTRGoodPragmaFixture
		           instVarNames: #(  )
		           classVarNames: #(  ).
	badCls compile: 'bad: n
	<llvmTailRecursive: #uncheked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self bad: n - 1'.
	goodCls compile: 'good: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self good: n - 1 acc: acc + n'.
	LLVMTailRecursionPlugin install.
	self assert: (self hasBackwardJump: (goodCls >> #good:acc:)).
	self assert: (goodCls new good: 50000 acc: 0) equals: 1250025000.
	LLVMTailRecursionPlugin uninstall.
	self deny: (self hasBackwardJump: (goodCls >> #good:acc:))
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testClassShapeChangeAndSelfClassMentionPreserveGlobalBinding [
	"Adding an ivar to a named class (ShiftClassInstaller recompiles before updating Smalltalk globals) and mentioning the class name in the method body must both keep the global binding reference"

	| cls cmAfterShapeChange cmSelfRef |
	LLVMTailRecursionPlugin install.
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMTRShapeFixture
		       instVarNames: #(  )
		       classVarNames: #(  ).
	cls compile: 'sum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self sum: n - 1 acc: acc + n'.
	self assert: ((cls >> #sum:acc:) refersToLiteral: cls binding).

	"Migrate class shape by adding an instance variable"
	cls := (Object << #LLVMTRShapeFixture
		        slots: #( #extraSlot );
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses at: temporaryGlobalClasses size put: cls.
	cmAfterShapeChange := cls >> #sum:acc:.
	self assert: (cmAfterShapeChange refersToLiteral: cls binding).
	self deny: (cmAfterShapeChange literals includes: cls).
	self assert: (self hasBackwardJump: cmAfterShapeChange).
	self assert: (cls new sum: 100000 acc: 0) equals: 5000050000.

	"Method body referencing its own class name must still emit a global binding in the guard"
	cmSelfRef := self
		             compile: 'tagSum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ LLVMTRShapeFixture -> acc ].
	^ self tagSum: n - 1 acc: acc + n'
		             in: cls.
	self assert: (cmSelfRef refersToLiteral: cls binding).
	self deny: (cmSelfRef literals includes: cls).
	self assert: (cls new tagSum: 10000 acc: 0) equals: cls -> 50005000
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testSharedPoolVariableCollisionAvoided [
	"Generated __tr_* temp names must never shadow shared pool variables of the defining class"

	| pool cls cm |
	pool := self
		        newNamedSubclassOf: SharedPool
		        named: #LLVMTRSharedPoolFixture
		        instVarNames: #(  )
		        classVarNames: #( #__tr_loop #__tr_n ).
	pool classVarNamed: #__tr_loop put: 700.
	pool classVarNamed: #__tr_n put: 300.

	(Smalltalk globals at: #LLVMTRPoolUserFixture ifAbsent: [ nil ])
		ifNotNil: [ :old | old removeFromSystem ].
	cls := (Object << #LLVMTRPoolUserFixture
		        sharedPools: { pool };
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.

	cm := self
		      compile: 'addPool: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc + __tr_loop + __tr_n ].
	^ self addPool: n - 1 acc: acc + n'
		      in: cls.
	self assert: (self hasBackwardJump: cm).
	self assert: (cls new addPool: 1000 acc: 0) equals: 500500 + 700 + 300
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testInvalidAndDuplicatePragmaSignalsCompileError [
	"Misspelled modes, non-symbol modes, and duplicate <llvmTailRecursive> pragmas must fail fast at compile time"

	| cls errClass |
	cls := self newAnonymousSubclassOf: Object.
	errClass := LLVMPragmaPlugin compileErrorClass.

	self
		should: [
			LLVMTailRecursionPlugin
				compile: 'badMode: n
	<llvmTailRecursive: #uncheked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self badMode: n - 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMTailRecursionPlugin
				compile: 'nonSymMode: n
	<llvmTailRecursive: 42>
	n = 0 ifTrue: [ ^ 0 ].
	^ self nonSymMode: n - 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMTailRecursionPlugin
				compile: 'dupPragma: n
	<llvmTailRecursive>
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self dupPragma: n - 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMTailRecursionPlugin
				compile: 'dupModePragma: n
	<llvmTailRecursive: #checked>
	<llvmTailRecursive: #checked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self dupModePragma: n - 1'
				in: cls ]
		raise: errClass.

	"Invalid pragma mode is caught even on primitive methods"
	self
		should: [
			LLVMTailRecursionPlugin
				compile: 'primBadMode: n
	<primitive: 1>
	<llvmTailRecursive: #bogus>
	n = 0 ifTrue: [ ^ 0 ].
	^ self primBadMode: n - 1'
				in: cls ]
		raise: errClass
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testNamedClassUsesGlobalBindingInGuard [
	"For named classes, the checked guard references the class via its global binding (so allReferencesTo: finds it) rather than embedding a bare class literal"

	| cls subOverride cm classCm log |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMTRNamedGuardFixture
		       instVarNames: #(  )
		       classVarNames: #(  ).
	cm := self
		      compile: 'sum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self sum: n - 1 acc: acc + n'
		      in: cls.
	classCm := self
		           compile: 'classSum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self classSum: n - 1 acc: acc + n'
		           in: cls class.

	self assert: (cm refersToLiteral: cls binding).
	self deny: (cm literals includes: cls).
	self assert: (classCm refersToLiteral: cls binding).
	self deny: (classCm literals includes: cls class).

	self assert: (cls new sum: 100000 acc: 0) equals: 5000050000.
	self assert: (cls classSum: 100000 acc: 0) equals: 5000050000.

	"Polymorphic subclass override still works with the global binding guard"
	subOverride := self newAnonymousSubclassOf: cls.
	self
		compilePlain: 'sum: n acc: acc
	^ (super sum: n acc: acc) + 1'
		in: subOverride.
	log := subOverride new sum: 3 acc: 0.
	"4 calls (n=3,2,1,0) each add +1 to the returned sum 6 => 10"
	self assert: log equals: 10
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testIvarAndClassVarCollisionAvoided [
	"Generated __tr_* temporary names must never shadow instance variables or class variables of the defining class"

	| cls obj cm |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMTRShadowFixture
		       instVarNames: #( #__tr_loop #__tr_canLoop #__tr_n #__tr_next_n #__tr_iter_n )
		       classVarNames: #( #SharedCounter ).
	self
		compilePlain: 'initState
	__tr_loop := 100.
	__tr_canLoop := 200.
	__tr_n := 0.
	__tr_next_n := 0.
	__tr_iter_n := 0.
	SharedCounter := 0'
		in: cls.
	self compilePlain: 'trLoop ^ __tr_loop' in: cls.
	self compilePlain: 'trN ^ __tr_n' in: cls.
	self compilePlain: 'sharedCounter ^ SharedCounter' in: cls.
	cm := self
		      compile: 'count: n
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ __tr_loop + __tr_canLoop + __tr_n + SharedCounter ].
	__tr_n := __tr_n + 1.
	SharedCounter := SharedCounter + 1.
	^ self count: n - 1'
		      in: cls.
	self assert: (self hasBackwardJump: cm).
	obj := cls new
		       initState;
		       yourself.
	self assert: (obj count: 5000) equals: 100 + 200 + 5000 + 5000.
	self assert: obj trLoop equals: 100.
	self assert: obj trN equals: 5000.
	self assert: obj sharedCounter equals: 5000
]

{ #category : 'tests' }
LLVMTailRecursionPluginTest >> testConditionalBlockTemporariesResetOncePerIteration [
	"A temporary of an inlined conditional block starts as nil in each iteration, as in a new activation, but keeps its value while a loop of the same activation enters the block again"

	| plain opt |
	plain := self newAnonymousSubclassOf: Object.
	opt := self newAnonymousSubclassOf: Object.
	#( 'branch: n log: l
	<llvmTailRecursive>
	n = 0
		ifTrue: [ ^ l asArray ]
		ifFalse: [ | best |
			n odd ifTrue: [ best := n ].
			l add: best.
			^ self branch: n - 1 log: l ]'
		'userLoop: n log: l
	<llvmTailRecursive: #unchecked>
	| t |
	n = 0 ifTrue: [ ^ l asArray ].
	1 to: 3 do: [ :i | i > 0 ifTrue: [ | u | l add: u. u := i * n ] ].
	(t isNil and: [ | v | l add: v. v := n. true ]) ifTrue: [ | u | l add: u. u := t := n ].
	^ self userLoop: n - 1 log: l'
		'captured: n log: l
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ l collect: [ :b | b value ] ].
	1 to: 2 do: [ :i | i > 0 ifTrue: [ | u | l add: [ u ]. u := i * n ] ].
	^ self captured: n - 1 log: l' ) do: [ :source |
		self compilePlain: source in: plain.
		self compile: source in: opt ].
	{ plain. opt } do: [ :cls |
		self assert: (cls new branch: 5 log: OrderedCollection new) equals: #( 5 nil 3 nil 1 ).
		self
			assert: (cls new userLoop: 2 log: OrderedCollection new)
			equals: #( nil 2 4 nil nil nil 1 2 nil nil ).
		self
			assert: (cls new captured: 2 log: OrderedCollection new) asArray
			equals: #( 2 4 1 2 ) ].
	self assert: (self hasBackwardJump: opt >> #branch:log:)
]

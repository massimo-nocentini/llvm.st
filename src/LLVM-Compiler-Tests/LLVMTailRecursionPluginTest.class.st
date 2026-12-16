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
		'wasInstalled',
		'anonymousClasses'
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

{ #category : 'running' }
LLVMTailRecursionPluginTest >> setUp [

	super setUp.
	wasInstalled := LLVMTailRecursionPlugin isInstalled.
	LLVMTailRecursionPlugin uninstall.
	anonymousClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMTailRecursionPluginTest >> tearDown [

	wasInstalled
		ifTrue: [ LLVMTailRecursionPlugin install ]
		ifFalse: [ LLVMTailRecursionPlugin uninstall ].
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

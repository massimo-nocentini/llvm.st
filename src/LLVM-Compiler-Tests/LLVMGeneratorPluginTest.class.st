"
I verify Track 4B.2a pure-Opal `<llvmGenerator>` state-machine compilation (`LLVMGeneratorPlugin` + `LLVMGenerator`):
- Sequential yields, conditionals (`ifTrue:`, `ifFalse:`, `ifTrue:ifFalse:`), loops (`whileTrue:`, `whileFalse:`, `to:do:`, `to:by:do:` with positive & negative step), nested loops/conditionals, early return;
- `take:`, `collect:`, `select:`, `peek`, `atEnd`, `nextOr:`, `reset`;
- GC survival across suspension;
- Nested generators composing with each other;
- Compile-time error diagnostics for invalid `self yield:` placement & `thisContext`.
"
Class {
	#name : 'LLVMGeneratorPluginTest',
	#superclass : 'TestCase',
	#instVars : [
		'testClass'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'private' }
LLVMGeneratorPluginTest >> compileGenerator: sourceString [

	| cm |
	cm := LLVMCompiler compile: sourceString in: testClass.
	testClass addSelectorSilently: cm selector withMethod: cm.
	^ cm
]

{ #category : 'running' }
LLVMGeneratorPluginTest >> setUp [

	super setUp.
	testClass := Object newAnonymousSubclass
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testBranchesAndLoopsYieldWhatThePlainMethodYields [
	"The same source without the plugin, with a yield: that collects, tells what the generator must answer"

	| body plain |
	body := '
	| i |
	a > 0 ifTrue: [ self yield: 1 ].
	a > 0 ifFalse: [ self yield: 2 ].
	a > 1 ifTrue: [ self yield: 3 ] ifFalse: [ self yield: 4 ].
	a > 1 ifFalse: [ self yield: 5 ] ifTrue: [ self yield: 6 ].
	i := a.
	[ i < 2 ] whileTrue: [ self yield: i. i := i + 1 ].
	[ i < 0 ] whileFalse: [ self yield: i. i := i - 1 ].
	a to: 2 do: [ :k | self yield: k * 10 ].
	2 to: a by: -1 do: [ :k | self yield: k * 100 ].
	self yield: 7'.
	plain := Object newAnonymousSubclass.
	plain addInstVarNamed: #yielded.
	plain compile: 'yield: x ^ yielded add: x'.
	plain compile: 'yieldedFor: a yielded := OrderedCollection new. self run: a. ^ yielded asArray'.
	plain compile: 'run: a' , body.
	self compileGenerator: 'run: a
	<llvmGenerator>' , body.
	-2 to: 4 do: [ :a |
		self
			assert: (testClass new run: a) asArray
			equals: (plain new yieldedFor: a) ]
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testBuiltInConstructorsDoNotNeedThePlugin [
	"The image compiles LLVMGenerator before anyone can install LLVMCompiler: a <llvmGenerator> method there would send yield: to the class"

	| calls gen |
	LLVMGenerator class localMethods , LLVMGenerator localMethods do: [ :method |
		self deny: (LLVMGeneratorPlugin isGeneratorMethod: method).
		self deny: (method sendsSelector: #yield:) ].

	self assert: (LLVMGenerator rangeFrom: 3 to: 2) atEnd.
	self assert: (LLVMGenerator rangeFrom: 1 to: 2 by: 1 / 2) asArray equals: { 1. (3 / 2). 2 }.
	gen := LLVMGenerator rangeFrom: 5 to: 1 by: -2.
	self assert: gen next equals: 5.
	gen reset.
	self assert: gen asArray equals: #( 5 3 1 ).
	self assert: gen atEnd.

	"iterate:from: evaluates its block only for the elements asked for, and a nil element does not end it"
	calls := 0.
	gen := LLVMGenerator
		       iterate: [ :x |
			       calls := calls + 1.
			       x ifNil: [ 1 ] ifNotNil: [ nil ] ]
		       from: 1.
	self assert: gen next equals: 1.
	self assert: calls equals: 0.
	self assert: (gen take: 3) equals: #( nil 1 nil ).
	self assert: calls equals: 3.
	gen reset.
	self assert: (gen take: 2) equals: #( 1 nil )
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testCloseAndLazySequenceIntegration [

	| gen seq partialGen partialSeq |
	self compileGenerator: 'naturalsWithNilAtTwo
	<llvmGenerator>
	| n |
	n := 1.
	[ true ] whileTrue: [
		n = 2
			ifTrue: [ self yield: nil ]
			ifFalse: [ self yield: n ].
		n := n + 1 ]'.
	gen := testClass new naturalsWithNilAtTwo.
	self assert: gen next equals: 1.
	gen close.
	self assert: gen atEnd.
	self assert: gen next isNil.
	"close is idempotent and reset revives factoryBlock generators"
	gen close.
	gen reset.
	self assert: (gen take: 4) equals: #( 1 nil 3 4 ).

	(Smalltalk globals includesKey: #LazySequence) ifTrue: [
		"Pristine <llvmGenerator> -> re-iterable LazySequence supporting nil elements"
		seq := (testClass new naturalsWithNilAtTwo) lazy.
		self assert: (seq first: 5) equals: #( 1 nil 3 4 5 ).
		self
			assert: (((seq reject: #isNil) collect: [ :x | x * x ]) first: 4)
			equals: #( 1 9 16 25 ).

		"Partially stepped generator -> once-only LazySequence from current position"
		partialGen := testClass new naturalsWithNilAtTwo.
		self assert: partialGen next equals: 1.
		partialSeq := partialGen lazy.
		self assert: (partialSeq first: 3) equals: #( nil 3 4 ).
		self should: [ partialSeq first ] raise: Error ].

	"Built-in class-side <llvmGenerator> constructors"
	self assert: (LLVMGenerator rangeFrom: 3 to: 7) asArray equals: #( 3 4 5 6 7 ).
	self assert: (LLVMGenerator rangeFrom: 10 to: 2 by: -3) asArray equals: #( 10 7 4 ).
	self assert: ((LLVMGenerator iterate: [ :x | x * 2 ] from: 1) take: 6) equals: #( 1 2 4 8 16 32 )
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testConditionalsAndEarlyReturn [

	| gen |
	self compileGenerator: 'filterEvenUntil: limit
	<llvmGenerator>
	1 to: 100 do: [ :i |
		i > limit ifTrue: [ ^ nil ].
		i even ifTrue: [ self yield: i ] ]'.
	gen := testClass new filterEvenUntil: 10.
	self assert: gen asArray equals: #( 2 4 6 8 10 ).
	self assert: gen atEnd.
	self assert: (gen nextOr: [ #done ]) equals: #done
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testFibonacciAndTakeAndReset [

	| gen |
	self compileGenerator: 'fibonacci
	<llvmGenerator>
	| a b next |
	a := 0.
	b := 1.
	[ true ] whileTrue: [
		self yield: a.
		next := a + b.
		a := b.
		b := next ]'.
	gen := testClass new fibonacci.
	self assert: gen peek equals: 0.
	self assert: (gen take: 8) equals: #( 0 1 1 2 3 5 8 13 ).
	self deny: gen atEnd.
	gen reset.
	self assert: (gen take: 5) equals: #( 0 1 1 2 3 )
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testGCSurvivalAcrossSuspendedGenerator [

	| gen first second third |
	self compileGenerator: 'pairs: n
	<llvmGenerator>
	1 to: n do: [ :i |
		| obj |
		obj := Array with: i with: i * 10.
		self yield: obj ]'.
	gen := testClass new pairs: 3.
	first := gen next.
	Smalltalk garbageCollect.
	second := gen next.
	Smalltalk garbageCollect.
	third := gen next.
	self assert: first equals: #( 1 10 ).
	self assert: second equals: #( 2 20 ).
	self assert: third equals: #( 3 30 ).
	self assert: gen atEnd
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testNextBatchKeepsNilElements [
	"The batch source protocol through which LLVMGenerator>>lazy reads me when lazy.st has no fromGenerator:"

	| gen seq |
	self compileGenerator: 'oneNilThree
	<llvmGenerator>
	self yield: 1.
	self yield: nil.
	self yield: 3'.
	gen := testClass new oneNilThree.
	self assert: gen nextBatch equals: #( 1 ).
	self assert: gen nextBatch equals: #( nil ).
	self assert: gen nextBatch equals: #( 3 ).
	self assert: gen nextBatch isNil.
	self assert: gen nextBatch isNil.

	Smalltalk globals at: #LazySequence ifPresent: [ :lazySequence |
		seq := lazySequence opening: [ testClass new oneNilThree ].
		2 timesRepeat: [ self assert: seq asArray equals: #( 1 nil 3 ) ].
		self assert: (seq first: 2) equals: #( 1 nil ) ]
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testNestedLoopsAndToByDoNegativeStep [

	| gen |
	self compileGenerator: 'countdownMatrix
	<llvmGenerator>
	3 to: 1 by: -1 do: [ :r |
		1 to: r do: [ :c |
			self yield: r * 10 + c ] ]'.
	gen := testClass new countdownMatrix.
	self assert: gen asArray equals: #( 31 32 33 21 22 11 )
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testNestedGeneratorsAndCollectionProtocol [

	| gen |
	self compileGenerator: 'rangeFrom: a to: b
	<llvmGenerator>
	a to: b do: [ :i | self yield: i ]'.
	self compileGenerator: 'flattenPairs
	<llvmGenerator>
	| sub |
	1 to: 3 do: [ :i |
		sub := self rangeFrom: i * 10 to: i * 10 + 1.
		[ sub atEnd ] whileFalse: [ self yield: sub next ] ]'.
	gen := testClass new flattenPairs.
	self assert: (gen select: [ :x | x odd ]) equals: #( 11 21 31 ).
	gen reset.
	self assert: (gen collect: [ :x | x + 1 ]) equals: #( 11 12 21 22 31 32 )
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testRejectsInvalidYieldPlacementAndThisContext [

	self
		should: [
			LLVMCompiler
				compile: 'badExprYield
	<llvmGenerator>
	| x |
	x := (self yield: 1) + 2'
				in: testClass ]
		raise: Error.
	self
		should: [
			LLVMCompiler
				compile: 'badThisContext
	<llvmGenerator>
	self yield: thisContext'
				in: testClass ]
		raise: Error.
	self
		should: [
			LLVMCompiler
				compile: 'badReturnInYieldExpr: flag
	<llvmGenerator>
	self yield: (flag ifTrue: [ ^ 1 ] ifFalse: [ 2 ])'
				in: testClass ]
		raise: Error
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testInnerBlockShadowingOuterLoopVariable [

	| gen |
	self compileGenerator: 'shadowLoopVar
	<llvmGenerator>
	1 to: 3 do: [ :i |
		| mapped |
		mapped := #( 10 20 ) collect: [ :i | i + 1 ].
		self yield: { i. mapped } ]'.
	gen := testClass new shadowLoopVar.
	self
		assert: gen upToEnd
		equals: #( #( 1 #( 11 21 ) ) #( 2 #( 11 21 ) ) #( 3 #( 11 21 ) ) )
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testSequentialYields [

	| gen |
	self compileGenerator: 'threeItems
	<llvmGenerator>
	self yield: #first.
	self yield: #second.
	self yield: #third'.
	gen := testClass new threeItems.
	self deny: gen atEnd.
	self assert: gen next equals: #first.
	self assert: gen next equals: #second.
	self assert: gen next equals: #third.
	self assert: gen atEnd.
	self assert: gen next isNil
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testClosuresKeepTheVariablesOfTheirIteration [
	"Blocks that are evaluated only after the generator has gone on"

	self compileGenerator: 'loopVariables
	<llvmGenerator>
	1 to: 3 do: [ :i |
		self yield: [ i ].
		5 to: 1 by: -4 do: [ :j | self yield: [ i * 100 + j ] ] ]'.
	self
		assert: (testClass new loopVariables asArray collect: [ :each | each value ])
		equals: #( 1 105 101 2 205 201 3 305 301 ).

	"The states and the closures of one iteration share the temporary, as in plain Pharo"
	self compileGenerator: 'temporaries: log
	<llvmGenerator>
	1 to: 3 do: [ :i | | t u |
		log add: t.
		t := i * 10.
		u := i.
		self yield: [ t ].
		u := u + 1.
		i even ifTrue: [ | v |
			log add: v.
			v := t + u.
			self yield: [ :x | v := t := x ].
			log add: v; add: t ].
		t := (log add: t) + 1 ]'.
	{ false. true } do: [ :late |
		| log blocks |
		log := OrderedCollection new.
		blocks := OrderedCollection new.
		(testClass new temporaries: log) do: [ :each |
			blocks add: each.
			(late not and: [ each numArgs = 1 ]) ifTrue: [ each value: 7 ] ].
		self
			assert: ((blocks select: [ :each | each numArgs = 0 ]) collect: [ :each | each value ]) asArray
			equals: (late ifTrue: [ #( 11 21 31 ) ] ifFalse: [ #( 11 8 31 ) ]).
		self
			assert: log asArray
			equals: (late
					 ifTrue: [ #( nil 10 nil nil 23 20 20 nil 30 ) ]
					 ifFalse: [ #( nil 10 nil nil 7 7 7 nil 30 ) ]) ].

	"whileTrue: evaluates its condition block anew in each iteration"
	self compileGenerator: 'condition
	<llvmGenerator>
	| n blocks |
	n := 0.
	blocks := OrderedCollection new.
	[ | c | c := n := n + 1. blocks add: [ c ]. c < 3 ] whileTrue: [ self yield: n ].
	self yield: (blocks collect: [ :each | each value ]) asArray'.
	self assert: testClass new condition asArray equals: #( 1 2 #( 1 2 3 ) )
]

{ #category : 'tests' }
LLVMGeneratorPluginTest >> testErrorFinishesTheGenerator [
	"As with the Generator of Pharo, the statements before the error do not run again"

	| log gen |
	self compileGenerator: 'log: log divisor: aBlock
	<llvmGenerator>
	log add: #a.
	self yield: 1.
	log add: #b.
	self yield: 10 / aBlock value.
	log add: #c.
	self yield: 3'.
	log := OrderedCollection new.
	gen := testClass new log: log divisor: [ 0 ].
	self assert: gen next equals: 1.
	self should: [ gen next ] raise: ZeroDivide.
	self assert: gen atEnd.
	self assert: gen next isNil.
	self assert: (gen nextOr: [ #done ]) equals: #done.
	self assert: gen asArray isEmpty.
	self assert: log asArray equals: #( #a #b ).

	"An error that is repaired in place does not unwind the step"
	gen := testClass new log: log divisor: [ 0 ].
	self
		assert: ([ gen asArray ] on: ZeroDivide do: [ :error | error return: #unwound ])
		equals: #unwound.
	gen reset.
	self
		assert: ([ gen asArray ] on: ZeroDivide do: [ :error | error resume: 7 ])
		equals: #( 1 7 3 ).

	"The same for a hand-written stepBlock; one that yields nothing ends the generator, and so does a close inside a step"
	gen := LLVMGenerator stepBlock: [ :g | self error: 'broken' ].
	self should: [ gen next ] raise: Error.
	self assert: gen atEnd.
	self assert: (LLVMGenerator stepBlock: [ :g |  ]) atEnd.
	gen := LLVMGenerator factoryBlock: [ [ :g | g close. g yieldValue: 1 ] ].
	self assert: gen atEnd.
	self assert: gen next isNil
]

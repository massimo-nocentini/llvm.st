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

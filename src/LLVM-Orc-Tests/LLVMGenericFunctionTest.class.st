"
I verify Track 4B.3 `LLVMGenericFunction`:
- Single, double, and triple argument multi-dispatch;
- Subclass specificity ordering (left-to-right inheritance distance);
- Epoch-guarded native LLVM IR `switch i64` compilation & live execution via `LLVMOrcEngine` (ABI v3);
- Epoch invalidation & recompilation when methods are added or removed dynamically;
- Transparent Smalltalk fallback when ORC is disabled or on uncached subclass tuples.
"
Class {
	#name : 'LLVMGenericFunctionTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'wasEnabled',
		'gf'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMGenericFunctionTest >> setUp [

	super setUp.
	engine := LLVMOrcEngine default.
	wasEnabled := engine isAvailable
		              ifTrue: [ engine isEnabled ]
		              ifFalse: [ false ].
	engine isAvailable ifTrue: [ engine enable ]
]

{ #category : 'running' }
LLVMGenericFunctionTest >> tearDown [

	gf ifNotNil: [ gf dispose ].
	engine isAvailable ifTrue: [
		[ engine revertAllPrimitives ] on: Error do: [ :ignore | ].
		wasEnabled
			ifTrue: [ [ engine enable ] on: Error do: [ :ignore | ] ]
			ifFalse: [ [ engine disable ] on: Error do: [ :ignore | ] ] ].
	super tearDown
]

{ #category : 'tests' }
LLVMGenericFunctionTest >> testDoubleDispatchEpochGuardedOrcSwitchAndInvalidation [

	| compiled ep1 |
	gf := LLVMGenericFunction named: #combine arity: 2.
	gf
		when: { SmallInteger. SmallInteger } do: [ :a :b | a + b ];
		when: { SmallInteger. ByteString } do: [ :a :b | b , ':' , a asString ];
		when: { Number. Number } do: [ :a :b | a * b ];
		default: [ :a :b | #default ].

	ep1 := gf epoch.
	compiled := gf compileDispatcher.
	self assert: (gf compiledIR includesSubstring: 'switch i64').
	self assert: (gf compiledIR includesSubstring: 'icmp eq i64 %ashr').

	engine isPrimitiveOverrideSupported ifTrue: [
		self assert: compiled.
		self assert: gf isCompiledForCurrentEpoch ].

	"Exact SmallInteger x SmallInteger hits native switch"
	self assert: (gf value: 10 value: 32) equals: 42.
	"Exact SmallInteger x ByteString hits native switch"
	self assert: (gf value: 7 value: 'hi') equals: 'hi:7'.
	"Subclass SmallFloat64 x SmallInteger resolves via Number x Number"
	self assert: (gf value: 2.5 value: 4) equals: 10.0.
	"Unmatched falls through to default"
	self assert: (gf value: #a value: #b) equals: #default.

	"Dynamic method addition bumps epoch, invalidates old switch, and recompiles cleanly"
	gf when: { SmallInteger. SmallInteger } do: [ :a :b | (a + b) * 10 ].
	self assert: gf epoch > ep1.
	self deny: gf isCompiledForCurrentEpoch.
	self assert: (gf value: 2 value: 3) equals: 50.

	gf compileDispatcher.
	engine isPrimitiveOverrideSupported ifTrue: [
		self assert: gf isCompiledForCurrentEpoch ].
	self assert: (gf value: 2 value: 3) equals: 50.

	"Removing signature reverts to Number x Number"
	self assert: (gf removeSignature: { SmallInteger. SmallInteger }).
	self assert: (gf value: 2 value: 3) equals: 6
]

{ #category : 'tests' }
LLVMGenericFunctionTest >> testSubclassSpecificityAndTripleDispatch [

	| shape circle rect |
	shape := Object newAnonymousSubclass.
	circle := shape newAnonymousSubclass.
	rect := shape newAnonymousSubclass.

	gf := LLVMGenericFunction named: #interact arity: 3.
	gf
		when: { shape. shape. Object } do: [ :a :b :c | #shapeShape ];
		when: { circle. shape. Object } do: [ :a :b :c | #circleShape ];
		when: { circle. rect. SmallInteger } do: [ :a :b :c | #circleRectInt -> c ].

	gf compileDispatcher.
	self assert: (gf value: rect new value: rect new value: 'x') equals: #shapeShape.
	self assert: (gf value: circle new value: circle new value: 'x') equals: #circleShape.
	self assert: (gf value: circle new value: rect new value: 99) equals: (#circleRectInt -> 99)
]

{ #category : 'tests' }
LLVMGenericFunctionTest >> testSingleArgImmediateAndHeapTags [

	gf := LLVMGenericFunction named: #classify arity: 1.
	gf
		when: { SmallInteger } do: [ :x | #smi -> x ];
		when: { Character } do: [ :x | #char -> x ];
		when: { SmallFloat64 } do: [ :x | #flt -> x ];
		when: { Point } do: [ :x | #pt -> x x ].

	gf compileDispatcher.
	self assert: (gf value: 5) equals: (#smi -> 5).
	self assert: (gf value: $A) equals: (#char -> $A).
	self assert: (gf value: 1.5) equals: (#flt -> 1.5).
	self assert: (gf value: 3 @ 4) equals: (#pt -> 3)
]

{ #category : 'tests' }
LLVMGenericFunctionTest >> testDispatchFollowsAChangeOfSuperclass [

	| classes a b x newClass untouched untouchedEpoch epoch |
	classes := OrderedCollection new.
	newClass := [ :name :superclass |
	            (superclass << name
		             slots: {  };
		             package: 'LLVM-Orc-Tests-Temp') install ].
	[
	a := newClass value: #LLVMGFChangeA value: Object.
	b := newClass value: #LLVMGFChangeB value: Object.
	x := newClass value: #LLVMGFChangeX value: a.
	classes addAll: { x. b. a }.
	gf := LLVMGenericFunction named: #changing arity: 1.
	gf
		when: { a } do: [ :each | #a ];
		when: { b } do: [ :each | #b ].
	untouched := LLVMGenericFunction named: #untouched arity: 1.
	untouched when: { b } do: [ :each | #b ].
	self assert: (untouched value: b new) equals: #b.
	untouchedEpoch := untouched epoch.
	self assert: (gf value: x new) equals: #a.
	gf compileDispatcher.
	self assert: (gf value: x new) equals: #a.

	"A change that does not matter keeps the native dispatcher"
	epoch := gf epoch.
	classes addFirst: (newClass value: #LLVMGFChangeY value: x).
	(a << #LLVMGFChangeX
		 slots: { #slot };
		 package: 'LLVM-Orc-Tests-Temp') install.
	self assert: gf epoch equals: epoch.
	self assert: (gf value: x new) equals: #a.

	(b << #LLVMGFChangeX
		 slots: {  };
		 package: 'LLVM-Orc-Tests-Temp') install.
	self assert: (gf value: (Smalltalk globals at: #LLVMGFChangeX) new) equals: #b.
	gf compileDispatcher.
	self assert: (gf value: (Smalltalk globals at: #LLVMGFChangeX) new) equals: #b.
	self assert: untouched epoch equals: untouchedEpoch ] ensure: [
		classes do: [ :each |
			[ each removeFromSystem ] on: Error do: [ :ignore | ] ] ]
]

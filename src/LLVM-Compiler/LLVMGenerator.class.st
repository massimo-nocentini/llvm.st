"
I am a lightweight, GC-safe, pure-Smalltalk state-machine generator produced by `<llvmGenerator>` methods transformed by `LLVMGeneratorPlugin`.

Because my state machine is compiled to ordinary Smalltalk bytecodes (zero VM hooks, zero `thisContext`, zero `StackPage` slicing), I work identically across Pass 1 threaded interpreter, Pass 2 Copy-and-Patch JIT, Pass 3 Offline Whole-Method AOT, live ORC, and WebAssembly, and survive arbitrary GC cycles and image snapshots cleanly.

Example:
```smalltalk
fibonacci: count
	<llvmGenerator>
	| a b next |
	a := 0.
	b := 1.
	1 to: count do: [ :i |
		self yield: a.
		next := a + b.
		a := b.
		b := next ]
```
"
Class {
	#name : 'LLVMGenerator',
	#superclass : 'Object',
	#instVars : [
		'factoryBlock',
		'stepBlock',
		'peeked',
		'hasPeeked',
		'exhausted'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'instance creation' }
LLVMGenerator class >> factoryBlock: aZeroArgBlock [
	"Create a resettable generator whose aZeroArgBlock returns a fresh 1-arg stepBlock `[ :gen | ... ]`."

	^ self new
		  initializeFactoryBlock: aZeroArgBlock;
		  yourself
]

{ #category : 'generators' }
LLVMGenerator class >> iterate: aOneArgBlock from: seedObject [
	"Answer an infinite resettable state-machine generator yielding seedObject, aOneArgBlock value: seedObject, ..."

	<llvmGenerator>
	| current |
	current := seedObject.
	[ true ] whileTrue: [
		self yield: current.
		current := aOneArgBlock value: current ]
]

{ #category : 'generators' }
LLVMGenerator class >> rangeFrom: startNumber to: stopNumber [
	"Answer a resettable state-machine generator yielding startNumber .. stopNumber by 1 without allocating an Interval or Context."

	<llvmGenerator>
	startNumber to: stopNumber do: [ :i | self yield: i ]
]

{ #category : 'generators' }
LLVMGenerator class >> rangeFrom: startNumber to: stopNumber by: stepNumber [
	"Answer a resettable state-machine generator yielding startNumber .. stopNumber by stepNumber without allocating an Interval or Context."

	<llvmGenerator>
	startNumber to: stopNumber by: stepNumber do: [ :i | self yield: i ]
]

{ #category : 'instance creation' }
LLVMGenerator class >> stepBlock: aOneArgBlock [
	"Create a single-use generator backed directly by a 1-arg stepBlock `[ :gen | ... ]`."

	^ self new
		  initializeStepBlock: aOneArgBlock;
		  yourself
]

{ #category : 'converting' }
LLVMGenerator >> asArray [

	^ self upToEnd
]

{ #category : 'testing' }
LLVMGenerator >> atEnd [

	self ensurePeeked.
	^ exhausted
]

{ #category : 'controlling' }
LLVMGenerator >> close [
	"Mark me exhausted and release my active stepBlock (idempotent)."

	exhausted := true.
	hasPeeked := false.
	peeked := nil.
	stepBlock := nil
]

{ #category : 'enumerating' }
LLVMGenerator >> collect: aBlock [

	| out |
	out := OrderedCollection new.
	self do: [ :each | out add: (aBlock value: each) ].
	^ out asArray
]

{ #category : 'accessing' }
LLVMGenerator >> contents [

	^ self upToEnd
]

{ #category : 'enumerating' }
LLVMGenerator >> do: aBlock [

	[ self atEnd ] whileFalse: [ aBlock value: self next ]
]

{ #category : 'initialization' }
LLVMGenerator >> initializeFactoryBlock: aZeroArgBlock [

	factoryBlock := aZeroArgBlock.
	stepBlock := nil.
	peeked := nil.
	hasPeeked := false.
	exhausted := false
]

{ #category : 'initialization' }
LLVMGenerator >> initializeStepBlock: aOneArgBlock [

	factoryBlock := nil.
	stepBlock := aOneArgBlock.
	peeked := nil.
	hasPeeked := false.
	exhausted := false
]

{ #category : 'testing' }
LLVMGenerator >> isExhausted [

	^ self atEnd
]

{ #category : 'converting' }
LLVMGenerator >> lazy [
	"Answer a LazySequence over my elements. When I am an unstepped resettable <llvmGenerator>, the returned LazySequence is re-iterable and opens a fresh generator state machine on each terminal; otherwise it reads me once from my current position."

	| lazySeqClass |
	lazySeqClass := Smalltalk globals
		                at: #LazySequence
		                ifAbsent: [ self error: 'LazySequence is not loaded' ].
	(factoryBlock notNil and: [ stepBlock isNil and: [ hasPeeked not and: [ exhausted not ] ] ])
		ifTrue: [
			^ (lazySeqClass respondsTo: #fromGenerator:)
				  ifTrue: [ lazySeqClass fromGenerator: [ self class factoryBlock: factoryBlock ] ]
				  ifFalse: [ lazySeqClass openingCursor: [ self class factoryBlock: factoryBlock ] ] ].
	^ lazySeqClass fromStream: self
]

{ #category : 'accessing' }
LLVMGenerator >> next [

	^ self nextOr: [ nil ]
]

{ #category : 'accessing' }
LLVMGenerator >> nextOr: absentBlock [

	| val |
	self ensurePeeked.
	exhausted ifTrue: [ ^ absentBlock value ].
	val := peeked.
	peeked := nil.
	hasPeeked := false.
	^ val
]

{ #category : 'accessing' }
LLVMGenerator >> peek [

	self ensurePeeked.
	exhausted ifTrue: [ ^ nil ].
	^ peeked
]

{ #category : 'controlling' }
LLVMGenerator >> reset [

	factoryBlock ifNil: [
		self error: 'This LLVMGenerator was not created with a factoryBlock and cannot be reset' ].
	stepBlock := nil.
	peeked := nil.
	hasPeeked := false.
	exhausted := false
]

{ #category : 'enumerating' }
LLVMGenerator >> select: aBlock [

	| out |
	out := OrderedCollection new.
	self do: [ :each | (aBlock value: each) ifTrue: [ out add: each ] ].
	^ out asArray
]

{ #category : 'enumerating' }
LLVMGenerator >> take: maxCount [

	| out count |
	out := OrderedCollection new: (maxCount max: 0).
	count := 0.
	[ count < maxCount and: [ self atEnd not ] ] whileTrue: [
		out add: self next.
		count := count + 1 ].
	^ out asArray
]

{ #category : 'accessing' }
LLVMGenerator >> upToEnd [

	| out |
	out := OrderedCollection new.
	self do: [ :each | out add: each ].
	^ out asArray
]

{ #category : 'private - protocol' }
LLVMGenerator >> ensurePeeked [

	(exhausted or: [ hasPeeked ]) ifTrue: [ ^ self ].
	stepBlock ifNil: [
		factoryBlock ifNil: [
			self markExhausted.
			^ self ].
		stepBlock := factoryBlock value ].
	stepBlock value: self
]

{ #category : 'private - protocol' }
LLVMGenerator >> markExhausted [

	peeked := nil.
	hasPeeked := false.
	exhausted := true
]

{ #category : 'private - protocol' }
LLVMGenerator >> yieldValue: anObject [

	peeked := anObject.
	hasPeeked := true
]

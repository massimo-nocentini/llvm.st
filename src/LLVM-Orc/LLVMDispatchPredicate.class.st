"
I represent a composable, VM-evaluable Spur64 shape or value predicate attached to a `LLVMGenericDispatch` rule (`rule[4]`).

Argument positions (`pos`) are 0-based across all dispatched positions (`0` = receiver, `1` = first argument, ..., `nargs` = last argument).

Compact Spur64 `Array` encoding shared with `GenericDispatchVM` (`generic_dispatch.inc`) and `LLVMGenericDecisionTreeCompiler`:
- `#(1 pos minBytes)` : `BYTE_SIZE_GE` (`arg:byteSizeAtLeast:`)
- `#(2 pos maxBytes)` : `BYTE_SIZE_LT` (`arg:byteSizeLessThan:`)
- `#(3 pos minSlots)` : `SLOT_SIZE_GE` (`arg:slotSizeAtLeast:`)
- `#(4 pos maxSlots)` : `SLOT_SIZE_LT` (`arg:slotSizeLessThan:`)
- `#(5 pos lo hi)`    : `SMI_RANGE` (`arg:smiBetween:and:`)
- `#(6 pos anObject)` : `VALUE_EQ` (`arg:equals:`)
- `#(7 pos)`          : `NON_EMPTY` (`(LLVMDispatchPredicate arg: pos) nonEmpty` or `argNonEmpty:`)
- `#(8 #(sub1 ...))`  : `AND_ALL` (`&`, flattening nested `&` and enforcing nesting depth <= 4)
"
Class {
	#name : 'LLVMDispatchPredicate',
	#superclass : 'Object',
	#instVars : [
		'spec',
		'weightOverride',
		'pendingArgPos'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> allOf: aPredicateCollection [

	| list |
	(aPredicateCollection isCollection and: [ aPredicateCollection isNotEmpty ]) ifFalse: [
		LLVMGenericDispatchError signal: 'Compound dispatch predicate requires at least one sub-predicate' ].
	list := aPredicateCollection asArray collect: [ :each | self coerce: each ].
	list size = 1 ifTrue: [ ^ list first ].
	^ list allButFirst inject: list first into: [ :acc :next | acc & next ]
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> arg: posInteger [
	"Return a positional predicate builder for 0-based `posInteger`, enabling `(LLVMDispatchPredicate arg: 1) nonEmpty` as well as fluent chained predicate construction."

	self validateArgPosition: posInteger.
	^ self new
		  initializePendingArgPos: posInteger;
		  yourself
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> arg: posInteger byteSizeAtLeast: minBytesInteger [

	self validateArgPosition: posInteger.
	self validateNonNegativeInteger: minBytesInteger named: 'minBytes'.
	^ self fromSpec: { 1. posInteger. minBytesInteger }
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> arg: posInteger byteSizeLessThan: maxBytesInteger [

	self validateArgPosition: posInteger.
	self validateNonNegativeInteger: maxBytesInteger named: 'maxBytes'.
	^ self fromSpec: { 2. posInteger. maxBytesInteger }
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> arg: posInteger equals: anObject [

	self validateArgPosition: posInteger.
	^ self fromSpec: { 6. posInteger. anObject }
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> arg: posInteger slotSizeAtLeast: minSlotsInteger [

	self validateArgPosition: posInteger.
	self validateNonNegativeInteger: minSlotsInteger named: 'minSlots'.
	^ self fromSpec: { 3. posInteger. minSlotsInteger }
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> arg: posInteger slotSizeLessThan: maxSlotsInteger [

	self validateArgPosition: posInteger.
	self validateNonNegativeInteger: maxSlotsInteger named: 'maxSlots'.
	^ self fromSpec: { 4. posInteger. maxSlotsInteger }
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> arg: posInteger smiBetween: loInteger and: hiInteger [

	self validateArgPosition: posInteger.
	((loInteger isKindOf: SmallInteger) and: [ hiInteger isKindOf: SmallInteger ]) ifFalse: [
		LLVMGenericDispatchError signal:
			'smiBetween:and: bounds must be SmallIntegers, got '
			, loInteger printString , ' and ' , hiInteger printString ].
	loInteger <= hiInteger ifFalse: [
		LLVMGenericDispatchError signal:
			'smiBetween:and: requires lo <= hi, got '
			, loInteger printString , ' > ' , hiInteger printString ].
	^ self fromSpec: { 5. posInteger. loInteger. hiInteger }
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> argNonEmpty: posInteger [

	self validateArgPosition: posInteger.
	^ self fromSpec: { 7. posInteger }
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> coerce: aPredicateOrSpecOrNil [

	aPredicateOrSpecOrNil ifNil: [ ^ nil ].
	(aPredicateOrSpecOrNil isKindOf: self) ifTrue: [
		aPredicateOrSpecOrNil asSpecArray ifNil: [
			LLVMGenericDispatchError signal:
				'Incomplete positional LLVMDispatchPredicate (missing predicate condition such as #nonEmpty)' ].
		^ aPredicateOrSpecOrNil ].
	aPredicateOrSpecOrNil isArray ifTrue: [ ^ self fromSpec: aPredicateOrSpecOrNil ].
	LLVMGenericDispatchError signal:
		'Expected LLVMDispatchPredicate or predicate spec Array, got '
		, aPredicateOrSpecOrNil printString
]

{ #category : 'validation' }
LLVMDispatchPredicate class >> depthOfSpec: aSpecArray [

	| kind subs maxSub |
	(aSpecArray isArray and: [ aSpecArray isNotEmpty ]) ifFalse: [
		LLVMGenericDispatchError signal: 'Invalid predicate spec: ' , aSpecArray printString ].
	kind := aSpecArray at: 1.
	(kind isInteger and: [ kind between: 1 and: 8 ]) ifFalse: [
		LLVMGenericDispatchError signal: 'Unknown predicate opcode: ' , kind printString ].
	kind < 8 ifTrue: [ ^ 1 ].
	(aSpecArray size = 2 and: [ (aSpecArray at: 2) isArray and: [ (aSpecArray at: 2) isNotEmpty ] ])
		ifFalse: [
			LLVMGenericDispatchError signal:
				'AND_ALL predicate spec expects #(8 #(subPred1 ...)), got ' , aSpecArray printString ].
	subs := aSpecArray at: 2.
	maxSub := 0.
	subs do: [ :sub | maxSub := maxSub max: (self depthOfSpec: sub) ].
	^ 1 + maxSub
]

{ #category : 'evaluation' }
LLVMDispatchPredicate class >> evaluateSpec: aSpecArray withArguments: argsArray [

	| kind pos arg sz |
	aSpecArray ifNil: [ ^ true ].
	kind := aSpecArray at: 1.
	kind = 8 ifTrue: [
		^ (aSpecArray at: 2) allSatisfy: [ :sub |
			  self evaluateSpec: sub withArguments: argsArray ] ].
	pos := aSpecArray at: 2.
	(pos + 1 <= argsArray size) ifFalse: [ ^ false ].
	arg := argsArray at: pos + 1.
	kind = 1 ifTrue: [
		^ (self isByteIndexableObject: arg) and: [ arg basicSize >= (aSpecArray at: 3) ] ].
	kind = 2 ifTrue: [
		^ (self isByteIndexableObject: arg) and: [ arg basicSize < (aSpecArray at: 3) ] ].
	kind = 3 ifTrue: [
		sz := self logicalIndexableSizeOf: arg.
		^ sz notNil and: [ sz >= (aSpecArray at: 3) ] ].
	kind = 4 ifTrue: [
		sz := self logicalIndexableSizeOf: arg.
		^ sz notNil and: [ sz < (aSpecArray at: 3) ] ].
	kind = 5 ifTrue: [
		^ (thisContext objectClass: arg) == SmallInteger
			  and: [ arg >= (aSpecArray at: 3) and: [ arg <= (aSpecArray at: 4) ] ] ].
	kind = 6 ifTrue: [ ^ arg == (aSpecArray at: 3) ].
	kind = 7 ifTrue: [
		sz := self logicalIndexableSizeOf: arg.
		^ sz notNil and: [ sz > 0 ] ].
	^ false
]

{ #category : 'formatting' }
LLVMDispatchPredicate class >> formatSpec: aSpecArray on: aStream [

	| kind pos |
	aSpecArray ifNil: [
		aStream nextPutAll: 'true'.
		^ self ].
	kind := aSpecArray at: 1.
	kind = 8 ifTrue: [
		(aSpecArray at: 2) withIndexDo: [ :sub :idx |
			idx > 1 ifTrue: [ aStream nextPutAll: ' & ' ].
			(sub isArray and: [ sub first = 8 ])
				ifTrue: [
					aStream nextPut: $(.
					self formatSpec: sub on: aStream.
					aStream nextPut: $) ]
				ifFalse: [ self formatSpec: sub on: aStream ] ].
		^ self ].
	pos := aSpecArray at: 2.
	aStream
		nextPutAll: 'arg[';
		print: pos;
		nextPutAll: '] '.
	kind = 1 ifTrue: [
		aStream
			nextPutAll: 'byteSize >= ';
			print: (aSpecArray at: 3).
		^ self ].
	kind = 2 ifTrue: [
		aStream
			nextPutAll: 'byteSize < ';
			print: (aSpecArray at: 3).
		^ self ].
	kind = 3 ifTrue: [
		aStream
			nextPutAll: 'slotSize >= ';
			print: (aSpecArray at: 3).
		^ self ].
	kind = 4 ifTrue: [
		aStream
			nextPutAll: 'slotSize < ';
			print: (aSpecArray at: 3).
		^ self ].
	kind = 5 ifTrue: [
		aStream
			nextPutAll: 'smiBetween ';
			print: (aSpecArray at: 3);
			nextPutAll: ' and ';
			print: (aSpecArray at: 4).
		^ self ].
	kind = 6 ifTrue: [
		aStream nextPutAll: '== '.
		self formatValueSafely: (aSpecArray at: 3) on: aStream.
		^ self ].
	kind = 7 ifTrue: [
		aStream nextPutAll: 'nonEmpty'.
		^ self ]
]

{ #category : 'formatting' }
LLVMDispatchPredicate class >> formatValueSafely: anObject on: aStream [
	"Format anObject without sending #printOn: to ProtoObject proxies that do not inherit from Object."

	| cls |
	anObject == nil ifTrue: [
		aStream nextPutAll: 'nil'.
		^ self ].
	anObject == true ifTrue: [
		aStream nextPutAll: 'true'.
		^ self ].
	anObject == false ifTrue: [
		aStream nextPutAll: 'false'.
		^ self ].
	cls := thisContext objectClass: anObject.
	(cls == Object or: [ cls inheritsFrom: Object ])
		ifTrue: [
			[ aStream print: anObject ]
				on: Error
				do: [
					aStream
						nextPut: $<;
						nextPutAll: (cls name ifNil: [ 'Object' ]) asString;
						nextPut: $> ] ]
		ifFalse: [
			aStream
				nextPut: $<;
				nextPutAll: (cls name ifNil: [ 'ProtoObject' ]) asString;
				nextPut: $> ]
]

{ #category : 'instance creation' }
LLVMDispatchPredicate class >> fromSpec: aSpecArray [

	self validateSpec: aSpecArray arity: nil.
	^ self new
		  initializeWithSpec: aSpecArray;
		  yourself
]

{ #category : 'evaluation' }
LLVMDispatchPredicate class >> isByteIndexableObject: anObject [
	"Spur64 byte-indexable objects have format 16..23 (excluding immediates and CompiledMethod 24..31). Uses mirror primitives for ProtoObject proxy safety."

	| instSpec |
	(LLVMAOTRuntimeABI isImmediateObject: anObject) ifTrue: [ ^ false ].
	instSpec := (thisContext objectClass: anObject) instSpec.
	^ instSpec between: 16 and: 23
]

{ #category : 'evaluation' }
LLVMDispatchPredicate class >> logicalIndexableSizeOf: anObject [
	"Answer the logical indexable element count for Spur64 variable-sized objects (fmt 2..4, 9..23), or nil for immediates, fixed-size objects (fmt 0, 1, 5), and CompiledMethods (fmt >= 24). Uses mirror primitives for ProtoObject proxy safety."

	| instSpec |
	(LLVMAOTRuntimeABI isImmediateObject: anObject) ifTrue: [ ^ nil ].
	instSpec := (thisContext objectClass: anObject) instSpec.
	((instSpec between: 2 and: 4) or: [ instSpec between: 9 and: 23 ]) ifFalse: [ ^ nil ].
	^ thisContext objectSize: anObject
]

{ #category : 'comparing' }
LLVMDispatchPredicate class >> spec: specA identicalTo: specB [
	"Compare two canonical predicate spec Arrays, using object identity (==) for VALUE_EQ (opcode 6) expected values."

	| kind subsA subsB |
	specA == specB ifTrue: [ ^ true ].
	(specA isNil or: [ specB isNil ]) ifTrue: [ ^ false ].
	(specA isArray and: [ specB isArray and: [ specA size = specB size ] ]) ifFalse: [ ^ false ].
	kind := specA at: 1.
	kind = (specB at: 1) ifFalse: [ ^ false ].
	kind = 8 ifTrue: [
		subsA := specA at: 2.
		subsB := specB at: 2.
		subsA size = subsB size ifFalse: [ ^ false ].
		1 to: subsA size do: [ :i |
			(self spec: (subsA at: i) identicalTo: (subsB at: i)) ifFalse: [ ^ false ] ].
		^ true ].
	kind = 6 ifTrue: [
		^ (specA at: 2) = (specB at: 2) and: [ (specA at: 3) == (specB at: 3) ] ].
	^ specA = specB
]

{ #category : 'comparing' }
LLVMDispatchPredicate class >> specHashFor: aSpecArray [

	| kind h target idHash |
	aSpecArray ifNil: [ ^ 0 ].
	kind := aSpecArray at: 1.
	kind = 8 ifTrue: [
		h := 8 hash.
		(aSpecArray at: 2) do: [ :sub | h := h bitXor: (self specHashFor: sub) ].
		^ h ].
	kind = 6 ifTrue: [
		target := aSpecArray at: 3.
		idHash := target == nil
			          ifTrue: [ 0 ]
			          ifFalse: [
				          (LLVMAOTRuntimeABI immediateOopFor: target) ifNil: [
					          (Object >> #basicIdentityHash)
						          valueWithReceiver: target
						          arguments: #(  ) ] ].
		^ (6 hash bitXor: (aSpecArray at: 2) hash) bitXor: idHash ].
	^ aSpecArray hash
]

{ #category : 'constants' }
LLVMDispatchPredicate class >> maxPredicateDepth [

	^ 4
]

{ #category : 'evaluation' }
LLVMDispatchPredicate class >> specificityWeightOfSpec: aSpecArray [

	| kind |
	aSpecArray ifNil: [ ^ 0 ].
	kind := aSpecArray at: 1.
	(kind between: 1 and: 4) ifTrue: [ ^ 2 ].
	kind = 5 ifTrue: [ ^ 3 ].
	kind = 6 ifTrue: [ ^ 4 ].
	kind = 7 ifTrue: [ ^ 1 ].
	kind = 8 ifTrue: [
		^ (aSpecArray at: 2) inject: 0 into: [ :sum :sub |
			  sum + (self specificityWeightOfSpec: sub) ] ].
	^ 1
]

{ #category : 'validation' }
LLVMDispatchPredicate class >> validateArgPosition: posInteger [

	(posInteger isInteger and: [ posInteger >= 0 ]) ifFalse: [
		LLVMGenericDispatchError signal:
			'Predicate argument position must be a non-negative 0-based integer, got '
			, posInteger printString ]
]

{ #category : 'validation' }
LLVMDispatchPredicate class >> validateNonNegativeInteger: anInteger named: aNameString [

	(anInteger isInteger and: [ anInteger >= 0 ]) ifFalse: [
		LLVMGenericDispatchError signal:
			'Predicate ' , aNameString , ' must be a non-negative integer, got '
			, anInteger printString ]
]

{ #category : 'validation' }
LLVMDispatchPredicate class >> validateSpec: aSpecArray arity: arityOrNil [

	| depth |
	depth := self depthOfSpec: aSpecArray.
	depth <= self maxPredicateDepth ifFalse: [
		LLVMGenericDispatchError signal:
			'Dispatch predicate nesting depth ' , depth asString
			, ' exceeds maximum depth ' , self maxPredicateDepth asString ].
	self validateSpecLeafFields: aSpecArray arity: arityOrNil
]

{ #category : 'validation' }
LLVMDispatchPredicate class >> validateSpecLeafFields: aSpecArray arity: arityOrNil [

	| kind pos |
	kind := aSpecArray at: 1.
	kind = 8 ifTrue: [
		(aSpecArray at: 2) do: [ :sub | self validateSpecLeafFields: sub arity: arityOrNil ].
		^ self ].
	aSpecArray size >= 2 ifFalse: [
		LLVMGenericDispatchError signal: 'Malformed predicate spec: ' , aSpecArray printString ].
	pos := aSpecArray at: 2.
	self validateArgPosition: pos.
	(arityOrNil notNil and: [ pos >= arityOrNil ]) ifTrue: [
		LLVMGenericDispatchError signal:
			'Predicate argument position ' , pos asString
			, ' is out of range for generic arity ' , arityOrNil asString ].
	(kind between: 1 and: 4) ifTrue: [
		aSpecArray size = 3 ifFalse: [
			LLVMGenericDispatchError signal: 'Size predicate expects 3 elements: ' , aSpecArray printString ].
		self validateNonNegativeInteger: (aSpecArray at: 3) named: 'threshold'.
		^ self ].
	kind = 5 ifTrue: [
		aSpecArray size = 4 ifFalse: [
			LLVMGenericDispatchError signal: 'SMI_RANGE predicate expects 4 elements: ' , aSpecArray printString ].
		(((aSpecArray at: 3) isKindOf: SmallInteger) and: [
			 ((aSpecArray at: 4) isKindOf: SmallInteger) and: [
				 (aSpecArray at: 3) <= (aSpecArray at: 4) ] ]) ifFalse: [
			LLVMGenericDispatchError signal: 'Invalid SMI_RANGE bounds in ' , aSpecArray printString ].
		^ self ].
	kind = 6 ifTrue: [
		aSpecArray size = 3 ifFalse: [
			LLVMGenericDispatchError signal: 'VALUE_EQ predicate expects 3 elements: ' , aSpecArray printString ].
		^ self ].
	kind = 7 ifTrue: [
		aSpecArray size = 2 ifFalse: [
			LLVMGenericDispatchError signal: 'NON_EMPTY predicate expects 2 elements: ' , aSpecArray printString ] ]
]

{ #category : 'composing' }
LLVMDispatchPredicate >> & anotherPredicate [
	"Compose self and anotherPredicate into an AND_ALL predicate #(8 #(sub1 sub2 ...)), flattening nested top-level AND_ALL nodes, preserving any custom specificityWeight overrides, and enforcing depth <= 4."

	| left right leftSubs rightSubs combined res combinedWeight |
	left := self class coerce: self.
	right := self class coerce: anotherPredicate.
	leftSubs := left kind = 8
		            ifTrue: [ left asSpecArray at: 2 ]
		            ifFalse: [ { left asSpecArray } ].
	rightSubs := right kind = 8
		             ifTrue: [ right asSpecArray at: 2 ]
		             ifFalse: [ { right asSpecArray } ].
	combined := {
		            8.
		            (leftSubs , rightSubs) asArray }.
	res := self class fromSpec: combined.
	combinedWeight := left specificityWeight + right specificityWeight.
	combinedWeight ~= (self class specificityWeightOfSpec: combined) ifTrue: [
		res specificityWeight: combinedWeight ].
	^ res
]

{ #category : 'comparing' }
LLVMDispatchPredicate >> = anObject [

	self == anObject ifTrue: [ ^ true ].
	(thisContext objectClass: anObject) == self class ifFalse: [ ^ false ].
	^ (self class spec: spec identicalTo: anObject asSpecArray)
		  and: [ self specificityWeight = anObject specificityWeight ]
]

{ #category : 'composing' }
LLVMDispatchPredicate >> and: anotherPredicate [

	^ self & anotherPredicate
]

{ #category : 'converting' }
LLVMDispatchPredicate >> asSpecArray [

	^ spec
]

{ #category : 'fluent positional building' }
LLVMDispatchPredicate >> byteSizeAtLeast: minBytesInteger [

	^ self class arg: self requirePendingArgPos byteSizeAtLeast: minBytesInteger
]

{ #category : 'fluent positional building' }
LLVMDispatchPredicate >> byteSizeLessThan: maxBytesInteger [

	^ self class arg: self requirePendingArgPos byteSizeLessThan: maxBytesInteger
]

{ #category : 'accessing' }
LLVMDispatchPredicate >> depth [

	^ self class depthOfSpec: spec
]

{ #category : 'fluent positional building' }
LLVMDispatchPredicate >> equals: anObject [

	^ self class arg: self requirePendingArgPos equals: anObject
]

{ #category : 'evaluating' }
LLVMDispatchPredicate >> evaluateWithArguments: argsArray [

	^ self class evaluateSpec: spec withArguments: argsArray
]

{ #category : 'comparing' }
LLVMDispatchPredicate >> hash [

	^ (self class specHashFor: spec) bitXor: self specificityWeight hash
]

{ #category : 'initialization' }
LLVMDispatchPredicate >> initializePendingArgPos: posInteger [

	spec := nil.
	weightOverride := nil.
	pendingArgPos := posInteger
]

{ #category : 'initialization' }
LLVMDispatchPredicate >> initializeWithSpec: aSpecArray [

	spec := aSpecArray.
	weightOverride := nil.
	pendingArgPos := nil
]

{ #category : 'accessing' }
LLVMDispatchPredicate >> kind [

	^ spec at: 1
]

{ #category : 'fluent positional building' }
LLVMDispatchPredicate >> nonEmpty [

	^ self class argNonEmpty: self requirePendingArgPos
]

{ #category : 'printing' }
LLVMDispatchPredicate >> printOn: aStream [

	spec ifNil: [
		aStream
			nextPutAll: 'arg[';
			print: pendingArgPos;
			nextPut: $].
		^ self ].
	self class formatSpec: spec on: aStream
]

{ #category : 'private' }
LLVMDispatchPredicate >> requirePendingArgPos [

	pendingArgPos ifNil: [
		LLVMGenericDispatchError signal: 'Predicate is already finalized: ' , self printString ].
	^ pendingArgPos
]

{ #category : 'fluent positional building' }
LLVMDispatchPredicate >> slotSizeAtLeast: minSlotsInteger [

	^ self class arg: self requirePendingArgPos slotSizeAtLeast: minSlotsInteger
]

{ #category : 'fluent positional building' }
LLVMDispatchPredicate >> slotSizeLessThan: maxSlotsInteger [

	^ self class arg: self requirePendingArgPos slotSizeLessThan: maxSlotsInteger
]

{ #category : 'fluent positional building' }
LLVMDispatchPredicate >> smiBetween: loInteger and: hiInteger [

	^ self class arg: self requirePendingArgPos smiBetween: loInteger and: hiInteger
]

{ #category : 'accessing' }
LLVMDispatchPredicate >> spec [

	^ spec
]

{ #category : 'accessing' }
LLVMDispatchPredicate >> specificityWeight [

	^ weightOverride ifNil: [ self class specificityWeightOfSpec: spec ]
]

{ #category : 'accessing' }
LLVMDispatchPredicate >> specificityWeight: aPositiveSmallInteger [

	((aPositiveSmallInteger isKindOf: SmallInteger) and: [ aPositiveSmallInteger >= 1 ]) ifFalse: [
		LLVMGenericDispatchError signal:
			'Predicate specificityWeight must be a positive SmallInteger, got '
			, aPositiveSmallInteger printString ].
	weightOverride := aPositiveSmallInteger
]

{ #category : 'validation' }
LLVMDispatchPredicate >> validateForArity: anArityInteger [

	self class validateSpec: spec arity: anArityInteger
]

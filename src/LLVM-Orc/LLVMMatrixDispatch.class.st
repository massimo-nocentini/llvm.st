"
I install and uninstall VM-native multiple-dispatch matrix operations (`#matMul:`, `#matTranspose`, `#matVecMul:`) on `ArrayedCollection` (`Float32Array` & `Float64Array`) and `LLVMMatrix` using `LLVMGenericDispatch` (`GenericDispatchVM`) and `LLVMDispatchPredicate` shape predicates (`slotSizeAtLeast:` / `slotSizeLessThan:`).

Shape-predicated fast paths:
- `(Float32Array, Float32Array)` / `(Float64Array, Float64Array)` with exact `slotSize` `4` (`2x2`), `9` (`3x3`), and `16` (`4x4`) route directly to `primitiveMat2x2/3x3/4x4MulF32/F64`;
- General square `n*n` `Float32Array` / `Float64Array` pairs route to `primitiveGemmF32/F64`, and mixed `(Float32Array, Float64Array)` / `(Float64Array, Float32Array)` pairs promote cleanly to `Float64Array` via `primitiveGemmF64`;
- `#matTranspose` routes `16`-slot buffers directly to `primitiveMat4x4TransposeF32/F64` and general square `n*n` buffers to `primitiveMatTransposeF32/F64`;
- `#matVecMul:` routes `(16, 4)` directly to `primitiveMat4x4VecMulF32/F64` and general `(n*n, n)` (including mixed `F32 x F64`) cleanly.
"
Class {
	#name : 'LLVMMatrixDispatch',
	#superclass : 'Object',
	#classVars : [
		'Installed',
		'InstalledTargets'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'compiling - orc' }
LLVMMatrixDispatch class >> compileNativeDispatchers [
	"Compile native LLVM 23 ORC decision trees for all installed matrix generic selectors. Answers the count of selectors compiled to native ORC."

	| count |
	self isInstalled ifFalse: [ self install ].
	count := 0.
	self installedTargets do: [ :pair |
		(LLVMGenericDispatch
			 compileNativeDispatcherFor: pair value
			 on: pair key
			 optLevel: 2) ifTrue: [ count := count + 1 ] ].
	^ count
]

{ #category : 'private - predicates' }
LLVMMatrixDispatch class >> exactPairSlotPredicateSlot0: slots0Integer slot1: slots1Integer weight: weightInteger [

	| pred |
	pred := ((LLVMDispatchPredicate arg: 0 slotSizeAtLeast: slots0Integer)
	         & (LLVMDispatchPredicate arg: 0 slotSizeLessThan: slots0Integer + 1))
	        & ((LLVMDispatchPredicate arg: 1 slotSizeAtLeast: slots1Integer)
	           & (LLVMDispatchPredicate arg: 1 slotSizeLessThan: slots1Integer + 1)).
	pred specificityWeight: weightInteger.
	^ pred
]

{ #category : 'private - predicates' }
LLVMMatrixDispatch class >> exactSlotPredicateArg: posInteger slotCount: slotsInteger weight: weightInteger [

	| pred |
	pred := (LLVMDispatchPredicate arg: posInteger slotSizeAtLeast: slotsInteger)
	        & (LLVMDispatchPredicate arg: posInteger slotSizeLessThan: slotsInteger + 1).
	pred specificityWeight: weightInteger.
	^ pred
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatMulF32: aF32 with: bF32 [

	| len n out |
	len := aF32 size.
	len = bF32 size ifFalse: [
		Error signal:
			'matMul: square buffer size mismatch: ' , len asString , ' vs ' , bF32 size asString ].
	n := self squareDimensionForLength: len.
	out := Float32Array new: len.
	^ LLVMMatrix
		  primGemmF32C: out
		  a: aF32
		  b: bF32
		  m: n
		  n: n
		  k: n
		  alpha: 1.0
		  beta: 0.0
		  transA: false
		  transB: false
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatMulF64: aF64 with: bF64 [

	| len n out |
	len := aF64 size.
	len = bF64 size ifFalse: [
		Error signal:
			'matMul: square buffer size mismatch: ' , len asString , ' vs ' , bF64 size asString ].
	n := self squareDimensionForLength: len.
	out := Float64Array new: len.
	^ LLVMMatrix
		  primGemmF64C: out
		  a: aF64
		  b: bF64
		  m: n
		  n: n
		  k: n
		  alpha: 1.0
		  beta: 0.0
		  transA: false
		  transB: false
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatMulMixedToF64: aArr with: bArr [

	| a64 b64 |
	a64 := (aArr isKindOf: Float64Array)
		       ifTrue: [ aArr ]
		       ifFalse: [ LLVMMatrix copyFloat32ToFloat64: aArr ].
	b64 := (bArr isKindOf: Float64Array)
		       ifTrue: [ bArr ]
		       ifFalse: [ LLVMMatrix copyFloat32ToFloat64: bArr ].
	^ self generalMatMulF64: a64 with: b64
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatTransposeF32: aF32 [

	| len n out |
	len := aF32 size.
	n := self squareDimensionForLength: len.
	out := Float32Array new: len.
	^ LLVMMatrix
		  primMatTransposeF32Out: out
		  a: aF32
		  rows: n
		  cols: n
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatTransposeF64: aF64 [

	| len n out |
	len := aF64 size.
	n := self squareDimensionForLength: len.
	out := Float64Array new: len.
	^ LLVMMatrix
		  primMatTransposeF64Out: out
		  a: aF64
		  rows: n
		  cols: n
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatVecMulF32: matF32 vec: vecF32 [

	| n mat |
	n := self squareDimensionForLength: matF32 size.
	vecF32 size = n ifFalse: [
		Error signal:
			'matVecMul: vector length (' , vecF32 size asString
			, ') does not match matrix dimension (' , n asString , ')' ].
	mat := LLVMMatrix rows: n cols: n data: matF32.
	^ mat transformVector: vecF32 into: (Float32Array new: n)
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatVecMulF64: matF64 vec: vecF64 [

	| n mat |
	n := self squareDimensionForLength: matF64 size.
	vecF64 size = n ifFalse: [
		Error signal:
			'matVecMul: vector length (' , vecF64 size asString
			, ') does not match matrix dimension (' , n asString , ')' ].
	mat := LLVMMatrix rows: n cols: n data: matF64.
	^ mat transformVector: vecF64 into: (Float64Array new: n)
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> generalMatVecMulMixedToF64: matArr vec: vecArr [

	| m64 v64 |
	m64 := (matArr isKindOf: Float64Array)
		       ifTrue: [ matArr ]
		       ifFalse: [ LLVMMatrix copyFloat32ToFloat64: matArr ].
	v64 := (vecArr isKindOf: Float64Array)
		       ifTrue: [ vecArr ]
		       ifFalse: [ LLVMMatrix copyFloat32ToFloat64: vecArr ].
	^ self generalMatVecMulF64: m64 vec: v64
]

{ #category : 'lifecycle' }
LLVMMatrixDispatch class >> install [

	| priorOwned newlyDefined completed |
	self isInstalled ifTrue: [ ^ self ].
	priorOwned := OrderedCollection new.
	InstalledTargets ifNotNil: [ :prev |
		prev do: [ :pair |
			((LLVMGenericDispatch entryFor: pair value on: pair key) notNil and: [
				 (priorOwned includes: pair) not ]) ifTrue: [ priorOwned add: pair ] ] ].
	Installed := false.
	InstalledTargets := nil.
	newlyDefined := OrderedCollection new.
	completed := false.
	[
		self installMatMulOnArrayedCollectionTracking: newlyDefined.
		self installMatTransposeOnArrayedCollectionTracking: newlyDefined.
		self installMatVecMulOnArrayedCollectionTracking: newlyDefined.
		self installOnLLVMMatrixTracking: newlyDefined.
		priorOwned do: [ :pair |
			(newlyDefined includes: pair) ifFalse: [ newlyDefined addFirst: pair ] ].
		InstalledTargets := newlyDefined.
		Installed := true.
		completed := true ]
		ensure: [
			completed ifFalse: [
				Installed := false.
				InstalledTargets := priorOwned isEmpty
					                    ifTrue: [ nil ]
					                    ifFalse: [ priorOwned ].
				newlyDefined reverseDo: [ :pair |
					[ LLVMGenericDispatch undefine: pair value on: pair key ]
						on: Error
						do: [ :ignore | ] ] ] ].
	^ self
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> allExpectedTargetsPresent [

	^ self expectedTargets allSatisfy: [ :pair |
		  (LLVMGenericDispatch entryFor: pair value on: pair key) notNil ]
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> defineOwned: aSelector on: anOwnerClass tracking: newlyDefinedList [

	| existed |
	existed := (LLVMGenericDispatch entryFor: aSelector on: anOwnerClass) notNil.
	LLVMGenericDispatch define: aSelector on: anOwnerClass policy: #symmetric.
	existed ifFalse: [ newlyDefinedList add: anOwnerClass -> aSelector ]
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> expectedTargets [

	^ {
		  (ArrayedCollection -> #matMul:).
		  (ArrayedCollection -> #matTranspose).
		  (ArrayedCollection -> #matVecMul:).
		  (LLVMMatrix -> #matMul:).
		  (LLVMMatrix -> #matTranspose).
		  (LLVMMatrix -> #matVecMul:) }
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installMatMulOnArrayedCollection [

	self installMatMulOnArrayedCollectionTracking:
		(InstalledTargets ifNil: [ InstalledTargets := OrderedCollection new ])
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installMatMulOnArrayedCollectionTracking: targetList [

	| owner |
	owner := ArrayedCollection.
	self defineOwned: #matMul: on: owner tracking: targetList.

	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float32Array. Float32Array }
		where: (self exactPairSlotPredicateSlot0: 4 slot1: 4 weight: 10)
		compile: 'matMul: b ^ LLVMMatrix primMat2x2MulF32Out: (Float32Array new: 4) a: self b: b'.
	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float32Array. Float32Array }
		where: (self exactPairSlotPredicateSlot0: 9 slot1: 9 weight: 12)
		compile: 'matMul: b ^ LLVMMatrix primMat3x3MulF32Out: (Float32Array new: 9) a: self b: b'.
	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float32Array. Float32Array }
		where: (self exactPairSlotPredicateSlot0: 16 slot1: 16 weight: 16)
		compile: 'matMul: b ^ LLVMMatrix primMat4x4MulF32Out: (Float32Array new: 16) a: self b: b'.
	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float32Array. Float32Array }
		compile: 'matMul: b ^ LLVMMatrixDispatch generalMatMulF32: self with: b'.

	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float64Array. Float64Array }
		where: (self exactPairSlotPredicateSlot0: 4 slot1: 4 weight: 10)
		compile: 'matMul: b ^ LLVMMatrix primMat2x2MulF64Out: (Float64Array new: 4) a: self b: b'.
	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float64Array. Float64Array }
		where: (self exactPairSlotPredicateSlot0: 9 slot1: 9 weight: 12)
		compile: 'matMul: b ^ LLVMMatrix primMat3x3MulF64Out: (Float64Array new: 9) a: self b: b'.
	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float64Array. Float64Array }
		where: (self exactPairSlotPredicateSlot0: 16 slot1: 16 weight: 16)
		compile: 'matMul: b ^ LLVMMatrix primMat4x4MulF64Out: (Float64Array new: 16) a: self b: b'.
	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float64Array. Float64Array }
		compile: 'matMul: b ^ LLVMMatrixDispatch generalMatMulF64: self with: b'.

	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float32Array. Float64Array }
		compile: 'matMul: b ^ LLVMMatrixDispatch generalMatMulMixedToF64: self with: b'.
	LLVMGenericDispatch
		for: #matMul:
		on: owner
		whenExact: { Float64Array. Float32Array }
		compile: 'matMul: b ^ LLVMMatrixDispatch generalMatMulMixedToF64: self with: b'
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installMatTransposeOnArrayedCollection [

	self installMatTransposeOnArrayedCollectionTracking:
		(InstalledTargets ifNil: [ InstalledTargets := OrderedCollection new ])
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installMatTransposeOnArrayedCollectionTracking: targetList [

	| owner |
	owner := ArrayedCollection.
	self defineOwned: #matTranspose on: owner tracking: targetList.

	LLVMGenericDispatch
		for: #matTranspose
		on: owner
		whenExact: { Float32Array }
		where: (self exactSlotPredicateArg: 0 slotCount: 16 weight: 10)
		compile: 'matTranspose ^ LLVMMatrix primMat4x4TransposeF32Out: (Float32Array new: 16) a: self'.
	LLVMGenericDispatch
		for: #matTranspose
		on: owner
		whenExact: { Float32Array }
		compile: 'matTranspose ^ LLVMMatrixDispatch generalMatTransposeF32: self'.

	LLVMGenericDispatch
		for: #matTranspose
		on: owner
		whenExact: { Float64Array }
		where: (self exactSlotPredicateArg: 0 slotCount: 16 weight: 10)
		compile: 'matTranspose ^ LLVMMatrix primMat4x4TransposeF64Out: (Float64Array new: 16) a: self'.
	LLVMGenericDispatch
		for: #matTranspose
		on: owner
		whenExact: { Float64Array }
		compile: 'matTranspose ^ LLVMMatrixDispatch generalMatTransposeF64: self'
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installMatVecMulOnArrayedCollection [

	self installMatVecMulOnArrayedCollectionTracking:
		(InstalledTargets ifNil: [ InstalledTargets := OrderedCollection new ])
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installMatVecMulOnArrayedCollectionTracking: targetList [

	| owner |
	owner := ArrayedCollection.
	self defineOwned: #matVecMul: on: owner tracking: targetList.

	LLVMGenericDispatch
		for: #matVecMul:
		on: owner
		whenExact: { Float32Array. Float32Array }
		where: (self exactPairSlotPredicateSlot0: 16 slot1: 4 weight: 12)
		compile: 'matVecMul: v ^ LLVMMatrix primMat4x4VecMulF32Out: (Float32Array new: 4) mat: self vec: v'.
	LLVMGenericDispatch
		for: #matVecMul:
		on: owner
		whenExact: { Float32Array. Float32Array }
		compile: 'matVecMul: v ^ LLVMMatrixDispatch generalMatVecMulF32: self vec: v'.

	LLVMGenericDispatch
		for: #matVecMul:
		on: owner
		whenExact: { Float64Array. Float64Array }
		where: (self exactPairSlotPredicateSlot0: 16 slot1: 4 weight: 12)
		compile: 'matVecMul: v ^ LLVMMatrix primMat4x4VecMulF64Out: (Float64Array new: 4) mat: self vec: v'.
	LLVMGenericDispatch
		for: #matVecMul:
		on: owner
		whenExact: { Float64Array. Float64Array }
		compile: 'matVecMul: v ^ LLVMMatrixDispatch generalMatVecMulF64: self vec: v'.

	LLVMGenericDispatch
		for: #matVecMul:
		on: owner
		whenExact: { Float32Array. Float64Array }
		compile: 'matVecMul: v ^ LLVMMatrixDispatch generalMatVecMulMixedToF64: self vec: v'.
	LLVMGenericDispatch
		for: #matVecMul:
		on: owner
		whenExact: { Float64Array. Float32Array }
		compile: 'matVecMul: v ^ LLVMMatrixDispatch generalMatVecMulMixedToF64: self vec: v'
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installOnLLVMMatrix [

	self installOnLLVMMatrixTracking:
		(InstalledTargets ifNil: [ InstalledTargets := OrderedCollection new ])
]

{ #category : 'private - installation' }
LLVMMatrixDispatch class >> installOnLLVMMatrixTracking: targetList [

	self defineOwned: #matMul: on: LLVMMatrix tracking: targetList.
	LLVMGenericDispatch
		for: #matMul:
		on: LLVMMatrix
		when: { LLVMMatrix. LLVMMatrix }
		compile: 'matMul: other ^ self multiplyBy: other'.

	self defineOwned: #matTranspose on: LLVMMatrix tracking: targetList.
	LLVMGenericDispatch
		for: #matTranspose
		on: LLVMMatrix
		when: { LLVMMatrix }
		compile: 'matTranspose ^ self transpose'.

	self defineOwned: #matVecMul: on: LLVMMatrix tracking: targetList.
	LLVMGenericDispatch
		for: #matVecMul:
		on: LLVMMatrix
		when: { LLVMMatrix. ArrayedCollection }
		compile: 'matVecMul: vec ^ self transformVector: vec'.
	LLVMGenericDispatch
		for: #matVecMul:
		on: LLVMMatrix
		when: { LLVMMatrix. LLVMMatrix }
		compile: 'matVecMul: vec ^ self transformVector: vec'
]

{ #category : 'accessing' }
LLVMMatrixDispatch class >> installedTargets [

	^ InstalledTargets
		  ifNil: [ #(  ) ]
		  ifNotNil: [ InstalledTargets asArray ]
]

{ #category : 'testing' }
LLVMMatrixDispatch class >> isInstalled [

	^ Installed == true and: [
		  InstalledTargets notNil and: [
			  InstalledTargets isNotEmpty and: [ self allExpectedTargetsPresent ] ] ]
]

{ #category : 'private - kernels' }
LLVMMatrixDispatch class >> squareDimensionForLength: lengthInteger [

	^ LLVMMatrix squareDimensionForLength: lengthInteger
]

{ #category : 'lifecycle' }
LLVMMatrixDispatch class >> uninstall [

	| targets |
	targets := InstalledTargets.
	InstalledTargets := nil.
	Installed := false.
	(targets isNil or: [ targets isEmpty ]) ifTrue: [ ^ false ].
	targets reverseDo: [ :pair |
		[ LLVMGenericDispatch undefine: pair value on: pair key ]
			on: Error
			do: [ :ignore | ] ].
	^ true
]

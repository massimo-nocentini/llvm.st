"
I am a lightweight column-major dense matrix wrapper over Spur64 `Float32Array` (`#f32`) or `Float64Array` (`#f64`).

Element `(row, col)` (1-based: `1 <= row <= rows`, `1 <= col <= cols`) is stored at 1-based flat index `(col - 1) * rows + row`, matching `@llvm.matrix.column.major.load`, `@llvm.matrix.column.major.store`, BLAS, OpenGL, and Cairo.

When `pharo-vm`'s built-in `'MatrixVM'` module is available, my operations dispatch directly to single-source `@llvm.matrix.*` native/WebAssembly SIMD primitives (`primitiveMat2x2/3x3/4x4Mul*`, `primitiveMat4x4Transpose*`, `primitiveMat4x4VecMul*`, `primitiveMatTranspose*`, `primitiveGemmF32/F64`) and otherwise fall back transparently to pure-Smalltalk IEEE-754 single/double precision arithmetic with identical validation semantics.

The two ways validate alike, but the elements of a matrix product can differ in their last bits when 8 or more products are added up per element (`k >= 8`): the primitive adds them in groups of four inside a 4x4 tile, the fallback one after the other. Compare such results with a tolerance. `LLVMMatrixTest>>#testGemmFallbackDiffersOnlyInRounding` shows by how much.
"
Class {
	#name : 'LLVMMatrix',
	#superclass : 'Object',
	#instVars : [
		'rows',
		'cols',
		'data'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'private - validation' }
LLVMMatrix class >> coerceBooleanFlag: anObject named: aNameString [

	(anObject == true or: [ anObject == 1 ]) ifTrue: [ ^ true ].
	(anObject == false or: [ anObject == 0 ]) ifTrue: [ ^ false ].
	Error signal:
		'Expected Boolean or 0/1 flag for ' , aNameString , ', got '
		, anObject printString
]

{ #category : 'private - validation' }
LLVMMatrix class >> coerceScalarFloat: aNumber named: aNameString [

	aNumber isNumber ifFalse: [
		Error signal:
			'Expected numeric scalar for ' , aNameString , ', got '
			, aNumber printString ].
	^ aNumber asFloat
]

{ #category : 'private - conversion' }
LLVMMatrix class >> copyFloat32ToFloat64: aFloat32Array [

	| n out |
	n := aFloat32Array size.
	out := Float64Array new: n.
	1 to: n do: [ :i | out at: i put: (aFloat32Array at: i) asFloat ].
	^ out
]

{ #category : 'instance creation' }
LLVMMatrix class >> f32Rows: rowsInteger cols: colsInteger [

	self validatePositiveDimension: rowsInteger named: 'rows'.
	self validatePositiveDimension: colsInteger named: 'cols'.
	^ self
		  rows: rowsInteger
		  cols: colsInteger
		  data: (Float32Array new: rowsInteger * colsInteger)
]

{ #category : 'instance creation' }
LLVMMatrix class >> f64Rows: rowsInteger cols: colsInteger [

	self validatePositiveDimension: rowsInteger named: 'rows'.
	self validatePositiveDimension: colsInteger named: 'cols'.
	^ self
		  rows: rowsInteger
		  cols: colsInteger
		  data: (Float64Array new: rowsInteger * colsInteger)
]

{ #category : 'private - fallbacks' }
LLVMMatrix class >> fallbackGemmF32C: cF32 a: aF32 b: bF32 m: mInt n: nInt k: kInt alpha: alphaNum beta: betaNum transA: transAFlag transB: transBFlag [

	| ta tb alphaF betaF scratch round32 alpha32 beta32 betaZero |
	((mInt isInteger and: [ mInt >= 0 ]) and: [
		 (nInt isInteger and: [ nInt >= 0 ]) and: [
			 kInt isInteger and: [ kInt >= 0 ] ] ]) ifFalse: [
		Error signal: 'GEMM dimensions m, n, k must be non-negative integers' ].
	ta := self coerceBooleanFlag: transAFlag named: 'transA'.
	tb := self coerceBooleanFlag: transBFlag named: 'transB'.
	alphaF := self coerceScalarFloat: alphaNum named: 'alpha'.
	betaF := self coerceScalarFloat: betaNum named: 'beta'.
	self
		validateBuffer: cF32
		isF32: true
		minSize: mInt * nInt
		writable: true
		named: 'c'.
	self
		validateBuffer: aF32
		isF32: true
		minSize: mInt * kInt
		writable: false
		named: 'a'.
	self
		validateBuffer: bF32
		isF32: true
		minSize: kInt * nInt
		writable: false
		named: 'b'.
	(cF32 == aF32 or: [ cF32 == bF32 ]) ifTrue: [
		Error signal: 'GEMM output matrix C cannot alias input A or B' ].

	(mInt = 0 or: [ nInt = 0 ]) ifTrue: [ ^ cF32 ].
	scratch := Float32Array new: 1.
	round32 := [ :v |
	           scratch at: 1 put: v.
	           scratch at: 1 ].
	alpha32 := round32 value: alphaF.
	beta32 := round32 value: betaF.
	betaZero := beta32 = 0.0.
	(kInt = 0 or: [ alpha32 = 0.0 ]) ifTrue: [
		betaZero
			ifTrue: [
				1 to: mInt * nInt do: [ :idx | cF32 at: idx put: 0.0 ] ]
			ifFalse: [
				1 to: mInt * nInt do: [ :idx |
					cF32 at: idx put: (round32 value: beta32 * (cF32 at: idx)) ] ].
		^ cF32 ].

	1 to: nInt do: [ :col |
		| cColOff |
		cColOff := (col - 1) * mInt.
		1 to: mInt do: [ :row |
			| sum cIdx res |
			sum := 0.0.
			1 to: kInt do: [ :p |
				| aVal bVal prod |
				aVal := ta
					        ifTrue: [ aF32 at: (row - 1) * kInt + p ]
					        ifFalse: [ aF32 at: (p - 1) * mInt + row ].
				bVal := tb
					        ifTrue: [ bF32 at: (p - 1) * nInt + col ]
					        ifFalse: [ bF32 at: (col - 1) * kInt + p ].
				prod := round32 value: aVal * bVal.
				sum := round32 value: sum + prod ].
			res := round32 value: alpha32 * sum.
			cIdx := cColOff + row.
			betaZero ifFalse: [
				| oldC scaledC |
				oldC := cF32 at: cIdx.
				scaledC := round32 value: beta32 * oldC.
				res := round32 value: res + scaledC ].
			cF32 at: cIdx put: res ] ].
	^ cF32
]

{ #category : 'private - fallbacks' }
LLVMMatrix class >> fallbackGemmF64C: cF64 a: aF64 b: bF64 m: mInt n: nInt k: kInt alpha: alphaNum beta: betaNum transA: transAFlag transB: transBFlag [

	| ta tb alphaF betaF betaZero |
	((mInt isInteger and: [ mInt >= 0 ]) and: [
		 (nInt isInteger and: [ nInt >= 0 ]) and: [
			 kInt isInteger and: [ kInt >= 0 ] ] ]) ifFalse: [
		Error signal: 'GEMM dimensions m, n, k must be non-negative integers' ].
	ta := self coerceBooleanFlag: transAFlag named: 'transA'.
	tb := self coerceBooleanFlag: transBFlag named: 'transB'.
	alphaF := self coerceScalarFloat: alphaNum named: 'alpha'.
	betaF := self coerceScalarFloat: betaNum named: 'beta'.
	self
		validateBuffer: cF64
		isF32: false
		minSize: mInt * nInt
		writable: true
		named: 'c'.
	self
		validateBuffer: aF64
		isF32: false
		minSize: mInt * kInt
		writable: false
		named: 'a'.
	self
		validateBuffer: bF64
		isF32: false
		minSize: kInt * nInt
		writable: false
		named: 'b'.
	(cF64 == aF64 or: [ cF64 == bF64 ]) ifTrue: [
		Error signal: 'GEMM output matrix C cannot alias input A or B' ].

	(mInt = 0 or: [ nInt = 0 ]) ifTrue: [ ^ cF64 ].
	betaZero := betaF = 0.0.
	(kInt = 0 or: [ alphaF = 0.0 ]) ifTrue: [
		betaZero
			ifTrue: [
				1 to: mInt * nInt do: [ :idx | cF64 at: idx put: 0.0 ] ]
			ifFalse: [
				1 to: mInt * nInt do: [ :idx |
					cF64 at: idx put: betaF * (cF64 at: idx) ] ].
		^ cF64 ].

	1 to: nInt do: [ :col |
		| cColOff |
		cColOff := (col - 1) * mInt.
		1 to: mInt do: [ :row |
			| sum cIdx res |
			sum := 0.0.
			1 to: kInt do: [ :p |
				| aVal bVal |
				aVal := ta
					        ifTrue: [ aF64 at: (row - 1) * kInt + p ]
					        ifFalse: [ aF64 at: (p - 1) * mInt + row ].
				bVal := tb
					        ifTrue: [ bF64 at: (p - 1) * nInt + col ]
					        ifFalse: [ bF64 at: (col - 1) * kInt + p ].
				sum := sum + (aVal * bVal) ].
			res := alphaF * sum.
			cIdx := cColOff + row.
			betaZero ifFalse: [ res := res + (betaF * (cF64 at: cIdx)) ].
			cF64 at: cIdx put: res ] ].
	^ cF64
]

{ #category : 'private - fallbacks' }
LLVMMatrix class >> fallbackMat4x4VecMulOut: outArr mat: matArr vec: vecArr isF32: isF32Bool [

	| v0 v1 v2 v3 scratch round |
	self
		validateBuffer: outArr
		isF32: isF32Bool
		minSize: 4
		writable: true
		named: 'out'.
	self
		validateBuffer: matArr
		isF32: isF32Bool
		minSize: 16
		writable: false
		named: 'mat'.
	self
		validateBuffer: vecArr
		isF32: isF32Bool
		minSize: 4
		writable: false
		named: 'vec'.

	v0 := vecArr at: 1.
	v1 := vecArr at: 2.
	v2 := vecArr at: 3.
	v3 := vecArr at: 4.
	isF32Bool
		ifTrue: [
			scratch := Float32Array new: 1.
			round := [ :x |
			         scratch at: 1 put: x.
			         scratch at: 1 ].
			1 to: 4 do: [ :row |
				| s |
				s := round value: ((matArr at: row) * v0).
				s := round value: s + (round value: ((matArr at: 4 + row) * v1)).
				s := round value: s + (round value: ((matArr at: 8 + row) * v2)).
				s := round value: s + (round value: ((matArr at: 12 + row) * v3)).
				outArr at: row put: s ] ]
		ifFalse: [
			1 to: 4 do: [ :row |
				| s |
				s := ((matArr at: row) * v0) + ((matArr at: 4 + row) * v1)
				     + ((matArr at: 8 + row) * v2) + ((matArr at: 12 + row) * v3).
				outArr at: row put: s ] ].
	^ outArr
]

{ #category : 'private - fallbacks' }
LLVMMatrix class >> fallbackMatSquareMulSize: dimInt out: outArr a: aArr b: bArr isF32: isF32Bool [

	| total tmp scratch round |
	total := dimInt * dimInt.
	self
		validateBuffer: outArr
		isF32: isF32Bool
		minSize: total
		writable: true
		named: 'out'.
	self
		validateBuffer: aArr
		isF32: isF32Bool
		minSize: total
		writable: false
		named: 'a'.
	self
		validateBuffer: bArr
		isF32: isF32Bool
		minSize: total
		writable: false
		named: 'b'.

	tmp := isF32Bool
		       ifTrue: [ Float32Array new: total ]
		       ifFalse: [ Float64Array new: total ].
	isF32Bool
		ifTrue: [
			scratch := Float32Array new: 1.
			round := [ :x |
			         scratch at: 1 put: x.
			         scratch at: 1 ].
			1 to: dimInt do: [ :col |
				| colOff |
				colOff := (col - 1) * dimInt.
				1 to: dimInt do: [ :row |
					| sum |
					sum := round value:
						       (aArr at: row) * (bArr at: colOff + 1).
					2 to: dimInt do: [ :p |
						| prod |
						prod := round value:
							        (aArr at: (p - 1) * dimInt + row) * (bArr at: colOff + p).
						sum := round value: sum + prod ].
					tmp at: colOff + row put: sum ] ] ]
		ifFalse: [
			1 to: dimInt do: [ :col |
				| colOff |
				colOff := (col - 1) * dimInt.
				1 to: dimInt do: [ :row |
					| sum |
					sum := (aArr at: row) * (bArr at: colOff + 1).
					2 to: dimInt do: [ :p |
						sum := sum + ((aArr at: (p - 1) * dimInt + row) * (bArr at: colOff + p)) ].
					tmp at: colOff + row put: sum ] ] ].
	1 to: total do: [ :i | outArr at: i put: (tmp at: i) ].
	^ outArr
]

{ #category : 'private - fallbacks' }
LLVMMatrix class >> fallbackMatTransposeOut: outArr a: aArr rows: rowsInt cols: colsInt isF32: isF32Bool [

	| total |
	((rowsInt isInteger and: [ rowsInt >= 0 ]) and: [
		 colsInt isInteger and: [ colsInt >= 0 ] ]) ifFalse: [
		Error signal: 'Matrix transpose rows and cols must be non-negative integers' ].
	total := rowsInt * colsInt.
	self
		validateBuffer: outArr
		isF32: isF32Bool
		minSize: total
		writable: true
		named: 'out'.
	self
		validateBuffer: aArr
		isF32: isF32Bool
		minSize: total
		writable: false
		named: 'a'.

	total = 0 ifTrue: [ ^ outArr ].
	outArr == aArr
		ifTrue: [
			rowsInt = colsInt ifFalse: [
				Error signal: 'Non-square matrix transpose cannot alias out == a in-place' ].
			1 to: rowsInt do: [ :col |
				col + 1 to: rowsInt do: [ :row |
					| idx1 idx2 t |
					idx1 := (col - 1) * rowsInt + row.
					idx2 := (row - 1) * rowsInt + col.
					t := outArr at: idx1.
					outArr at: idx1 put: (outArr at: idx2).
					outArr at: idx2 put: t ] ] ]
		ifFalse: [
			1 to: colsInt do: [ :col |
				| srcColOff |
				srcColOff := (col - 1) * rowsInt.
				1 to: rowsInt do: [ :row |
					outArr
						at: (row - 1) * colsInt + col
						put: (aArr at: srcColOff + row) ] ] ].
	^ outArr
]

{ #category : 'instance creation' }
LLVMMatrix class >> fromColumnsF32: columnCollections [

	| cols rows buf |
	(columnCollections isCollection and: [ columnCollections isNotEmpty ]) ifFalse: [
		Error signal: 'fromColumnsF32: requires a non-empty collection of columns' ].
	cols := columnCollections size.
	rows := columnCollections first size.
	self validatePositiveDimension: rows named: 'rows'.
	buf := Float32Array new: rows * cols.
	columnCollections withIndexDo: [ :col :cIdx |
		(col isCollection and: [ col size = rows ]) ifFalse: [
			Error signal: 'All columns in fromColumnsF32: must have equal length ' , rows asString ].
		col withIndexDo: [ :val :rIdx |
			buf at: (cIdx - 1) * rows + rIdx put: val asFloat ] ].
	^ self rows: rows cols: cols data: buf
]

{ #category : 'instance creation' }
LLVMMatrix class >> fromColumnsF64: columnCollections [

	| cols rows buf |
	(columnCollections isCollection and: [ columnCollections isNotEmpty ]) ifFalse: [
		Error signal: 'fromColumnsF64: requires a non-empty collection of columns' ].
	cols := columnCollections size.
	rows := columnCollections first size.
	self validatePositiveDimension: rows named: 'rows'.
	buf := Float64Array new: rows * cols.
	columnCollections withIndexDo: [ :col :cIdx |
		(col isCollection and: [ col size = rows ]) ifFalse: [
			Error signal: 'All columns in fromColumnsF64: must have equal length ' , rows asString ].
		col withIndexDo: [ :val :rIdx |
			buf at: (cIdx - 1) * rows + rIdx put: val asFloat ] ].
	^ self rows: rows cols: cols data: buf
]

{ #category : 'instance creation' }
LLVMMatrix class >> fromRowsF32: rowCollections [

	| rows cols buf |
	(rowCollections isCollection and: [ rowCollections isNotEmpty ]) ifFalse: [
		Error signal: 'fromRowsF32: requires a non-empty collection of rows' ].
	rows := rowCollections size.
	cols := rowCollections first size.
	self validatePositiveDimension: cols named: 'cols'.
	buf := Float32Array new: rows * cols.
	rowCollections withIndexDo: [ :row :rIdx |
		(row isCollection and: [ row size = cols ]) ifFalse: [
			Error signal: 'All rows in fromRowsF32: must have equal length ' , cols asString ].
		row withIndexDo: [ :val :cIdx |
			buf at: (cIdx - 1) * rows + rIdx put: val asFloat ] ].
	^ self rows: rows cols: cols data: buf
]

{ #category : 'instance creation' }
LLVMMatrix class >> fromRowsF64: rowCollections [

	| rows cols buf |
	(rowCollections isCollection and: [ rowCollections isNotEmpty ]) ifFalse: [
		Error signal: 'fromRowsF64: requires a non-empty collection of rows' ].
	rows := rowCollections size.
	cols := rowCollections first size.
	self validatePositiveDimension: cols named: 'cols'.
	buf := Float64Array new: rows * cols.
	rowCollections withIndexDo: [ :row :rIdx |
		(row isCollection and: [ row size = cols ]) ifFalse: [
			Error signal: 'All rows in fromRowsF64: must have equal length ' , cols asString ].
		row withIndexDo: [ :val :cIdx |
			buf at: (cIdx - 1) * rows + rIdx put: val asFloat ] ].
	^ self rows: rows cols: cols data: buf
]

{ #category : 'instance creation' }
LLVMMatrix class >> identityF32: sizeInteger [

	| mat |
	mat := self f32Rows: sizeInteger cols: sizeInteger.
	1 to: sizeInteger do: [ :i | mat at: i at: i put: 1.0 ].
	^ mat
]

{ #category : 'instance creation' }
LLVMMatrix class >> identityF64: sizeInteger [

	| mat |
	mat := self f64Rows: sizeInteger cols: sizeInteger.
	1 to: sizeInteger do: [ :i | mat at: i at: i put: 1.0 ].
	^ mat
]

{ #category : 'testing' }
LLVMMatrix class >> isMatrixVMAvailable [

	| info |
	info := self primMatrixVMInfo.
	^ info isArray and: [ info size >= 3 and: [ (info at: 3) == true ] ]
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primGemmF32C: cF32 a: aF32 b: bF32 m: m n: n k: k alpha: alpha beta: beta transA: transA transB: transB [

	| alphaF betaF |
	alphaF := self coerceScalarFloat: alpha named: 'alpha'.
	betaF := self coerceScalarFloat: beta named: 'beta'.
	^ self
		  rawPrimGemmF32C: cF32
		  a: aF32
		  b: bF32
		  m: m
		  n: n
		  k: k
		  alpha: alphaF
		  beta: betaF
		  transA: transA
		  transB: transB
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primGemmF64C: cF64 a: aF64 b: bF64 m: m n: n k: k alpha: alpha beta: beta transA: transA transB: transB [

	| alphaF betaF |
	alphaF := self coerceScalarFloat: alpha named: 'alpha'.
	betaF := self coerceScalarFloat: beta named: 'beta'.
	^ self
		  rawPrimGemmF64C: cF64
		  a: aF64
		  b: bF64
		  m: m
		  n: n
		  k: k
		  alpha: alphaF
		  beta: betaF
		  transA: transA
		  transB: transB
]

{ #category : 'private - primitives' }
LLVMMatrix class >> rawPrimGemmF32C: cF32 a: aF32 b: bF32 m: m n: n k: k alpha: alphaF beta: betaF transA: transA transB: transB [

	<primitive: 'primitiveGemmF32' module: 'MatrixVM' error: ec>
	^ self
		  fallbackGemmF32C: cF32
		  a: aF32
		  b: bF32
		  m: m
		  n: n
		  k: k
		  alpha: alphaF
		  beta: betaF
		  transA: transA
		  transB: transB
]

{ #category : 'private - primitives' }
LLVMMatrix class >> rawPrimGemmF64C: cF64 a: aF64 b: bF64 m: m n: n k: k alpha: alphaF beta: betaF transA: transA transB: transB [

	<primitive: 'primitiveGemmF64' module: 'MatrixVM' error: ec>
	^ self
		  fallbackGemmF64C: cF64
		  a: aF64
		  b: bF64
		  m: m
		  n: n
		  k: k
		  alpha: alphaF
		  beta: betaF
		  transA: transA
		  transB: transB
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat2x2MulF32Out: outF32 a: aF32 b: bF32 [

	<primitive: 'primitiveMat2x2MulF32' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatSquareMulSize: 2
		  out: outF32
		  a: aF32
		  b: bF32
		  isF32: true
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat2x2MulF64Out: outF64 a: aF64 b: bF64 [

	<primitive: 'primitiveMat2x2MulF64' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatSquareMulSize: 2
		  out: outF64
		  a: aF64
		  b: bF64
		  isF32: false
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat3x3MulF32Out: outF32 a: aF32 b: bF32 [

	<primitive: 'primitiveMat3x3MulF32' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatSquareMulSize: 3
		  out: outF32
		  a: aF32
		  b: bF32
		  isF32: true
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat3x3MulF64Out: outF64 a: aF64 b: bF64 [

	<primitive: 'primitiveMat3x3MulF64' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatSquareMulSize: 3
		  out: outF64
		  a: aF64
		  b: bF64
		  isF32: false
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat4x4MulF32Out: outF32 a: aF32 b: bF32 [

	<primitive: 'primitiveMat4x4MulF32' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatSquareMulSize: 4
		  out: outF32
		  a: aF32
		  b: bF32
		  isF32: true
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat4x4MulF64Out: outF64 a: aF64 b: bF64 [

	<primitive: 'primitiveMat4x4MulF64' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatSquareMulSize: 4
		  out: outF64
		  a: aF64
		  b: bF64
		  isF32: false
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat4x4TransposeF32Out: outF32 a: aF32 [

	<primitive: 'primitiveMat4x4TransposeF32' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatTransposeOut: outF32
		  a: aF32
		  rows: 4
		  cols: 4
		  isF32: true
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat4x4TransposeF64Out: outF64 a: aF64 [

	<primitive: 'primitiveMat4x4TransposeF64' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatTransposeOut: outF64
		  a: aF64
		  rows: 4
		  cols: 4
		  isF32: false
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat4x4VecMulF32Out: outF32 mat: matF32 vec: vecF32 [

	<primitive: 'primitiveMat4x4VecMulF32' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMat4x4VecMulOut: outF32
		  mat: matF32
		  vec: vecF32
		  isF32: true
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMat4x4VecMulF64Out: outF64 mat: matF64 vec: vecF64 [

	<primitive: 'primitiveMat4x4VecMulF64' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMat4x4VecMulOut: outF64
		  mat: matF64
		  vec: vecF64
		  isF32: false
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMatTransposeF32Out: outF32 a: aF32 rows: rowsInt cols: colsInt [

	<primitive: 'primitiveMatTransposeF32' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatTransposeOut: outF32
		  a: aF32
		  rows: rowsInt
		  cols: colsInt
		  isF32: true
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMatTransposeF64Out: outF64 a: aF64 rows: rowsInt cols: colsInt [

	<primitive: 'primitiveMatTransposeF64' module: 'MatrixVM' error: ec>
	^ self
		  fallbackMatTransposeOut: outF64
		  a: aF64
		  rows: rowsInt
		  cols: colsInt
		  isF32: false
]

{ #category : 'primitives - MatrixVM' }
LLVMMatrix class >> primMatrixVMInfo [

	<primitive: 'primitiveMatrixVMInfo' module: 'MatrixVM' error: ec>
	^ nil
]

{ #category : 'instance creation' }
LLVMMatrix class >> rows: rowsInteger cols: colsInteger data: aFloatArray [

	self validatePositiveDimension: rowsInteger named: 'rows'.
	self validatePositiveDimension: colsInteger named: 'cols'.
	((aFloatArray isKindOf: Float32Array) or: [ aFloatArray isKindOf: Float64Array ])
		ifFalse: [
			Error signal:
				'LLVMMatrix data must be a Float32Array or Float64Array, got '
				, aFloatArray class name asString ].
	aFloatArray size = (rowsInteger * colsInteger) ifFalse: [
		Error signal:
			'LLVMMatrix data length (' , aFloatArray size asString
			, ') does not match rows * cols (' , (rowsInteger * colsInteger) asString , ')' ].
	^ self new
		  initializeRows: rowsInteger cols: colsInteger data: aFloatArray;
		  yourself
]

{ #category : 'private - validation' }
LLVMMatrix class >> squareDimensionForLength: lengthInteger [

	| n |
	(lengthInteger isInteger and: [ lengthInteger >= 1 ]) ifFalse: [
		Error signal: 'Matrix buffer must be non-empty' ].
	n := lengthInteger sqrtFloor.
	n * n = lengthInteger ifFalse: [
		Error signal:
			'Flat matrix buffer length (' , lengthInteger asString
			, ') is not a square dimension n*n (wrap rectangular matrices in LLVMMatrix)' ].
	^ n
]

{ #category : 'private - validation' }
LLVMMatrix class >> validateBuffer: anArray isF32: isF32Bool minSize: minElements writable: writableBool named: aNameString [

	| expectedCls |
	expectedCls := isF32Bool
		               ifTrue: [ Float32Array ]
		               ifFalse: [ Float64Array ].
	(anArray isKindOf: expectedCls) ifFalse: [
		Error signal:
			'Expected ' , expectedCls name asString , ' for ' , aNameString , ', got '
			, anArray class name asString ].
	(writableBool and: [ anArray isReadOnlyObject ]) ifTrue: [
		Error signal: 'Matrix output buffer ' , aNameString , ' is read-only' ].
	anArray size >= minElements ifFalse: [
		Error signal:
			'Matrix buffer ' , aNameString , ' length (' , anArray size asString
			, ') is smaller than required ' , minElements asString ]
]

{ #category : 'private - validation' }
LLVMMatrix class >> validatePositiveDimension: anInteger named: aNameString [

	(anInteger isInteger and: [ anInteger >= 1 ]) ifFalse: [
		Error signal:
			'LLVMMatrix ' , aNameString , ' must be an integer >= 1, got '
			, anInteger printString ]
]

{ #category : 'arithmetic' }
LLVMMatrix >> * aMatrixOrNumber [

	(aMatrixOrNumber isKindOf: LLVMMatrix) ifTrue: [
		^ self multiplyBy: aMatrixOrNumber ].
	aMatrixOrNumber isNumber ifTrue: [ ^ self scaleBy: aMatrixOrNumber ].
	Error signal:
		'LLVMMatrix>>* expects an LLVMMatrix or Number, got '
		, aMatrixOrNumber class name asString
]

{ #category : 'arithmetic' }
LLVMMatrix >> + anotherMatrix [

	| useF64 n outBuf lhsBuf rhsBuf scratch round |
	(anotherMatrix isKindOf: LLVMMatrix) ifFalse: [
		Error signal: 'LLVMMatrix>>+ expects an LLVMMatrix' ].
	(rows = anotherMatrix rows and: [ cols = anotherMatrix cols ]) ifFalse: [
		Error signal:
			'Matrix dimension mismatch in +: ' , rows asString , 'x' , cols asString
			, ' vs ' , anotherMatrix rows asString , 'x' , anotherMatrix cols asString ].
	useF64 := self isFloat64 or: [ anotherMatrix isFloat64 ].
	n := data size.
	lhsBuf := data.
	rhsBuf := anotherMatrix data.
	useF64
		ifTrue: [
			outBuf := Float64Array new: n.
			1 to: n do: [ :i |
				outBuf at: i put: ((lhsBuf at: i) asFloat + (rhsBuf at: i) asFloat) ] ]
		ifFalse: [
			scratch := Float32Array new: 1.
			round := [ :v |
			         scratch at: 1 put: v.
			         scratch at: 1 ].
			outBuf := Float32Array new: n.
			1 to: n do: [ :i |
				outBuf at: i put: (round value: (lhsBuf at: i) + (rhsBuf at: i)) ] ].
	^ self class rows: rows cols: cols data: outBuf
]

{ #category : 'arithmetic' }
LLVMMatrix >> - anotherMatrix [

	| useF64 n outBuf lhsBuf rhsBuf scratch round |
	(anotherMatrix isKindOf: LLVMMatrix) ifFalse: [
		Error signal: 'LLVMMatrix>>- expects an LLVMMatrix' ].
	(rows = anotherMatrix rows and: [ cols = anotherMatrix cols ]) ifFalse: [
		Error signal:
			'Matrix dimension mismatch in -: ' , rows asString , 'x' , cols asString
			, ' vs ' , anotherMatrix rows asString , 'x' , anotherMatrix cols asString ].
	useF64 := self isFloat64 or: [ anotherMatrix isFloat64 ].
	n := data size.
	lhsBuf := data.
	rhsBuf := anotherMatrix data.
	useF64
		ifTrue: [
			outBuf := Float64Array new: n.
			1 to: n do: [ :i |
				outBuf at: i put: ((lhsBuf at: i) asFloat - (rhsBuf at: i) asFloat) ] ]
		ifFalse: [
			scratch := Float32Array new: 1.
			round := [ :v |
			         scratch at: 1 put: v.
			         scratch at: 1 ].
			outBuf := Float32Array new: n.
			1 to: n do: [ :i |
				outBuf at: i put: (round value: (lhsBuf at: i) - (rhsBuf at: i)) ] ].
	^ self class rows: rows cols: cols data: outBuf
]

{ #category : 'comparing' }
LLVMMatrix >> = anObject [

	self == anObject ifTrue: [ ^ true ].
	(anObject isKindOf: LLVMMatrix) ifFalse: [ ^ false ].
	^ rows = anObject rows
		  and: [ cols = anObject cols
		  and: [ self elementType == anObject elementType
		  and: [ data = anObject data ] ] ]
]

{ #category : 'comparing' }
LLVMMatrix >> approxEquals: anotherMatrix [

	| defaultEps |
	(anotherMatrix isKindOf: LLVMMatrix) ifFalse: [ ^ false ].
	defaultEps := (self isFloat32 or: [ anotherMatrix isFloat32 ])
		              ifTrue: [ 1.0e-5 ]
		              ifFalse: [ 1.0e-11 ].
	^ self approxEquals: anotherMatrix epsilon: defaultEps
]

{ #category : 'comparing' }
LLVMMatrix >> approxEquals: anotherMatrix epsilon: epsilonNumber [

	| eps otherData |
	(anotherMatrix isKindOf: LLVMMatrix) ifFalse: [ ^ false ].
	(rows = anotherMatrix rows and: [ cols = anotherMatrix cols ]) ifFalse: [
		^ false ].
	eps := epsilonNumber asFloat.
	(eps isNaN or: [ eps < 0.0 ]) ifTrue: [ ^ false ].
	otherData := anotherMatrix data.
	1 to: data size do: [ :i |
		| a b |
		a := (data at: i) asFloat.
		b := (otherData at: i) asFloat.
		(a isNaN or: [ b isNaN ]) ifTrue: [ ^ false ].
		a = b ifFalse: [
			| scale |
			(a isInfinite or: [ b isInfinite ]) ifTrue: [ ^ false ].
			scale := 1.0 max: (a abs max: b abs).
			(a - b) abs <= (eps * scale) ifFalse: [ ^ false ] ] ].
	^ true
]

{ #category : 'converting' }
LLVMMatrix >> asColumnArrays [

	^ (1 to: cols) collect: [ :c | self columnAt: c ]
]

{ #category : 'converting' }
LLVMMatrix >> asFloat32Matrix [

	| buf |
	self isFloat32 ifTrue: [ ^ self copy ].
	buf := Float32Array new: data size.
	1 to: data size do: [ :i | buf at: i put: (data at: i) asFloat ].
	^ self class rows: rows cols: cols data: buf
]

{ #category : 'converting' }
LLVMMatrix >> asFloat64Matrix [

	self isFloat64 ifTrue: [ ^ self copy ].
	^ self class
		  rows: rows
		  cols: cols
		  data: (self class copyFloat32ToFloat64: data)
]

{ #category : 'converting' }
LLVMMatrix >> asRowArrays [

	^ (1 to: rows) collect: [ :r | self rowAt: r ]
]

{ #category : 'accessing' }
LLVMMatrix >> at: rowIndex at: colIndex [

	self validateRow: rowIndex col: colIndex.
	^ data at: (colIndex - 1) * rows + rowIndex
]

{ #category : 'accessing' }
LLVMMatrix >> at: rowIndex at: colIndex put: aNumber [

	self validateRow: rowIndex col: colIndex.
	^ data at: (colIndex - 1) * rows + rowIndex put: aNumber asFloat
]

{ #category : 'accessing' }
LLVMMatrix >> cols [

	^ cols
]

{ #category : 'accessing' }
LLVMMatrix >> columnAt: colIndex [

	| base |
	(colIndex isInteger and: [ colIndex between: 1 and: cols ]) ifFalse: [
		Error signal: 'Column index ' , colIndex printString , ' out of bounds 1..' , cols asString ].
	base := (colIndex - 1) * rows.
	^ (1 to: rows) collect: [ :r | data at: base + r ]
]

{ #category : 'accessing' }
LLVMMatrix >> data [

	^ data
]

{ #category : 'accessing' }
LLVMMatrix >> elementType [

	^ self isFloat32
		  ifTrue: [ #f32 ]
		  ifFalse: [ #f64 ]
]

{ #category : 'metrics' }
LLVMMatrix >> frobeniusNorm [
	"Overflow- and underflow-safe scaled Frobenius norm (LAPACK dlange/dnrm2 style)."

	| maxAbs hasInf sumSq |
	maxAbs := 0.0.
	hasInf := false.
	1 to: data size do: [ :i |
		| v a |
		v := (data at: i) asFloat.
		v isNaN ifTrue: [ ^ Float nan ].
		v isInfinite
			ifTrue: [ hasInf := true ]
			ifFalse: [
				a := v abs.
				a > maxAbs ifTrue: [ maxAbs := a ] ] ].
	hasInf ifTrue: [ ^ Float infinity ].
	maxAbs = 0.0 ifTrue: [ ^ 0.0 ].
	sumSq := 0.0.
	1 to: data size do: [ :i |
		| s |
		s := (data at: i) asFloat / maxAbs.
		sumSq := sumSq + (s * s) ].
	^ maxAbs * sumSq sqrt
]

{ #category : 'operations' }
LLVMMatrix >> gemm: rhsMatrix into: outMatrix alpha: alphaNumber beta: betaNumber transA: transABool transB: transBBool [

	| ta tb alphaF betaF m kA kB n outBuf aBuf bBuf targetBuf |
	((rhsMatrix isKindOf: LLVMMatrix) and: [ outMatrix isKindOf: LLVMMatrix ])
		ifFalse: [ Error signal: 'gemm:into:... expects LLVMMatrix operands' ].
	ta := self class coerceBooleanFlag: transABool named: 'transA'.
	tb := self class coerceBooleanFlag: transBBool named: 'transB'.
	alphaF := self class coerceScalarFloat: alphaNumber named: 'alpha'.
	betaF := self class coerceScalarFloat: betaNumber named: 'beta'.
	m := ta
		     ifTrue: [ cols ]
		     ifFalse: [ rows ].
	kA := ta
		      ifTrue: [ rows ]
		      ifFalse: [ cols ].
	kB := tb
		      ifTrue: [ rhsMatrix cols ]
		      ifFalse: [ rhsMatrix rows ].
	n := tb
		     ifTrue: [ rhsMatrix rows ]
		     ifFalse: [ rhsMatrix cols ].
	kA = kB ifFalse: [
		Error signal:
			'GEMM inner dimension mismatch: op(A) cols ' , kA asString
			, ' ~= op(B) rows ' , kB asString ].
	(outMatrix rows = m and: [ outMatrix cols = n ]) ifFalse: [
		Error signal:
			'GEMM output dimension mismatch: expected ' , m asString , 'x' , n asString
			, ', got ' , outMatrix rows asString , 'x' , outMatrix cols asString ].
	outBuf := outMatrix data.
	outBuf isReadOnlyObject ifTrue: [
		Error signal: 'Matrix output buffer outMatrix is read-only' ].

	outMatrix isFloat32
		ifTrue: [
			(self isFloat32 and: [ rhsMatrix isFloat32 ]) ifFalse: [
				Error signal: 'Float32 output matrix cannot accept Float64 GEMM inputs without explicit conversion' ].
			aBuf := data.
			bBuf := rhsMatrix data.
			targetBuf := (outBuf == aBuf or: [ outBuf == bBuf ])
				             ifTrue: [ outBuf copy ]
				             ifFalse: [ outBuf ].
			self class
				primGemmF32C: targetBuf
				a: aBuf
				b: bBuf
				m: m
				n: n
				k: kA
				alpha: alphaF
				beta: betaF
				transA: ta
				transB: tb ]
		ifFalse: [
			aBuf := self isFloat64
				        ifTrue: [ data ]
				        ifFalse: [ self class copyFloat32ToFloat64: data ].
			bBuf := rhsMatrix isFloat64
				        ifTrue: [ rhsMatrix data ]
				        ifFalse: [ self class copyFloat32ToFloat64: rhsMatrix data ].
			targetBuf := (outBuf == aBuf or: [ outBuf == bBuf ])
				             ifTrue: [ outBuf copy ]
				             ifFalse: [ outBuf ].
			self class
				primGemmF64C: targetBuf
				a: aBuf
				b: bBuf
				m: m
				n: n
				k: kA
				alpha: alphaF
				beta: betaF
				transA: ta
				transB: tb ].
	targetBuf ~~ outBuf ifTrue: [
		1 to: m * n do: [ :i | outBuf at: i put: (targetBuf at: i) ] ].
	^ outMatrix
]

{ #category : 'comparing' }
LLVMMatrix >> hash [

	^ ((rows hash bitXor: cols hash) bitXor: self elementType hash) bitXor: data hash
]

{ #category : 'initialization' }
LLVMMatrix >> initializeRows: rowsInteger cols: colsInteger data: aFloatArray [

	rows := rowsInteger.
	cols := colsInteger.
	data := aFloatArray
]

{ #category : 'testing' }
LLVMMatrix >> isFloat32 [

	^ data isKindOf: Float32Array
]

{ #category : 'testing' }
LLVMMatrix >> isFloat64 [

	^ data isKindOf: Float64Array
]

{ #category : 'testing' }
LLVMMatrix >> isMatrixVMAvailable [

	^ self class isMatrixVMAvailable
]

{ #category : 'testing' }
LLVMMatrix >> isSquare [

	^ rows = cols
]

{ #category : 'operations' }
LLVMMatrix >> multiplyBy: rhsMatrix [

	| out |
	(rhsMatrix isKindOf: LLVMMatrix) ifFalse: [
		Error signal: 'multiplyBy: expects an LLVMMatrix, got ' , rhsMatrix class name asString ].
	cols = rhsMatrix rows ifFalse: [
		Error signal:
			'Matrix multiply dimension mismatch: ' , rows asString , 'x' , cols asString
			, ' * ' , rhsMatrix rows asString , 'x' , rhsMatrix cols asString ].
	out := (self isFloat64 or: [ rhsMatrix isFloat64 ])
		       ifTrue: [ self class f64Rows: rows cols: rhsMatrix cols ]
		       ifFalse: [ self class f32Rows: rows cols: rhsMatrix cols ].
	^ self multiplyBy: rhsMatrix into: out
]

{ #category : 'operations' }
LLVMMatrix >> multiplyBy: rhsMatrix into: outMatrix [

	| outBuf aBuf bBuf targetBuf total |
	((rhsMatrix isKindOf: LLVMMatrix) and: [ outMatrix isKindOf: LLVMMatrix ])
		ifFalse: [ Error signal: 'multiplyBy:into: expects LLVMMatrix operands' ].
	cols = rhsMatrix rows ifFalse: [
		Error signal:
			'Matrix multiply inner dimension mismatch: ' , cols asString
			, ' ~= ' , rhsMatrix rows asString ].
	(outMatrix rows = rows and: [ outMatrix cols = rhsMatrix cols ]) ifFalse: [
		Error signal:
			'Output matrix dimension mismatch: expected ' , rows asString , 'x'
			, rhsMatrix cols asString , ', got ' , outMatrix rows asString , 'x'
			, outMatrix cols asString ].
	outBuf := outMatrix data.
	outBuf isReadOnlyObject ifTrue: [
		Error signal: 'Matrix output buffer outMatrix is read-only' ].
	total := rows * rhsMatrix cols.

	outMatrix isFloat32
		ifTrue: [
			(self isFloat32 and: [ rhsMatrix isFloat32 ]) ifFalse: [
				Error signal: 'Float32 output matrix cannot receive Float64 inputs' ].
			aBuf := data.
			bBuf := rhsMatrix data.
			(rows = cols and: [ cols = rhsMatrix cols ]) ifTrue: [
				rows = 2 ifTrue: [
					self class primMat2x2MulF32Out: outBuf a: aBuf b: bBuf.
					^ outMatrix ].
				rows = 3 ifTrue: [
					self class primMat3x3MulF32Out: outBuf a: aBuf b: bBuf.
					^ outMatrix ].
				rows = 4 ifTrue: [
					self class primMat4x4MulF32Out: outBuf a: aBuf b: bBuf.
					^ outMatrix ] ].
			targetBuf := (outBuf == aBuf or: [ outBuf == bBuf ])
				             ifTrue: [ Float32Array new: total ]
				             ifFalse: [ outBuf ].
			self class
				primGemmF32C: targetBuf
				a: aBuf
				b: bBuf
				m: rows
				n: rhsMatrix cols
				k: cols
				alpha: 1.0
				beta: 0.0
				transA: false
				transB: false ]
		ifFalse: [
			aBuf := self isFloat64
				        ifTrue: [ data ]
				        ifFalse: [ self class copyFloat32ToFloat64: data ].
			bBuf := rhsMatrix isFloat64
				        ifTrue: [ rhsMatrix data ]
				        ifFalse: [ self class copyFloat32ToFloat64: rhsMatrix data ].
			(rows = cols and: [ cols = rhsMatrix cols ]) ifTrue: [
				rows = 2 ifTrue: [
					self class primMat2x2MulF64Out: outBuf a: aBuf b: bBuf.
					^ outMatrix ].
				rows = 3 ifTrue: [
					self class primMat3x3MulF64Out: outBuf a: aBuf b: bBuf.
					^ outMatrix ].
				rows = 4 ifTrue: [
					self class primMat4x4MulF64Out: outBuf a: aBuf b: bBuf.
					^ outMatrix ] ].
			targetBuf := (outBuf == aBuf or: [ outBuf == bBuf ])
				             ifTrue: [ Float64Array new: total ]
				             ifFalse: [ outBuf ].
			self class
				primGemmF64C: targetBuf
				a: aBuf
				b: bBuf
				m: rows
				n: rhsMatrix cols
				k: cols
				alpha: 1.0
				beta: 0.0
				transA: false
				transB: false ].
	targetBuf ~~ outBuf ifTrue: [
		1 to: total do: [ :i | outBuf at: i put: (targetBuf at: i) ] ].
	^ outMatrix
]

{ #category : 'copying' }
LLVMMatrix >> postCopy [

	super postCopy.
	data := data copy
]

{ #category : 'printing' }
LLVMMatrix >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		print: rows;
		nextPut: $x;
		print: cols;
		space;
		nextPutAll: self elementType asString;
		nextPut: $)
]

{ #category : 'accessing' }
LLVMMatrix >> rowAt: rowIndex [

	(rowIndex isInteger and: [ rowIndex between: 1 and: rows ]) ifFalse: [
		Error signal: 'Row index ' , rowIndex printString , ' out of bounds 1..' , rows asString ].
	^ (1 to: cols) collect: [ :c | data at: (c - 1) * rows + rowIndex ]
]

{ #category : 'accessing' }
LLVMMatrix >> rows [

	^ rows
]

{ #category : 'arithmetic' }
LLVMMatrix >> scaleBy: scalarNumber [

	| s n outBuf scratch round |
	s := self class coerceScalarFloat: scalarNumber named: 'scalar'.
	n := data size.
	self isFloat32
		ifTrue: [
			| s32 |
			scratch := Float32Array new: 1.
			round := [ :v |
			         scratch at: 1 put: v.
			         scratch at: 1 ].
			s32 := round value: s.
			outBuf := Float32Array new: n.
			1 to: n do: [ :i | outBuf at: i put: (round value: (data at: i) * s32) ] ]
		ifFalse: [
			outBuf := Float64Array new: n.
			1 to: n do: [ :i | outBuf at: i put: (data at: i) asFloat * s ] ].
	^ self class rows: rows cols: cols data: outBuf
]

{ #category : 'accessing' }
LLVMMatrix >> shape [

	^ { rows. cols }
]

{ #category : 'accessing' }
LLVMMatrix >> size [

	^ data size
]

{ #category : 'operations' }
LLVMMatrix >> transformVector: aVector [

	| out |
	(aVector isKindOf: LLVMMatrix) ifTrue: [
		aVector cols = 1 ifFalse: [
			Error signal: 'transformVector: expects a 1-column LLVMMatrix or FloatArray' ].
		^ self multiplyBy: aVector ].
	aVector isCollection ifFalse: [
		Error signal: 'transformVector: expects a FloatArray or SequenceableCollection' ].
	aVector size = cols ifFalse: [
		Error signal:
			'Vector length (' , aVector size asString
			, ') does not match matrix cols (' , cols asString , ')' ].
	out := (self isFloat32 and: [ (aVector isKindOf: Float64Array) not ])
		       ifTrue: [ Float32Array new: rows ]
		       ifFalse: [ Float64Array new: rows ].
	^ self transformVector: aVector into: out
]

{ #category : 'operations' }
LLVMMatrix >> transformVector: aVector into: outVector [

	| vecSnap scratch round |
	(aVector isKindOf: LLVMMatrix) ifTrue: [
		((outVector isKindOf: LLVMMatrix) and: [
			 aVector cols = 1 and: [ outVector cols = 1 ] ]) ifFalse: [
			Error signal: 'transformVector:into: with LLVMMatrix vector requires 1-column LLVMMatrix out' ].
		^ self multiplyBy: aVector into: outVector ].
	aVector isCollection ifFalse: [
		Error signal: 'transformVector:into: expects a collection vector' ].
	aVector size = cols ifFalse: [
		Error signal:
			'Vector length (' , aVector size asString
			, ') does not match matrix cols (' , cols asString , ')' ].
	((outVector isKindOf: Float32Array) or: [ outVector isKindOf: Float64Array ])
		ifFalse: [
			Error signal: 'transformVector:into: outVector must be a Float32Array or Float64Array' ].
	outVector isReadOnlyObject ifTrue: [
		Error signal: 'transformVector:into: outVector is read-only' ].
	outVector size >= rows ifFalse: [
		Error signal:
			'outVector length (' , outVector size asString
			, ') is smaller than matrix rows (' , rows asString , ')' ].

	(rows = 4 and: [ cols = 4 ]) ifTrue: [
		(self isFloat32 and: [
			 (aVector isKindOf: Float32Array) and: [ outVector isKindOf: Float32Array ] ])
			ifTrue: [
				^ self class primMat4x4VecMulF32Out: outVector mat: data vec: aVector ].
		(self isFloat64 and: [
			 (aVector isKindOf: Float64Array) and: [ outVector isKindOf: Float64Array ] ])
			ifTrue: [
				^ self class primMat4x4VecMulF64Out: outVector mat: data vec: aVector ] ].

	vecSnap := (1 to: cols) collect: [ :j | (aVector at: j) asFloat ].
	[
	| targetVec |
	targetVec := outVector == data
		             ifTrue: [
			             (outVector isKindOf: Float32Array)
				             ifTrue: [ Float32Array new: rows ]
				             ifFalse: [ Float64Array new: rows ] ]
		             ifFalse: [ outVector ].
	(targetVec isKindOf: Float32Array)
		ifTrue: [
			scratch := Float32Array new: 1.
			round := [ :v |
			         scratch at: 1 put: v.
			         scratch at: 1 ].
			1 to: rows do: [ :i |
				| sum |
				sum := 0.0.
				1 to: cols do: [ :j |
					| prod |
					prod := round value: (data at: (j - 1) * rows + i) * (round value: (vecSnap at: j)).
					sum := round value: sum + prod ].
				targetVec at: i put: sum ] ]
		ifFalse: [
			1 to: rows do: [ :i |
				| sum |
				sum := 0.0.
				1 to: cols do: [ :j |
					sum := sum + ((data at: (j - 1) * rows + i) asFloat * (vecSnap at: j)) ].
				targetVec at: i put: sum ] ].
	targetVec ~~ outVector ifTrue: [
		1 to: rows do: [ :i | outVector at: i put: (targetVec at: i) ] ] ] value.
	^ outVector
]

{ #category : 'operations' }
LLVMMatrix >> transpose [

	| out |
	out := self isFloat32
		       ifTrue: [ self class f32Rows: cols cols: rows ]
		       ifFalse: [ self class f64Rows: cols cols: rows ].
	^ self transposeInto: out
]

{ #category : 'operations' }
LLVMMatrix >> transposeInto: outMatrix [

	(outMatrix isKindOf: LLVMMatrix) ifFalse: [
		Error signal: 'transposeInto: expects an LLVMMatrix' ].
	(outMatrix rows = cols and: [ outMatrix cols = rows ]) ifFalse: [
		Error signal:
			'transposeInto: output dimension mismatch: expected ' , cols asString , 'x'
			, rows asString , ', got ' , outMatrix rows asString , 'x'
			, outMatrix cols asString ].
	self elementType == outMatrix elementType ifFalse: [
		Error signal: 'transposeInto: requires matching elementType' ].

	(rows = 4 and: [ cols = 4 ])
		ifTrue: [
			self isFloat32
				ifTrue: [ self class primMat4x4TransposeF32Out: outMatrix data a: data ]
				ifFalse: [ self class primMat4x4TransposeF64Out: outMatrix data a: data ] ]
		ifFalse: [
			self isFloat32
				ifTrue: [
					self class
						primMatTransposeF32Out: outMatrix data
						a: data
						rows: rows
						cols: cols ]
				ifFalse: [
					self class
						primMatTransposeF64Out: outMatrix data
						a: data
						rows: rows
						cols: cols ] ].
	^ outMatrix
]

{ #category : 'private' }
LLVMMatrix >> validateRow: rowIndex col: colIndex [

	((rowIndex isInteger and: [ rowIndex between: 1 and: rows ]) and: [
		 colIndex isInteger and: [ colIndex between: 1 and: cols ] ]) ifFalse: [
		Error signal:
			'Matrix index (' , rowIndex printString , ', ' , colIndex printString
			, ') out of bounds for ' , rows asString , 'x' , cols asString ]
]

"
I verify the four LLVM Matrix Intrinsics layers in `llvm.st`:

1. `LLVMIRBuilder` `@llvm.matrix.*` emitters (`matrixColumnMajorLoad:...`, `matrixColumnMajorStore:...`, `matrixMultiply:...`, `matrixTranspose:...`, `splatScalar:...`, vector fast-math FP ops, 64-bit `.i64` & 32-bit `.i32` strides, `immarg` declarations, dimension/type validation) verified end-to-end with LLVM 23 `opt -passes=lower-matrix-intrinsics,verify`, `opt -O3`, and `llc` (`x86_64`, `aarch64`, `wasm32`);
2. `LLVMMatrix` column-major `Float32Array` & `Float64Array` accuracy vs pure-Smalltalk reference across `2x2`, `3x3`, `4x4`, `4x4` transpose (disjoint & in-place), `4x4` vec-mul (disjoint & in-place), rectangular non-multiple-of-4 (`1x1`, `3x5 * 5x7`, `13x17 * 17x11`, `64x64`), all `transA`/`transB` combinations, `alpha`/`beta` (`beta = 0` overwriting `NaN` in `C`), and bounds/aliasing/immutability error handling;
3. `LLVMMatrixCompiler` & `LLVMCompiledMatrixKernel` fused `C := alpha * op(A) * op(B) + beta * C` and 3-matrix `A * B * C` register pipelines (strict IEEE-754 and `reassoc contract` FMA, Spur64 `SmallFloat64`/`SmallInteger`/`BoxedFloat64` decoding, `255` overflow slot headers, GC stress, error guards, and `dispose`);
4. `LLVMMatrixDispatch` VM-native `GenericDispatchVM` shape-predicated routing (`Float32Array` `4`/`9`/`16`/`64`, `Float64Array` `4`/`9`/`16`/`64`, mixed `F32 x F64`, `matTranspose`, `matVecMul:`, native ORC decision trees, and clean `uninstall`).
"
Class {
	#name : 'LLVMMatrixTest',
	#superclass : 'TestCase',
	#instVars : [
		'compiledKernels',
		'dispatchWasInstalled'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers - reference' }
LLVMMatrixTest >> assertFloatArray: actualArray approxEquals: expectedArray epsilon: eps [

	self assert: actualArray class equals: expectedArray class.
	self assert: actualArray size equals: expectedArray size.
	1 to: actualArray size do: [ :i |
		| a b |
		a := (actualArray at: i) asFloat.
		b := (expectedArray at: i) asFloat.
		self deny: a isNaN.
		self deny: b isNaN.
		self assert: (a - b) abs <= eps ]
]

{ #category : 'helpers - tools' }
LLVMMatrixTest >> buildComprehensiveMatrixIRModuleAddress32: isAddr32 [

	| mod v4f v16f v6d v4d v4i fnF32 b pOut pA pB alpha ma mb mt prod splat scaled fnF64 fnI32 |
	mod := LLVMModule named: (isAddr32
			        ifTrue: [ 'matrix_ir_32' ]
			        ifFalse: [ 'matrix_ir_64' ]).
	v4f := LLVMType vector: LLVMType float length: 4.
	v16f := LLVMType vector: LLVMType float length: 16.
	v6d := LLVMType vector: LLVMType double length: 6.
	v4d := LLVMType vector: LLVMType double length: 4.
	v4i := LLVMType vector: LLVMType i32 length: 4.

	fnF32 := mod
		         defineFunction: 'fused_4x4_f32'
		         returnType: LLVMType void
		         paramTypes: {
				         LLVMType ptr.
				         LLVMType ptr.
				         LLVMType ptr.
				         LLVMType float }
		         paramNames: #( 'out' 'a' 'b' 'alpha' ).
	pOut := fnF32 argumentAt: 1.
	pA := fnF32 argumentAt: 2.
	pB := fnF32 argumentAt: 3.
	alpha := fnF32 argumentAt: 4.

	b := LLVMIRBuilder new
		     address32: isAddr32;
		     yourself.
	b positionAtEnd: (fnF32 appendBlock: 'entry').
	ma := b
		      matrixColumnMajorLoad: pA
		      stride: 4
		      rows: 4
		      cols: 4
		      elemType: LLVMType float
		      isVolatile: false
		      align: 4.
	mb := b
		      matrixColumnMajorLoad: pB
		      stride: 4
		      rows: 4
		      cols: 4
		      elemType: #f32.
	self assert: ma type equals: v16f.
	self assert: mb type equals: v16f.
	mt := b matrixTranspose: ma rows: 4 cols: 4 elemType: LLVMType float.
	prod := b
		        matrixMultiply: mt
		        by: mb
		        rows: 4
		        inner: 4
		        cols: 4
		        elemType: LLVMType float
		        fastMathFlags: 'reassoc contract'.
	splat := b splatScalar: alpha toVectorLength: 16 elemType: LLVMType float.
	scaled := b fmul: prod and: splat fastMathFlags: 'reassoc contract'.
	scaled := b fadd: scaled and: mb fastMathFlags: 'reassoc contract'.
	b
		matrixColumnMajorStore: scaled
		to: pOut
		stride: 4
		rows: 4
		cols: 4
		elemType: LLVMType float
		isVolatile: false
		align: 4.
	b retVoid.

	fnF64 := mod
		         defineFunction: 'rect_2x3x2_f64'
		         returnType: LLVMType void
		         paramTypes: {
				         LLVMType ptr.
				         LLVMType ptr.
				         LLVMType ptr }
		         paramNames: #( 'out' 'a' 'b' ).
	b positionAtEnd: (fnF64 appendBlock: 'entry').
	ma := b
		      matrixColumnMajorLoad: (fnF64 argumentAt: 2)
		      stride: 2
		      rows: 2
		      cols: 3
		      elemType: LLVMType double
		      align: 8.
	mb := b
		      matrixColumnMajorLoad: (fnF64 argumentAt: 3)
		      stride: 3
		      rows: 3
		      cols: 2
		      elemType: #f64
		      align: 8.
	self assert: ma type equals: v6d.
	prod := b
		        matrixMultiply: ma
		        by: mb
		        rows: 2
		        inner: 3
		        cols: 2
		        elemType: LLVMType double.
	self assert: prod type equals: v4d.
	b
		matrixColumnMajorStore: prod
		to: (fnF64 argumentAt: 1)
		stride: 2
		rows: 2
		cols: 2
		elemType: LLVMType double
		align: 8.
	b retVoid.

	fnI32 := mod
		         defineFunction: 'int_2x2_i32'
		         returnType: v4i
		         paramTypes: {
				         LLVMType ptr.
				         LLVMType ptr }
		         paramNames: #( 'a' 'b' ).
	b positionAtEnd: (fnI32 appendBlock: 'entry').
	ma := b
		      matrixColumnMajorLoad: (fnI32 argumentAt: 1)
		      stride: 2
		      rows: 2
		      cols: 2
		      elemType: LLVMType i32.
	mb := b
		      matrixColumnMajorLoad: (fnI32 argumentAt: 2)
		      stride: 2
		      rows: 2
		      cols: 2
		      elemType: #i32.
	prod := b
		        matrixMultiply: ma
		        by: mb
		        rows: 2
		        inner: 2
		        cols: 2
		        elemType: LLVMType i32.
	self assert: v4f notNil.
	b ret: (b matrixTranspose: prod rows: 2 cols: 2 elemType: LLVMType i32).

	^ mod
]

{ #category : 'helpers - reference' }
LLVMMatrixTest >> deterministicMatrixRows: r cols: c elemType: elemSym seed: seedInt [

	| mat state |
	mat := elemSym == #f32
		       ifTrue: [ LLVMMatrix f32Rows: r cols: c ]
		       ifFalse: [ LLVMMatrix f64Rows: r cols: c ].
	state := seedInt bitAnd: 16r7FFFFFFF.
	1 to: c do: [ :col |
		1 to: r do: [ :row |
			| val |
			state := (state * 1103515245 + 12345) bitAnd: 16r7FFFFFFF.
			val := ((state \\ 401) - 200) / 32.0.
			mat at: row at: col put: val ] ].
	^ mat
]

{ #category : 'helpers - tools' }
LLVMMatrixTest >> discoverLLVMToolNamed: toolName envVar: envVarName [

	| envVal pathEnv homeDir candidates |
	envVal := OSEnvironment current at: envVarName ifAbsent: [ nil ].
	(envVal notNil and: [ envVal isNotEmpty and: [ envVal asFileReference isFile ] ])
		ifTrue: [ ^ envVal ].
	pathEnv := OSEnvironment current at: 'PATH' ifAbsent: [ '' ].
	(pathEnv splitOn: $:) do: [ :dir |
		dir isNotEmpty ifTrue: [
			| candidate |
			candidate := dir asFileReference / toolName.
			candidate isFile ifTrue: [ ^ candidate fullName ] ] ].
	homeDir := OSEnvironment current at: 'HOME' ifAbsent: [ nil ].
	(homeDir notNil and: [ homeDir isNotEmpty ]) ifTrue: [
		candidates := {
			              (homeDir asFileReference / '.local' / 'opt' / 'llvm' / 'bin' / toolName).
			              (homeDir asFileReference / '.local' / 'opt' / 'llvm-23.1.7' / 'bin' / toolName) }.
		candidates do: [ :cand |
			cand isFile ifTrue: [ ^ cand fullName ] ] ].
	^ nil
]

{ #category : 'helpers - reference' }
LLVMMatrixTest >> nonDyadicMatrixRows: r cols: c elemType: elemSym seed: seedInt [
	"Generate non-dyadic irrational / prime-denominator matrix entries (1/3, 1/7, pi, sqrt(2)) so every product and sum exercises IEEE-754 Float32/Float64 rounding."

	| mat state irrationalOffsets |
	mat := elemSym == #f32
		       ifTrue: [ LLVMMatrix f32Rows: r cols: c ]
		       ifFalse: [ LLVMMatrix f64Rows: r cols: c ].
	irrationalOffsets := {
		                     (1.0 / 3.0).
		                     (-1.0 / 7.0).
		                     (Float pi / 11.0).
		                     (2.0 sqrt / 5.0).
		                     (-1.0 / 13.0) }.
	state := seedInt bitAnd: 16r7FFFFFFF.
	1 to: c do: [ :col |
		1 to: r do: [ :row |
			| base extra |
			state := (state * 1103515245 + 12345) bitAnd: 16r7FFFFFFF.
			base := ((state \\ 997) - 498) / 137.0.
			extra := irrationalOffsets at: ((row + col + state) \\ irrationalOffsets size) + 1.
			mat at: row at: col put: base + extra ] ].
	^ mat
]

{ #category : 'helpers - reference' }
LLVMMatrixTest >> referenceGemmA: matA b: matB c: origC alpha: alpha beta: beta transA: transA transB: transB [

	| m k n out |
	m := transA
		     ifTrue: [ matA cols ]
		     ifFalse: [ matA rows ].
	k := transA
		     ifTrue: [ matA rows ]
		     ifFalse: [ matA cols ].
	n := transB
		     ifTrue: [ matB rows ]
		     ifFalse: [ matB cols ].
	out := origC isFloat32
		       ifTrue: [ LLVMMatrix f32Rows: m cols: n ]
		       ifFalse: [ LLVMMatrix f64Rows: m cols: n ].
	1 to: n do: [ :col |
		1 to: m do: [ :row |
			| sum val |
			sum := 0.0.
			1 to: k do: [ :p |
				| av bv |
				av := transA
					      ifTrue: [ (matA at: p at: row) asFloat ]
					      ifFalse: [ (matA at: row at: p) asFloat ].
				bv := transB
					      ifTrue: [ (matB at: col at: p) asFloat ]
					      ifFalse: [ (matB at: p at: col) asFloat ].
				sum := sum + (av * bv) ].
			val := alpha asFloat * sum.
			beta asFloat = 0.0 ifFalse: [
				val := val + (beta asFloat * (origC at: row at: col) asFloat) ].
			out at: row at: col put: val ] ].
	^ out
]

{ #category : 'helpers - reference' }
LLVMMatrixTest >> referenceTranspose: aMatrix [

	| out |
	out := aMatrix isFloat32
		       ifTrue: [ LLVMMatrix f32Rows: aMatrix cols cols: aMatrix rows ]
		       ifFalse: [ LLVMMatrix f64Rows: aMatrix cols cols: aMatrix rows ].
	1 to: aMatrix rows do: [ :r |
		1 to: aMatrix cols do: [ :c |
			out at: c at: r put: (aMatrix at: r at: c) ] ].
	^ out
]

{ #category : 'helpers - reference' }
LLVMMatrixTest >> referenceVecMulMatrix: aMatrix vector: aVec [

	| out |
	out := (aMatrix isFloat32 and: [ (aVec isKindOf: Float64Array) not ])
		       ifTrue: [ Float32Array new: aMatrix rows ]
		       ifFalse: [ Float64Array new: aMatrix rows ].
	1 to: aMatrix rows do: [ :r |
		| sum |
		sum := 0.0.
		1 to: aMatrix cols do: [ :c |
			sum := sum + ((aMatrix at: r at: c) asFloat * (aVec at: c) asFloat) ].
		out at: r put: sum ].
	^ out
]

{ #category : 'helpers - tools' }
LLVMMatrixTest >> runShellCommand: aCommandString [

	| libC |
	libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
	libC ifNil: [ ^ nil ].
	^ [ libC uniqueInstance system: aCommandString ]
		  on: Error
		  do: [ nil ]
]

{ #category : 'running' }
LLVMMatrixTest >> setUp [

	super setUp.
	compiledKernels := OrderedCollection new.
	dispatchWasInstalled := LLVMMatrixDispatch isInstalled
]

{ #category : 'running' }
LLVMMatrixTest >> tearDown [

	compiledKernels ifNotNil: [
		compiledKernels reverseDo: [ :k |
			[ k dispose ] on: Error do: [ :ignore | ] ] ].
	dispatchWasInstalled == true
		ifTrue: [ [ LLVMMatrixDispatch install ] on: Error do: [ :ignore | ] ]
		ifFalse: [ [ LLVMMatrixDispatch uninstall ] on: Error do: [ :ignore | ] ].
	super tearDown
]

{ #category : 'tests - compiler' }
LLVMMatrixTest >> testCompilerFusedChain3MatrixIRAndExecution [

	| a32 b32 c32 ref32 k32Strict k32Fast out32 a64 b64 c64 ref64 k64 out64 |
	a32 := self deterministicMatrixRows: 3 cols: 4 elemType: #f32 seed: 101.
	b32 := self deterministicMatrixRows: 4 cols: 2 elemType: #f32 seed: 202.
	c32 := self deterministicMatrixRows: 2 cols: 5 elemType: #f32 seed: 303.
	ref32 := (a32 multiplyBy: b32) multiplyBy: c32.

	k32Strict := self trackKernel: (LLVMMatrixCompiler
			              compileFusedChain: #( 3 4 2 5 )
			              elemType: #f32
			              fastMath: false).
	self assert: k32Strict isChain.
	self assert: (k32Strict ir includesSubstring: '@llvm.matrix.multiply.v6f32.v12f32.v8f32').
	self assert: (k32Strict ir includesSubstring: '@llvm.matrix.multiply.v15f32.v6f32.v10f32').
	self deny: (k32Strict ir includesSubstring: 'reassoc contract').

	LLVMMatrixCompiler isOrcMatrixSupported ifTrue: [
		self assert: k32Strict isInstalled ].
	out32 := k32Strict evaluateA: a32 b: b32 c: c32.
	self assert: (out32 approxEquals: ref32 epsilon: 1.0e-3).

	k32Fast := self trackKernel: (LLVMMatrixCompiler
			            compileFusedChain: { #( 3 4 ). #( 4 2 ). #( 2 5 ) }
			            elemType: #f32
			            fastMath: true).
	self assert: (k32Fast ir includesSubstring: 'reassoc contract').
	self assert: ((k32Fast evaluateA: a32 b: b32 c: c32) approxEquals: ref32 epsilon: 1.0e-3).

	a64 := self deterministicMatrixRows: 4 cols: 4 elemType: #f64 seed: 404.
	b64 := self deterministicMatrixRows: 4 cols: 4 elemType: #f64 seed: 505.
	c64 := self deterministicMatrixRows: 4 cols: 4 elemType: #f64 seed: 606.
	ref64 := (a64 multiplyBy: b64) multiplyBy: c64.

	k64 := self trackKernel: (LLVMMatrixCompiler
			        compileFusedChain: #( 4 4 4 4 )
			        elemType: #f64
			        fastMath: true).
	out64 := LLVMMatrix f64Rows: 4 cols: 4.
	Smalltalk garbageCollect.
	self assert: (k64 evaluateOut: out64 a: a64 b: b64 c: c64) == out64.
	self assert: (out64 approxEquals: ref64 epsilon: 1.0e-10).

	k64 dispose.
	self deny: k64 isInstalled.
	self assert: k64 isDisposed
]

{ #category : 'tests - compiler' }
LLVMMatrixTest >> testCompilerFusedMatMulAddIRGuardsOverflowSlotsGCAndDispose [

	| a b cInit cOut ref kernelStrict kernelFast boxedAlpha a16 b16 c16 ref16 k16 readOnlyOut shortBuf wrongTypeBuf |
	a := self deterministicMatrixRows: 4 cols: 3 elemType: #f64 seed: 11.
	b := self deterministicMatrixRows: 2 cols: 3 elemType: #f64 seed: 22.
	cInit := self deterministicMatrixRows: 4 cols: 2 elemType: #f64 seed: 33.

	kernelStrict := self trackKernel: (LLVMMatrixCompiler
			                 compileFusedMatMulAddRows: 4
			                 inner: 3
			                 cols: 2
			                 elemType: #f64
			                 transA: false
			                 transB: true
			                 fastMath: false).
	self assert: kernelStrict isMatMulAdd.
	self assert: (kernelStrict ir includesSubstring: '@llvm.matrix.column.major.load.v12f64.i64').
	self assert: (kernelStrict ir includesSubstring: '@llvm.matrix.transpose.v6f64').
	self assert: (kernelStrict ir includesSubstring: '@llvm.matrix.multiply.v8f64.v12f64.v6f64').
	self assert: (kernelStrict ir includesSubstring: '@llvm.matrix.column.major.store.v8f64.i64').

	LLVMMatrixCompiler isOrcMatrixSupported ifTrue: [
		self assert: kernelStrict isInstalled ].

	"1. SmallFloat64 alpha & SmallInteger beta"
	cOut := cInit copy.
	ref := self
		       referenceGemmA: a
		       b: b
		       c: cInit
		       alpha: 1.75
		       beta: -2
		       transA: false
		       transB: true.
	kernelStrict
		evaluateOut: cOut
		a: a
		b: b
		alpha: 1.75
		beta: -2.
	self assert: (cOut approxEquals: ref epsilon: 1.0e-11).

	"2. BoxedFloat64 scalar decoding + GC stress + beta = 0 overwriting NaN in C"
	boxedAlpha := 1.0e100.
	self assert: boxedAlpha class == BoxedFloat64.
	1 to: cOut size do: [ :i | cOut data at: i put: Float nan ].
	Smalltalk garbageCollect.
	kernelStrict
		evaluateOut: cOut
		a: a * 1.0e-100
		b: b
		alpha: boxedAlpha
		beta: 0.0.
	ref := self
		       referenceGemmA: a * 1.0e-100
		       b: b
		       c: cInit
		       alpha: boxedAlpha
		       beta: 0.0
		       transA: false
		       transB: true.
	self assert: (cOut approxEquals: ref epsilon: 1.0e-11).

	"3. FastMath reassoc contract FMA kernel"
	kernelFast := self trackKernel: (LLVMMatrixCompiler
			               compileFusedMatMulAddRows: 4
			               inner: 3
			               cols: 2
			               elemType: #f64
			               transA: false
			               transB: true
			               fastMath: true).
	self assert: (kernelFast ir includesSubstring: 'reassoc contract').
	cOut := cInit copy.
	kernelFast
		evaluateOut: cOut
		a: a
		b: b
		alpha: 1.75
		beta: -2.0.
	ref := self
		       referenceGemmA: a
		       b: b
		       c: cInit
		       alpha: 1.75
		       beta: -2.0
		       transA: false
		       transB: true.
	self assert: (cOut approxEquals: ref epsilon: 1.0e-10).

	"4. Spur64 255-slot overflow header verification (16x16 Float64Array = 256 slots >= 255)"
	a16 := self deterministicMatrixRows: 16 cols: 16 elemType: #f64 seed: 71.
	b16 := self deterministicMatrixRows: 16 cols: 16 elemType: #f64 seed: 72.
	c16 := LLVMMatrix f64Rows: 16 cols: 16.
	k16 := self trackKernel: (LLVMMatrixCompiler
			        compileFusedMatMulAddRows: 16
			        inner: 16
			        cols: 16
			        elemType: #f64
			        transA: false
			        transB: false
			        fastMath: true).
	k16
		evaluateOut: c16
		a: a16
		b: b16
		alpha: 1.0
		beta: 0.0.
	ref16 := self
		         referenceGemmA: a16
		         b: b16
		         c: c16
		         alpha: 1.0
		         beta: 0.0
		         transA: false
		         transB: false.
	self assert: (c16 approxEquals: ref16 epsilon: 1.0e-9).

	"5. Safety guards on raw buffers: read-only out, short buffer, wrong format, non-numeric alpha"
	readOnlyOut := (Float64Array new: 8) beReadOnlyObject; yourself.
	shortBuf := Float64Array new: 3.
	wrongTypeBuf := Float32Array new: 12.
	self
		should: [
			kernelStrict
				evaluateOut: readOnlyOut
				a: a data
				b: b data
				alpha: 1.0
				beta: 0.0 ]
		raise: Error.
	self
		should: [
			kernelStrict
				evaluateOut: (Float64Array new: 8)
				a: shortBuf
				b: b data
				alpha: 1.0
				beta: 0.0 ]
		raise: Error.
	self
		should: [
			kernelStrict
				evaluateOut: (Float64Array new: 8)
				a: wrongTypeBuf
				b: b data
				alpha: 1.0
				beta: 0.0 ]
		raise: Error.
	self
		should: [
			kernelStrict
				evaluateOut: (Float64Array new: 8)
				a: a data
				b: b data
				alpha: 'notANumber'
				beta: 0.0 ]
		raise: Error.

	"6. Clean dispose reverts primitive override while preserving fallback usability"
	kernelStrict dispose.
	self deny: kernelStrict isInstalled.
	cOut := cInit copy.
	kernelStrict
		evaluateOut: cOut
		a: a
		b: b
		alpha: 2.5
		beta: 0.0.
	ref := self
		       referenceGemmA: a
		       b: b
		       c: cInit
		       alpha: 2.5
		       beta: 0.0
		       transA: false
		       transB: true.
	self assert: (cOut approxEquals: ref epsilon: 1.0e-11)
]

{ #category : 'tests - dispatch' }
LLVMMatrixTest >> testGenericDispatchMatrixRoutingPredicatesMixedPrecisionAndUninstall [

	| stubMul stubTrans stubVec winner targetSelectors |
	LLVMMatrixDispatch uninstall.
	self deny: LLVMMatrixDispatch isInstalled.
	self deny: (Float32Array canUnderstand: #matMul:).

	LLVMMatrixDispatch install.
	self assert: LLVMMatrixDispatch isInstalled.
	stubMul := ArrayedCollection >> #matMul:.
	stubTrans := ArrayedCollection >> #matTranspose.
	stubVec := ArrayedCollection >> #matVecMul:.
	self assert: (LLVMGenericDispatch isGenericStub: stubMul).
	self assert: (LLVMGenericDispatch isGenericStub: stubTrans).
	self assert: (LLVMGenericDispatch isGenericStub: stubVec).

	targetSelectors := [ :cm |
	                   (1 to: cm numLiterals) collect: [ :i | cm literalAt: i ] ].

	"1. Verify exact shape-predicated resolution on Float32Array (4 -> 2x2, 9 -> 3x3, 16 -> 4x4, 64 -> gemm)"
	#( #( 2 #primMat2x2MulF32Out:a:b: )
	   #( 3 #primMat3x3MulF32Out:a:b: )
	   #( 4 #primMat4x4MulF32Out:a:b: )
	   #( 8 #generalMatMulF32:with: ) ) do: [ :spec |
		| n aMat bMat res expected |
		n := spec first.
		aMat := self deterministicMatrixRows: n cols: n elemType: #f32 seed: 500 + n.
		bMat := self deterministicMatrixRows: n cols: n elemType: #f32 seed: 600 + n.
		winner := LLVMGenericDispatch
			          resolveStub: stubMul
			          withArguments: { aMat data. bMat data }.
		self assert: ((targetSelectors value: winner) includes: spec second).
		res := aMat data matMul: bMat data.
		expected := (aMat multiplyBy: bMat) data.
		self assertFloatArray: res approxEquals: expected epsilon: 1.0e-3 ].

	"2. Verify exact shape-predicated resolution on Float64Array (4 -> 2x2, 9 -> 3x3, 16 -> 4x4, 64 -> gemm)"
	#( #( 2 #primMat2x2MulF64Out:a:b: )
	   #( 3 #primMat3x3MulF64Out:a:b: )
	   #( 4 #primMat4x4MulF64Out:a:b: )
	   #( 8 #generalMatMulF64:with: ) ) do: [ :spec |
		| n aMat bMat res expected |
		n := spec first.
		aMat := self deterministicMatrixRows: n cols: n elemType: #f64 seed: 700 + n.
		bMat := self deterministicMatrixRows: n cols: n elemType: #f64 seed: 800 + n.
		winner := LLVMGenericDispatch
			          resolveStub: stubMul
			          withArguments: { aMat data. bMat data }.
		self assert: ((targetSelectors value: winner) includes: spec second).
		res := aMat data matMul: bMat data.
		expected := (aMat multiplyBy: bMat) data.
		self assertFloatArray: res approxEquals: expected epsilon: 1.0e-11 ].

	"3. Mixed Float32Array x Float64Array and Float64Array x Float32Array promote to Float64Array"
	[
	| m32 m64 r1 r2 exp1 exp2 |
	m32 := self deterministicMatrixRows: 4 cols: 4 elemType: #f32 seed: 901.
	m64 := self deterministicMatrixRows: 4 cols: 4 elemType: #f64 seed: 902.
	r1 := m32 data matMul: m64 data.
	r2 := m64 data matMul: m32 data.
	exp1 := (m32 asFloat64Matrix multiplyBy: m64) data.
	exp2 := (m64 multiplyBy: m32 asFloat64Matrix) data.
	self assert: r1 class equals: Float64Array.
	self assert: r2 class equals: Float64Array.
	self assertFloatArray: r1 approxEquals: exp1 epsilon: 1.0e-11.
	self assertFloatArray: r2 approxEquals: exp2 epsilon: 1.0e-11 ] value.

	"4. matTranspose (16 -> 4x4 fast path, 25 -> general square) & matVecMul: (16+4 -> 4x4 fast path, 9+3 -> general)"
	[
	| m4f v4f m5d m3d v3d |
	m4f := self deterministicMatrixRows: 4 cols: 4 elemType: #f32 seed: 911.
	v4f := Float32Array with: 1.5 with: -2.0 with: 0.25 with: 3.0.
	winner := LLVMGenericDispatch resolveStub: stubTrans withArguments: { m4f data }.
	self assert: ((targetSelectors value: winner) includes: #primMat4x4TransposeF32Out:a:).
	self
		assertFloatArray: m4f data matTranspose
		approxEquals: m4f transpose data
		epsilon: 1.0e-6.

	winner := LLVMGenericDispatch resolveStub: stubVec withArguments: { m4f data. v4f }.
	self assert: ((targetSelectors value: winner) includes: #primMat4x4VecMulF32Out:mat:vec:).
	self
		assertFloatArray: (m4f data matVecMul: v4f)
		approxEquals: (m4f transformVector: v4f)
		epsilon: 1.0e-4.

	m5d := self deterministicMatrixRows: 5 cols: 5 elemType: #f64 seed: 922.
	winner := LLVMGenericDispatch resolveStub: stubTrans withArguments: { m5d data }.
	self assert: ((targetSelectors value: winner) includes: #generalMatTransposeF64:).
	self
		assertFloatArray: m5d data matTranspose
		approxEquals: m5d transpose data
		epsilon: 1.0e-12.

	m3d := self deterministicMatrixRows: 3 cols: 3 elemType: #f64 seed: 933.
	v3d := Float64Array with: 2.0 with: -1.0 with: 4.5.
	self
		assertFloatArray: (m3d data matVecMul: v3d)
		approxEquals: (m3d transformVector: v3d)
		epsilon: 1.0e-12.

	"LLVMMatrix receiver also dispatches cleanly through #matMul:, #matTranspose, #matVecMul:"
	self assert: ((m4f matMul: m4f) approxEquals: (m4f multiplyBy: m4f) epsilon: 1.0e-4).
	self assert: (m4f matTranspose approxEquals: m4f transpose epsilon: 1.0e-6).
	self
		assertFloatArray: (m4f matVecMul: v4f)
		approxEquals: (m4f transformVector: v4f)
		epsilon: 1.0e-4 ] value.

	"5. Decision tree IR for all installed generic selectors emits switch i64 and compiles live if ORC ABI v4 is supported"
	#( #matMul: #matTranspose #matVecMul: ) do: [ :sel |
		| entry dtIr |
		entry := LLVMGenericDispatch entryFor: sel on: ArrayedCollection.
		dtIr := entry buildDecisionTreeIR.
		self assert: (dtIr includesSubstring: 'switch i64') ].
	LLVMOrcEngine default isGenericDispatcherSupported ifTrue: [
		self assert: LLVMMatrixDispatch compileNativeDispatchers >= 3.
		self assert: (LLVMGenericDispatch entryFor: #matMul: on: ArrayedCollection) isCompiledForCurrentEpoch ].

	"6. Clean uninstall removes selectors cleanly"
	self assert: LLVMMatrixDispatch uninstall.
	self deny: LLVMMatrixDispatch isInstalled.
	self deny: (Float32Array canUnderstand: #matMul:).
	self deny: (Float64Array canUnderstand: #matTranspose).
	self deny: (Float32Array canUnderstand: #matVecMul:).
	self deny: (LLVMMatrix canUnderstand: #matMul:)
]

{ #category : 'tests - ir builder' }
LLVMMatrixTest >> testIRBuilderMatrixIntrinsicsValidationAndLLVM23Lowering [

	| mod64 ir64 mod32 ir32 declCount badMod badFn b p v4f |
	mod64 := self buildComprehensiveMatrixIRModuleAddress32: false.
	ir64 := mod64 printIR.

	self assert: (ir64 includesSubstring:
			 'declare <16 x float> @llvm.matrix.column.major.load.v16f32.i64(ptr, i64, i1 immarg, i32 immarg, i32 immarg)').
	self assert: (ir64 includesSubstring:
			 'declare void @llvm.matrix.column.major.store.v16f32.i64(<16 x float>, ptr, i64, i1 immarg, i32 immarg, i32 immarg)').
	self assert: (ir64 includesSubstring:
			 'declare <16 x float> @llvm.matrix.transpose.v16f32(<16 x float>, i32 immarg, i32 immarg)').
	self assert: (ir64 includesSubstring:
			 'declare <16 x float> @llvm.matrix.multiply.v16f32.v16f32.v16f32(<16 x float>, <16 x float>, i32 immarg, i32 immarg, i32 immarg)').
	self assert: (ir64 includesSubstring:
			 'declare <4 x double> @llvm.matrix.multiply.v4f64.v6f64.v6f64(<6 x double>, <6 x double>, i32 immarg, i32 immarg, i32 immarg)').
	self assert: (ir64 includesSubstring:
			 'declare <4 x i32> @llvm.matrix.multiply.v4i32.v4i32.v4i32(<4 x i32>, <4 x i32>, i32 immarg, i32 immarg, i32 immarg)').
	self assert: (ir64 includesSubstring:
			 'call <16 x float> @llvm.matrix.column.major.load.v16f32.i64(ptr align 4 %a, i64 4, i1 false, i32 4, i32 4)').
	self assert: (ir64 includesSubstring:
			 'call <16 x float> @llvm.matrix.column.major.load.v16f32.i64(ptr %b, i64 4, i1 false, i32 4, i32 4)').
	self assert: (ir64 includesSubstring:
			 'call reassoc contract <16 x float> @llvm.matrix.multiply.v16f32.v16f32.v16f32(').

	"Duplicate intrinsic uses must emit only a single declare line"
	declCount := (ir64 lines select: [ :ln |
		              ln beginsWith: 'declare <16 x float> @llvm.matrix.column.major.load.v16f32.i64' ])
		             size.
	self assert: declCount equals: 1.

	"Verify 32-bit address space (.i32 stride) emits canonical .i32 declarations"
	mod32 := self buildComprehensiveMatrixIRModuleAddress32: true.
	ir32 := mod32 printIR.
	self assert: (ir32 includesSubstring:
			 'declare <16 x float> @llvm.matrix.column.major.load.v16f32.i32(ptr, i32, i1 immarg, i32 immarg, i32 immarg)').
	self assert: (ir32 includesSubstring:
			 'declare void @llvm.matrix.column.major.store.v16f32.i32(<16 x float>, ptr, i32, i1 immarg, i32 immarg, i32 immarg)').

	"Verify strict input validation prevents malformed IR and i32 overflow"
	badMod := LLVMModule named: 'bad_matrix'.
	badFn := badMod
		         defineFunction: 'bad'
		         returnType: LLVMType void
		         paramTypes: { LLVMType ptr }
		         paramNames: #( 'p' ).
	p := badFn argumentAt: 1.
	b := LLVMIRBuilder new.
	b positionAtEnd: (badFn appendBlock: 'entry').
	v4f := b matrixColumnMajorLoad: p stride: 2 rows: 2 cols: 2 elemType: LLVMType float.

	self should: [ b matrixColumnMajorLoad: p stride: 2 rows: 0 cols: 2 elemType: #f32 ] raise: Error.
	self should: [ b matrixColumnMajorLoad: p stride: 1 rows: 2 cols: 2 elemType: #f32 ] raise: Error.
	self should: [ b matrixColumnMajorLoad: (LLVMValue i64: 0) stride: 2 rows: 2 cols: 2 elemType: #f32 ] raise: Error.
	self should: [ b matrixColumnMajorLoad: p stride: 2 rows: 2 cols: 2 elemType: #f32 align: 3 ] raise: Error.
	self should: [ b matrixColumnMajorStore: v4f to: p stride: 4 rows: 4 cols: 4 elemType: #f32 ] raise: Error.
	self should: [ b matrixMultiply: v4f by: v4f rows: 4 inner: 2 cols: 2 elemType: #f32 ] raise: Error.
	self should: [ b matrixMultiply: v4f by: v4f rows: 2 inner: 2 cols: 2 elemType: #f32 fastMathFlags: 'fast' ] raise: Error.
	self should: [
		| v4i |
		v4i := b matrixColumnMajorLoad: p stride: 2 rows: 2 cols: 2 elemType: #i32.
		b matrixMultiply: v4i by: v4i rows: 2 inner: 2 cols: 2 elemType: #i32 fastMathFlags: 'reassoc' ]
		raise: Error.
	self should: [ b matrixTranspose: v4f rows: 3 cols: 2 elemType: #f32 ] raise: Error.
	"H1: i32 dimension and r * c element-count overflow bounds in LLVMIRBuilder"
	self
		should: [ b matrixColumnMajorLoad: p stride: 16r80000000 rows: 16r80000000 cols: 1 elemType: #f32 ]
		raise: Error.
	self
		should: [ b matrixColumnMajorLoad: p stride: 65536 rows: 65536 cols: 65536 elemType: #f32 ]
		raise: Error.
	self
		should: [ b matrixMultiply: v4f by: v4f rows: 65536 inner: 65536 cols: 1 elemType: #f32 ]
		raise: Error
]

{ #category : 'tests - matrix' }
LLVMMatrixTest >> testMatrixConstructorsAccessorsArithmeticAndValidation [

	| mRows mCols id3 cp sum diff scaled norm |
	mRows := LLVMMatrix fromRowsF64: #( #( 1 2 3 ) #( 4 5 6 ) ).
	self assert: mRows rows equals: 2.
	self assert: mRows cols equals: 3.
	self assert: mRows elementType equals: #f64.
	self assert: mRows isFloat64.
	self deny: mRows isFloat32.
	self deny: mRows isSquare.
	"Verify column-major layout: col 1 = (1, 4), col 2 = (2, 5), col 3 = (3, 6)"
	self assert: mRows data asArray equals: #( 1.0 4.0 2.0 5.0 3.0 6.0 ).
	self assert: (mRows at: 2 at: 3) equals: 6.0.
	self assert: (mRows rowAt: 2) equals: #( 4.0 5.0 6.0 ).
	self assert: (mRows columnAt: 2) equals: #( 2.0 5.0 ).
	self assert: mRows asRowArrays equals: #( #( 1.0 2.0 3.0 ) #( 4.0 5.0 6.0 ) ).

	mCols := LLVMMatrix fromColumnsF64: #( #( 1 4 ) #( 2 5 ) #( 3 6 ) ).
	self assert: mCols equals: mRows.

	id3 := LLVMMatrix identityF32: 3.
	self assert: id3 isFloat32.
	self assert: id3 isSquare.
	self assert: (id3 frobeniusNorm - 3.0 sqrt) abs < 1.0e-6.

	cp := mRows copy.
	cp at: 1 at: 1 put: 99.0.
	self assert: (mRows at: 1 at: 1) equals: 1.0.
	self assert: (cp at: 1 at: 1) equals: 99.0.

	sum := mRows + mCols.
	diff := sum - mRows.
	scaled := mRows * 2.5.
	self assert: (diff approxEquals: mRows epsilon: 1.0e-12).
	self assert: (scaled at: 2 at: 3) equals: 15.0.
	norm := (LLVMMatrix fromRowsF64: #( #( 3 4 ) )) frobeniusNorm.
	self assert: (norm - 5.0) abs < 1.0e-12.

	"Bounds, aliasing, and immutability error checks"
	self should: [ LLVMMatrix f32Rows: 0 cols: 3 ] raise: Error.
	self should: [ LLVMMatrix rows: 2 cols: 2 data: (Float32Array new: 5) ] raise: Error.
	self should: [ mRows at: 3 at: 1 ] raise: Error.
	self should: [ mRows at: 1 at: 4 put: 1.0 ] raise: Error.

	"Non-square in-place transpose aliasing must fail"
	self
		should: [
			LLVMMatrix
				primMatTransposeF64Out: mRows data
				a: mRows data
				rows: 2
				cols: 3 ]
		raise: Error.

	"Low-level raw primitive GEMM output C aliasing A or B must fail, whereas high-level LLVMMatrix>>gemm:into:... copies via a temporary buffer cleanly"
	self
		should: [
			| sq |
			sq := LLVMMatrix identityF64: 4.
			LLVMMatrix
				primGemmF64C: sq data
				a: sq data
				b: sq data
				m: 4
				n: 4
				k: 4
				alpha: 1.0
				beta: 0.0
				transA: false
				transB: false ]
		raise: Error.

	"Read-only output buffer must fail"
	self
		should: [
			| ro a |
			ro := LLVMMatrix f32Rows: 4 cols: 4.
			ro data beReadOnlyObject.
			a := LLVMMatrix identityF32: 4.
			a multiplyBy: a into: ro ]
		raise: Error
]

{ #category : 'tests - matrix' }
LLVMMatrixTest >> testMatrixNumericalAccuracyAcrossAllShapesTypesTransposesAndNaNBetaZero [

	#( #f32 #f64 ) do: [ :dtype |
		| eps |
		eps := dtype == #f32
			       ifTrue: [ 1.0e-3 ]
			       ifFalse: [ 1.0e-10 ].

		"1. Fixed square 2x2, 3x3, 4x4 + rectangular & non-multiple-of-4 (1x1, 3x5 * 5x7, 13x17 * 17x11, 64x64)"
		#( #( 1 1 1 ) #( 2 2 2 ) #( 3 3 3 ) #( 4 4 4 ) #( 3 5 7 ) #( 13 17 11 ) #( 64 64 64 ) )
			do: [ :dims |
				| r k c a b actual expected |
				r := dims first.
				k := dims second.
				c := dims third.
				a := self deterministicMatrixRows: r cols: k elemType: dtype seed: r * 17 + k.
				b := self deterministicMatrixRows: k cols: c elemType: dtype seed: k * 31 + c.
				actual := a multiplyBy: b.
				expected := self
					            referenceGemmA: a
					            b: b
					            c: (dtype == #f32
							             ifTrue: [ LLVMMatrix f32Rows: r cols: c ]
							             ifFalse: [ LLVMMatrix f64Rows: r cols: c ])
					            alpha: 1.0
					            beta: 0.0
					            transA: false
					            transB: false.
				self assert: (actual approxEquals: expected epsilon: eps * (k max: 1)) ].

		"2. 4x4 transpose (disjoint and in-place) + rectangular transpose (3x5, 13x17) + 5x5 square in-place"
		[
		| m4 ref4 inPlace4 rect refRect m5 ref5 |
		m4 := self deterministicMatrixRows: 4 cols: 4 elemType: dtype seed: 44.
		ref4 := self referenceTranspose: m4.
		self assert: (m4 transpose approxEquals: ref4 epsilon: eps).
		inPlace4 := m4 copy.
		inPlace4 transposeInto: inPlace4.
		self assert: (inPlace4 approxEquals: ref4 epsilon: eps).

		rect := self deterministicMatrixRows: 13 cols: 17 elemType: dtype seed: 1317.
		refRect := self referenceTranspose: rect.
		self assert: (rect transpose approxEquals: refRect epsilon: eps).

		m5 := self deterministicMatrixRows: 5 cols: 5 elemType: dtype seed: 55.
		ref5 := self referenceTranspose: m5.
		m5 transposeInto: m5.
		self assert: (m5 approxEquals: ref5 epsilon: eps) ] value.

		"3. 4x4 matrix-vector multiply (disjoint and in-place out == vec) + rectangular 5x7 vec-mul"
		[
		| m4 vec refVec outDisjoint inPlaceVec mRect vRect |
		m4 := self deterministicMatrixRows: 4 cols: 4 elemType: dtype seed: 404.
		vec := dtype == #f32
			       ifTrue: [ Float32Array with: 1.25 with: -3.5 with: 2.0 with: -0.75 ]
			       ifFalse: [ Float64Array with: 1.25 with: -3.5 with: 2.0 with: -0.75 ].
		refVec := self referenceVecMulMatrix: m4 vector: vec.
		outDisjoint := m4 transformVector: vec.
		self assertFloatArray: outDisjoint approxEquals: refVec epsilon: eps.
		inPlaceVec := vec copy.
		m4 transformVector: inPlaceVec into: inPlaceVec.
		self assertFloatArray: inPlaceVec approxEquals: refVec epsilon: eps.

		mRect := self deterministicMatrixRows: 5 cols: 7 elemType: dtype seed: 57.
		vRect := dtype == #f32
			         ifTrue: [ Float32Array withAll: #( 1.0 -2.0 0.5 3.0 -1.5 2.25 -0.25 ) ]
			         ifFalse: [ Float64Array withAll: #( 1.0 -2.0 0.5 3.0 -1.5 2.25 -0.25 ) ].
		self
			assertFloatArray: (mRect transformVector: vRect)
			approxEquals: (self referenceVecMulMatrix: mRect vector: vRect)
			epsilon: eps ] value.

		"4. All 4 (transA, transB) combinations with non-trivial alpha/beta AND beta = 0 overwriting NaN in C"
		#( #( false false ) #( true false ) #( false true ) #( true true ) ) do: [ :flags |
			| ta tb aRows aCols bRows bCols a b cOrig cOut ref nanC refZero |
			ta := flags first.
			tb := flags second.
			aRows := ta ifTrue: [ 5 ] ifFalse: [ 3 ].
			aCols := ta ifTrue: [ 3 ] ifFalse: [ 5 ].
			bRows := tb ifTrue: [ 7 ] ifFalse: [ 5 ].
			bCols := tb ifTrue: [ 5 ] ifFalse: [ 7 ].
			a := self deterministicMatrixRows: aRows cols: aCols elemType: dtype seed: 71.
			b := self deterministicMatrixRows: bRows cols: bCols elemType: dtype seed: 83.
			cOrig := self deterministicMatrixRows: 3 cols: 7 elemType: dtype seed: 97.
			cOut := cOrig copy.
			a
				gemm: b
				into: cOut
				alpha: -1.5
				beta: 0.75
				transA: ta
				transB: tb.
			ref := self
				       referenceGemmA: a
				       b: b
				       c: cOrig
				       alpha: -1.5
				       beta: 0.75
				       transA: ta
				       transB: tb.
			self assert: (cOut approxEquals: ref epsilon: eps).

			nanC := cOrig copy.
			1 to: nanC size do: [ :i | nanC data at: i put: Float nan ].
			a
				gemm: b
				into: nanC
				alpha: 2.25
				beta: 0.0
				transA: ta
				transB: tb.
			refZero := self
				           referenceGemmA: a
				           b: b
				           c: cOrig
				           alpha: 2.25
				           beta: 0.0
				           transA: ta
				           transB: tb.
			self assert: (nanC approxEquals: refZero epsilon: eps).

			"Also verify pure-Smalltalk fallback methods directly even when MatrixVM is active"
			dtype == #f32
				ifTrue: [
					| fbC |
					fbC := cOrig data copy.
					LLVMMatrix
						fallbackGemmF32C: fbC
						a: a data
						b: b data
						m: 3
						n: 7
						k: 5
						alpha: -1.5
						beta: 0.75
						transA: ta
						transB: tb.
					self assertFloatArray: fbC approxEquals: cOut data epsilon: eps ]
				ifFalse: [
					| fbC |
					fbC := cOrig data copy.
					LLVMMatrix
						fallbackGemmF64C: fbC
						a: a data
						b: b data
						m: 3
						n: 7
						k: 5
						alpha: -1.5
						beta: 0.75
						transA: ta
						transB: tb.
					self assertFloatArray: fbC approxEquals: cOut data epsilon: eps ] ] ]
]

{ #category : 'tests - adversarial gaps' }
LLVMMatrixTest >> testAlphaBetaEdgeValuesSignedZeroNaNInfFractionsAndIntegers [

	#( #f32 #f64 ) do: [ :dtype |
		| eps isF32 a b cOrig cOut ref k nanInfA nanInfB negZeroA posB negProd |
		isF32 := dtype == #f32.
		eps := isF32
			       ifTrue: [ 1.0e-5 ]
			       ifFalse: [ 1.0e-12 ].
		a := self nonDyadicMatrixRows: 3 cols: 4 elemType: dtype seed: 111.
		b := self nonDyadicMatrixRows: 4 cols: 3 elemType: dtype seed: 222.
		cOrig := self nonDyadicMatrixRows: 3 cols: 3 elemType: dtype seed: 333.

		k := self trackKernel: (LLVMMatrixCompiler
				      compileFusedMatMulAddRows: 3
				      inner: 4
				      cols: 3
				      elemType: dtype
				      transA: false
				      transB: false
				      fastMath: false).

		"1. Fraction, negative SmallInteger, LargePositiveInteger, LargeNegativeInteger, and -0.0 scalars"
		{
			{ (1 / 3). (-2 / 5) }.
			{ -3. -5 }.
			{ -0.0. -0.0 }.
			{ ((1 bitShift: 62) * 1.0e-19). (1 / 7) } } do: [ :pair |
			| alphaVal betaVal cKernel |
			alphaVal := pair first.
			betaVal := pair second.
			cOut := cOrig copy.
			a
				gemm: b
				into: cOut
				alpha: alphaVal
				beta: betaVal
				transA: false
				transB: false.
			ref := self
				       referenceGemmA: a
				       b: b
				       c: cOrig
				       alpha: alphaVal
				       beta: betaVal
				       transA: false
				       transB: false.
			self assert: (cOut approxEquals: ref epsilon: eps).

			cKernel := cOrig copy.
			k
				evaluateOut: cKernel
				a: a
				b: b
				alpha: alphaVal
				beta: betaVal.
			self assert: (cKernel approxEquals: ref epsilon: eps) ].

		"LargeInteger scalar directly converted via asFloat without primitive failure"
		[
		| smallA smallB largeAlpha c1 c2 refLarge |
		smallA := a * 1.0e-20.
		smallB := b.
		largeAlpha := 1 bitShift: 62.
		self deny: largeAlpha class == SmallInteger.
		c1 := cOrig copy.
		smallA
			gemm: smallB
			into: c1
			alpha: largeAlpha
			beta: -1
			transA: false
			transB: false.
		c2 := cOrig copy.
		k
			evaluateOut: c2
			a: smallA
			b: smallB
			alpha: largeAlpha
			beta: -1.
		refLarge := self
			            referenceGemmA: smallA
			            b: smallB
			            c: cOrig
			            alpha: largeAlpha
			            beta: -1
			            transA: false
			            transB: false.
		self assert: (c1 approxEquals: refLarge epsilon: (isF32 ifTrue: [ 1.0e-4 ] ifFalse: [ 1.0e-11 ])).
		self assert: (c2 approxEquals: refLarge epsilon: (isF32 ifTrue: [ 1.0e-4 ] ifFalse: [ 1.0e-11 ])) ] value.

		"2. BLAS alpha == 0.0 (and -0.0) with NaN / +Inf / -Inf inside A and B MUST NOT contaminate C"
		nanInfA := a copy.
		nanInfA at: 1 at: 1 put: Float nan.
		nanInfA at: 2 at: 3 put: Float infinity.
		nanInfB := b copy.
		nanInfB at: 4 at: 2 put: Float negativeInfinity.
		nanInfB at: 1 at: 3 put: Float nan.

		{ 0.0. -0.0 } do: [ :zeroAlpha |
			"2a. alpha = 0, beta = 0 with NaN in C -> clean 0.0"
			| cNan fbBuf kNan cScaled fbScaled kScaled |
			cNan := cOrig copy.
			1 to: cNan size do: [ :i | cNan data at: i put: Float nan ].
			fbBuf := cNan data copy.
			isF32
				ifTrue: [
					LLVMMatrix
						fallbackGemmF32C: fbBuf
						a: nanInfA data
						b: nanInfB data
						m: 3
						n: 3
						k: 4
						alpha: zeroAlpha
						beta: 0.0
						transA: false
						transB: false ]
				ifFalse: [
					LLVMMatrix
						fallbackGemmF64C: fbBuf
						a: nanInfA data
						b: nanInfB data
						m: 3
						n: 3
						k: 4
						alpha: zeroAlpha
						beta: 0.0
						transA: false
						transB: false ].
			1 to: fbBuf size do: [ :i |
				self deny: (fbBuf at: i) isNaN.
				self assert: (fbBuf at: i) equals: 0.0 ].

			kNan := cNan copy.
			k
				evaluateOut: kNan
				a: nanInfA
				b: nanInfB
				alpha: zeroAlpha
				beta: 0.0.
			1 to: kNan size do: [ :i |
				self deny: (kNan data at: i) isNaN.
				self assert: (kNan data at: i) equals: 0.0 ].

			"2b. alpha = 0, beta = 2.0 with finite C -> exact 2.0 * C without reading A/B"
			fbScaled := cOrig data copy.
			isF32
				ifTrue: [
					LLVMMatrix
						fallbackGemmF32C: fbScaled
						a: nanInfA data
						b: nanInfB data
						m: 3
						n: 3
						k: 4
						alpha: zeroAlpha
						beta: 2.0
						transA: false
						transB: false ]
				ifFalse: [
					LLVMMatrix
						fallbackGemmF64C: fbScaled
						a: nanInfA data
						b: nanInfB data
						m: 3
						n: 3
						k: 4
						alpha: zeroAlpha
						beta: 2.0
						transA: false
						transB: false ].
			cScaled := cOrig * 2.0.
			self assertFloatArray: fbScaled approxEquals: cScaled data epsilon: eps.

			kScaled := cOrig copy.
			k
				evaluateOut: kScaled
				a: nanInfA
				b: nanInfB
				alpha: zeroAlpha
				beta: 2.0.
			self assert: (kScaled approxEquals: cScaled epsilon: eps) ].

		"3. beta = NaN must read/propagate NaN (never take the beta == 0 branch)"
		[
		| cBetaNan |
		cBetaNan := cOrig copy.
		k
			evaluateOut: cBetaNan
			a: a
			b: b
			alpha: 1.0
			beta: Float nan.
		self assert: ((1 to: cBetaNan size) allSatisfy: [ :i | (cBetaNan data at: i) isNaN ]) ] value.

		"4. Signed zero (-0.0 * +0.0 = -0.0) preservation in 2x2/3x3/4x4 square multiply"
		negZeroA := isF32
			            ifTrue: [ LLVMMatrix f32Rows: 3 cols: 3 ]
			            ifFalse: [ LLVMMatrix f64Rows: 3 cols: 3 ].
		1 to: 9 do: [ :i | negZeroA data at: i put: -0.0 ].
		posB := isF32
			        ifTrue: [ LLVMMatrix identityF32: 3 ]
			        ifFalse: [ LLVMMatrix identityF64: 3 ].
		1 to: 9 do: [ :i |
			(posB data at: i) = 0.0 ifTrue: [ posB data at: i put: 0.0 ] ].
		negProd := negZeroA multiplyBy: posB.
		1 to: 9 do: [ :i |
			self assert: (negProd data at: i) asFloat signBit equals: 1 ] ]
]

{ #category : 'tests - dispatch' }
LLVMMatrixTest >> testGemmFallbackDiffersOnlyInRounding [
	"The primitive and the fallback add the products of an element in a different order. Both must be
	 within the error bound of a sum of k products: k times the rounding unit times the sum of the
	 magnitudes. Up to 4 products they are equal."

	| random fill |
	random := Random seed: 42.
	fill := [ :buffer |
	        1 to: buffer size do: [ :i | buffer at: i put: (random next - 0.5) * 100 ].
	        buffer ].
	#( 1 4 8 16 33 ) do: [ :k |
		{
			{ Float32Array. 2.0 raisedTo: -23 }.
			{ Float64Array. 2.0 raisedTo: -52 } } do: [ :spec |
			| a b viaPrimitive viaFallback size |
			size := 6.
			a := fill value: (spec first new: size * k).
			b := fill value: (spec first new: k * size).
			viaPrimitive := spec first new: size * size.
			viaFallback := spec first new: size * size.
			spec first = Float32Array
				ifTrue: [
					LLVMMatrix primGemmF32C: viaPrimitive a: a b: b m: size n: size k: k alpha: 1.0 beta: 0.0 transA: false transB: false.
					LLVMMatrix fallbackGemmF32C: viaFallback a: a b: b m: size n: size k: k alpha: 1.0 beta: 0.0 transA: false transB: false ]
				ifFalse: [
					LLVMMatrix primGemmF64C: viaPrimitive a: a b: b m: size n: size k: k alpha: 1.0 beta: 0.0 transA: false transB: false.
					LLVMMatrix fallbackGemmF64C: viaFallback a: a b: b m: size n: size k: k alpha: 1.0 beta: 0.0 transA: false transB: false ].
			1 to: size do: [ :col |
				1 to: size do: [ :row |
					| index magnitude difference |
					index := (col - 1) * size + row.
					magnitude := (1 to: k) inject: 0.0 into: [ :sum :p |
						             sum + ((a at: (p - 1) * size + row) * (b at: (col - 1) * k + p)) abs ].
					difference := ((viaPrimitive at: index) - (viaFallback at: index)) abs.
					k <= 4
						ifTrue: [ self assert: difference equals: 0.0 ]
						ifFalse: [ self assert: difference <= (k * spec second * magnitude) ] ] ] ] ]
]

{ #category : 'tests - adversarial gaps' }
LLVMMatrixTest >> testInPlaceAliasingAcrossAllSizesGemmAndCompiledKernels [

	#( #f32 #f64 ) do: [ :dtype |
		| eps m5 ref5 inPlace5 m13 ref13 inPlace13 a3x5 b5x5 refL inPlaceL a5x5 b5x3 refR inPlaceR gA gB gOrig gRef gInA gInB gSelfRef gSelf kFma kOutA kOutB kChain cM1 cM2 cM3 cRef cIn1 cIn3 |
		eps := dtype == #f32
			       ifTrue: [ 1.0e-3 ]
			       ifFalse: [ 1.0e-10 ].

		"1. 5x5 and 13x13 in-place m multiplyBy: m into: m"
		m5 := self nonDyadicMatrixRows: 5 cols: 5 elemType: dtype seed: 505.
		ref5 := m5 multiplyBy: m5.
		inPlace5 := m5 copy.
		self assert: (inPlace5 multiplyBy: inPlace5 into: inPlace5) == inPlace5.
		self assert: (inPlace5 approxEquals: ref5 epsilon: eps).

		m13 := self nonDyadicMatrixRows: 13 cols: 13 elemType: dtype seed: 1313.
		ref13 := m13 multiplyBy: m13.
		inPlace13 := m13 copy.
		inPlace13 multiplyBy: inPlace13 into: inPlace13.
		self assert: (inPlace13 approxEquals: ref13 epsilon: eps).

		"2. Rectangular in-place multiplyBy:into: (out == a for 3x5 * 5x5, out == b for 5x5 * 5x3)"
		a3x5 := self nonDyadicMatrixRows: 3 cols: 5 elemType: dtype seed: 35.
		b5x5 := self nonDyadicMatrixRows: 5 cols: 5 elemType: dtype seed: 55.
		refL := a3x5 multiplyBy: b5x5.
		inPlaceL := a3x5 copy.
		inPlaceL multiplyBy: b5x5 into: inPlaceL.
		self assert: (inPlaceL approxEquals: refL epsilon: eps).

		a5x5 := b5x5.
		b5x3 := self nonDyadicMatrixRows: 5 cols: 3 elemType: dtype seed: 53.
		refR := a5x5 multiplyBy: b5x3.
		inPlaceR := b5x3 copy.
		a5x5 multiplyBy: inPlaceR into: inPlaceR.
		self assert: (inPlaceR approxEquals: refR epsilon: eps).

		"3. High-level gemm:into:alpha:beta:transA:transB: aliasing (out == a, out == b, out == a == b with non-zero beta)"
		gA := self nonDyadicMatrixRows: 6 cols: 6 elemType: dtype seed: 61.
		gB := self nonDyadicMatrixRows: 6 cols: 6 elemType: dtype seed: 62.
		gOrig := gA copy.
		gRef := self
			        referenceGemmA: gOrig
			        b: gB
			        c: gOrig
			        alpha: 1.25
			        beta: -0.5
			        transA: true
			        transB: false.
		gInA := gOrig copy.
		gInA
			gemm: gB
			into: gInA
			alpha: 1.25
			beta: -0.5
			transA: true
			transB: false.
		self assert: (gInA approxEquals: gRef epsilon: eps).

		gInB := gB copy.
		gRef := self
			        referenceGemmA: gA
			        b: gB
			        c: gB
			        alpha: -0.75
			        beta: 0.25
			        transA: false
			        transB: true.
		gA
			gemm: gInB
			into: gInB
			alpha: -0.75
			beta: 0.25
			transA: false
			transB: true.
		self assert: (gInB approxEquals: gRef epsilon: eps).

		gSelfRef := self
			            referenceGemmA: gA
			            b: gA
			            c: gA
			            alpha: 0.5
			            beta: 1.5
			            transA: false
			            transB: false.
		gSelf := gA copy.
		gSelf
			gemm: gSelf
			into: gSelf
			alpha: 0.5
			beta: 1.5
			transA: false
			transB: false.
		self assert: (gSelf approxEquals: gSelfRef epsilon: eps).

		"4. Compiled ORC/fallback matMulAdd kernel with out == a and out == b"
		kFma := self trackKernel: (LLVMMatrixCompiler
				         compileFusedMatMulAddRows: 5
				         inner: 5
				         cols: 5
				         elemType: dtype
				         transA: false
				         transB: false
				         fastMath: false).
		kOutA := m5 copy.
		kFma
			evaluateOut: kOutA
			a: kOutA
			b: b5x5
			alpha: 1.5
			beta: -0.5.
		self assert: (kOutA
				 approxEquals: (self
						  referenceGemmA: m5
						  b: b5x5
						  c: m5
						  alpha: 1.5
						  beta: -0.5
						  transA: false
						  transB: false)
				 epsilon: eps).

		kOutB := b5x5 copy.
		kFma
			evaluateOut: kOutB
			a: m5
			b: kOutB
			alpha: -1.25
			beta: 0.5.
		self assert: (kOutB
				 approxEquals: (self
						  referenceGemmA: m5
						  b: b5x5
						  c: b5x5
						  alpha: -1.25
						  beta: 0.5
						  transA: false
						  transB: false)
				 epsilon: eps).

		"5. Compiled ORC/fallback chain kernel with out == m1 and out == m3"
		kChain := self trackKernel: (LLVMMatrixCompiler
				           compileFusedChain: #( 4 4 4 4 )
				           elemType: dtype
				           fastMath: false).
		cM1 := self nonDyadicMatrixRows: 4 cols: 4 elemType: dtype seed: 801.
		cM2 := self nonDyadicMatrixRows: 4 cols: 4 elemType: dtype seed: 802.
		cM3 := self nonDyadicMatrixRows: 4 cols: 4 elemType: dtype seed: 803.
		cRef := (cM1 multiplyBy: cM2) multiplyBy: cM3.

		cIn1 := cM1 copy.
		kChain evaluateOut: cIn1 a: cIn1 b: cM2 c: cM3.
		self assert: (cIn1 approxEquals: cRef epsilon: eps).

		cIn3 := cM3 copy.
		kChain evaluateOut: cIn3 a: cM1 b: cM2 c: cIn3.
		self assert: (cIn3 approxEquals: cRef epsilon: eps) ]
]

{ #category : 'tests - adversarial gaps' }
LLVMMatrixTest >> testLongChainsDimensionCapsIRBuilderI32CapsAndMockInstallFailure [

	| m1 m2 m3 m4 m5 ref4 k4 out4 ref5 k5 out5 ir14 mockCls mockEng compiler fallbackKernel a2 b2 |
	"1. 4-matrix and 5-matrix chains exercise the perform:withArguments: path"
	m1 := self nonDyadicMatrixRows: 2 cols: 3 elemType: #f64 seed: 1001.
	m2 := self nonDyadicMatrixRows: 3 cols: 4 elemType: #f64 seed: 1002.
	m3 := self nonDyadicMatrixRows: 4 cols: 2 elemType: #f64 seed: 1003.
	m4 := self nonDyadicMatrixRows: 2 cols: 5 elemType: #f64 seed: 1004.
	m5 := self nonDyadicMatrixRows: 5 cols: 3 elemType: #f64 seed: 1005.

	ref4 := ((m1 multiplyBy: m2) multiplyBy: m3) multiplyBy: m4.
	k4 := self trackKernel: (LLVMMatrixCompiler
			       compileFusedChain: #( 2 3 4 2 5 )
			       elemType: #f64
			       fastMath: false).
	out4 := k4 evaluateMatrices: { m1. m2. m3. m4 }.
	self assert: (out4 approxEquals: ref4 epsilon: 1.0e-11).

	ref5 := ref4 multiplyBy: m5.
	k5 := self trackKernel: (LLVMMatrixCompiler
			       compileFusedChain: #( 2 3 4 2 5 3 )
			       elemType: #f64
			       fastMath: true).
	out5 := k5 evaluateMatrices: { m1. m2. m3. m4. m5 }.
	self assert: (out5 approxEquals: ref5 epsilon: 1.0e-10).

	"Chain runtime failure checks: wrong matrix count, mismatched shape, read-only output"
	self should: [ k4 evaluateMatrices: { m1. m2. m3 } ] raise: Error.
	self should: [ k4 evaluateMatrices: { m1. m2. m4. m4 } ] raise: Error.
	self
		should: [
			| ro |
			ro := (Float64Array new: 10) beReadOnlyObject; yourself.
			k4 evaluateOut: ro matrices: { m1. m2. m3. m4 } ]
		raise: Error.

	"2. Chain length 14 (15 primitive args = Pharo max) builds IR cleanly; chain length 15 (> 14) is rejected upfront"
	ir14 := LLVMMatrixCompiler
		        buildFusedChainIRForSymbol: 'chain14_ok'
		        shapes: (Array new: 15 withAll: 2)
		        elemType: #f32
		        fastMath: false.
	self assert: (ir14 includesSubstring: 'define void @chain14_ok()').

	self
		should: [
			LLVMMatrixCompiler
				compileFusedChain: (Array new: 16 withAll: 2)
				elemType: #f32
				fastMath: false ]
		raise: Error.
	self
		should: [
			LLVMMatrixCompiler
				buildFusedChainIRForSymbol: 'chain15_bad'
				shapes: (Array new: 16 withAll: 2)
				elemType: #f32
				fastMath: false ]
		raise: Error.

	"3. H1: Kernel dimensions > 16 are rejected upfront before building IR"
	self
		should: [
			LLVMMatrixCompiler
				compileFusedMatMulAddRows: 17
				inner: 4
				cols: 4
				elemType: #f64
				transA: false
				transB: false
				fastMath: false ]
		raise: Error.
	self
		should: [
			LLVMMatrixCompiler
				compileFusedMatMulAddRows: 4
				inner: 17
				cols: 4
				elemType: #f64
				transA: false
				transB: false
				fastMath: false ]
		raise: Error.
	self
		should: [
			LLVMMatrixCompiler
				compileFusedMatMulAddRows: 4
				inner: 4
				cols: 17
				elemType: #f64
				transA: false
				transB: false
				fastMath: false ]
		raise: Error.
	self
		should: [
			LLVMMatrixCompiler
				compileFusedChain: #( 4 17 4 )
				elemType: #f32
				fastMath: false ]
		raise: Error.

	"4. Mock LLVMOrcEngine raising LLVMOrcError during installNamedPrimitive: returns a working fallback kernel and restores disabled state"
	mockCls := LLVMOrcEngine newAnonymousSubclass.
	mockCls addInstVarNamed: 'mockEnabled'.
	mockCls compile: 'isAvailable ^ true'.
	mockCls compile: 'isEnabled ^ mockEnabled == true'.
	mockCls compile: 'enable mockEnabled := true. ^ true'.
	mockCls compile: 'disable mockEnabled := false. ^ false'.
	mockCls compile: 'isPrimitiveOverrideSupported ^ true'.
	mockCls compile: 'isMatrixIntrinsicsSupported ^ true'.
	mockCls compile:
		'installNamedPrimitive: p module: m ir: ir symbol: s optLevel: o LLVMOrcError signal: ''simulated ORC compile failure'''.
	mockEng := mockCls new.
	self deny: mockEng isEnabled.

	compiler := LLVMMatrixCompiler new
		            engine: mockEng;
		            yourself.
	fallbackKernel := self trackKernel: (compiler
			                   compileFusedMatMulAddRows: 2
			                   inner: 2
			                   cols: 2
			                   elemType: #f64
			                   transA: false
			                   transB: false
			                   fastMath: false).
	self deny: fallbackKernel isInstalled.
	self deny: mockEng isEnabled.
	a2 := LLVMMatrix fromRowsF64: #( #( 1.5 -2.0 ) #( 3.0 0.5 ) ).
	b2 := LLVMMatrix fromRowsF64: #( #( 2.0 1.0 ) #( -1.0 4.0 ) ).
	self assert: ((fallbackKernel evaluateA: a2 b: b2) approxEquals: (a2 multiplyBy: b2) epsilon: 1.0e-12).

	"5. Dead #matrix pragma kind removed from LLVMAOTPragmaPlugin"
	self deny: (LLVMAOTPragmaPlugin validIntrinsicKinds includes: #matrix)
]

{ #category : 'tests - adversarial gaps' }
LLVMMatrixTest >> testNonDyadicFloat32RoundingMatrixVMVsFallbackAndStrictVsFastMath [

	"1. Fixed 2x2, 3x3, 4x4 and 4x4 vec-mul on non-dyadic Float32 data: MatrixVM vs pure-Smalltalk fallback"
	#( 2 3 4 ) do: [ :dim |
		| a b primOut fbOut |
		a := self nonDyadicMatrixRows: dim cols: dim elemType: #f32 seed: 4100 + dim.
		b := self nonDyadicMatrixRows: dim cols: dim elemType: #f32 seed: 5200 + dim.
		primOut := (a multiplyBy: b) data.
		fbOut := Float32Array new: dim * dim.
		LLVMMatrix
			fallbackMatSquareMulSize: dim
			out: fbOut
			a: a data
			b: b data
			isF32: true.
		"No FMA contraction in fixed kernels and matching accumulation order -> exact Float32 equality"
		self assert: primOut equals: fbOut ].

	[
	| m4 vec primVec fbVec aRect bRect primRect fbRect kStrict kFast strictOut fastOut f64Ref fmaA fmaB fmaCStrict fmaCFast kFmaStrict kFmaFast eps12 |
	m4 := self nonDyadicMatrixRows: 4 cols: 4 elemType: #f32 seed: 6104.
	vec := Float32Array
		       with: 1.0 / 3.0
		       with: Float pi negated
		       with: 1.0 / 7.0
		       with: 2.0 sqrt.
	primVec := m4 transformVector: vec.
	fbVec := Float32Array new: 4.
	LLVMMatrix
		fallbackMat4x4VecMulOut: fbVec
		mat: m4 data
		vec: vec
		isF32: true.
	self assert: primVec equals: fbVec.

	"2. Rectangular 11x13 * 13x9 non-dyadic Float32 GEMM: MatrixVM vs fallback vs Float64 reference"
	aRect := self nonDyadicMatrixRows: 11 cols: 13 elemType: #f32 seed: 7113.
	bRect := self nonDyadicMatrixRows: 13 cols: 9 elemType: #f32 seed: 8139.
	primRect := aRect multiplyBy: bRect.
	fbRect := Float32Array new: 11 * 9.
	LLVMMatrix
		fallbackGemmF32C: fbRect
		a: aRect data
		b: bRect data
		m: 11
		n: 9
		k: 13
		alpha: 1.0
		beta: 0.0
		transA: false
		transB: false.
	f64Ref := (aRect asFloat64Matrix multiplyBy: bRect asFloat64Matrix) asFloat32Matrix.
	self assertFloatArray: primRect data approxEquals: fbRect epsilon: 1.0e-5.
	self assert: (primRect approxEquals: f64Ref epsilon: 1.0e-5).

	"3. Strict vs fastMath: true ORC/fallback kernels on non-dyadic Float32 inputs + FMA-sensitive cancellation triple"
	kStrict := self trackKernel: (LLVMMatrixCompiler
			            compileFusedMatMulAddRows: 4
			            inner: 4
			            cols: 4
			            elemType: #f32
			            transA: false
			            transB: false
			            fastMath: false).
	kFast := self trackKernel: (LLVMMatrixCompiler
			          compileFusedMatMulAddRows: 4
			          inner: 4
			          cols: 4
			          elemType: #f32
			          transA: false
			          transB: false
			          fastMath: true).
	strictOut := kStrict evaluateA: m4 b: m4.
	fastOut := kFast evaluateA: m4 b: m4.
	self assert: (strictOut approxEquals: (m4 asFloat64Matrix multiplyBy: m4 asFloat64Matrix) asFloat32Matrix epsilon: 1.0e-5).
	self assert: (fastOut approxEquals: (m4 asFloat64Matrix multiplyBy: m4 asFloat64Matrix) asFloat32Matrix epsilon: 1.0e-5).

	"1x1x1 FMA-sensitive cancellation: (1 + 2^-12)*(1 + 2^-12) + (-1 - 2^-11)
	 Under strict two-rounding Float32: (1 + 2^-12)^2 rounds to (1 + 2^-11), so sum = 0.0;
	 under hardware FMA (when ORC fastMath contracts), sum = 2^-24 (~5.96e-8)."
	eps12 := 1.0 / 4096.0.
	fmaA := LLVMMatrix rows: 1 cols: 1 data: (Float32Array with: 1.0 + eps12).
	fmaB := LLVMMatrix rows: 1 cols: 1 data: (Float32Array with: 1.0 + eps12).
	fmaCStrict := LLVMMatrix rows: 1 cols: 1 data: (Float32Array with: -1.0 - (2.0 * eps12)).
	fmaCFast := fmaCStrict copy.
	kFmaStrict := self trackKernel: (LLVMMatrixCompiler
			               compileFusedMatMulAddRows: 1
			               inner: 1
			               cols: 1
			               elemType: #f32
			               transA: false
			               transB: false
			               fastMath: false).
	kFmaFast := self trackKernel: (LLVMMatrixCompiler
			             compileFusedMatMulAddRows: 1
			             inner: 1
			             cols: 1
			             elemType: #f32
			             transA: false
			             transB: false
			             fastMath: true).
	kFmaStrict
		evaluateOut: fmaCStrict
		a: fmaA
		b: fmaB
		alpha: 1.0
		beta: 1.0.
	self assert: (fmaCStrict at: 1 at: 1) equals: 0.0.
	kFmaFast
		evaluateOut: fmaCFast
		a: fmaA
		b: fmaB
		alpha: 1.0
		beta: 1.0.
	self assert: ((fmaCFast at: 1 at: 1) = 0.0 or: [
			 ((fmaCFast at: 1 at: 1) - (eps12 * eps12)) abs <= 1.0e-12 ]) ] value
]

{ #category : 'tests - adversarial gaps' }
LLVMMatrixTest >> testOddLengthFloat32OverflowHeaderBufferClassGuardsAndForwarders [

	| a16 b16 ref16 k16Fma k16Chain sentinel badBuffers32 badBuffers64 kF64 |
	a16 := self nonDyadicMatrixRows: 16 cols: 16 elemType: #f32 seed: 1601.
	b16 := self nonDyadicMatrixRows: 16 cols: 16 elemType: #f32 seed: 1602.
	ref16 := a16 multiplyBy: b16.
	k16Fma := self trackKernel: (LLVMMatrixCompiler
			           compileFusedMatMulAddRows: 16
			           inner: 16
			           cols: 16
			           elemType: #f32
			           transA: false
			           transB: false
			           fastMath: false).
	k16Chain := self trackKernel: (LLVMMatrixCompiler
			             compileFusedChain: #( 16 16 16 )
			             elemType: #f32
			             fastMath: false).

	"1. Odd- and even-length Float32Arrays across the Spur64 255-slot overflow header boundary:
	    509 elements = 255 slots (fmt 11, overflow header!),
	    510 elements = 255 slots (fmt 10, overflow header!),
	    511 elements = 256 slots (fmt 11, overflow header!)"
	sentinel := -77.25.
	#( 509 510 511 513 ) do: [ :bufLen |
		| rawOut rawA rawB rawChainOut |
		rawOut := Float32Array new: bufLen withAll: sentinel.
		rawA := Float32Array new: bufLen withAll: sentinel.
		rawB := Float32Array new: bufLen withAll: sentinel.
		1 to: 256 do: [ :i |
			rawA at: i put: (a16 data at: i).
			rawB at: i put: (b16 data at: i) ].

		k16Fma
			evaluateOut: rawOut
			a: rawA
			b: rawB
			alpha: 1.0
			beta: 0.0.
		self
			assertFloatArray: (rawOut copyFrom: 1 to: 256)
			approxEquals: ref16 data
			epsilon: 1.0e-4.
		self assert: ((257 to: bufLen) allSatisfy: [ :i | (rawOut at: i) = sentinel ]).

		rawChainOut := Float32Array new: bufLen withAll: sentinel.
		k16Chain evaluateOut: rawChainOut matrices: { rawA. rawB }.
		self
			assertFloatArray: (rawChainOut copyFrom: 1 to: 256)
			approxEquals: ref16 data
			epsilon: 1.0e-4.
		self assert: ((257 to: bufLen) allSatisfy: [ :i | (rawChainOut at: i) = sentinel ]).

		rawOut atAllPut: sentinel.
		LLVMMatrix
			primGemmF32C: rawOut
			a: rawA
			b: rawB
			m: 16
			n: 16
			k: 16
			alpha: 1.0
			beta: 0.0
			transA: false
			transB: false.
		self
			assertFloatArray: (rawOut copyFrom: 1 to: 256)
			approxEquals: ref16 data
			epsilon: 1.0e-4.
		self assert: ((257 to: bufLen) allSatisfy: [ :i | (rawOut at: i) = sentinel ]) ].

	"2. M2: WideString, WordArray, Bitmap (fmt 10..11) and DoubleWordArray (fmt 9) MUST be rejected by BOTH MatrixVM and ORC kernels"
	badBuffers32 := OrderedCollection
		                with: (WideString new: 256)
		                with: (WordArray new: 256).
	Smalltalk globals at: #Bitmap ifPresent: [ :bmpCls |
		badBuffers32 add: (bmpCls new: 256) ].
	badBuffers32 do: [ :badBuf |
		self
			should: [
				k16Fma
					evaluateOut: badBuf
					a: a16 data
					b: b16 data
					alpha: 1.0
					beta: 0.0 ]
			raise: Error.
		self
			should: [
				k16Fma
					evaluateOut: (Float32Array new: 256)
					a: badBuf
					b: b16 data
					alpha: 1.0
					beta: 0.0 ]
			raise: Error.
		self
			should: [ k16Chain evaluateOut: badBuf matrices: { a16 data. b16 data } ]
			raise: Error.
		self
			should: [
				LLVMMatrix
					primMat4x4MulF32Out: badBuf
					a: (Float32Array new: 16)
					b: (Float32Array new: 16) ]
			raise: Error.
		self
			should: [
				LLVMMatrix
					primGemmF32C: badBuf
					a: a16 data
					b: b16 data
					m: 16
					n: 16
					k: 16
					alpha: 1.0
					beta: 0.0
					transA: false
					transB: false ]
			raise: Error ].

	kF64 := self trackKernel: (LLVMMatrixCompiler
			         compileFusedMatMulAddRows: 2
			         inner: 2
			         cols: 2
			         elemType: #f64
			         transA: false
			         transB: false
			         fastMath: false).
	badBuffers64 := OrderedCollection new.
	Smalltalk globals at: #DoubleWordArray ifPresent: [ :dwCls |
		badBuffers64 add: (dwCls new: 16) ].
	badBuffers64 add: (WordArray new: 32).
	badBuffers64 do: [ :bad64 |
		self
			should: [
				kF64
					evaluateOut: bad64
					a: (Float64Array new: 4)
					b: (Float64Array new: 4)
					alpha: 1.0
					beta: 0.0 ]
			raise: Error.
		self
			should: [
				kF64
					evaluateOut: (Float64Array new: 4)
					a: bad64
					b: (Float64Array new: 4)
					alpha: 1.0
					beta: 0.0 ]
			raise: Error.
		self
			should: [
				LLVMMatrix
					primMat2x2MulF64Out: bad64
					a: (Float64Array new: 4)
					b: (Float64Array new: 4) ]
			raise: Error ].

	"3. M3: Forwarded buffers (after becomeForward: and Spur64 young-object pinInMemory) evaluate cleanly without raising #'bad argument'"
	[
	| oldOut replacementOut oldA replacementA pinnedOut holder |
	oldOut := Float32Array new: 256.
	replacementOut := Float32Array new: 256.
	oldA := a16 data copy.
	replacementA := a16 data copy.
	oldOut becomeForward: replacementOut.
	oldA becomeForward: replacementA.
	k16Fma
		evaluateOut: oldOut
		a: oldA
		b: b16 data
		alpha: 1.0
		beta: 0.0.
	self assertFloatArray: replacementOut approxEquals: ref16 data epsilon: 1.0e-4.

	"Spur64 young-object pinInMemory turns the young buffer into a forwarder to an old-space pinned clone"
	holder := Array with: (Float32Array new: 256) with: a16 data copy.
	(holder first respondsTo: #pinInMemory) ifTrue: [
		holder first pinInMemory.
		holder second pinInMemory ].
	k16Fma
		evaluateOut: holder first
		a: holder second
		b: b16 data
		alpha: 1.0
		beta: 0.0.
	pinnedOut := holder first.
	self assertFloatArray: pinnedOut approxEquals: ref16 data epsilon: 1.0e-4 ] value
]

{ #category : 'tests - adversarial gaps' }
LLVMMatrixTest >> testScaledFrobeniusNormRelativeApproxEqualsSqrtFloorAndDispatchAtomicity [

	| huge tiny infMat nanInfMat bigA bigB bigBad exactN exactSq nonSq stubBefore |
	"1. Scaled Frobenius norm prevents overflow (> 1e154) and underflow (< 1e-160), and preserves NaN > Inf"
	huge := LLVMMatrix fromRowsF64: { { 3.0e200. 4.0e200 } }.
	self deny: huge frobeniusNorm isInfinite.
	self assert: ((huge frobeniusNorm - 5.0e200) abs / 5.0e200) < 1.0e-12.

	tiny := LLVMMatrix fromRowsF64: { { 3.0e-200. 4.0e-200 } }.
	self deny: tiny frobeniusNorm = 0.0.
	self assert: ((tiny frobeniusNorm - 5.0e-200) abs / 5.0e-200) < 1.0e-12.

	infMat := LLVMMatrix fromRowsF64: { { Float infinity. 1.0 } }.
	self assert: infMat frobeniusNorm isInfinite.

	nanInfMat := LLVMMatrix fromRowsF64: { { Float infinity. Float nan } }.
	self assert: nanInfMat frobeniusNorm isNaN.

	"2. Combined relative + absolute tolerance in approxEquals:epsilon:"
	bigA := LLVMMatrix fromRowsF64: #( #( 1.0e12 -2.0e12 ) #( 3.0e12 4.0e12 ) ).
	bigB := LLVMMatrix fromRowsF64: {
			        { (1.0e12 + 1.0e-2). (-2.0e12 - 1.0e-2) }.
			        { (3.0e12 + 1.0e-2). (4.0e12 - 1.0e-2) } }.
	bigBad := LLVMMatrix fromRowsF64: {
			          { (1.0e12 + 100.0). -2.0e12 }.
			          { 3.0e12. 4.0e12 } }.
	self assert: (bigA approxEquals: bigB epsilon: 1.0e-11).
	self deny: (bigA approxEquals: bigBad epsilon: 1.0e-11).
	self deny: (bigA approxEquals: bigB epsilon: -1.0e-11).

	"3. Exact sqrtFloor in squareDimensionForLength: where Float sqrt rounds falsely"
	exactN := (1 bitShift: 27) + 1.
	exactSq := exactN * exactN.
	nonSq := exactSq - 1.
	self assert: nonSq asFloat sqrt truncated * nonSq asFloat sqrt truncated ~= nonSq.
	self assert: (LLVMMatrix squareDimensionForLength: exactSq) equals: exactN.
	self assert: (LLVMMatrixDispatch squareDimensionForLength: exactSq) equals: exactN.
	self should: [ LLVMMatrix squareDimensionForLength: nonSq ] raise: Error.
	self should: [ LLVMMatrixDispatch squareDimensionForLength: nonSq ] raise: Error.

	"4. LLVMMatrixDispatch install idempotency and safe uninstall preserving independent selectors"
	LLVMMatrixDispatch uninstall.
	self deny: LLVMMatrixDispatch isInstalled.
	self deny: LLVMMatrixDispatch uninstall.

	"Pre-existing independent selector when uninstalled MUST NOT be removed by uninstall"
	[
	LLVMGenericDispatch
		for: #matTranspose
		on: LLVMMatrix
		when: { LLVMMatrix }
		compile: 'matTranspose ^ self'.
	self assert: (LLVMGenericDispatch entryFor: #matTranspose on: LLVMMatrix) notNil.
	self deny: LLVMMatrixDispatch uninstall.
	self assert: (LLVMGenericDispatch entryFor: #matTranspose on: LLVMMatrix) notNil ]
		ensure: [
			[ LLVMGenericDispatch undefine: #matTranspose on: LLVMMatrix ]
				on: Error
				do: [ :ignore | ] ].

	LLVMMatrixDispatch install.
	self assert: LLVMMatrixDispatch isInstalled.
	stubBefore := ArrayedCollection >> #matMul:.
	LLVMMatrixDispatch install.
	self assert: LLVMMatrixDispatch isInstalled.
	self assert: (ArrayedCollection >> #matMul:) == stubBefore.

	"5. Atomic rollback on partial install failure leaves Installed = false and rolls back earlier registrations"
	LLVMMatrixDispatch uninstall.
	[
	| failingDispatchSub |
	failingDispatchSub := LLVMMatrixDispatch newAnonymousSubclass.
	failingDispatchSub class compile:
		'installOnLLVMMatrixTracking: targetList Error signal: ''simulated partial install failure'''.
	self should: [ failingDispatchSub install ] raise: Error.
	self deny: LLVMMatrixDispatch isInstalled.
	self assert: LLVMMatrixDispatch installedTargets isEmpty.
	self assert: (LLVMGenericDispatch entryFor: #matMul: on: ArrayedCollection) isNil.
	self assert: (LLVMGenericDispatch entryFor: #matTranspose on: ArrayedCollection) isNil.
	self assert: (LLVMGenericDispatch entryFor: #matVecMul: on: ArrayedCollection) isNil ] value.
	LLVMMatrixDispatch install.
	self assert: LLVMMatrixDispatch isInstalled
]

{ #category : 'tests - ir builder' }
LLVMMatrixTest >> testVerifyAllMatrixIRPipelinesWithOptAndLlc [
	"End-to-end external LLVM 23 `opt -passes=lower-matrix-intrinsics,verify`, `opt -O3`, and `llc` verification across LLVMIRBuilder (64-bit & wasm32), LLVMMatrixCompiler (matMulAdd & chain), and LLVMMatrixDispatch decision trees. Explicitly signals `self skip:` (M8) if `opt`/`llc` are not installed."

	| ir64 ir32 fmaIr chainStrictIr chainFastIr |
	ir64 := (self buildComprehensiveMatrixIRModuleAddress32: false) printIR.
	self
		verifyMatrixIR: ir64
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'irbuilder_matrix_64'.

	ir32 := (self buildComprehensiveMatrixIRModuleAddress32: true) printIR.
	self
		verifyMatrixIR: ir32
		triples: #( 'wasm32-unknown-unknown' )
		label: 'irbuilder_matrix_wasm32'.

	fmaIr := LLVMMatrixCompiler
		         buildFusedMatMulAddIRForSymbol: 'verify_fma_4x3x2_f64'
		         rows: 4
		         inner: 3
		         cols: 2
		         elemType: #f64
		         transA: false
		         transB: true
		         fastMath: false.
	self
		verifyMatrixIR: fmaIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'fma_4x3x2_f64_transB'.

	chainStrictIr := LLVMMatrixCompiler
		                 buildFusedChainIRForSymbol: 'verify_chain_strict'
		                 shapes: #( 3 4 2 5 )
		                 elemType: #f32
		                 fastMath: false.
	self
		verifyMatrixIR: chainStrictIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'chain_3x4x2x5_f32_strict'.

	chainFastIr := LLVMMatrixCompiler
		               buildFusedChainIRForSymbol: 'verify_chain_fast'
		               shapes: #( 3 4 2 5 )
		               elemType: #f32
		               fastMath: true.
	self
		verifyMatrixIR: chainFastIr
		triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
		label: 'chain_3x4x2x5_f32_fast'.

	LLVMMatrixDispatch install.
	#( #matMul: #matTranspose #matVecMul: ) do: [ :sel |
		| dtIr |
		dtIr := (LLVMGenericDispatch entryFor: sel on: ArrayedCollection) buildDecisionTreeIR.
		self
			verifyMatrixIR: dtIr
			triples: #( 'x86_64-unknown-linux-gnu' 'aarch64-unknown-linux-gnu' )
			label: 'matrix_gd_' , (sel asString copyReplaceAll: ':' with: '') ]
]

{ #category : 'helpers' }
LLVMMatrixTest >> trackKernel: aCompiledKernel [

	compiledKernels add: aCompiledKernel.
	^ aCompiledKernel
]

{ #category : 'helpers - tools' }
LLVMMatrixTest >> verifyMatrixIR: irString triples: triplesArray label: labelString [

	| optPath llcPath dir inFile lowerFile opt3File rc |
	optPath := self discoverLLVMToolNamed: 'opt' envVar: 'LLVMIR_OPT'.
	llcPath := self discoverLLVMToolNamed: 'llc' envVar: 'LLVMIR_LLC'.
	(optPath isNil or: [ llcPath isNil ]) ifTrue: [
		self skip: 'LLVM opt/llc tools not found in PATH or ~/.local/opt/llvm' ].
	(Smalltalk globals includesKey: #LibC) ifFalse: [
		self skip: 'LibC FFI shell execution unavailable in this image' ].

	dir := FileLocator temp / ('llvm_matrix_test_' , UUID new asString).
	dir ensureCreateDirectory.
	[
		inFile := dir / (labelString , '.ll').
		lowerFile := dir / (labelString , '.lowered.ll').
		opt3File := dir / (labelString , '.opt3.ll').
		inFile writeStreamDo: [ :s | s nextPutAll: irString ].

		rc := self runShellCommand:
			      '"' , optPath , '" -passes=lower-matrix-intrinsics,verify -S "'
			      , inFile fullName , '" -o "' , lowerFile fullName , '"'.
		rc ifNil: [
			self skip: 'Shell command execution via LibC unavailable on this runtime' ].
		self
			assert: rc = 0
			description: 'opt -passes=lower-matrix-intrinsics,verify failed for ' , labelString.

		rc := self runShellCommand:
			      '"' , optPath , '" -O3 -S "'
			      , lowerFile fullName , '" -o "' , opt3File fullName , '"'.
		self
			assert: rc = 0
			description: 'opt -O3 after lower-matrix-intrinsics failed for ' , labelString.

		triplesArray do: [ :triple |
			| asmFile extraFlags |
			asmFile := dir / (labelString , '.' , (triple copyReplaceAll: '-' with: '_') , '.s').
			extraFlags := (triple beginsWith: 'wasm32')
				              ifTrue: [ ' -mattr=+simd128' ]
				              ifFalse: [ '' ].
			rc := self runShellCommand:
				      '"' , llcPath , '" -O2 -mtriple=' , triple , extraFlags , ' "'
				      , opt3File fullName , '" -o "' , asmFile fullName , '"'.
			self
				assert: rc = 0
				description: 'llc (' , triple , ') failed for ' , labelString ].
		^ opt3File contents ]
		ensure: [ [ dir ensureDeleteAll ] on: Error do: [ :ignore | ] ]
]

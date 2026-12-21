"
I am a compiled handle returned by `LLVMMatrixCompiler` representing a fused `@llvm.matrix.*` pipeline (`#matMulAdd` or `#chain`).

When `LLVMOrcEngine` ABI v3 with `@llvm.matrix.*` lowering is available, my `#isInstalled` is `true` and evaluation invokes native `-mcpu=native` machine code directly via my anonymous helper class named primitive override with zero intermediate heap allocations; `#dispose` reverts the named primitive override and retires the ORC code unit cleanly.
"
Class {
	#name : 'LLVMCompiledMatrixKernel',
	#superclass : 'Object',
	#instVars : [
		'kind',
		'symbolName',
		'primitiveName',
		'moduleName',
		'ir',
		'elemType',
		'rows',
		'inner',
		'cols',
		'transA',
		'transB',
		'fastMath',
		'matrixShapes',
		'helperClass',
		'helperInstance',
		'orcOverride',
		'engine',
		'disposed'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'private - fallback' }
LLVMCompiledMatrixKernel class >> fallbackChainOut: outBuf inputs: inputBufs shapes: shapesArray elemType: elemTypeSym errorCode: ec [

	| isF32 cur curRows curCols outRows outCols |
	ec == #'no modification' ifTrue: [
		Error signal: 'Fused matrix kernel output buffer is read-only' ].
	ec == #'bad number of arguments' ifTrue: [
		Error signal: 'Wrong argument count passed to fused matrix chain kernel' ].

	isF32 := elemTypeSym == #f32.
	outRows := shapesArray first first.
	outCols := shapesArray last second.
	LLVMMatrix
		validateBuffer: outBuf
		isF32: isF32
		minSize: outRows * outCols
		writable: true
		named: 'out'.
	shapesArray withIndexDo: [ :pair :idx |
		LLVMMatrix
			validateBuffer: (inputBufs at: idx)
			isF32: isF32
			minSize: pair first * pair second
			writable: false
			named: 'm' , idx asString ].

	curRows := shapesArray first first.
	curCols := shapesArray first second.
	cur := inputBufs first.
	2 to: shapesArray size do: [ :idx |
		| nextCols nextBuf tmpOut |
		nextCols := (shapesArray at: idx) second.
		nextBuf := inputBufs at: idx.
		tmpOut := idx = shapesArray size
			          ifTrue: [
				          (outBuf == cur or: [ outBuf == nextBuf ])
					          ifTrue: [
						          isF32
							          ifTrue: [ Float32Array new: curRows * nextCols ]
							          ifFalse: [ Float64Array new: curRows * nextCols ] ]
					          ifFalse: [ outBuf ] ]
			          ifFalse: [
				          isF32
					          ifTrue: [ Float32Array new: curRows * nextCols ]
					          ifFalse: [ Float64Array new: curRows * nextCols ] ].
		isF32
			ifTrue: [
				LLVMMatrix
					fallbackGemmF32C: tmpOut
					a: cur
					b: nextBuf
					m: curRows
					n: nextCols
					k: curCols
					alpha: 1.0
					beta: 0.0
					transA: false
					transB: false ]
			ifFalse: [
				LLVMMatrix
					fallbackGemmF64C: tmpOut
					a: cur
					b: nextBuf
					m: curRows
					n: nextCols
					k: curCols
					alpha: 1.0
					beta: 0.0
					transA: false
					transB: false ].
		(idx = shapesArray size and: [ tmpOut ~~ outBuf ]) ifTrue: [
			1 to: curRows * nextCols do: [ :i | outBuf at: i put: (tmpOut at: i) ] ].
		cur := tmpOut.
		curCols := nextCols ].
	^ outBuf
]

{ #category : 'private - fallback' }
LLVMCompiledMatrixKernel class >> fallbackMatMulAddOut: outBuf a: aBuf b: bBuf alpha: alpha beta: beta rows: r inner: k cols: c elemType: elemTypeSym transA: transABool transB: transBBool errorCode: ec [

	| isF32 targetBuf |
	ec == #'no modification' ifTrue: [
		Error signal: 'Fused matrix kernel output buffer is read-only' ].
	ec == #'bad number of arguments' ifTrue: [
		Error signal: 'Wrong argument count passed to fused matrix kernel' ].

	isF32 := elemTypeSym == #f32.
	LLVMMatrix
		validateBuffer: outBuf
		isF32: isF32
		minSize: r * c
		writable: true
		named: 'outC'.
	LLVMMatrix
		validateBuffer: aBuf
		isF32: isF32
		minSize: r * k
		writable: false
		named: 'a'.
	LLVMMatrix
		validateBuffer: bBuf
		isF32: isF32
		minSize: k * c
		writable: false
		named: 'b'.
	targetBuf := (outBuf == aBuf or: [ outBuf == bBuf ])
		             ifTrue: [ outBuf copy ]
		             ifFalse: [ outBuf ].
	isF32
		ifTrue: [
			LLVMMatrix
				fallbackGemmF32C: targetBuf
				a: aBuf
				b: bBuf
				m: r
				n: c
				k: k
				alpha: alpha
				beta: beta
				transA: transABool
				transB: transBBool ]
		ifFalse: [
			LLVMMatrix
				fallbackGemmF64C: targetBuf
				a: aBuf
				b: bBuf
				m: r
				n: c
				k: k
				alpha: alpha
				beta: beta
				transA: transABool
				transB: transBBool ].
	targetBuf ~~ outBuf ifTrue: [
		1 to: r * c do: [ :i | outBuf at: i put: (targetBuf at: i) ] ].
	^ outBuf
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> cols [

	^ cols
]

{ #category : 'lifecycle' }
LLVMCompiledMatrixKernel >> dispose [

	disposed := true.
	orcOverride ifNotNil: [ :ov |
		[ ov revert ] on: Error do: [ :ignore | ].
		orcOverride := nil ].
	^ true
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> elemType [

	^ elemType
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> engine [

	^ engine
]

{ #category : 'evaluating' }
LLVMCompiledMatrixKernel >> evaluateA: aMatrixOrBuf b: bMatrixOrBuf [

	| outMat |
	self requireMatMulAddKind.
	outMat := self isFloat32
		          ifTrue: [ LLVMMatrix f32Rows: rows cols: cols ]
		          ifFalse: [ LLVMMatrix f64Rows: rows cols: cols ].
	^ self
		  evaluateOut: outMat
		  a: aMatrixOrBuf
		  b: bMatrixOrBuf
		  alpha: 1.0
		  beta: 0.0
]

{ #category : 'evaluating' }
LLVMCompiledMatrixKernel >> evaluateA: aMat b: bMat c: cMat [

	^ self evaluateMatrices: { aMat. bMat. cMat }
]

{ #category : 'evaluating' }
LLVMCompiledMatrixKernel >> evaluateA: aMatrixOrBuf b: bMatrixOrBuf into: outMatrixOrBuf alpha: alpha beta: beta [

	^ self
		  evaluateOut: outMatrixOrBuf
		  a: aMatrixOrBuf
		  b: bMatrixOrBuf
		  alpha: alpha
		  beta: beta
]

{ #category : 'evaluating' }
LLVMCompiledMatrixKernel >> evaluateMatrices: matrixOrBufCollection [

	| outMat |
	self requireChainKind.
	outMat := self isFloat32
		          ifTrue: [ LLVMMatrix f32Rows: rows cols: cols ]
		          ifFalse: [ LLVMMatrix f64Rows: rows cols: cols ].
	^ self evaluateOut: outMat matrices: matrixOrBufCollection
]

{ #category : 'evaluating' }
LLVMCompiledMatrixKernel >> evaluateOut: outMatrixOrBuf a: aMatrixOrBuf b: bMatrixOrBuf alpha: alpha beta: beta [

	| expARows expACols expBRows expBCols outBuf aBuf bBuf alphaF betaF |
	self requireMatMulAddKind.
	alphaF := LLVMMatrix coerceScalarFloat: alpha named: 'alpha'.
	betaF := LLVMMatrix coerceScalarFloat: beta named: 'beta'.
	expARows := transA
		            ifTrue: [ inner ]
		            ifFalse: [ rows ].
	expACols := transA
		            ifTrue: [ rows ]
		            ifFalse: [ inner ].
	expBRows := transB
		            ifTrue: [ cols ]
		            ifFalse: [ inner ].
	expBCols := transB
		            ifTrue: [ inner ]
		            ifFalse: [ cols ].
	outBuf := self
		          unwrapBuffer: outMatrixOrBuf
		          expectedRows: rows
		          expectedCols: cols
		          named: 'outC'.
	aBuf := self
		        unwrapBuffer: aMatrixOrBuf
		        expectedRows: expARows
		        expectedCols: expACols
		        named: 'a'.
	bBuf := self
		        unwrapBuffer: bMatrixOrBuf
		        expectedRows: expBRows
		        expectedCols: expBCols
		        named: 'b'.
	helperInstance
		invokeOut: outBuf
		a: aBuf
		b: bBuf
		alpha: alphaF
		beta: betaF.
	^ outMatrixOrBuf
]

{ #category : 'evaluating' }
LLVMCompiledMatrixKernel >> evaluateOut: outMatrixOrBuf a: aMat b: bMat c: cMat [

	^ self evaluateOut: outMatrixOrBuf matrices: { aMat. bMat. cMat }
]

{ #category : 'evaluating' }
LLVMCompiledMatrixKernel >> evaluateOut: outMatrixOrBuf matrices: matrixOrBufCollection [

	| inputs outBuf sel allArgs |
	self requireChainKind.
	inputs := matrixOrBufCollection asArray.
	inputs size = matrixShapes size ifFalse: [
		Error signal:
			'Expected ' , matrixShapes size asString , ' input matrices for chain kernel, got '
			, inputs size asString ].
	outBuf := self
		          unwrapBuffer: outMatrixOrBuf
		          expectedRows: rows
		          expectedCols: cols
		          named: 'out'.
	allArgs := Array new: 1 + inputs size.
	allArgs at: 1 put: outBuf.
	inputs withIndexDo: [ :item :idx |
		| pair |
		pair := matrixShapes at: idx.
		allArgs at: idx + 1 put: (self
				 unwrapBuffer: item
				 expectedRows: pair first
				 expectedCols: pair second
				 named: 'm' , idx asString) ].
	inputs size = 2 ifTrue: [
		helperInstance invokeOut: (allArgs at: 1) m1: (allArgs at: 2) m2: (allArgs at: 3).
		^ outMatrixOrBuf ].
	inputs size = 3 ifTrue: [
		helperInstance
			invokeOut: (allArgs at: 1)
			m1: (allArgs at: 2)
			m2: (allArgs at: 3)
			m3: (allArgs at: 4).
		^ outMatrixOrBuf ].
	sel := (String streamContents: [ :s |
		        s nextPutAll: 'invokeOut:'.
		        1 to: inputs size do: [ :i |
			        s
				        nextPut: $m;
				        print: i;
				        nextPut: $: ] ]) asSymbol.
	helperInstance perform: sel withArguments: allArgs.
	^ outMatrixOrBuf
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> fastMath [

	^ fastMath == true
]

{ #category : 'initialization' }
LLVMCompiledMatrixKernel >> initializeFromSpec: aSpecDict [

	kind := aSpecDict at: #kind.
	symbolName := aSpecDict at: #symbolName.
	primitiveName := aSpecDict at: #primitiveName.
	moduleName := aSpecDict at: #moduleName.
	ir := aSpecDict at: #ir.
	elemType := aSpecDict at: #elemType.
	rows := aSpecDict at: #rows.
	inner := aSpecDict at: #inner ifAbsent: [ nil ].
	cols := aSpecDict at: #cols.
	transA := (aSpecDict at: #transA ifAbsent: [ false ]) == true.
	transB := (aSpecDict at: #transB ifAbsent: [ false ]) == true.
	fastMath := (aSpecDict at: #fastMath ifAbsent: [ false ]) == true.
	matrixShapes := aSpecDict at: #matrixShapes ifAbsent: [ nil ].
	helperClass := aSpecDict at: #helperClass.
	helperInstance := aSpecDict at: #helperInstance.
	orcOverride := aSpecDict at: #orcOverride ifAbsent: [ nil ].
	engine := aSpecDict at: #engine.
	disposed := false
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> inner [

	^ inner
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> ir [

	^ ir
]

{ #category : 'testing' }
LLVMCompiledMatrixKernel >> isChain [

	^ kind == #chain
]

{ #category : 'testing' }
LLVMCompiledMatrixKernel >> isDisposed [

	^ disposed == true
]

{ #category : 'testing' }
LLVMCompiledMatrixKernel >> isFloat32 [

	^ elemType == #f32
]

{ #category : 'testing' }
LLVMCompiledMatrixKernel >> isFloat64 [

	^ elemType == #f64
]

{ #category : 'testing' }
LLVMCompiledMatrixKernel >> isInstalled [

	^ disposed ~~ true and: [ orcOverride notNil and: [ orcOverride isValid ] ]
]

{ #category : 'testing' }
LLVMCompiledMatrixKernel >> isMatMulAdd [

	^ kind == #matMulAdd
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> kind [

	^ kind
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> matrixShapes [

	^ matrixShapes
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> moduleName [

	^ moduleName
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> orcOverride [

	^ orcOverride
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> primitiveName [

	^ primitiveName
]

{ #category : 'printing' }
LLVMCompiledMatrixKernel >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: kind asString;
		space;
		print: rows;
		nextPut: $x;
		print: cols;
		space;
		nextPutAll: elemType asString;
		nextPutAll: (self isInstalled
				 ifTrue: [ ', ORC installed' ]
				 ifFalse: [ ', fallback' ]);
		nextPut: $)
]

{ #category : 'private' }
LLVMCompiledMatrixKernel >> requireChainKind [

	self isChain ifFalse: [
		Error signal: 'This kernel is a ' , kind asString , ' kernel, not a chain kernel' ]
]

{ #category : 'private' }
LLVMCompiledMatrixKernel >> requireMatMulAddKind [

	self isMatMulAdd ifFalse: [
		Error signal: 'This kernel is a ' , kind asString , ' kernel, not a matMulAdd kernel' ]
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> rows [

	^ rows
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> symbolName [

	^ symbolName
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> transA [

	^ transA == true
]

{ #category : 'accessing' }
LLVMCompiledMatrixKernel >> transB [

	^ transB == true
]

{ #category : 'private' }
LLVMCompiledMatrixKernel >> unwrapBuffer: aMatrixOrBuf expectedRows: expRows expectedCols: expCols named: aNameString [

	(aMatrixOrBuf isKindOf: LLVMMatrix) ifFalse: [ ^ aMatrixOrBuf ].
	(aMatrixOrBuf rows = expRows and: [ aMatrixOrBuf cols = expCols ]) ifFalse: [
		Error signal:
			'Matrix ' , aNameString , ' dimension mismatch: expected '
			, expRows asString , 'x' , expCols asString , ', got '
			, aMatrixOrBuf rows asString , 'x' , aMatrixOrBuf cols asString ].
	^ aMatrixOrBuf data
]

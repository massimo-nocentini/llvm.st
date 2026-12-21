"
I compile custom compile-time-shaped fused `@llvm.matrix.*` pipelines (`C := alpha * op(A) * op(B) + beta * C` and multi-matrix register chains `M1 * M2 * ... * Mn`) directly into self-contained, GC-safe, Spur64-checked LLVM 23 IR and install them live via `LLVMOrcEngine` (ABI v3 named primitive override) with `-mcpu=native` vectorization and zero intermediate heap allocations.
"
Class {
	#name : 'LLVMMatrixCompiler',
	#superclass : 'Object',
	#instVars : [
		'engine',
		'optLevel'
	],
	#classVars : [
		'CachedOrcMatrixSession',
		'CachedOrcMatrixSupported',
		'NextKernelId'
	],
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'building - ir' }
LLVMMatrixCompiler class >> buildFusedChainIRForSymbol: symName shapes: shapesSpec elemType: elemTypeSymOrType fastMath: fastMathBool [

	^ self new
		  buildFusedChainIRForSymbol: symName
		  shapes: shapesSpec
		  elemType: elemTypeSymOrType
		  fastMath: fastMathBool
]

{ #category : 'building - ir' }
LLVMMatrixCompiler class >> buildFusedMatMulAddIRForSymbol: symName rows: r inner: k cols: c elemType: elemTypeSymOrType transA: transABool transB: transBBool fastMath: fastMathBool [

	^ self new
		  buildFusedMatMulAddIRForSymbol: symName
		  rows: r
		  inner: k
		  cols: c
		  elemType: elemTypeSymOrType
		  transA: transABool
		  transB: transBBool
		  fastMath: fastMathBool
]

{ #category : 'compiling - orc' }
LLVMMatrixCompiler class >> compileFusedChain: shapesSpec elemType: elemTypeSymOrType fastMath: fastMathBool [

	^ self new
		  compileFusedChain: shapesSpec
		  elemType: elemTypeSymOrType
		  fastMath: fastMathBool
]

{ #category : 'compiling - orc' }
LLVMMatrixCompiler class >> compileFusedMatMulAddRows: r inner: k cols: c elemType: elemTypeSymOrType transA: transABool transB: transBBool fastMath: fastMathBool [

	^ self new
		  compileFusedMatMulAddRows: r
		  inner: k
		  cols: c
		  elemType: elemTypeSymOrType
		  transA: transABool
		  transB: transBBool
		  fastMath: fastMathBool
]

{ #category : 'testing' }
LLVMMatrixCompiler class >> isOrcMatrixSupported [

	^ self isOrcMatrixSupportedOn: LLVMOrcEngine default
]

{ #category : 'testing' }
LLVMMatrixCompiler class >> isOrcMatrixSupportedOn: anEngine [
	"Query anEngine's explicit primitiveInfo capability flag (#matrixIntrinsicsSupported) without ever running a compile probe that could trigger a fatal ISel abort on older plugins."

	| supported |
	(anEngine notNil and: [ anEngine isPrimitiveOverrideSupported ]) ifFalse: [
		^ false ].
	(anEngine == LLVMOrcEngine default and: [
		 CachedOrcMatrixSession == Smalltalk session and: [
			 CachedOrcMatrixSupported notNil ] ]) ifTrue: [
		^ CachedOrcMatrixSupported ].
	supported := (anEngine respondsTo: #isMatrixIntrinsicsSupported)
		             ifTrue: [ anEngine isMatrixIntrinsicsSupported == true ]
		             ifFalse: [
			             | info |
			             info := [ anEngine info ] on: Error do: [ :ignore | nil ].
			             info notNil and: [
				             (info at: #matrixIntrinsicsSupported ifAbsent: [ false ]) == true ] ].
	anEngine == LLVMOrcEngine default ifTrue: [
		CachedOrcMatrixSession := Smalltalk session.
		CachedOrcMatrixSupported := supported ].
	^ supported
]

{ #category : 'constants' }
LLVMMatrixCompiler class >> kernelModuleName [

	^ 'LLVMMatrixKernelPlugin'
]

{ #category : 'constants' }
LLVMMatrixCompiler class >> maxChainLength [
	"Pharo methods/primitives support at most 15 arguments (1 output buffer + 14 input matrices)."

	^ 14
]

{ #category : 'constants' }
LLVMMatrixCompiler class >> maxKernelDimension [
	"Match LLVMOrcPlugin's compile-time security cap (1..16 per matrix dimension)."

	^ 16
]

{ #category : 'constants' }
LLVMMatrixCompiler class >> maxKernelElements [
	"Match LLVMOrcPlugin's compile-time security cap (<= 256 elements per matrix operand/result)."

	^ 256
]

{ #category : 'private' }
LLVMMatrixCompiler class >> nextKernelId [

	NextKernelId := (NextKernelId ifNil: [ 0 ]) + 1.
	^ NextKernelId
]

{ #category : 'testing' }
LLVMMatrixCompiler class >> resetCachedCapabilities [

	CachedOrcMatrixSession := nil.
	CachedOrcMatrixSupported := nil
]

{ #category : 'private - validation' }
LLVMMatrixCompiler class >> validateKernelDimension: dimValue named: aNameString [

	LLVMMatrix validatePositiveDimension: dimValue named: aNameString.
	dimValue <= self maxKernelDimension ifFalse: [
		Error signal:
			'Compiled matrix kernel ' , aNameString , ' (' , dimValue asString
			, ') exceeds maximum register dimension ' , self maxKernelDimension asString ]
]

{ #category : 'private - validation' }
LLVMMatrixCompiler class >> validateKernelMatMulRows: r inner: k cols: c [

	self validateKernelDimension: r named: 'rows'.
	self validateKernelDimension: k named: 'inner'.
	self validateKernelDimension: c named: 'cols'.
	(r * k <= self maxKernelElements and: [
		 k * c <= self maxKernelElements and: [ r * c <= self maxKernelElements ] ])
		ifFalse: [
			Error signal:
				'Compiled matrix kernel operand size exceeds maximum '
				, self maxKernelElements asString , ' register elements' ]
]

{ #category : 'private - validation' }
LLVMMatrixCompiler class >> normalizeElementType: elemTypeSymOrType [

	| sym |
	(elemTypeSymOrType isKindOf: LLVMType) ifTrue: [
		elemTypeSymOrType isFloat ifTrue: [ ^ #f32 ].
		elemTypeSymOrType isDouble ifTrue: [ ^ #f64 ] ].
	(elemTypeSymOrType isSymbol or: [ elemTypeSymOrType isString ]) ifTrue: [
		sym := elemTypeSymOrType asSymbol.
		(sym == #f32 or: [ sym == #float ]) ifTrue: [ ^ #f32 ].
		(sym == #f64 or: [ sym == #double ]) ifTrue: [ ^ #f64 ] ].
	Error signal:
		'Unsupported matrix kernel elementType (expected #f32 or #f64), got '
		, elemTypeSymOrType printString
]

{ #category : 'private - validation' }
LLVMMatrixCompiler class >> normalizeMatrixShapes: shapesSpec [
	"Accept either a dimension chain `#( d0 d1 d2 ... dN )` (`N >= 2` matrices) or an array of `{rows. cols}` / `rows -> cols` shape pairs `#( #(r1 c1) #(r2 c2) ... )`."

	| raw pairs |
	(shapesSpec isCollection and: [ shapesSpec isNotEmpty ]) ifFalse: [
		Error signal: 'Fused matrix chain requires a non-empty shapes collection' ].
	raw := shapesSpec asArray.
	raw first isInteger
		ifTrue: [
			raw size >= 3 ifFalse: [
				Error signal:
					'Dimension chain requires at least 3 dimensions (2 matrices), got '
					, raw printString ].
			raw size - 1 <= self maxChainLength ifFalse: [
				Error signal:
					'Fused matrix chain length (' , (raw size - 1) asString
					, ') exceeds Pharo 15-argument primitive limit (maximum '
					, self maxChainLength asString , ' matrices)' ].
			raw do: [ :d |
				self validateKernelDimension: d named: 'chain dimension' ].
			pairs := (1 to: raw size - 1) collect: [ :i |
				         {
					         (raw at: i).
					         (raw at: i + 1) } ] ]
		ifFalse: [
			raw size >= 2 ifFalse: [
				Error signal:
					'Fused matrix chain requires at least 2 matrix shape pairs, got '
					, raw size asString ].
			raw size <= self maxChainLength ifFalse: [
				Error signal:
					'Fused matrix chain length (' , raw size asString
					, ') exceeds Pharo 15-argument primitive limit (maximum '
					, self maxChainLength asString , ' matrices)' ].
			pairs := raw collect: [ :item |
				         | r c |
				         (item isKindOf: Association)
					         ifTrue: [
						         r := item key.
						         c := item value ]
					         ifFalse: [
						         (item isCollection and: [ item size = 2 ]) ifFalse: [
							         Error signal: 'Invalid matrix shape pair: ' , item printString ].
						         r := item first.
						         c := item second ].
				         self validateKernelDimension: r named: 'rows'.
				         self validateKernelDimension: c named: 'cols'.
				         { r. c } ].
			1 to: pairs size - 1 do: [ :i |
				(pairs at: i) second = (pairs at: i + 1) first ifFalse: [
					Error signal:
						'Fused matrix chain inner dimension mismatch between matrix '
						, i asString , ' (' , (pairs at: i) second asString
						, ') and matrix ' , (i + 1) asString , ' ('
						, (pairs at: i + 1) first asString , ')' ] ] ].
	pairs do: [ :pair |
		(pair first * pair second <= self maxKernelElements and: [
			 pairs first first * pair second <= self maxKernelElements ]) ifFalse: [
			Error signal:
				'Fused matrix chain operand size exceeds maximum '
				, self maxKernelElements asString , ' register elements' ] ].
	^ pairs
]

{ #category : 'building - ir' }
LLVMMatrixCompiler >> buildFusedChainIRForSymbol: symName shapes: shapesSpec elemType: elemTypeSymOrType fastMath: fastMathBool [

	| pairs isF32 scalarTy elemAlign fmf mod fn b |
	pairs := self class normalizeMatrixShapes: shapesSpec.
	isF32 := (self class normalizeElementType: elemTypeSymOrType) == #f32.
	scalarTy := isF32
		            ifTrue: [ LLVMType float ]
		            ifFalse: [ LLVMType double ].
	elemAlign := isF32
		             ifTrue: [ 4 ]
		             ifFalse: [ 8 ].
	fmf := fastMathBool == true
		       ifTrue: [ 'reassoc contract' ]
		       ifFalse: [ nil ].

	mod := LLVMModule named: 'mat_chain_' , symName asString.
	self declarePrimHelpersOn: mod.
	fn := mod
		      defineFunction: symName asString
		      returnType: LLVMType void
		      paramTypes: #(  )
		      paramNames: #(  )
		      attributes: 'nounwind'.
	b := LLVMIRBuilder new.
	self
		emitFusedChainBodyOn: b
		function: fn
		shapes: pairs
		scalarType: scalarTy
		align: elemAlign
		fastMathFlags: fmf.
	^ mod printIR
]

{ #category : 'building - ir' }
LLVMMatrixCompiler >> buildFusedMatMulAddIRForSymbol: symName rows: r inner: k cols: c elemType: elemTypeSymOrType transA: transABool transB: transBBool fastMath: fastMathBool [

	| isF32 scalarTy elemAlign fmf ta tb mod fn b |
	self class validateKernelMatMulRows: r inner: k cols: c.
	isF32 := (self class normalizeElementType: elemTypeSymOrType) == #f32.
	scalarTy := isF32
		            ifTrue: [ LLVMType float ]
		            ifFalse: [ LLVMType double ].
	elemAlign := isF32
		             ifTrue: [ 4 ]
		             ifFalse: [ 8 ].
	fmf := fastMathBool == true
		       ifTrue: [ 'reassoc contract' ]
		       ifFalse: [ nil ].
	ta := LLVMMatrix coerceBooleanFlag: transABool named: 'transA'.
	tb := LLVMMatrix coerceBooleanFlag: transBBool named: 'transB'.

	mod := LLVMModule named: 'mat_fma_' , symName asString.
	self declarePrimHelpersOn: mod.
	fn := mod
		      defineFunction: symName asString
		      returnType: LLVMType void
		      paramTypes: #(  )
		      paramNames: #(  )
		      attributes: 'nounwind'.
	b := LLVMIRBuilder new.
	self
		emitFusedMatMulAddBodyOn: b
		function: fn
		dims: { r. k. c }
		scalarType: scalarTy
		align: elemAlign
		transFlags: { ta. tb }
		fastMathFlags: fmf.
	^ mod printIR
]

{ #category : 'compiling - orc' }
LLVMMatrixCompiler >> compileFusedChain: shapesSpec elemType: elemTypeSymOrType fastMath: fastMathBool [

	| pairs normElem id symName primName ir helperCls src spec |
	pairs := self class normalizeMatrixShapes: shapesSpec.
	normElem := self class normalizeElementType: elemTypeSymOrType.
	id := self class nextKernelId.
	symName := 'llvm_mat_chain_' , id asString , '_' , normElem asString.
	primName := 'prim_' , symName.
	ir := self
		      buildFusedChainIRForSymbol: symName
		      shapes: pairs
		      elemType: normElem
		      fastMath: fastMathBool == true.

	helperCls := Object newAnonymousSubclass.
	src := String streamContents: [ :s |
		       s nextPutAll: 'invokeOut: outBuf'.
		       1 to: pairs size do: [ :i |
			       s
				       nextPutAll: ' m';
				       print: i;
				       nextPutAll: ': m';
				       print: i ].
		       s
			       lf;
			       tab;
			       nextPutAll: '<primitive: ''';
			       nextPutAll: primName;
			       nextPutAll: ''' module: ''';
			       nextPutAll: self class kernelModuleName;
			       nextPutAll: ''' error: ec>';
			       lf;
			       tab;
			       nextPutAll: '^ LLVMCompiledMatrixKernel fallbackChainOut: outBuf inputs: { '.
		       1 to: pairs size do: [ :i |
			       i > 1 ifTrue: [ s nextPutAll: '. ' ].
			       s
				       nextPut: $m;
				       print: i ].
		       s
			       nextPutAll: ' } shapes: ';
			       print: pairs;
			       nextPutAll: ' elemType: #';
			       nextPutAll: normElem asString;
			       nextPutAll: ' errorCode: ec' ].
	helperCls compile: src.

	spec := Dictionary new
		        at: #kind put: #chain;
		        at: #symbolName put: symName;
		        at: #primitiveName put: primName;
		        at: #moduleName put: self class kernelModuleName;
		        at: #ir put: ir;
		        at: #elemType put: normElem;
		        at: #rows put: pairs first first;
		        at: #cols put: pairs last second;
		        at: #fastMath put: fastMathBool == true;
		        at: #matrixShapes put: pairs;
		        at: #helperClass put: helperCls;
		        at: #helperInstance put: helperCls new;
		        at: #engine put: self engine;
		        yourself.
	^ self installOrcIfAvailableAndBuildKernel: spec
]

{ #category : 'compiling - orc' }
LLVMMatrixCompiler >> compileFusedMatMulAddRows: r inner: k cols: c elemType: elemTypeSymOrType transA: transABool transB: transBBool fastMath: fastMathBool [

	| normElem ta tb id symName primName ir helperCls src spec |
	self class validateKernelMatMulRows: r inner: k cols: c.
	normElem := self class normalizeElementType: elemTypeSymOrType.
	ta := LLVMMatrix coerceBooleanFlag: transABool named: 'transA'.
	tb := LLVMMatrix coerceBooleanFlag: transBBool named: 'transB'.
	id := self class nextKernelId.
	symName := 'llvm_mat_fma_' , id asString , '_' , r asString , 'x' , k asString , 'x'
	           , c asString , '_' , normElem asString.
	primName := 'prim_' , symName.
	ir := self
		      buildFusedMatMulAddIRForSymbol: symName
		      rows: r
		      inner: k
		      cols: c
		      elemType: normElem
		      transA: ta
		      transB: tb
		      fastMath: fastMathBool == true.

	helperCls := Object newAnonymousSubclass.
	src := String streamContents: [ :s |
		       s
			       nextPutAll: 'invokeOut: outBuf a: aBuf b: bBuf alpha: alpha beta: beta';
			       lf;
			       tab;
			       nextPutAll: '<primitive: ''';
			       nextPutAll: primName;
			       nextPutAll: ''' module: ''';
			       nextPutAll: self class kernelModuleName;
			       nextPutAll: ''' error: ec>';
			       lf;
			       tab;
			       nextPutAll:
				       '^ LLVMCompiledMatrixKernel fallbackMatMulAddOut: outBuf a: aBuf b: bBuf alpha: alpha beta: beta rows: ';
			       print: r;
			       nextPutAll: ' inner: ';
			       print: k;
			       nextPutAll: ' cols: ';
			       print: c;
			       nextPutAll: ' elemType: #';
			       nextPutAll: normElem asString;
			       nextPutAll: ' transA: ';
			       print: ta;
			       nextPutAll: ' transB: ';
			       print: tb;
			       nextPutAll: ' errorCode: ec' ].
	helperCls compile: src.

	spec := Dictionary new
		        at: #kind put: #matMulAdd;
		        at: #symbolName put: symName;
		        at: #primitiveName put: primName;
		        at: #moduleName put: self class kernelModuleName;
		        at: #ir put: ir;
		        at: #elemType put: normElem;
		        at: #rows put: r;
		        at: #inner put: k;
		        at: #cols put: c;
		        at: #transA put: ta;
		        at: #transB put: tb;
		        at: #fastMath put: fastMathBool == true;
		        at: #helperClass put: helperCls;
		        at: #helperInstance put: helperCls new;
		        at: #engine put: self engine;
		        yourself.
	^ self installOrcIfAvailableAndBuildKernel: spec
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> declarePrimHelpersOn: aModule [

	aModule
		declareFunction: 'llvmir_prim_arg_count'
		returnType: LLVMType i64
		paramTypes: #(  ).
	aModule
		declareFunction: 'llvmir_prim_stack_value'
		returnType: LLVMType i64
		paramTypes: { LLVMType i64 }.
	aModule
		declareFunction: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		paramTypes: {
				LLVMType i64.
				LLVMType i64 }.
	aModule
		declareFunction: 'llvmir_prim_fail_for'
		returnType: LLVMType void
		paramTypes: { LLVMType i64 }
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitDecodeNumberOop: oopVal toType: targetScalarType on: b function: fn failBlock: failBlk tag: tagPrefix [
	"Decode a Spur64 numeric Oop supporting SmallFloat64 (tag 4), SmallInteger (tag 1), and BoxedFloat64 (pointer tag 0, classIndex 34), failing to failBlk on any non-numeric Oop."

	| sfloatBlk smiCheckBlk smiBlk ptrCheckBlk ptrHdrBlk boxLoadBlk joinBlk tagBits sfDouble smiDouble boxDouble joinedDouble |
	sfloatBlk := fn appendBlock: tagPrefix , '_sfloat'.
	smiCheckBlk := fn appendBlock: tagPrefix , '_chk_smi'.
	smiBlk := fn appendBlock: tagPrefix , '_smi'.
	ptrCheckBlk := fn appendBlock: tagPrefix , '_chk_ptr'.
	ptrHdrBlk := fn appendBlock: tagPrefix , '_ptr_hdr'.
	boxLoadBlk := fn appendBlock: tagPrefix , '_box_ld'.
	joinBlk := fn appendBlock: tagPrefix , '_num_ok'.

	tagBits := b and: oopVal and: (LLVMValue i64: 7).
	b
		condBr: (b icmp: #eq lhs: tagBits rhs: (LLVMValue i64: 4))
		then: sfloatBlk
		else: smiCheckBlk.

	b positionAtEnd: sfloatBlk.
	[
	| rot0 rot1 dBits |
	rot0 := b lshr: oopVal by: (LLVMValue i64: 3).
	rot1 := b
		        select: (b icmp: #ugt lhs: rot0 rhs: (LLVMValue i64: 1))
		        then: (b add: rot0 and: (LLVMValue i64: 8070450532247928832))
		        else: rot0.
	dBits := b
		         or: (b shl: rot1 by: (LLVMValue i64: 63))
		         and: (b lshr: rot1 by: (LLVMValue i64: 1)).
	sfDouble := b bitcast: dBits to: LLVMType double ] value.
	b br: joinBlk.

	b positionAtEnd: smiCheckBlk.
	b
		condBr: (b icmp: #eq lhs: tagBits rhs: (LLVMValue i64: 1))
		then: smiBlk
		else: ptrCheckBlk.

	b positionAtEnd: smiBlk.
	smiDouble := b sitofp: (b ashr: oopVal by: (LLVMValue i64: 3)) to: LLVMType double.
	b br: joinBlk.

	b positionAtEnd: ptrCheckBlk.
	b
		condBr: (b
				 and: (b icmp: #eq lhs: tagBits rhs: (LLVMValue i64: 0))
				 and: (b icmp: #ne lhs: oopVal rhs: (LLVMValue i64: 0)))
		then: ptrHdrBlk
		else: failBlk.

	b positionAtEnd: ptrHdrBlk.
	[
	| boxPtr boxHdr |
	boxPtr := b intToPtr: oopVal type: LLVMType ptr.
	boxHdr := b load: LLVMType i64 from: boxPtr align: 8.
	b
		condBr: (b
				 icmp: #eq
				 lhs: (b and: boxHdr and: (LLVMValue i64: 16r3FFFFF))
				 rhs: (LLVMValue i64: 34))
		then: boxLoadBlk
		else: failBlk.
	b positionAtEnd: boxLoadBlk.
	boxDouble := b load: LLVMType double from: (b gepI8: boxPtr offset: 8) align: 8 ] value.
	b br: joinBlk.

	b positionAtEnd: joinBlk.
	joinedDouble := b
		                phi: LLVMType double
		                incoming: {
				                sfDouble -> sfloatBlk.
				                smiDouble -> smiBlk.
				                boxDouble -> boxLoadBlk }.
	^ targetScalarType isFloat
		  ifTrue: [ b fptrunc: joinedDouble to: LLVMType float ]
		  ifFalse: [ joinedDouble ]
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitFailBlocksOn: b function: fn [

	| failArgcBlk failBadArgBlk failReadOnlyBlk |
	failArgcBlk := fn appendBlock: 'fail_argc'.
	failBadArgBlk := fn appendBlock: 'fail_bad_arg'.
	failReadOnlyBlk := fn appendBlock: 'fail_readonly'.

	b positionAtEnd: failArgcBlk.
	b call: 'llvmir_prim_fail_for' returnType: LLVMType void args: { LLVMValue i64: 5 }.
	b retVoid.

	b positionAtEnd: failBadArgBlk.
	b call: 'llvmir_prim_fail_for' returnType: LLVMType void args: { LLVMValue i64: 3 }.
	b retVoid.

	b positionAtEnd: failReadOnlyBlk.
	b call: 'llvmir_prim_fail_for' returnType: LLVMType void args: { LLVMValue i64: 8 }.
	b retVoid.

	^ { failArgcBlk. failBadArgBlk. failReadOnlyBlk }
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitFusedChainBodyOn: b function: fn shapes: pairs scalarType: scalarTy align: elemAlign fastMathFlags: fmf [

	| isF32 nMats outRows outCols entryBlk argsBlk fails outOop matOops outPtr matPtrs acc curCols |
	isF32 := scalarTy isFloat.
	nMats := pairs size.
	outRows := pairs first first.
	outCols := pairs last second.

	entryBlk := fn appendBlock: 'entry'.
	argsBlk := fn appendBlock: 'check_args'.
	fails := self emitFailBlocksOn: b function: fn.

	b positionAtEnd: entryBlk.
	b
		condBr: (b
				 icmp: #eq
				 lhs: (b call: 'llvmir_prim_arg_count' returnType: LLVMType i64 args: #(  ) name: 'argc')
				 rhs: (LLVMValue i64: 1 + nMats))
		then: argsBlk
		else: fails first.

	b positionAtEnd: argsBlk.
	outOop := b
		          call: 'llvmir_prim_stack_value'
		          returnType: LLVMType i64
		          args: { LLVMValue i64: nMats }
		          name: 'out_oop'.
	matOops := (1 to: nMats) collect: [ :idx |
		           b
			           call: 'llvmir_prim_stack_value'
			           returnType: LLVMType i64
			           args: { LLVMValue i64: nMats - idx }
			           name: 'm' , idx asString , '_oop' ].

	outPtr := self
		          emitValidateFloatBufferOop: outOop
		          isF32: isF32
		          minElements: outRows * outCols
		          writable: true
		          on: b
		          function: fn
		          fails: fails
		          tag: 'out'.
	matPtrs := (1 to: nMats) collect: [ :idx |
		           | pair |
		           pair := pairs at: idx.
		           self
			           emitValidateFloatBufferOop: (matOops at: idx)
			           isF32: isF32
			           minElements: pair first * pair second
			           writable: false
			           on: b
			           function: fn
			           fails: fails
			           tag: 'm' , idx asString ].

	acc := b
		       matrixColumnMajorLoad: matPtrs first
		       stride: outRows
		       rows: outRows
		       cols: pairs first second
		       elemType: scalarTy
		       isVolatile: false
		       align: elemAlign.
	curCols := pairs first second.
	2 to: nMats do: [ :idx |
		| pair rhs |
		pair := pairs at: idx.
		rhs := b
			       matrixColumnMajorLoad: (matPtrs at: idx)
			       stride: pair first
			       rows: pair first
			       cols: pair second
			       elemType: scalarTy
			       isVolatile: false
			       align: elemAlign.
		acc := b
			       matrixMultiply: acc
			       by: rhs
			       rows: outRows
			       inner: curCols
			       cols: pair second
			       elemType: scalarTy
			       fastMathFlags: fmf.
		curCols := pair second ].

	b
		matrixColumnMajorStore: acc
		to: outPtr
		stride: outRows
		rows: outRows
		cols: outCols
		elemType: scalarTy
		isVolatile: false
		align: elemAlign.
	b
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: {
				LLVMValue i64: nMats + 2.
				outOop }.
	b retVoid
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitFusedMatMulAddBodyOn: b function: fn dims: dimsTriple scalarType: scalarTy align: elemAlign transFlags: transPair fastMathFlags: fmf [

	| r k c isF32 zeroScalar vecTy entryBlk argsBlk alphaZeroBlk alphaZeroBetaZeroBlk alphaZeroBetaNonZeroBlk alphaNonZeroBlk betaZeroBlk betaNonZeroBlk fails outOop ptrs scalars scaledProd |
	r := dimsTriple first.
	k := dimsTriple second.
	c := dimsTriple third.
	isF32 := scalarTy isFloat.
	zeroScalar := isF32
		              ifTrue: [ LLVMValue f32: 0.0 ]
		              ifFalse: [ LLVMValue f64: 0.0 ].
	vecTy := LLVMType vector: scalarTy length: r * c.

	entryBlk := fn appendBlock: 'entry'.
	argsBlk := fn appendBlock: 'check_args'.
	alphaZeroBlk := fn appendBlock: 'alpha_zero'.
	alphaZeroBetaZeroBlk := fn appendBlock: 'alpha_zero_beta_zero'.
	alphaZeroBetaNonZeroBlk := fn appendBlock: 'alpha_zero_beta_nonzero'.
	alphaNonZeroBlk := fn appendBlock: 'alpha_nonzero'.
	betaZeroBlk := fn appendBlock: 'beta_zero'.
	betaNonZeroBlk := fn appendBlock: 'beta_nonzero'.
	fails := self emitFailBlocksOn: b function: fn.

	b positionAtEnd: entryBlk.
	b
		condBr: (b
				 icmp: #eq
				 lhs: (b call: 'llvmir_prim_arg_count' returnType: LLVMType i64 args: #(  ) name: 'argc')
				 rhs: (LLVMValue i64: 5))
		then: argsBlk
		else: fails first.

	b positionAtEnd: argsBlk.
	outOop := b
		          call: 'llvmir_prim_stack_value'
		          returnType: LLVMType i64
		          args: { LLVMValue i64: 4 }
		          name: 'out_oop'.
	ptrs := self
		        emitLoadMatMulBuffersOutOop: outOop
		        dims: dimsTriple
		        transFlags: transPair
		        isF32: isF32
		        on: b
		        function: fn
		        fails: fails.
	scalars := self
		           emitLoadAlphaBetaToType: scalarTy
		           on: b
		           function: fn
		           failBlock: fails second.

	"BLAS-standard alpha == 0.0 path: scale or zero C without reading A or B so NaN/Inf in A or B never contaminates C."
	b
		condBr: (b fcmp: #oeq lhs: scalars first rhs: zeroScalar)
		then: alphaZeroBlk
		else: alphaNonZeroBlk.

	b positionAtEnd: alphaZeroBlk.
	b
		condBr: (b fcmp: #oeq lhs: scalars second rhs: zeroScalar)
		then: alphaZeroBetaZeroBlk
		else: alphaZeroBetaNonZeroBlk.

	b positionAtEnd: alphaZeroBetaZeroBlk.
	b
		matrixColumnMajorStore: (LLVMValue zeroInitializer: vecTy)
		to: ptrs first
		stride: r
		rows: r
		cols: c
		elemType: scalarTy
		isVolatile: false
		align: elemAlign.
	b
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: {
				LLVMValue i64: 6.
				outOop }.
	b retVoid.

	b positionAtEnd: alphaZeroBetaNonZeroBlk.
	[
	| oldC0 betaVec0 scaledC0 |
	oldC0 := b
		         matrixColumnMajorLoad: ptrs first
		         stride: r
		         rows: r
		         cols: c
		         elemType: scalarTy
		         isVolatile: false
		         align: elemAlign.
	betaVec0 := b splatScalar: scalars second toVectorLength: r * c elemType: scalarTy.
	scaledC0 := b fmul: oldC0 and: betaVec0 fastMath: fmf.
	b
		matrixColumnMajorStore: scaledC0
		to: ptrs first
		stride: r
		rows: r
		cols: c
		elemType: scalarTy
		isVolatile: false
		align: elemAlign ] value.
	b
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: {
				LLVMValue i64: 6.
				outOop }.
	b retVoid.

	b positionAtEnd: alphaNonZeroBlk.
	scaledProd := self
		              emitScaledMatMulAPtr: ptrs second
		              bPtr: ptrs third
		              alpha: scalars first
		              dims: dimsTriple
		              transFlags: transPair
		              scalarType: scalarTy
		              align: elemAlign
		              fastMathFlags: fmf
		              on: b.

	b
		condBr: (b fcmp: #oeq lhs: scalars second rhs: zeroScalar)
		then: betaZeroBlk
		else: betaNonZeroBlk.

	b positionAtEnd: betaZeroBlk.
	b
		matrixColumnMajorStore: scaledProd
		to: ptrs first
		stride: r
		rows: r
		cols: c
		elemType: scalarTy
		isVolatile: false
		align: elemAlign.
	b
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: {
				LLVMValue i64: 6.
				outOop }.
	b retVoid.

	b positionAtEnd: betaNonZeroBlk.
	[
	| oldC betaVec sumVec |
	oldC := b
		        matrixColumnMajorLoad: ptrs first
		        stride: r
		        rows: r
		        cols: c
		        elemType: scalarTy
		        isVolatile: false
		        align: elemAlign.
	betaVec := b splatScalar: scalars second toVectorLength: r * c elemType: scalarTy.
	sumVec := b
		          fadd: scaledProd
		          and: (b fmul: oldC and: betaVec fastMath: fmf)
		          fastMath: fmf.
	b
		matrixColumnMajorStore: sumVec
		to: ptrs first
		stride: r
		rows: r
		cols: c
		elemType: scalarTy
		isVolatile: false
		align: elemAlign ] value.
	b
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: {
				LLVMValue i64: 6.
				outOop }.
	b retVoid
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitLoadAlphaBetaToType: scalarTy on: b function: fn failBlock: failBlk [

	| alphaOop betaOop alphaVal betaVal |
	alphaOop := b
		            call: 'llvmir_prim_stack_value'
		            returnType: LLVMType i64
		            args: { LLVMValue i64: 1 }
		            name: 'alpha_oop'.
	betaOop := b
		           call: 'llvmir_prim_stack_value'
		           returnType: LLVMType i64
		           args: { LLVMValue i64: 0 }
		           name: 'beta_oop'.
	alphaVal := self
		            emitDecodeNumberOop: alphaOop
		            toType: scalarTy
		            on: b
		            function: fn
		            failBlock: failBlk
		            tag: 'alpha'.
	betaVal := self
		           emitDecodeNumberOop: betaOop
		           toType: scalarTy
		           on: b
		           function: fn
		           failBlock: failBlk
		           tag: 'beta'.
	^ { alphaVal. betaVal }
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitLoadMatMulBuffersOutOop: outOop dims: dimsTriple transFlags: transPair isF32: isF32 on: b function: fn fails: fails [

	| r k c aOop bOop outPtr aPtr bPtr |
	r := dimsTriple first.
	k := dimsTriple second.
	c := dimsTriple third.
	aOop := b
		        call: 'llvmir_prim_stack_value'
		        returnType: LLVMType i64
		        args: { LLVMValue i64: 3 }
		        name: 'a_oop'.
	bOop := b
		        call: 'llvmir_prim_stack_value'
		        returnType: LLVMType i64
		        args: { LLVMValue i64: 2 }
		        name: 'b_oop'.
	outPtr := self
		          emitValidateFloatBufferOop: outOop
		          isF32: isF32
		          minElements: r * c
		          writable: true
		          on: b
		          function: fn
		          fails: fails
		          tag: 'out'.
	aPtr := self
		        emitValidateFloatBufferOop: aOop
		        isF32: isF32
		        minElements: r * k
		        writable: false
		        on: b
		        function: fn
		        fails: fails
		        tag: 'a'.
	bPtr := self
		        emitValidateFloatBufferOop: bOop
		        isF32: isF32
		        minElements: k * c
		        writable: false
		        on: b
		        function: fn
		        fails: fails
		        tag: 'b'.
	^ { outPtr. aPtr. bPtr }
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitScaledMatMulAPtr: aPtr bPtr: bPtr alpha: alphaVal dims: dimsTriple transFlags: transPair scalarType: scalarTy align: elemAlign fastMathFlags: fmf on: b [

	| r k c ta tb loadARows loadACols loadBRows loadBCols rawA matA rawB matB prod alphaVec |
	r := dimsTriple first.
	k := dimsTriple second.
	c := dimsTriple third.
	ta := transPair first.
	tb := transPair second.
	loadARows := ta ifTrue: [ k ] ifFalse: [ r ].
	loadACols := ta ifTrue: [ r ] ifFalse: [ k ].
	loadBRows := tb ifTrue: [ c ] ifFalse: [ k ].
	loadBCols := tb ifTrue: [ k ] ifFalse: [ c ].

	rawA := b
		        matrixColumnMajorLoad: aPtr
		        stride: loadARows
		        rows: loadARows
		        cols: loadACols
		        elemType: scalarTy
		        isVolatile: false
		        align: elemAlign.
	matA := ta
		        ifTrue: [ b matrixTranspose: rawA rows: loadARows cols: loadACols elemType: scalarTy ]
		        ifFalse: [ rawA ].
	rawB := b
		        matrixColumnMajorLoad: bPtr
		        stride: loadBRows
		        rows: loadBRows
		        cols: loadBCols
		        elemType: scalarTy
		        isVolatile: false
		        align: elemAlign.
	matB := tb
		        ifTrue: [ b matrixTranspose: rawB rows: loadBRows cols: loadBCols elemType: scalarTy ]
		        ifFalse: [ rawB ].
	prod := b
		        matrixMultiply: matA
		        by: matB
		        rows: r
		        inner: k
		        cols: c
		        elemType: scalarTy
		        fastMathFlags: fmf.
	alphaVec := b splatScalar: alphaVal toVectorLength: r * c elemType: scalarTy.
	^ b fmul: prod and: alphaVec fastMath: fmf
]

{ #category : 'private - ir' }
LLVMMatrixCompiler >> emitValidateFloatBufferOop: oopVal isF32: isF32Bool minElements: minElemsInt writable: writableBool on: b function: fn fails: failsTriple tag: tagPrefix [
	"Verify Spur64 non-immediate pointer tag, exact 22-bit Spur64 classIndex for Float32Array or Float64Array (strictly rejecting forwarders, WideString, WordArray, Bitmap, and DoubleWordArray), exact Spur64 Float32Array (fmt 10..11) or Float64Array (fmt 9) format, immutability bit ((hdr >> 23) & 1 == 0) when writable, 255-overflow slot count at header-8, and elemCount >= minElemsInt; return payload ptr (obj + 8)."

	| expectedCls expectedClassIndex failBadArgBlk failReadOnlyBlk hdrBlk mutBlk slotsBlk ovBlk joinSlotsBlk okBlk objPtr hdr fmt rawSlots ovSlots numSlots elemCount |
	expectedCls := isF32Bool
		               ifTrue: [ Float32Array ]
		               ifFalse: [ Float64Array ].
	expectedClassIndex := expectedCls basicIdentityHash bitAnd: 16r3FFFFF.
	expectedClassIndex > 8 ifFalse: [
		Error signal:
			'Invalid Spur64 classIndex (' , expectedClassIndex asString , ') for '
			, expectedCls name asString ].
	failBadArgBlk := failsTriple second.
	failReadOnlyBlk := failsTriple third.
	hdrBlk := fn appendBlock: tagPrefix , '_hdr'.
	mutBlk := writableBool
		          ifTrue: [ fn appendBlock: tagPrefix , '_mut' ]
		          ifFalse: [ nil ].
	slotsBlk := fn appendBlock: tagPrefix , '_slots'.
	ovBlk := fn appendBlock: tagPrefix , '_ov'.
	joinSlotsBlk := fn appendBlock: tagPrefix , '_len'.
	okBlk := fn appendBlock: tagPrefix , '_ok'.

	b
		condBr: (b
				 and: (b icmp: #eq lhs: (b and: oopVal and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))
				 and: (b icmp: #ne lhs: oopVal rhs: (LLVMValue i64: 0)))
		then: hdrBlk
		else: failBadArgBlk.

	b positionAtEnd: hdrBlk.
	objPtr := b intToPtr: oopVal type: LLVMType ptr.
	hdr := b load: LLVMType i64 from: objPtr align: 8.
	fmt := b and: (b lshr: hdr by: (LLVMValue i64: 24)) and: (LLVMValue i64: 31).
	b
		condBr: (b
				 and: (b
						  icmp: #eq
						  lhs: (b and: hdr and: (LLVMValue i64: 16r3FFFFF))
						  rhs: (LLVMValue i64: expectedClassIndex))
				 and: (isF32Bool
						  ifTrue: [
							  b
								  icmp: #ult
								  lhs: (b sub: fmt and: (LLVMValue i64: 10))
								  rhs: (LLVMValue i64: 2) ]
						  ifFalse: [ b icmp: #eq lhs: fmt rhs: (LLVMValue i64: 9) ]))
		then: (writableBool
				 ifTrue: [ mutBlk ]
				 ifFalse: [ slotsBlk ])
		else: failBadArgBlk.

	writableBool ifTrue: [
		b positionAtEnd: mutBlk.
		b
			condBr: (b
					 icmp: #eq
					 lhs: (b and: (b lshr: hdr by: (LLVMValue i64: 23)) and: (LLVMValue i64: 1))
					 rhs: (LLVMValue i64: 0))
			then: slotsBlk
			else: failReadOnlyBlk ].

	b positionAtEnd: slotsBlk.
	rawSlots := b lshr: hdr by: (LLVMValue i64: 56).
	b
		condBr: (b icmp: #eq lhs: rawSlots rhs: (LLVMValue i64: 255))
		then: ovBlk
		else: joinSlotsBlk.

	b positionAtEnd: ovBlk.
	ovSlots := b
		           and: (b load: LLVMType i64 from: (b gepI8: objPtr offset: -8) align: 8)
		           and: (LLVMValue i64: 16r00FFFFFFFFFFFFFF).
	b br: joinSlotsBlk.

	b positionAtEnd: joinSlotsBlk.
	numSlots := b
		            phi: LLVMType i64
		            incoming: {
				            rawSlots -> slotsBlk.
				            ovSlots -> ovBlk }.
	elemCount := isF32Bool
		             ifTrue: [
			             b
				             sub: (b shl: numSlots by: (LLVMValue i64: 1))
				             and: (b and: fmt and: (LLVMValue i64: 1)) ]
		             ifFalse: [ numSlots ].
	b
		condBr: (b icmp: #uge lhs: elemCount rhs: (LLVMValue i64: minElemsInt))
		then: okBlk
		else: failBadArgBlk.

	b positionAtEnd: okBlk.
	^ b gepI8: objPtr offset: 8
]

{ #category : 'accessing' }
LLVMMatrixCompiler >> engine [

	^ engine ifNil: [ engine := LLVMOrcEngine default ]
]

{ #category : 'accessing' }
LLVMMatrixCompiler >> engine: anLLVMOrcEngine [

	engine := anLLVMOrcEngine
]

{ #category : 'private' }
LLVMMatrixCompiler >> installOrcIfAvailableAndBuildKernel: aSpecDict [

	| eng override wasEnabled |
	eng := self engine.
	override := nil.
	(eng notNil and: [
		 eng isPrimitiveOverrideSupported and: [
			 self class isOrcMatrixSupportedOn: eng ] ]) ifTrue: [
		wasEnabled := eng isEnabled.
		[
			[
				wasEnabled ifFalse: [ eng enable ].
				override := eng
					            installNamedPrimitive: (aSpecDict at: #primitiveName)
					            module: (aSpecDict at: #moduleName)
					            ir: (aSpecDict at: #ir)
					            symbol: (aSpecDict at: #symbolName)
					            optLevel: self optLevel ]
				on: Error
				do: [ :ignore | override := nil ] ]
			ensure: [
				wasEnabled ifFalse: [
					[ eng disable ] on: Error do: [ :ignore | ] ] ] ].
	override ifNotNil: [ aSpecDict at: #orcOverride put: override ].
	^ LLVMCompiledMatrixKernel new
		  initializeFromSpec: aSpecDict;
		  yourself
]

{ #category : 'accessing' }
LLVMMatrixCompiler >> optLevel [

	^ optLevel ifNil: [ optLevel := 3 ]
]

{ #category : 'accessing' }
LLVMMatrixCompiler >> optLevel: anInteger [

	optLevel := ((anInteger ifNil: [ 3 ]) max: 0) min: 3
]

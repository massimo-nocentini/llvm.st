Class {
	#name : 'LLVMSimdBulkTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'tests' }
LLVMSimdBulkTest >> testBitBltStage3Argb32FillCopyAndRule34Parity [

	| dst src bb |
	dst := Form extent: 19 @ 7 depth: 32.
	dst bits atAllPut: 16r11223344.

	"Solid fill via Rule 3 + 1-word halftone Bitmap"
	bb := (BitBlt toForm: dst)
		      combinationRule: 3;
		      halftoneForm: (Bitmap with: 16rFF804020);
		      destX: 2 destY: 1 width: 13 height: 5;
		      yourself.
	bb copyBits.
	self assert: (dst bits at: 1) equals: 16r11223344.
	self assert: (dst bits at: 1 * 19 + 3) equals: 16rFF804020.
	self assert: (dst bits at: 5 * 19 + 15) equals: 16rFF804020.
	self assert: (dst bits at: 5 * 19 + 16) equals: 16r11223344.

	"Rule 3 same-Form horizontal and vertical overlapping copies"
	1 to: dst bits size do: [ :i | dst bits at: i put: (16rFF000000 bitOr: i) ].
	bb := (BitBlt toForm: dst)
		      sourceForm: dst;
		      combinationRule: 3;
		      sourceX: 0;
		      sourceY: 0;
		      destX: 1 destY: 0 width: 17 height: 4;
		      yourself.
	bb copyBits.
	self assert: (dst bits at: 2) equals: (16rFF000000 bitOr: 1).
	self assert: (dst bits at: 18) equals: (16rFF000000 bitOr: 17).

	"Rule 34 premultiplied alpha blend: alpha=0 preserves dst, alpha=255 overwrites, translucent blends"
	src := Form extent: 9 @ 2 depth: 32.
	dst := Form extent: 9 @ 2 depth: 32.
	dst bits atAllPut: 16rFFFFFFFF.
	src bits
		at: 1 put: 16r00000000;
		at: 2 put: 16r00123456;
		at: 3 put: 16rFF112233;
		at: 4 put: 16r80402010;
		at: 5 put: 16r00000000;
		at: 6 put: 16r00000000;
		at: 7 put: 16r00000000;
		at: 8 put: 16r00000000;
		at: 9 put: 16rFFABCDEF.
	bb := (BitBlt toForm: dst)
		      sourceForm: src;
		      combinationRule: 34;
		      sourceX: 0;
		      sourceY: 0;
		      destX: 0 destY: 0 width: 9 height: 1;
		      yourself.
	bb copyBits.
	self assert: (dst bits at: 1) equals: 16rFFFFFFFF.
	self assert: (dst bits at: 2) equals: 16rFFFFFFFF.
	self assert: (dst bits at: 3) equals: 16rFF112233.
	self assert: (dst bits at: 5) equals: 16rFFFFFFFF.
	self assert: (dst bits at: 9) equals: 16rFFABCDEF
]

{ #category : 'tests' }
LLVMSimdBulkTest >> testFloat64BulkOpsAndEdgeCases [

	| a b hPosZero hNegZero nanArr |
	a := Float64Array withAll: #( 1.5 -3.25 10.0 4.5 -0.5 2.25 8.0 ).
	self assert: (LLVMSimdBulk f64Sum: a) closeTo: 22.5.
	self assert: (LLVMSimdBulk f64Min: a) equals: -3.25.
	self assert: (LLVMSimdBulk f64Max: a) equals: 10.0.
	self assert: (LLVMSimdBulk f64Sum: (Float64Array new: 0)) equals: 0.0.
	self should: [ LLVMSimdBulk f64Min: (Float64Array new: 0) ] raise: CollectionIsEmpty.
	self should: [ LLVMSimdBulk f64Max: (Float64Array new: 0) ] raise: CollectionIsEmpty.

	nanArr := Float64Array withAll: { 1.0. 2.0. Float nan. 4.0 }.
	self assert: (LLVMSimdBulk f64Min: nanArr) isNaN.
	self assert: (LLVMSimdBulk f64Max: nanArr) isNaN.

	"Signed-zero tie-breaking and bit-exact 2-lane pairwise f64Sum parity"
	self assert: (LLVMSimdBulk f64Min: (Float64Array withAll: #( 1.0 -0.0 0.0 1.0 ))) signBit equals: 1.
	self assert: (LLVMSimdBulk f64Min: (Float64Array withAll: #( 1.0 0.0 -0.0 1.0 ))) signBit equals: 1.
	self assert: (LLVMSimdBulk f64Max: (Float64Array withAll: #( -1.0 -0.0 0.0 -1.0 ))) signBit equals: 0.
	self assert: (LLVMSimdBulk f64Max: (Float64Array withAll: #( -1.0 0.0 -0.0 -1.0 ))) signBit equals: 0.
	[
		| exactArr ref0 ref1 |
		exactArr := Float64Array withAll: #( 0.1 0.2 0.3 -1.7 1.0e-5 42.125 -0.0003 ).
		ref0 := ((0.0 + (exactArr at: 1)) + (exactArr at: 3)) + (exactArr at: 5).
		ref1 := ((0.0 + (exactArr at: 2)) + (exactArr at: 4)) + (exactArr at: 6).
		self
			assert: (LLVMSimdBulk f64Sum: exactArr) asIEEE64BitWord
			equals: ((ref0 + ref1) + (exactArr at: 7)) asIEEE64BitWord ] value.

	b := Float64Array withAll: #( 2.0 4.0 -1.0 0.5 3.0 -2.0 1.0 ).
	LLVMSimdBulk f64AxpyY: a x: b alpha: 2.0.
	self assert: (a at: 1) closeTo: 5.5.
	self assert: (a at: 2) closeTo: 4.75.
	self assert: (a at: 7) closeTo: 10.0.

	hPosZero := LLVMSimdBulk f64Hash: (Float64Array withAll: { 0.0. 1.25. -3.5. 0.0. 7.0 }).
	hNegZero := LLVMSimdBulk f64Hash: (Float64Array withAll: { -0.0. 1.25. -3.5. -0.0. 7.0 }).
	self assert: hPosZero equals: hNegZero.
	self assert: (hPosZero between: 0 and: 16r1FFFFFFF).
	self assert: hPosZero equals: (LLVMSimdBulk fallbackHashWords: (WordArray withAll: {
		0. 0.
		1.25 asIEEE64BitWord bitAnd: 16rFFFFFFFF. (1.25 asIEEE64BitWord bitShift: -32) bitAnd: 16rFFFFFFFF.
		-3.5 asIEEE64BitWord bitAnd: 16rFFFFFFFF. (-3.5 asIEEE64BitWord bitShift: -32) bitAnd: 16rFFFFFFFF.
		0. 0.
		7.0 asIEEE64BitWord bitAnd: 16rFFFFFFFF. (7.0 asIEEE64BitWord bitShift: -32) bitAnd: 16rFFFFFFFF }) countTag: 5)
]

{ #category : 'tests' }
LLVMSimdBulkTest >> testInt32BulkOpsAndSignedBoundaries [

	| a b |
	a := IntegerArray withAll: #( -2147483648 -100 0 42 2147483647 -7 19 -500 1000 ).
	self assert: (LLVMSimdBulk i32Sum: a) equals: 453.
	self assert: (LLVMSimdBulk i32Min: a) equals: -2147483648.
	self assert: (LLVMSimdBulk i32Max: a) equals: 2147483647.
	self assert: (LLVMSimdBulk i32Sum: (IntegerArray new: 0)) equals: 0.
	self should: [ LLVMSimdBulk i32Min: (IntegerArray new: 0) ] raise: CollectionIsEmpty.

	a := IntegerArray withAll: #( 10 -20 30 -40 50 ).
	b := IntegerArray withAll: #( 1 2 3 4 5 ).
	LLVMSimdBulk i32AxpyY: a x: b alpha: -3.
	self assert: a asArray equals: #( 7 -26 21 -52 35 ).

	"Reject wrong buffer class or read-only target"
	self should: [ LLVMSimdBulk i32Sum: (WordArray new: 4) ] raise: Error.
	a beReadOnlyObject.
	self should: [ LLVMSimdBulk i32AxpyY: a x: b alpha: 1 ] raise: ModificationForbidden
]

{ #category : 'tests' }
LLVMSimdBulkTest >> testMatrix2x3Stage3TransformAndComposeParity [

	| m1 m2 composed pt rect |
	(Smalltalk globals includesKey: #MatrixTransform2x3) ifFalse: [
		self skip: 'MatrixTransform2x3 is not in this image' ].
	m1 := (Smalltalk globals at: #MatrixTransform2x3) identity.
	self assert: m1 isIdentity.
	self assert: m1 isPureTranslation.
	m1 offset: 15 @ -25.
	self deny: m1 isIdentity.
	self assert: m1 isPureTranslation.
	pt := m1 localPointToGlobal: 10 @ 30.
	self assert: pt equals: 25 @ 5.

	m2 := (Smalltalk globals at: #MatrixTransform2x3) withScale: 2.0 @ -3.0.
	composed := m1 composedWithLocal: m2.
	self assert: (composed localPointToGlobal: 4 @ 5) equals: 23 @ -40.
	rect := composed localBoundsToGlobal: (0 @ 0 corner: 10 @ 8).
	self assert: rect origin equals: 15 @ -49.
	self assert: rect corner equals: 35 @ -25
]

{ #category : 'tests' }
LLVMSimdBulkTest >> testUint32BulkOpsBitsetsAndHashing [

	| a b c |
	a := WordArray withAll: #( 16rFFFFFFFF 10 20 30 16r80000000 5 15 25 0 ).
	self assert: (LLVMSimdBulk u32Sum: a) equals: 16rFFFFFFFF + 10 + 20 + 30 + 16r80000000 + 5 + 15 + 25.
	self assert: (LLVMSimdBulk u32Min: a) equals: 0.
	self assert: (LLVMSimdBulk u32Max: a) equals: 16rFFFFFFFF.
	self assert: (LLVMSimdBulk u32Ctpop: a) equals: (32 + 2 + 2 + 4 + 1 + 2 + 4 + 3 + 0).
	self
		assert: (LLVMSimdBulk u32Hash: a)
		equals: (LLVMSimdBulk fallbackHashWords: a countTag: a size).

	b := WordArray withAll: #( 16rF0F0F0F0 16r0F0F0F0F 16rAAAAAAAA 16r55555555 16r12345678 ).
	c := WordArray withAll: #( 16rFF00FF00 16r00FF00FF 16rCCCCCCCC 16r33333333 16r87654321 ).
	self
		assert: (LLVMSimdBulk u32BitAndDst: b copy src: c) asArray
		equals: #( 16rF000F000 16r000F000F 16r88888888 16r11111111 16r02244220 ).
	self
		assert: (LLVMSimdBulk u32BitOrDst: b copy src: c) asArray
		equals: #( 16rFFF0FFF0 16r0FFF0FFF 16rEEEEEEEE 16r77777777 16r97755779 ).
	self
		assert: (LLVMSimdBulk u32BitXorDst: b copy src: c) asArray
		equals: #( 16r0FF00FF0 16r0FF00FF0 16r66666666 16r66666666 16r95511559 ).

	b := WordArray withAll: #( 1 2 3 4 16rFFFFFFFF ).
	c := WordArray withAll: #( 10 20 30 40 2 ).
	LLVMSimdBulk u32AxpyY: b x: c alpha: 3.
	self assert: b asArray equals: #( 31 62 93 124 5 )
]

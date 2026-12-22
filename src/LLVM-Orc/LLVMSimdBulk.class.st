"
I expose single-source Stage 3 auto-vectorized bulk operations over Spur64 `WordArray` / `Bitmap` (`u32`), `IntegerArray` (`i32`), and `Float64Array` (`f64`) via `pharo-vm`'s built-in `'SimdBulkVM'` module (native x86-64 SSE2 / AArch64 NEON and Emscripten WebAssembly SIMD128), with transparent pure-Smalltalk fallbacks.
"
Class {
	#name : 'LLVMSimdBulk',
	#superclass : 'Object',
	#category : 'LLVM-Orc',
	#package : 'LLVM-Orc'
}

{ #category : 'operations - float64' }
LLVMSimdBulk class >> f64AxpyY: yF64 x: xF64 alpha: alphaNum [

	<primitive: 'primitiveF64Axpy' module: 'SimdBulkVM' error: ec>
	| n a |
	self validateF64: yF64 writable: true.
	self validateF64: xF64 writable: false.
	alphaNum isNumber ifFalse: [ Error signal: 'Expected numeric alpha' ].
	a := alphaNum asFloat.
	n := yF64 size.
	xF64 size < n ifTrue: [ Error signal: 'Source Float64Array shorter than destination' ].
	1 to: n do: [ :i | yF64 at: i put: (yF64 at: i) + (a * (xF64 at: i)) ].
	^ yF64
]

{ #category : 'operations - float64' }
LLVMSimdBulk class >> f64Hash: aF64 [

	<primitive: 'primitiveF64Hash' module: 'SimdBulkVM' error: ec>
	| words |
	self validateF64: aF64 writable: false.
	words := WordArray new: aF64 size * 2.
	1 to: aF64 size do: [ :idx |
		| w lo hi |
		w := (aF64 at: idx) asIEEE64BitWord.
		lo := w bitAnd: 16rFFFFFFFF.
		hi := (w bitShift: -32) bitAnd: 16rFFFFFFFF.
		(lo = 0 and: [ hi = 16r80000000 ]) ifTrue: [ hi := 0 ].
		words at: idx * 2 - 1 put: lo.
		words at: idx * 2 put: hi ].
	^ self fallbackHashWords: words countTag: aF64 size
]

{ #category : 'operations - float64' }
LLVMSimdBulk class >> f64Max: aF64 [
	"Pairwise 2-lane IEEE-754 reduction with signed-zero tie-breaking matching Stage 3 llvmir_simd_f64_max."

	<primitive: 'primitiveF64Max' module: 'SimdBulkVM' error: ec>
	| n b0 b1 i acc |
	self validateF64: aF64 writable: false.
	n := aF64 size.
	n <= 0 ifTrue: [ CollectionIsEmpty signalWith: aF64 ].
	n = 1 ifTrue: [ ^ aF64 at: 1 ].
	b0 := aF64 at: 1.
	b1 := aF64 at: 2.
	i := 3.
	[ i + 1 <= n ] whileTrue: [
		| e0 e1 |
		e0 := aF64 at: i.
		e1 := aF64 at: i + 1.
		b0 isNaN ifFalse: [ (e0 isNaN or: [ b0 <= e0 ]) ifTrue: [ b0 := e0 ] ].
		b1 isNaN ifFalse: [ (e1 isNaN or: [ b1 <= e1 ]) ifTrue: [ b1 := e1 ] ].
		i := i + 2 ].
	acc := b0 isNaN
		       ifTrue: [ b0 ]
		       ifFalse: [ (b1 isNaN or: [ b0 <= b1 ]) ifTrue: [ b1 ] ifFalse: [ b0 ] ].
	i <= n ifTrue: [
		| v |
		v := aF64 at: i.
		acc isNaN ifFalse: [ (v isNaN or: [ acc <= v ]) ifTrue: [ acc := v ] ] ].
	acc = 0.0 ifTrue: [
		1 to: n do: [ :k |
			| elem |
			elem := aF64 at: k.
			(elem = 0.0 and: [ elem signBit = 0 ]) ifTrue: [ ^ 0.0 ] ].
		^ -0.0 ].
	^ acc
]

{ #category : 'operations - float64' }
LLVMSimdBulk class >> f64Min: aF64 [
	"Pairwise 2-lane IEEE-754 reduction with signed-zero tie-breaking matching Stage 3 llvmir_simd_f64_min."

	<primitive: 'primitiveF64Min' module: 'SimdBulkVM' error: ec>
	| n b0 b1 i acc |
	self validateF64: aF64 writable: false.
	n := aF64 size.
	n <= 0 ifTrue: [ CollectionIsEmpty signalWith: aF64 ].
	n = 1 ifTrue: [ ^ aF64 at: 1 ].
	b0 := aF64 at: 1.
	b1 := aF64 at: 2.
	i := 3.
	[ i + 1 <= n ] whileTrue: [
		| e0 e1 |
		e0 := aF64 at: i.
		e1 := aF64 at: i + 1.
		b0 isNaN ifFalse: [ (e0 isNaN or: [ b0 >= e0 ]) ifTrue: [ b0 := e0 ] ].
		b1 isNaN ifFalse: [ (e1 isNaN or: [ b1 >= e1 ]) ifTrue: [ b1 := e1 ] ].
		i := i + 2 ].
	acc := b0 isNaN
		       ifTrue: [ b0 ]
		       ifFalse: [ (b1 isNaN or: [ b0 >= b1 ]) ifTrue: [ b1 ] ifFalse: [ b0 ] ].
	i <= n ifTrue: [
		| v |
		v := aF64 at: i.
		acc isNaN ifFalse: [ (v isNaN or: [ acc >= v ]) ifTrue: [ acc := v ] ] ].
	acc = 0.0 ifTrue: [
		1 to: n do: [ :k |
			| elem |
			elem := aF64 at: k.
			(elem = 0.0 and: [ elem signBit ~= 0 ]) ifTrue: [ ^ -0.0 ] ].
		^ 0.0 ].
	^ acc
]

{ #category : 'operations - float64' }
LLVMSimdBulk class >> f64Sum: aF64 [
	"Pairwise 2-lane IEEE-754 accumulation matching Stage 3 llvmir_simd_f64_sum."

	<primitive: 'primitiveF64Sum' module: 'SimdBulkVM' error: ec>
	| n acc0 acc1 i sum |
	self validateF64: aF64 writable: false.
	n := aF64 size.
	acc0 := 0.0.
	acc1 := 0.0.
	i := 1.
	[ i + 1 <= n ] whileTrue: [
		acc0 := acc0 + (aF64 at: i).
		acc1 := acc1 + (aF64 at: i + 1).
		i := i + 2 ].
	sum := acc0 + acc1.
	i <= n ifTrue: [ sum := sum + (aF64 at: i) ].
	^ sum
]

{ #category : 'private - fallbacks' }
LLVMSimdBulk class >> fallbackHashWords: words countTag: countTag [

	| n acc0 acc1 acc2 acc3 i rot32 h |
	n := words size.
	acc0 := 16r9E3779B1.
	acc1 := 16r85EBCA77.
	acc2 := 16rC2B2AE3D.
	acc3 := 16r27D4EB2F.
	i := 1.
	[ i + 3 <= n ] whileTrue: [
		acc0 := ((acc0 bitXor: (((words at: i) * 16r9E3779B1) bitAnd: 16rFFFFFFFF)) * 16r85EBCA77) bitAnd: 16rFFFFFFFF.
		acc1 := ((acc1 bitXor: (((words at: i + 1) * 16r9E3779B1) bitAnd: 16rFFFFFFFF)) * 16r85EBCA77) bitAnd: 16rFFFFFFFF.
		acc2 := ((acc2 bitXor: (((words at: i + 2) * 16r9E3779B1) bitAnd: 16rFFFFFFFF)) * 16r85EBCA77) bitAnd: 16rFFFFFFFF.
		acc3 := ((acc3 bitXor: (((words at: i + 3) * 16r9E3779B1) bitAnd: 16rFFFFFFFF)) * 16r85EBCA77) bitAnd: 16rFFFFFFFF.
		i := i + 4 ].
	rot32 := [ :v :s | (((v bitShift: s) bitAnd: 16rFFFFFFFF) bitOr: (v bitShift: s - 32)) bitAnd: 16rFFFFFFFF ].
	h := (acc0 + (rot32 value: acc1 value: 5) + (rot32 value: acc2 value: 11) + (rot32 value: acc3 value: 17) + (countTag bitAnd: 16rFFFFFFFF)) bitAnd: 16rFFFFFFFF.
	[ i <= n ] whileTrue: [
		h := ((h bitXor: (((words at: i) * 16rC2B2AE3D) bitAnd: 16rFFFFFFFF)) * 16r27D4EB2F) bitAnd: 16rFFFFFFFF.
		i := i + 1 ].
	h := h bitXor: (h bitShift: -16).
	h := (h * 16r85EBCA77) bitAnd: 16rFFFFFFFF.
	h := h bitXor: (h bitShift: -13).
	^ h bitAnd: 16r1FFFFFFF
]

{ #category : 'operations - int32' }
LLVMSimdBulk class >> i32AxpyY: yI32 x: xI32 alpha: alphaInt [

	<primitive: 'primitiveI32Axpy' module: 'SimdBulkVM' error: ec>
	| n |
	self validateI32: yI32 writable: true.
	self validateI32: xI32 writable: false.
	(alphaInt isInteger and: [
		 alphaInt >= -2147483648 and: [ alphaInt <= 2147483647 ] ]) ifFalse: [
		Error signal: 'Expected 32-bit signed integer alpha' ].
	n := yI32 size.
	xI32 size < n ifTrue: [ Error signal: 'Source IntegerArray shorter than destination' ].
	1 to: n do: [ :i |
		| v |
		v := ((yI32 at: i) + (alphaInt * (xI32 at: i))) bitAnd: 16rFFFFFFFF.
		v >= 16r80000000 ifTrue: [ v := v - 16r100000000 ].
		yI32 at: i put: v ].
	^ yI32
]

{ #category : 'operations - int32' }
LLVMSimdBulk class >> i32Max: anI32 [

	<primitive: 'primitiveI32Max' module: 'SimdBulkVM' error: ec>
	| n acc |
	self validateI32: anI32 writable: false.
	n := anI32 size.
	n <= 0 ifTrue: [ CollectionIsEmpty signalWith: anI32 ].
	acc := anI32 at: 1.
	2 to: n do: [ :i |
		| v |
		v := anI32 at: i.
		v > acc ifTrue: [ acc := v ] ].
	^ acc
]

{ #category : 'operations - int32' }
LLVMSimdBulk class >> i32Min: anI32 [

	<primitive: 'primitiveI32Min' module: 'SimdBulkVM' error: ec>
	| n acc |
	self validateI32: anI32 writable: false.
	n := anI32 size.
	n <= 0 ifTrue: [ CollectionIsEmpty signalWith: anI32 ].
	acc := anI32 at: 1.
	2 to: n do: [ :i |
		| v |
		v := anI32 at: i.
		v < acc ifTrue: [ acc := v ] ].
	^ acc
]

{ #category : 'operations - int32' }
LLVMSimdBulk class >> i32Sum: anI32 [

	<primitive: 'primitiveI32Sum' module: 'SimdBulkVM' error: ec>
	| acc |
	self validateI32: anI32 writable: false.
	acc := 0.
	1 to: anI32 size do: [ :i | acc := acc + (anI32 at: i) ].
	^ acc
]

{ #category : 'testing' }
LLVMSimdBulk class >> isAvailable [

	^ [
	  | info |
	  info := self primitiveSimdBulkVMInfo.
	  info isArray and: [ info size >= 3 and: [ (info at: 3) == true ] ] ]
		  on: Error
		  do: [ false ]
]

{ #category : 'private - primitives' }
LLVMSimdBulk class >> primitiveSimdBulkVMInfo [

	<primitive: 'primitiveSimdBulkVMInfo' module: 'SimdBulkVM' error: ec>
	self primitiveFailed
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32AxpyY: yU32 x: xU32 alpha: alphaInt [

	<primitive: 'primitiveU32Axpy' module: 'SimdBulkVM' error: ec>
	| n |
	self validateU32: yU32 writable: true.
	self validateU32: xU32 writable: false.
	(alphaInt isInteger and: [ alphaInt >= 0 and: [ alphaInt <= 16rFFFFFFFF ] ])
		ifFalse: [ Error signal: 'Expected 32-bit unsigned integer alpha' ].
	n := yU32 size.
	xU32 size < n ifTrue: [ Error signal: 'Source WordArray shorter than destination' ].
	1 to: n do: [ :i |
		yU32 at: i put: (((yU32 at: i) + (alphaInt * (xU32 at: i))) bitAnd: 16rFFFFFFFF) ].
	^ yU32
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32BitAndDst: dstU32 src: srcU32 [

	<primitive: 'primitiveU32BitAnd' module: 'SimdBulkVM' error: ec>
	| n |
	self validateU32: dstU32 writable: true.
	self validateU32: srcU32 writable: false.
	n := dstU32 size.
	srcU32 size < n ifTrue: [ Error signal: 'Source WordArray shorter than destination' ].
	1 to: n do: [ :i | dstU32 at: i put: ((dstU32 at: i) bitAnd: (srcU32 at: i)) ].
	^ dstU32
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32BitOrDst: dstU32 src: srcU32 [

	<primitive: 'primitiveU32BitOr' module: 'SimdBulkVM' error: ec>
	| n |
	self validateU32: dstU32 writable: true.
	self validateU32: srcU32 writable: false.
	n := dstU32 size.
	srcU32 size < n ifTrue: [ Error signal: 'Source WordArray shorter than destination' ].
	1 to: n do: [ :i | dstU32 at: i put: ((dstU32 at: i) bitOr: (srcU32 at: i)) ].
	^ dstU32
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32BitXorDst: dstU32 src: srcU32 [

	<primitive: 'primitiveU32BitXor' module: 'SimdBulkVM' error: ec>
	| n |
	self validateU32: dstU32 writable: true.
	self validateU32: srcU32 writable: false.
	n := dstU32 size.
	srcU32 size < n ifTrue: [ Error signal: 'Source WordArray shorter than destination' ].
	1 to: n do: [ :i | dstU32 at: i put: ((dstU32 at: i) bitXor: (srcU32 at: i)) ].
	^ dstU32
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32Ctpop: aU32 [

	<primitive: 'primitiveU32Ctpop' module: 'SimdBulkVM' error: ec>
	| total word |
	self validateU32: aU32 writable: false.
	total := 0.
	"Add up the bits in parallel within each 32-bit word: Pharo has no Integer>>#bitCount."
	1 to: aU32 size do: [ :i |
		word := aU32 at: i.
		word := word - ((word bitShift: -1) bitAnd: 16r55555555).
		word := (word bitAnd: 16r33333333) + ((word bitShift: -2) bitAnd: 16r33333333).
		word := word + (word bitShift: -4) bitAnd: 16r0F0F0F0F.
		total := total + ((word * 16r01010101 bitShift: -24) bitAnd: 16rFF) ].
	^ total
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32Hash: aU32 [

	<primitive: 'primitiveU32Hash' module: 'SimdBulkVM' error: ec>
	self validateU32: aU32 writable: false.
	^ self fallbackHashWords: aU32 countTag: aU32 size
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32Max: aU32 [

	<primitive: 'primitiveU32Max' module: 'SimdBulkVM' error: ec>
	| n acc |
	self validateU32: aU32 writable: false.
	n := aU32 size.
	n <= 0 ifTrue: [ CollectionIsEmpty signalWith: aU32 ].
	acc := aU32 at: 1.
	2 to: n do: [ :i |
		| v |
		v := aU32 at: i.
		v > acc ifTrue: [ acc := v ] ].
	^ acc
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32Min: aU32 [

	<primitive: 'primitiveU32Min' module: 'SimdBulkVM' error: ec>
	| n acc |
	self validateU32: aU32 writable: false.
	n := aU32 size.
	n <= 0 ifTrue: [ CollectionIsEmpty signalWith: aU32 ].
	acc := aU32 at: 1.
	2 to: n do: [ :i |
		| v |
		v := aU32 at: i.
		v < acc ifTrue: [ acc := v ] ].
	^ acc
]

{ #category : 'operations - uint32' }
LLVMSimdBulk class >> u32Sum: aU32 [

	<primitive: 'primitiveU32Sum' module: 'SimdBulkVM' error: ec>
	| acc |
	self validateU32: aU32 writable: false.
	acc := 0.
	1 to: aU32 size do: [ :i | acc := acc + (aU32 at: i) ].
	^ acc
]

{ #category : 'private - validation' }
LLVMSimdBulk class >> validateF64: anObj writable: writableBool [

	anObj class == Float64Array ifFalse: [
		Error signal: 'Expected Float64Array, got ' , anObj class name ].
	(writableBool and: [ anObj isReadOnlyObject ]) ifTrue: [
		(ModificationForbidden new
			 object: anObj;
			 fieldIndex: 1;
			 newValue: 0;
			 retrySelector: #at:put:;
			 yourself) signal ]
]

{ #category : 'private - validation' }
LLVMSimdBulk class >> validateI32: anObj writable: writableBool [

	anObj class == IntegerArray ifFalse: [
		Error signal: 'Expected IntegerArray, got ' , anObj class name ].
	(writableBool and: [ anObj isReadOnlyObject ]) ifTrue: [
		(ModificationForbidden new
			 object: anObj;
			 fieldIndex: 1;
			 newValue: 0;
			 retrySelector: #at:put:;
			 yourself) signal ]
]

{ #category : 'private - validation' }
LLVMSimdBulk class >> validateU32: anObj writable: writableBool [

	(anObj class == WordArray or: [ anObj class == Bitmap ]) ifFalse: [
		Error signal: 'Expected WordArray or Bitmap, got ' , anObj class name ].
	(writableBool and: [ anObj isReadOnlyObject ]) ifTrue: [
		(ModificationForbidden new
			 object: anObj;
			 fieldIndex: 1;
			 newValue: 0;
			 retrySelector: #at:put:;
			 yourself) signal ]
]

{ #category : 'accessing' }
LLVMSimdBulk class >> vmInfo [

	^ self primitiveSimdBulkVMInfo
]

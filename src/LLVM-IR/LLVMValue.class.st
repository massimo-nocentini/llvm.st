"
I represent an LLVM IR value operand: an SSA register (`%x`), function argument (`%vm`), integer/boolean/null constant (`42`, `true`, `null`), or global symbol (`@foo`).
"
Class {
	#name : 'LLVMValue',
	#superclass : 'Object',
	#instVars : [
		'kind',
		'name',
		'type',
		'constantValue',
		'parameterAttributes'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMValue class >> argument: aNameString type: anLLVMType [

	^ self new
		  initializeKind: #argument
		  name: aNameString
		  type: anLLVMType
		  constantValue: nil;
		  yourself
]

{ #category : 'instance creation' }
LLVMValue class >> constantInt: anInteger type: anLLVMType [

	^ self new
		  initializeKind: #constant
		  name: anInteger asString
		  type: anLLVMType
		  constantValue: anInteger;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> f32: aNumber [
	"Emit the exact 64-bit IEEE-754 double hex literal representing aNumber rounded to float32 (required by LLVM IR syntax for `float` hex constants)."

	| f w32 sign exp32 mant32 exp64 mant64 bits64 |
	f := aNumber asFloat.
	w32 := f asIEEE32BitWord.
	sign := (w32 bitShift: -31) bitAnd: 1.
	exp32 := (w32 bitShift: -23) bitAnd: 16rFF.
	mant32 := w32 bitAnd: 16r7FFFFF.
	exp32 = 0
		ifTrue: [
			mant32 = 0
				ifTrue: [
					exp64 := 0.
					mant64 := 0 ]
				ifFalse: [
					| m shift |
					m := mant32.
					shift := 0.
					[ (m bitAnd: 16r800000) = 0 ] whileTrue: [
						m := m bitShift: 1.
						shift := shift + 1 ].
					exp64 := 897 - shift.
					mant64 := (m bitAnd: 16r7FFFFF) bitShift: 29 ] ]
		ifFalse: [
			exp32 = 16rFF
				ifTrue: [
					exp64 := 16r7FF.
					mant64 := mant32 bitShift: 29 ]
				ifFalse: [
					exp64 := exp32 + 896.
					mant64 := mant32 bitShift: 29 ] ].
	bits64 := (sign bitShift: 63) bitOr: ((exp64 bitShift: 52) bitOr: mant64).
	^ self new
		  initializeKind: #constant
		  name: (self hex64Literal: bits64)
		  type: LLVMType float
		  constantValue: f;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> f64: aNumber [
	"Emit the exact 64-bit IEEE-754 hex literal `0xHHHHHHHHHHHHHHHH` from Pharo big-endian Float words (at: 1 = high 32 bits, at: 2 = low 32 bits)."

	| f hi lo bits |
	f := aNumber asFloat.
	hi := (f at: 1) bitAnd: 16rFFFFFFFF.
	lo := (f at: 2) bitAnd: 16rFFFFFFFF.
	bits := (hi bitShift: 32) bitOr: lo.
	^ self new
		  initializeKind: #constant
		  name: (self hex64Literal: bits)
		  type: LLVMType double
		  constantValue: f;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> f64Bits: a64BitUint [

	| masked |
	masked := a64BitUint bitAnd: 16rFFFFFFFFFFFFFFFF.
	^ self new
		  initializeKind: #constant
		  name: (self hex64Literal: masked)
		  type: LLVMType double
		  constantValue: masked;
		  yourself
]

{ #category : 'instance creation' }
LLVMValue class >> global: aNameString type: anLLVMType [

	^ self new
		  initializeKind: #global
		  name: aNameString
		  type: anLLVMType
		  constantValue: nil;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> hex64Literal: a64BitUint [

	| masked |
	masked := a64BitUint bitAnd: 16rFFFFFFFFFFFFFFFF.
	^ '0x' , (masked printStringBase: 16 length: 16 padded: true) asUppercase
]

{ #category : 'constants' }
LLVMValue class >> i1: aBooleanOrInteger [

	| boolVal str |
	boolVal := aBooleanOrInteger == true or: [ aBooleanOrInteger = 1 ].
	str := boolVal
		       ifTrue: [ 'true' ]
		       ifFalse: [ 'false' ].
	^ self new
		  initializeKind: #constant
		  name: str
		  type: LLVMType i1
		  constantValue: boolVal;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> i16: anInteger [

	^ self constantInt: anInteger type: LLVMType i16
]

{ #category : 'constants' }
LLVMValue class >> i32: anInteger [

	^ self constantInt: anInteger type: LLVMType i32
]

{ #category : 'constants' }
LLVMValue class >> i64: anInteger [

	^ self constantInt: anInteger type: LLVMType i64
]

{ #category : 'constants' }
LLVMValue class >> i8: anInteger [

	^ self constantInt: anInteger type: LLVMType i8
]

{ #category : 'constants' }
LLVMValue class >> noneToken [

	^ self new
		  initializeKind: #constant
		  name: 'none'
		  type: LLVMType token
		  constantValue: nil;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> nullPtr [

	^ self new
		  initializeKind: #constant
		  name: 'null'
		  type: LLVMType ptr
		  constantValue: 0;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> poison: anLLVMType [

	^ self new
		  initializeKind: #constant
		  name: 'poison'
		  type: anLLVMType
		  constantValue: nil;
		  yourself
]

{ #category : 'instance creation' }
LLVMValue class >> register: aNameString type: anLLVMType [

	^ self new
		  initializeKind: #register
		  name: aNameString
		  type: anLLVMType
		  constantValue: nil;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> undef: anLLVMType [

	^ self new
		  initializeKind: #constant
		  name: 'undef'
		  type: anLLVMType
		  constantValue: nil;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> vectorConstant: aValuesArray type: aVectorType [

	| elemsStr |
	aVectorType isVector ifFalse: [
		self error: 'vectorConstant:type: requires a vector LLVMType' ].
	elemsStr := String streamContents: [ :s |
		            s nextPut: $<.
		            aValuesArray withIndexDo: [ :val :i |
			            i > 1 ifTrue: [ s nextPutAll: ', ' ].
			            val isInteger
				            ifTrue: [
					            s
						            nextPutAll: aVectorType elementType irString;
						            space;
						            print: val ]
				            ifFalse: [ s nextPutAll: val typedOperand ] ].
		            s nextPut: $> ].
	^ self new
		  initializeKind: #constant
		  name: elemsStr
		  type: aVectorType
		  constantValue: aValuesArray asArray;
		  yourself
]

{ #category : 'constants' }
LLVMValue class >> zeroInitializer: anLLVMType [

	^ self new
		  initializeKind: #constant
		  name: 'zeroinitializer'
		  type: anLLVMType
		  constantValue: 0;
		  yourself
]

{ #category : 'comparing' }
LLVMValue >> = anObject [

	self == anObject ifTrue: [ ^ true ].
	self class == anObject class ifFalse: [ ^ false ].
	^ kind == anObject kind and: [
		  name = anObject name and: [ type = anObject type ] ]
]

{ #category : 'accessing' }
LLVMValue >> constantValue [

	^ constantValue
]

{ #category : 'comparing' }
LLVMValue >> hash [

	^ (kind hash bitXor: name hash) bitXor: type hash
]

{ #category : 'initialization' }
LLVMValue >> initializeKind: aKindSymbol name: aNameString type: anLLVMType constantValue: aConstVal [

	kind := aKindSymbol.
	name := aNameString.
	type := anLLVMType.
	constantValue := aConstVal
]

{ #category : 'printing' }
LLVMValue >> irOperand [

	kind == #constant ifTrue: [ ^ name ].
	kind == #global ifTrue: [ ^ '@' , (LLVMIRPrinter formatIdentifier: name) ].
	^ '%' , (LLVMIRPrinter formatIdentifier: name)
]

{ #category : 'testing' }
LLVMValue >> isConstant [

	^ kind == #constant
]

{ #category : 'testing' }
LLVMValue >> isGlobal [

	^ kind == #global
]

{ #category : 'testing' }
LLVMValue >> isRegister [

	^ kind == #register or: [ kind == #argument ]
]

{ #category : 'accessing' }
LLVMValue >> kind [

	^ kind
]

{ #category : 'accessing' }
LLVMValue >> name [

	^ name
]

{ #category : 'accessing' }
LLVMValue >> parameterAttributes [

	^ parameterAttributes
]

{ #category : 'accessing' }
LLVMValue >> parameterAttributes: anAttrStringOrNil [

	parameterAttributes := anAttrStringOrNil
]

{ #category : 'printing' }
LLVMValue >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: self typedOperand;
		nextPut: $)
]

{ #category : 'accessing' }
LLVMValue >> type [

	^ type
]

{ #category : 'printing' }
LLVMValue >> typedOperand [

	^ type irString , ' ' , self irOperand
]

{ #category : 'printing' }
LLVMValue >> typedParameterOperand [

	(parameterAttributes notNil and: [ parameterAttributes isNotEmpty ]) ifTrue: [
		^ type irString , ' ' , parameterAttributes , ' ' , self irOperand ].
	^ self typedOperand
]

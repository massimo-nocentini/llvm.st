"
I represent an immutable LLVM IR type (`void`, `i1`, `i8`, `i16`, `i32`, `i64`, `float`, `double`, opaque `ptr`, fixed vectors, arrays, literal structs, and function signatures).

I am pure Smalltalk with zero VM plugin dependencies and run identically on stock Pharo 12-15, native LLVM-IR VMs, and WebAssembly VMs.
"
Class {
	#name : 'LLVMType',
	#superclass : 'Object',
	#instVars : [
		'kind',
		'bitWidth',
		'elementType',
		'elementCount',
		'fieldTypes',
		'returnType',
		'paramTypes',
		'isVarArg',
		'irStringCache'
	],
	#classVars : [
		'DoubleType',
		'FloatType',
		'I16Type',
		'I1Type',
		'I32Type',
		'I64Type',
		'I8Type',
		'LabelType',
		'MetadataType',
		'PtrType',
		'TokenType',
		'VoidType'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMType class >> array: aCount of: anElementType [

	^ self new
		  initializeArray: aCount of: anElementType;
		  yourself
]

{ #category : 'instance creation' }
LLVMType class >> array: anElementType length: aCount [

	^ self array: aCount of: anElementType
]

{ #category : 'primitives' }
LLVMType class >> double [

	^ DoubleType ifNil: [
		  DoubleType := self new
			                initializePrimitive: #double
			                bitWidth: 64
			                irString: 'double';
			                yourself ]
]

{ #category : 'primitives' }
LLVMType class >> float [

	^ FloatType ifNil: [
		  FloatType := self new
			               initializePrimitive: #float
			               bitWidth: 32
			               irString: 'float';
			               yourself ]
]

{ #category : 'instance creation' }
LLVMType class >> functionReturning: aReturnType params: aParamTypesArray [

	^ self
		  functionReturning: aReturnType
		  params: aParamTypesArray
		  isVarArg: false
]

{ #category : 'instance creation' }
LLVMType class >> functionReturning: aReturnType params: aParamTypesArray isVarArg: aBoolean [

	^ self new
		  initializeFunctionReturning: aReturnType
		  params: aParamTypesArray
		  isVarArg: aBoolean;
		  yourself
]

{ #category : 'primitives' }
LLVMType class >> i1 [

	^ I1Type ifNil: [
		  I1Type := self new
			            initializePrimitive: #integer
			            bitWidth: 1
			            irString: 'i1';
			            yourself ]
]

{ #category : 'primitives' }
LLVMType class >> i16 [

	^ I16Type ifNil: [
		  I16Type := self new
			             initializePrimitive: #integer
			             bitWidth: 16
			             irString: 'i16';
			             yourself ]
]

{ #category : 'primitives' }
LLVMType class >> i32 [

	^ I32Type ifNil: [
		  I32Type := self new
			             initializePrimitive: #integer
			             bitWidth: 32
			             irString: 'i32';
			             yourself ]
]

{ #category : 'primitives' }
LLVMType class >> i64 [

	^ I64Type ifNil: [
		  I64Type := self new
			             initializePrimitive: #integer
			             bitWidth: 64
			             irString: 'i64';
			             yourself ]
]

{ #category : 'primitives' }
LLVMType class >> i8 [

	^ I8Type ifNil: [
		  I8Type := self new
			            initializePrimitive: #integer
			            bitWidth: 8
			            irString: 'i8';
			            yourself ]
]

{ #category : 'primitives' }
LLVMType class >> integerOfWidth: aBitWidth [

	aBitWidth = 1 ifTrue: [ ^ self i1 ].
	aBitWidth = 8 ifTrue: [ ^ self i8 ].
	aBitWidth = 16 ifTrue: [ ^ self i16 ].
	aBitWidth = 32 ifTrue: [ ^ self i32 ].
	aBitWidth = 64 ifTrue: [ ^ self i64 ].
	^ self new
		  initializePrimitive: #integer
		  bitWidth: aBitWidth
		  irString: 'i' , aBitWidth asString;
		  yourself
]

{ #category : 'primitives' }
LLVMType class >> label [

	^ LabelType ifNil: [
		  LabelType := self new
			               initializePrimitive: #label
			               bitWidth: 0
			               irString: 'label';
			               yourself ]
]

{ #category : 'primitives' }
LLVMType class >> metadata [

	^ MetadataType ifNil: [
		  MetadataType := self new
			                  initializePrimitive: #metadata
			                  bitWidth: 0
			                  irString: 'metadata';
			                  yourself ]
]

{ #category : 'primitives' }
LLVMType class >> ptr [

	^ PtrType ifNil: [
		  PtrType := self new
			             initializePrimitive: #ptr
			             bitWidth: 64
			             irString: 'ptr';
			             yourself ]
]

{ #category : 'instance creation' }
LLVMType class >> struct: aFieldTypesArray [

	^ self new
		  initializeStruct: aFieldTypesArray;
		  yourself
]

{ #category : 'primitives' }
LLVMType class >> token [
	"The type of the values that tie intrinsic calls together. They cannot be stored, passed on or joined by a phi."

	^ TokenType ifNil: [
		  TokenType := self new
			               initializePrimitive: #token
			               bitWidth: 0
			               irString: 'token';
			               yourself ]
]

{ #category : 'instance creation' }
LLVMType class >> vector: aCount of: anElementType [

	^ self new
		  initializeVector: aCount of: anElementType;
		  yourself
]

{ #category : 'instance creation' }
LLVMType class >> vector: anElementType length: aCount [

	^ self vector: aCount of: anElementType
]

{ #category : 'primitives' }
LLVMType class >> void [

	^ VoidType ifNil: [
		  VoidType := self new
			              initializePrimitive: #void
			              bitWidth: 0
			              irString: 'void';
			              yourself ]
]

{ #category : 'comparing' }
LLVMType >> = anObject [

	self == anObject ifTrue: [ ^ true ].
	self class == anObject class ifFalse: [ ^ false ].
	^ self irString = anObject irString
]

{ #category : 'accessing' }
LLVMType >> bitWidth [

	^ bitWidth
]

{ #category : 'accessing' }
LLVMType >> elementCount [

	^ elementCount
]

{ #category : 'accessing' }
LLVMType >> elementType [

	^ elementType
]

{ #category : 'accessing' }
LLVMType >> fieldTypeAt: zeroBasedIndex [

	kind == #struct ifTrue: [ ^ fieldTypes at: zeroBasedIndex + 1 ].
	kind == #array ifTrue: [ ^ elementType ].
	self error: 'Type ' , self irString , ' does not have indexed fields'
]

{ #category : 'accessing' }
LLVMType >> fieldTypes [

	^ fieldTypes
]

{ #category : 'comparing' }
LLVMType >> hash [

	^ self irString hash
]

{ #category : 'initialization' }
LLVMType >> initializeArray: aCount of: anElementType [

	kind := #array.
	elementCount := aCount.
	elementType := anElementType.
	irStringCache := '[' , aCount asString , ' x ' , anElementType irString , ']'
]

{ #category : 'initialization' }
LLVMType >> initializeFunctionReturning: aReturnType params: aParamTypesArray isVarArg: aBoolean [

	kind := #function.
	returnType := aReturnType.
	paramTypes := aParamTypesArray asArray.
	isVarArg := aBoolean.
	irStringCache := String streamContents: [ :s |
		                 s
			                 nextPutAll: returnType irString;
			                 nextPutAll: ' ('.
		                 paramTypes withIndexDo: [ :pt :i |
			                 i > 1 ifTrue: [ s nextPutAll: ', ' ].
			                 s nextPutAll: pt irString ].
		                 isVarArg ifTrue: [
			                 paramTypes isNotEmpty ifTrue: [ s nextPutAll: ', ' ].
			                 s nextPutAll: '...' ].
		                 s nextPut: $) ]
]

{ #category : 'initialization' }
LLVMType >> initializePrimitive: aKindSymbol bitWidth: aBitWidth irString: aString [

	kind := aKindSymbol.
	bitWidth := aBitWidth.
	irStringCache := aString
]

{ #category : 'initialization' }
LLVMType >> initializeStruct: aFieldTypesArray [

	kind := #struct.
	fieldTypes := aFieldTypesArray asArray.
	irStringCache := String streamContents: [ :s |
		                 s nextPutAll: '{ '.
		                 fieldTypes withIndexDo: [ :ft :i |
			                 i > 1 ifTrue: [ s nextPutAll: ', ' ].
			                 s nextPutAll: ft irString ].
		                 s nextPutAll: ' }' ]
]

{ #category : 'initialization' }
LLVMType >> initializeVector: aCount of: anElementType [

	(aCount isInteger and: [ aCount >= 1 ]) ifFalse: [
		self error: 'LLVM fixed vector length must be a positive integer, got ' , aCount printString ].
	kind := #vector.
	elementCount := aCount.
	elementType := anElementType.
	irStringCache := '<' , aCount asString , ' x ' , anElementType irString , '>'
]

{ #category : 'printing' }
LLVMType >> intrinsicSuffix [
	"The mangled name of this type in the name of an overloaded intrinsic."

	kind == #integer ifTrue: [ ^ irStringCache ].
	kind == #float ifTrue: [ ^ 'f32' ].
	kind == #double ifTrue: [ ^ 'f64' ].
	kind == #vector ifTrue: [
		^ 'v' , elementCount asString , elementType intrinsicSuffix ].
	kind == #ptr ifTrue: [ ^ 'p0' ].
	kind == #void ifTrue: [ ^ 'isVoid' ].
	kind == #array ifTrue: [
		^ 'a' , elementCount asString , elementType intrinsicSuffix ].
	kind == #struct ifTrue: [
		^ 'sl_' , ('' join: (fieldTypes collect: [ :each | each intrinsicSuffix ])) , 's' ].
	self error: 'No LLVM intrinsic type suffix for ' , self irString
]

{ #category : 'printing' }
LLVMType >> irString [

	^ irStringCache
]

{ #category : 'testing' }
LLVMType >> isAggregate [

	^ kind == #struct or: [ kind == #array ]
]

{ #category : 'testing' }
LLVMType >> isArray [

	^ kind == #array
]

{ #category : 'testing' }
LLVMType >> isDouble [

	^ kind == #double
]

{ #category : 'testing' }
LLVMType >> isFloat [

	^ kind == #float
]

{ #category : 'testing' }
LLVMType >> isFloatingPoint [

	^ kind == #float or: [ kind == #double ]
]

{ #category : 'testing' }
LLVMType >> isFunction [

	^ kind == #function
]

{ #category : 'testing' }
LLVMType >> isInteger [

	^ kind == #integer
]

{ #category : 'testing' }
LLVMType >> isPointer [

	^ kind == #ptr
]

{ #category : 'testing' }
LLVMType >> isStruct [

	^ kind == #struct
]

{ #category : 'testing' }
LLVMType >> isToken [

	^ kind == #token
]

{ #category : 'testing' }
LLVMType >> isVarArg [

	^ isVarArg == true
]

{ #category : 'testing' }
LLVMType >> isVector [

	^ kind == #vector
]

{ #category : 'testing' }
LLVMType >> isVoid [

	^ kind == #void
]

{ #category : 'accessing' }
LLVMType >> kind [

	^ kind
]

{ #category : 'accessing' }
LLVMType >> paramTypes [

	^ paramTypes
]

{ #category : 'printing' }
LLVMType >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: (irStringCache ifNil: [ '?' ]);
		nextPut: $)
]

{ #category : 'accessing' }
LLVMType >> returnType [

	^ returnType
]

{ #category : 'accessing' }
LLVMType >> vectorLength [

	^ kind == #vector
		  ifTrue: [ elementCount ]
		  ifFalse: [ nil ]
]

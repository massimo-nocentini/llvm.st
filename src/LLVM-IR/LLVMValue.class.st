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
		'constantValue'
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
LLVMValue class >> nullPtr [

	^ self new
		  initializeKind: #constant
		  name: 'null'
		  type: LLVMType ptr
		  constantValue: 0;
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
	kind == #global ifTrue: [ ^ '@' , name ].
	^ '%' , name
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

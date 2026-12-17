"
Deterministic SSA value and basic-block label generator for Pass 1 & Pass 2
canonical LLVM IR lowering.
"
Class {
	#name : 'LLVMTempNameGenerator',
	#superclass : 'Object',
	#instVars : [
		'prefix',
		'counter'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'instance creation' }
LLVMTempNameGenerator class >> prefix: aString [

	^ self new
		  prefix: aString;
		  yourself
]

{ #category : 'emitting' }
LLVMTempNameGenerator >> emitLoadVmFieldType: tyString offset: offInteger dst: dstOrNil into: outLines [

	| p r |
	p := self next: 'vmp'.
	r := dstOrNil ifNil: [ self next: 'vmv' ].
	outLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %vm, i64 ' , offInteger printString.
	outLines add: '  ' , r , ' = load ' , tyString , ', ptr ' , p , ', align 8'.
	^ r
]

{ #category : 'emitting' }
LLVMTempNameGenerator >> emitLoadVmFieldType: tyString offset: offInteger into: outLines [

	^ self
		  emitLoadVmFieldType: tyString
		  offset: offInteger
		  dst: nil
		  into: outLines
]

{ #category : 'initialization' }
LLVMTempNameGenerator >> initialize [

	super initialize.
	prefix := ''.
	counter := 0
]

{ #category : 'generating' }
LLVMTempNameGenerator >> label [

	^ self label: 'L'
]

{ #category : 'generating' }
LLVMTempNameGenerator >> label: hintString [

	counter := counter + 1.
	^ prefix , hintString , counter printString
]

{ #category : 'generating' }
LLVMTempNameGenerator >> next [

	^ self next: 't'
]

{ #category : 'generating' }
LLVMTempNameGenerator >> next: hintString [

	counter := counter + 1.
	^ '%' , prefix , hintString , counter printString
]

{ #category : 'accessing' }
LLVMTempNameGenerator >> prefix [

	^ prefix
]

{ #category : 'accessing' }
LLVMTempNameGenerator >> prefix: aString [

	prefix := aString
]

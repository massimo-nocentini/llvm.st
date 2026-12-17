"
I am an ergonomic Smalltalk builder for emitting valid textual LLVM IR instructions into an `LLVMBasicBlock`.
"
Class {
	#name : 'LLVMIRBuilder',
	#superclass : 'Object',
	#instVars : [
		'currentBlock'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'arithmetic' }
LLVMIRBuilder >> add: lhsValue and: rhsValue [

	^ self binaryOp: 'add' lhs: lhsValue rhs: rhsValue name: 'add'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> add: lhsValue and: rhsValue name: prefixString [

	^ self binaryOp: 'add' lhs: lhsValue rhs: rhsValue name: prefixString
]

{ #category : 'memory' }
LLVMIRBuilder >> alloca: anLLVMType align: alignInteger [

	^ self alloca: anLLVMType name: 'slot' align: alignInteger
]

{ #category : 'memory' }
LLVMIRBuilder >> alloca: anLLVMType name: aNameString align: alignInteger [

	| reg line |
	reg := self newRegisterNamed: aNameString type: LLVMType ptr.
	line := String streamContents: [ :s |
		        s
			        nextPutAll: reg irOperand;
			        nextPutAll: ' = alloca ';
			        nextPutAll: anLLVMType irString.
		        alignInteger ifNotNil: [
			        s
				        nextPutAll: ', align ';
				        print: alignInteger ] ].
	currentBlock addInstruction: line.
	^ reg
]

{ #category : 'bitwise' }
LLVMIRBuilder >> and: lhsValue and: rhsValue [

	^ self binaryOp: 'and' lhs: lhsValue rhs: rhsValue name: 'and'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> and: lhsValue and: rhsValue name: prefixString [

	^ self binaryOp: 'and' lhs: lhsValue rhs: rhsValue name: prefixString
]

{ #category : 'bitwise' }
LLVMIRBuilder >> ashr: lhsValue by: rhsValue [

	^ self binaryOp: 'ashr' lhs: lhsValue rhs: rhsValue name: 'ashr'
]

{ #category : 'private' }
LLVMIRBuilder >> binaryOp: opString lhs: lhsValue rhs: rhsValue name: prefixString [

	| reg |
	reg := self newRegisterPrefixed: prefixString type: lhsValue type.
	currentBlock addInstruction:
		reg irOperand , ' = ' , opString , ' ' , lhsValue type irString , ' '
		, lhsValue irOperand , ', ' , rhsValue irOperand.
	^ reg
]

{ #category : 'casts' }
LLVMIRBuilder >> bitcast: aValue to: targetType [

	^ self castOp: 'bitcast' value: aValue to: targetType name: 'bc'
]

{ #category : 'terminators' }
LLVMIRBuilder >> br: aTargetBlock [

	currentBlock addTerminator: 'br label ' , (self blockLabelOf: aTargetBlock)
]

{ #category : 'calls' }
LLVMIRBuilder >> call: fnNameOrValue returnType: aReturnType args: argsArray [

	^ self
		  call: fnNameOrValue
		  returnType: aReturnType
		  args: argsArray
		  name: 'call'
]

{ #category : 'calls' }
LLVMIRBuilder >> call: fnNameOrValue returnType: aReturnType args: argsArray name: prefixString [

	| calleeStr argStr line reg |
	calleeStr := fnNameOrValue isString
		             ifTrue: [ '@' , fnNameOrValue ]
		             ifFalse: [ fnNameOrValue irOperand ].
	argStr := String streamContents: [ :s |
		          argsArray withIndexDo: [ :arg :i |
			          i > 1 ifTrue: [ s nextPutAll: ', ' ].
			          s nextPutAll: arg typedOperand ] ].
	aReturnType isVoid ifTrue: [
		line := 'call void ' , calleeStr , '(' , argStr , ')'.
		currentBlock addInstruction: line.
		^ nil ].
	reg := self newRegisterPrefixed: prefixString type: aReturnType.
	line := reg irOperand , ' = call ' , aReturnType irString , ' ' , calleeStr
	        , '(' , argStr , ')'.
	currentBlock addInstruction: line.
	^ reg
]

{ #category : 'private' }
LLVMIRBuilder >> castOp: opString value: aValue to: targetType name: prefixString [

	| reg |
	reg := self newRegisterPrefixed: prefixString type: targetType.
	currentBlock addInstruction:
		reg irOperand , ' = ' , opString , ' ' , aValue typedOperand , ' to '
		, targetType irString.
	^ reg
]

{ #category : 'terminators' }
LLVMIRBuilder >> condBr: condValue then: thenBlock else: elseBlock [

	currentBlock addTerminator:
		'br i1 ' , condValue irOperand , ', label ' , (self blockLabelOf: thenBlock)
		, ', label ' , (self blockLabelOf: elseBlock)
]

{ #category : 'accessing' }
LLVMIRBuilder >> currentBlock [

	^ currentBlock
]

{ #category : 'accessing' }
LLVMIRBuilder >> currentFunction [

	^ currentBlock function
]

{ #category : 'accessing' }
LLVMIRBuilder >> currentModule [

	^ currentBlock function module
]

{ #category : 'aggregates' }
LLVMIRBuilder >> extractValue: aggregateValue index: zeroBasedIndex [

	| elemType reg |
	elemType := aggregateValue type fieldTypeAt: zeroBasedIndex.
	reg := self newRegisterPrefixed: 'ev' type: elemType.
	currentBlock addInstruction:
		reg irOperand , ' = extractvalue ' , aggregateValue typedOperand , ', '
		, zeroBasedIndex asString.
	^ reg
]

{ #category : 'memory' }
LLVMIRBuilder >> gepI8: basePtrValue offset: offsetValueOrInteger [

	| offStr reg |
	offStr := offsetValueOrInteger isInteger
		          ifTrue: [ 'i64 ' , offsetValueOrInteger asString ]
		          ifFalse: [ offsetValueOrInteger typedOperand ].
	reg := self newRegisterPrefixed: 'gep' type: LLVMType ptr.
	currentBlock addInstruction:
		reg irOperand , ' = getelementptr inbounds i8, ptr '
		, basePtrValue irOperand , ', ' , offStr.
	^ reg
]

{ #category : 'memory' }
LLVMIRBuilder >> gepStruct: structType ptr: basePtrValue indices: indicesArray [

	| idxStr reg |
	idxStr := String streamContents: [ :s |
		          indicesArray withIndexDo: [ :idx :i |
			          i > 1 ifTrue: [ s nextPutAll: ', ' ].
			          idx isInteger
				          ifTrue: [
					          s
						          nextPutAll: 'i32 ';
						          print: idx ]
				          ifFalse: [ s nextPutAll: idx typedOperand ] ] ].
	reg := self newRegisterPrefixed: 'gep' type: LLVMType ptr.
	currentBlock addInstruction:
		reg irOperand , ' = getelementptr inbounds ' , structType irString
		, ', ptr ' , basePtrValue irOperand , ', ' , idxStr.
	^ reg
]

{ #category : 'comparisons' }
LLVMIRBuilder >> icmp: predicateSymbol lhs: lhsValue rhs: rhsValue [

	| reg |
	reg := self newRegisterPrefixed: 'cmp' type: LLVMType i1.
	currentBlock addInstruction:
		reg irOperand , ' = icmp ' , predicateSymbol asString , ' '
		, lhsValue type irString , ' ' , lhsValue irOperand , ', '
		, rhsValue irOperand.
	^ reg
]

{ #category : 'casts' }
LLVMIRBuilder >> intToPtr: intValue type: ptrType [

	^ self castOp: 'inttoptr' value: intValue to: ptrType name: 'i2p'
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue align: alignInteger [

	^ self
		  load: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: false
		  name: 'ld'
]

{ #category : 'memory' }
LLVMIRBuilder >> load: anLLVMType from: ptrValue align: alignInteger volatile: isVolatile name: prefixString [

	| reg line |
	reg := self newRegisterPrefixed: prefixString type: anLLVMType.
	line := String streamContents: [ :s |
		        s
			        nextPutAll: reg irOperand;
			        nextPutAll: ' = load '.
		        isVolatile ifTrue: [ s nextPutAll: 'volatile ' ].
		        s
			        nextPutAll: anLLVMType irString;
			        nextPutAll: ', ptr ';
			        nextPutAll: ptrValue irOperand.
		        alignInteger ifNotNil: [
			        s
				        nextPutAll: ', align ';
				        print: alignInteger ] ].
	currentBlock addInstruction: line.
	^ reg
]

{ #category : 'memory' }
LLVMIRBuilder >> loadVolatile: anLLVMType from: ptrValue align: alignInteger [

	^ self
		  load: anLLVMType
		  from: ptrValue
		  align: alignInteger
		  volatile: true
		  name: 'vld'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> lshr: lhsValue by: rhsValue [

	^ self binaryOp: 'lshr' lhs: lhsValue rhs: rhsValue name: 'lshr'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> mul: lhsValue and: rhsValue [

	^ self binaryOp: 'mul' lhs: lhsValue rhs: rhsValue name: 'mul'
]

{ #category : 'private' }
LLVMIRBuilder >> newRegisterNamed: aNameString type: anLLVMType [

	^ LLVMValue register: aNameString type: anLLVMType
]

{ #category : 'private' }
LLVMIRBuilder >> newRegisterPrefixed: prefixString type: anLLVMType [

	| regName |
	regName := currentBlock function context nextName: prefixString.
	^ LLVMValue register: regName type: anLLVMType
]

{ #category : 'bitwise' }
LLVMIRBuilder >> or: lhsValue and: rhsValue [

	^ self binaryOp: 'or' lhs: lhsValue rhs: rhsValue name: 'or'
]

{ #category : 'private' }
LLVMIRBuilder >> overflowIntrinsic: opName lhs: lhsValue rhs: rhsValue [

	| intType retType intrName |
	intType := lhsValue type.
	retType := LLVMType struct: {
			           intType.
			           LLVMType i1 }.
	intrName := 'llvm.' , opName , '.with.overflow.' , intType irString.
	self currentModule
		declareFunction: intrName
		returnType: retType
		paramTypes: {
				intType.
				intType }.
	^ self
		  call: intrName
		  returnType: retType
		  args: {
				  lhsValue.
				  rhsValue }
		  name: opName , 'ov'
]

{ #category : 'ssa' }
LLVMIRBuilder >> phi: anLLVMType incoming: pairsArray [
	"Emit a PHI node. Each element in pairsArray is `value -> blockOrLabelName`."

	| reg line |
	reg := self newRegisterPrefixed: 'phi' type: anLLVMType.
	line := String streamContents: [ :s |
		        s
			        nextPutAll: reg irOperand;
			        nextPutAll: ' = phi ';
			        nextPutAll: anLLVMType irString;
			        space.
		        pairsArray withIndexDo: [ :pair :i |
			        i > 1 ifTrue: [ s nextPutAll: ', ' ].
			        s
				        nextPutAll: '[ ';
				        nextPutAll: pair key irOperand;
				        nextPutAll: ', ';
				        nextPutAll: (self blockLabelOf: pair value);
				        nextPutAll: ' ]' ] ].
	currentBlock addInstruction: line.
	^ reg
]

{ #category : 'positioning' }
LLVMIRBuilder >> positionAtEnd: anLLVMBasicBlock [

	currentBlock := anLLVMBasicBlock
]

{ #category : 'casts' }
LLVMIRBuilder >> ptrToInt: ptrValue type: intType [

	^ self castOp: 'ptrtoint' value: ptrValue to: intType name: 'p2i'
]

{ #category : 'terminators' }
LLVMIRBuilder >> ret: aValue [

	currentBlock addTerminator: 'ret ' , aValue typedOperand
]

{ #category : 'terminators' }
LLVMIRBuilder >> retVoid [

	currentBlock addTerminator: 'ret void'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> saddWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'sadd' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> sdiv: lhsValue and: rhsValue [

	^ self binaryOp: 'sdiv' lhs: lhsValue rhs: rhsValue name: 'sdiv'
]

{ #category : 'ssa' }
LLVMIRBuilder >> select: condValue then: trueValue else: falseValue [

	| reg |
	reg := self newRegisterPrefixed: 'sel' type: trueValue type.
	currentBlock addInstruction:
		reg irOperand , ' = select i1 ' , condValue irOperand , ', '
		, trueValue typedOperand , ', ' , falseValue typedOperand.
	^ reg
]

{ #category : 'casts' }
LLVMIRBuilder >> sext: aValue to: targetType [

	^ self castOp: 'sext' value: aValue to: targetType name: 'sext'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> shl: lhsValue by: rhsValue [

	^ self binaryOp: 'shl' lhs: lhsValue rhs: rhsValue name: 'shl'
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> smulWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'smul' lhs: lhsValue rhs: rhsValue
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> ssubWithOverflow: lhsValue and: rhsValue [

	^ self overflowIntrinsic: 'ssub' lhs: lhsValue rhs: rhsValue
]

{ #category : 'memory' }
LLVMIRBuilder >> store: aValue to: ptrValue align: alignInteger [

	| line |
	line := String streamContents: [ :s |
		        s
			        nextPutAll: 'store ';
			        nextPutAll: aValue typedOperand;
			        nextPutAll: ', ptr ';
			        nextPutAll: ptrValue irOperand.
		        alignInteger ifNotNil: [
			        s
				        nextPutAll: ', align ';
				        print: alignInteger ] ].
	currentBlock addInstruction: line
]

{ #category : 'arithmetic' }
LLVMIRBuilder >> sub: lhsValue and: rhsValue [

	^ self binaryOp: 'sub' lhs: lhsValue rhs: rhsValue name: 'sub'
]

{ #category : 'terminators' }
LLVMIRBuilder >> switch: aValue default: defaultBlock cases: casePairsArray [
	"Emit a switch terminator. Each element in casePairsArray is `intOrValue -> targetBlock`."

	| line |
	line := String streamContents: [ :s |
		        s
			        nextPutAll: 'switch ';
			        nextPutAll: aValue typedOperand;
			        nextPutAll: ', label ';
			        nextPutAll: (self blockLabelOf: defaultBlock);
			        nextPutAll: ' [';
			        lf.
		        casePairsArray do: [ :pair |
			        | caseOperand |
			        caseOperand := pair key isInteger
				                       ifTrue: [ aValue type irString , ' ' , pair key asString ]
				                       ifFalse: [ pair key typedOperand ].
			        s
				        nextPutAll: '    ';
				        nextPutAll: caseOperand;
				        nextPutAll: ', label ';
				        nextPutAll: (self blockLabelOf: pair value);
				        lf ].
		        s nextPutAll: '  ]' ].
	currentBlock addTerminator: line
]

{ #category : 'casts' }
LLVMIRBuilder >> trunc: aValue to: targetType [

	^ self castOp: 'trunc' value: aValue to: targetType name: 'trunc'
]

{ #category : 'bitwise' }
LLVMIRBuilder >> xor: lhsValue and: rhsValue [

	^ self binaryOp: 'xor' lhs: lhsValue rhs: rhsValue name: 'xor'
]

{ #category : 'casts' }
LLVMIRBuilder >> zext: aValue to: targetType [

	^ self castOp: 'zext' value: aValue to: targetType name: 'zext'
]

{ #category : 'private' }
LLVMIRBuilder >> blockLabelOf: aBlockOrLabelString [

	^ aBlockOrLabelString isString
		  ifTrue: [
			  (aBlockOrLabelString beginsWith: '%')
				  ifTrue: [ aBlockOrLabelString ]
				  ifFalse: [ '%' , aBlockOrLabelString ] ]
		  ifFalse: [ aBlockOrLabelString labelOperand ]
]

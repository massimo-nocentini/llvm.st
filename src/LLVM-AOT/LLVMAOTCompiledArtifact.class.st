"
I hold the compiled LLVM IR module and runtime registration metadata produced by `LLVMAOTSliceLowering` for a `CompiledMethod`.
"
Class {
	#name : 'LLVMAOTCompiledArtifact',
	#superclass : 'Object',
	#instVars : [
		'method',
		'module',
		'irString',
		'functionName',
		'headerOop',
		'headerOopHex',
		'fnv1a64',
		'fnv1a64Hex',
		'bytecodeSize',
		'flags',
		'osrPCs',
		'reachablePCs',
		'usedSpeculation',
		'speculativeEpoch',
		'isUffiStub',
		'usedLiteralKeying',
		'expectedLiteralHash',
		'inlinedCalleeSnapshots'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> bytecodeSize [

	^ bytecodeSize
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> bytecodeSize: anInteger [

	bytecodeSize := anInteger
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> flags [

	^ flags
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> flags: anInteger [

	flags := anInteger
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> fnv1a64 [

	^ fnv1a64
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> fnv1a64: anInteger [

	fnv1a64 := anInteger
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> fnv1a64Hex [

	^ fnv1a64Hex
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> fnv1a64Hex: aString [

	fnv1a64Hex := aString
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> functionName [

	^ functionName
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> functionName: aString [

	functionName := aString
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> headerOop [

	^ headerOop
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> headerOop: anInteger [

	headerOop := anInteger
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> headerOopHex [

	^ headerOopHex
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> headerOopHex: aString [

	headerOopHex := aString
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> irString [

	^ irString ifNil: [ irString := module printIR ]
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> irString: aString [

	irString := aString
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> method [

	^ method
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> method: aCompiledMethod [

	method := aCompiledMethod
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> module [

	^ module
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> module: anLLVMModule [

	module := anLLVMModule
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> osrPCs [

	^ osrPCs
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> osrPCs: anArray [

	osrPCs := anArray
]

{ #category : 'printing' }
LLVMAOTCompiledArtifact >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: (functionName ifNil: [ '?' ]);
		nextPutAll: ', bc=';
		print: bytecodeSize;
		nextPutAll: ', flags=';
		print: flags;
		nextPut: $)
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> reachablePCs [

	^ reachablePCs
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> reachablePCs: anArray [

	reachablePCs := anArray
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> speculativeEpoch [

	^ speculativeEpoch
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> speculativeEpoch: anIntegerOrNil [

	speculativeEpoch := anIntegerOrNil
]

{ #category : 'initialization' }
LLVMAOTCompiledArtifact >> initialize [

	super initialize.
	isUffiStub := false.
	usedLiteralKeying := false.
	expectedLiteralHash := nil.
	inlinedCalleeSnapshots := nil
]

{ #category : 'testing' }
LLVMAOTCompiledArtifact >> hasInlinedCalleeSnapshots [

	^ inlinedCalleeSnapshots notNil and: [ inlinedCalleeSnapshots isNotEmpty ]
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> inlinedCalleeSnapshots [

	^ inlinedCalleeSnapshots
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> inlinedCalleeSnapshots: anArrayOrNil [

	inlinedCalleeSnapshots := anArrayOrNil
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> expectedLiteralHash [

	^ expectedLiteralHash
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> expectedLiteralHash: anIntegerOrNil [

	expectedLiteralHash := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> isUffiStub [

	^ isUffiStub == true
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> isUffiStub: aBoolean [

	isUffiStub := aBoolean == true
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> usedLiteralKeying [

	^ usedLiteralKeying == true
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> usedLiteralKeying: aBoolean [

	usedLiteralKeying := aBoolean == true
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> usedSpeculation [

	^ usedSpeculation == true
]

{ #category : 'accessing' }
LLVMAOTCompiledArtifact >> usedSpeculation: aBoolean [

	usedSpeculation := aBoolean == true
]

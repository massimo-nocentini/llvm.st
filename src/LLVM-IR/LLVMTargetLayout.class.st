"
I hold the Spur64 `LLVMIRHotState` byte offsets, runtime ABI constants, and exported host symbol table (`LLVMIRVMLayoutInfo`) used when lowering SistaV1 methods to LLVM IR.

I can be constructed either live from `LLVMOrcEngine default vmLayout` (via `LLVMOrcPlugin>>primitiveVMLayout`) or offline via `#defaultOffline` / `#defaultNativeX86_64WithJIT` for pure-Smalltalk compilation and testing on stock or WebAssembly VMs.
"
Class {
	#name : 'LLVMTargetLayout',
	#superclass : 'Object',
	#instVars : [
		'abiVersion',
		'ptrSize',
		'hasJit',
		'hasAot',
		'layoutHash',
		'hotStateSize',
		'aotEntrySize',
		'aotSlotSize',
		'offStackLimitPtr',
		'offNilObj',
		'offFalseObj',
		'offTrueObj',
		'offMethodCache',
		'offClassTableFirstPage',
		'offOutIp',
		'offOutSp',
		'offOutFp',
		'offOutMethod',
		'offOutTos',
		'offAotOutEntry',
		'offAotEpochPtr',
		'offAotOutPc',
		'offAotArrayClassIdx',
		'offAotByteArrayClassIdx',
		'offAotByteStringClassIdx',
		'offAotFloat32ArrayClassIdx',
		'offAotFloat64ArrayClassIdx',
		'offAotWordArrayClassIdx',
		'offAotFastFlagsPtr',
		'offAotSelFlagsPtr',
		'offAotInt32ArrayClassIdx',
		'aotBailoutSentinel',
		'aotMaxDepth',
		'symbolNames',
		'symbolNameSet',
		'targetTriple',
		'targetDataLayout'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64NoJIT [
	"Exact Spur64 LLVMIRHotState offsets matching pharo-vm/src/llvmir/src/runtime_bridge.inc without LLVM_IR_JIT."

	^ self fromPrimitiveResult: {
			  #( 1 8 0 1 0 392 48 64
			     40 0 16 8 24 48
			     192 200 208 216 224
			     296 304 312
			     320 324 328 336 340 344
			     280 348 16rFFFFFFFF
			     7 64 ).
			  #( 'llvmir_rt_aot_events' 'llvmir_rt_aot_send_miss' 'llvmir_rt_return'
			     'llvmir_rt_generic' 'llvmir_aot_force_bail' ) }
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64WithJIT [
	"Exact Spur64 LLVMIRHotState offsets matching pharo-vm/src/llvmir/src/runtime_bridge.inc with LLVM_IR_JIT + LLVM_IR_AOT."

	^ self fromPrimitiveResult: {
			  #( 1 8 1 1 0 512 48 64
			     40 0 16 8 24 48
			     192 200 208 216 224
			     416 424 432
			     440 444 448 456 460 464
			     280 468 16rFFFFFFFF
			     7 64 ).
			  #( 'llvmir_rt_aot_events' 'llvmir_rt_aot_send_miss' 'llvmir_rt_return'
			     'llvmir_rt_generic' 'llvmir_aot_force_bail' ) }
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultOffline [

	^ self defaultNativeX86_64WithJIT
]

{ #category : 'constants' }
LLVMTargetLayout class >> expectedAbiVersion [

	^ 1
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> fromPrimitiveResult: aTwoElementArray [
	"Construct from LLVMOrcPlugin>>primitiveVMLayout -> #(layoutIntsArray symbolNamesArray)."

	| ints syms layout |
	(aTwoElementArray isArray and: [ aTwoElementArray size >= 2 ]) ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage: 'Expected #(layoutIntsArray symbolNamesArray) from primitiveVMLayout' ].
	ints := aTwoElementArray first.
	syms := aTwoElementArray second.
	(ints isArray and: [ ints size >= 33 ]) ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage: 'Expected at least 33 layout integers from primitiveVMLayout' ].
	layout := self new
		          initializeFromInts: ints symbolNames: syms;
		          yourself.
	layout validateAbiVersion.
	^ layout
]

{ #category : 'accessing' }
LLVMTargetLayout >> abiVersion [

	^ abiVersion
]

{ #category : 'accessing' }
LLVMTargetLayout >> aotBailoutSentinel [

	^ aotBailoutSentinel
]

{ #category : 'accessing' }
LLVMTargetLayout >> aotEntrySize [

	^ aotEntrySize
]

{ #category : 'accessing' }
LLVMTargetLayout >> aotMaxDepth [

	^ aotMaxDepth
]

{ #category : 'accessing' }
LLVMTargetLayout >> aotSlotSize [

	^ aotSlotSize
]

{ #category : 'accessing' }
LLVMTargetLayout >> hasAot [

	^ hasAot
]

{ #category : 'accessing' }
LLVMTargetLayout >> hasJit [

	^ hasJit
]

{ #category : 'testing' }
LLVMTargetLayout >> hasSymbol: aSymbolNameString [

	^ symbolNameSet includes: aSymbolNameString
]

{ #category : 'accessing' }
LLVMTargetLayout >> hotStateSize [

	^ hotStateSize
]

{ #category : 'initialization' }
LLVMTargetLayout >> initializeFromInts: ints symbolNames: syms [

	abiVersion := ints at: 1.
	ptrSize := ints at: 2.
	hasJit := (ints at: 3) ~= 0.
	hasAot := (ints at: 4) ~= 0.
	layoutHash := ints at: 5.
	hotStateSize := ints at: 6.
	aotEntrySize := ints at: 7.
	aotSlotSize := ints at: 8.
	offStackLimitPtr := ints at: 9.
	offNilObj := ints at: 10.
	offFalseObj := ints at: 11.
	offTrueObj := ints at: 12.
	offMethodCache := ints at: 13.
	offClassTableFirstPage := ints at: 14.
	offOutIp := ints at: 15.
	offOutSp := ints at: 16.
	offOutFp := ints at: 17.
	offOutMethod := ints at: 18.
	offOutTos := ints at: 19.
	offAotOutEntry := ints at: 20.
	offAotEpochPtr := ints at: 21.
	offAotOutPc := ints at: 22.
	offAotArrayClassIdx := ints at: 23.
	offAotByteArrayClassIdx := ints at: 24.
	offAotByteStringClassIdx := ints at: 25.
	offAotFloat32ArrayClassIdx := ints at: 26.
	offAotFloat64ArrayClassIdx := ints at: 27.
	offAotWordArrayClassIdx := ints at: 28.
	offAotFastFlagsPtr := ints at: 29.
	offAotSelFlagsPtr := ints at: 30.
	offAotInt32ArrayClassIdx := ints at: 31.
	aotBailoutSentinel := ints at: 32.
	aotMaxDepth := ints at: 33.
	symbolNames := syms asArray.
	symbolNameSet := symbolNames asSet
]

{ #category : 'accessing' }
LLVMTargetLayout >> layoutHash [

	^ layoutHash
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotArrayClassIdx [

	^ offAotArrayClassIdx
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotByteArrayClassIdx [

	^ offAotByteArrayClassIdx
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotByteStringClassIdx [

	^ offAotByteStringClassIdx
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotEpochPtr [

	^ offAotEpochPtr
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotFastFlagsPtr [

	^ offAotFastFlagsPtr
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotFloat32ArrayClassIdx [

	^ offAotFloat32ArrayClassIdx
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotFloat64ArrayClassIdx [

	^ offAotFloat64ArrayClassIdx
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotInt32ArrayClassIdx [

	^ offAotInt32ArrayClassIdx
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotOutEntry [

	^ offAotOutEntry
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotOutPc [

	^ offAotOutPc
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotSelFlagsPtr [

	^ offAotSelFlagsPtr
]

{ #category : 'accessing' }
LLVMTargetLayout >> offAotWordArrayClassIdx [

	^ offAotWordArrayClassIdx
]

{ #category : 'accessing' }
LLVMTargetLayout >> offClassTableFirstPage [

	^ offClassTableFirstPage
]

{ #category : 'accessing' }
LLVMTargetLayout >> offFalseObj [

	^ offFalseObj
]

{ #category : 'accessing' }
LLVMTargetLayout >> offMethodCache [

	^ offMethodCache
]

{ #category : 'accessing' }
LLVMTargetLayout >> offNilObj [

	^ offNilObj
]

{ #category : 'accessing' }
LLVMTargetLayout >> offOutFp [

	^ offOutFp
]

{ #category : 'accessing' }
LLVMTargetLayout >> offOutIp [

	^ offOutIp
]

{ #category : 'accessing' }
LLVMTargetLayout >> offOutMethod [

	^ offOutMethod
]

{ #category : 'accessing' }
LLVMTargetLayout >> offOutSp [

	^ offOutSp
]

{ #category : 'accessing' }
LLVMTargetLayout >> offOutTos [

	^ offOutTos
]

{ #category : 'accessing' }
LLVMTargetLayout >> offStackLimitPtr [

	^ offStackLimitPtr
]

{ #category : 'accessing' }
LLVMTargetLayout >> offTrueObj [

	^ offTrueObj
]

{ #category : 'printing' }
LLVMTargetLayout >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: 'abi=';
		print: abiVersion;
		nextPutAll: ', ptr=';
		print: ptrSize;
		nextPutAll: ', jit=';
		print: hasJit;
		nextPutAll: ', aot=';
		print: hasAot;
		nextPutAll: ', syms=';
		print: symbolNames size;
		nextPut: $)
]

{ #category : 'accessing' }
LLVMTargetLayout >> ptrSize [

	^ ptrSize
]

{ #category : 'accessing' }
LLVMTargetLayout >> symbolNames [

	^ symbolNames copy
]

{ #category : 'accessing' }
LLVMTargetLayout >> targetDataLayout [

	^ targetDataLayout
]

{ #category : 'accessing' }
LLVMTargetLayout >> targetDataLayout: aStringOrNil [

	targetDataLayout := aStringOrNil
]

{ #category : 'accessing' }
LLVMTargetLayout >> targetTriple [

	^ targetTriple
]

{ #category : 'accessing' }
LLVMTargetLayout >> targetTriple: aStringOrNil [

	targetTriple := aStringOrNil
]

{ #category : 'validation' }
LLVMTargetLayout >> validateAbiVersion [

	abiVersion = self class expectedAbiVersion ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage:
				'LLVMOrcPlugin ABI version mismatch: expected '
				, self class expectedAbiVersion asString , ', got '
				, abiVersion asString ].
	^ self
]

{ #category : 'validation' }
LLVMTargetLayout >> validateLiveLayout [

	self validateAbiVersion.
	(layoutHash isInteger and: [ layoutHash ~= 0 ]) ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage: 'Invalid VM layout hash (expected non-zero layoutHash)' ].
	^ self
]

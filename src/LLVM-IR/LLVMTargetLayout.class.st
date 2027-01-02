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
		'targetDataLayout',
		'address32',
		'callingConventionName',
		'isWasm',
		'preserveMostColdHelpers'
	],
	#category : 'LLVM-IR',
	#package : 'LLVM-IR'
}

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeAArch64DarwinNoJIT [
	"Spur64 LLVMIRHotState offsets for AArch64 macOS without LLVM_IR_JIT."

	^ self defaultNativeX86_64NoJIT
		  targetTriple: 'arm64-apple-macos11.0';
		  targetDataLayout:
			  'e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32';
		  callingConventionName: 'preserve_nonecc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeAArch64DarwinWithJIT [
	"Spur64 LLVMIRHotState offsets for AArch64 macOS with LLVM_IR_JIT + LLVM_IR_AOT."

	^ self defaultNativeX86_64WithJIT
		  targetTriple: 'arm64-apple-macos11.0';
		  targetDataLayout:
			  'e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32';
		  callingConventionName: 'preserve_nonecc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeAArch64LinuxNoJIT [
	"Spur64 LLVMIRHotState offsets for AArch64 Linux without LLVM_IR_JIT."

	^ self defaultNativeX86_64NoJIT
		  targetTriple: 'aarch64-unknown-linux-gnu';
		  targetDataLayout:
			  'e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32';
		  callingConventionName: 'preserve_nonecc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeAArch64LinuxWithJIT [
	"Spur64 LLVMIRHotState offsets for AArch64 Linux with LLVM_IR_JIT + LLVM_IR_AOT."

	^ self defaultNativeX86_64WithJIT
		  targetTriple: 'aarch64-unknown-linux-gnu';
		  targetDataLayout:
			  'e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32';
		  callingConventionName: 'preserve_nonecc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64DarwinNoJIT [

	^ self defaultNativeX86_64NoJIT
		  targetTriple: 'x86_64-apple-macos11.0';
		  targetDataLayout:
			  'e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128';
		  callingConventionName: 'ghccc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64DarwinWithJIT [

	^ self defaultNativeX86_64WithJIT
		  targetTriple: 'x86_64-apple-macos11.0';
		  targetDataLayout:
			  'e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128';
		  callingConventionName: 'ghccc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64LinuxNoJIT [

	^ self defaultNativeX86_64NoJIT
		  targetTriple: 'x86_64-unknown-linux-gnu';
		  targetDataLayout:
			  'e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128';
		  callingConventionName: 'ghccc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64LinuxWithJIT [

	^ self defaultNativeX86_64WithJIT
		  targetTriple: 'x86_64-unknown-linux-gnu';
		  targetDataLayout:
			  'e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128';
		  callingConventionName: 'ghccc';
		  isWasm: false;
		  address32: false;
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64NoJIT [
	"Exact Spur64 LLVMIRHotState offsets matching pharo-vm/src/llvmir/src/runtime_bridge.inc without LLVM_IR_JIT."

	^ (self fromPrimitiveResult: {
			  #( 1 8 0 1 0 400 48 64
			     40 0 16 8 24 48
			     192 200 208 216 224
			     296 304 312
			     320 324 328 336 340 344
			     280 348 16rFFFFFFFF
			     7 64 ).
			  #( 'llvmir_rt_aot_events' 'llvmir_rt_aot_send_miss' 'llvmir_rt_return'
			     'llvmir_rt_generic' 'llvmir_aot_force_bail' ) })
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultNativeX86_64WithJIT [
	"Exact Spur64 LLVMIRHotState offsets matching pharo-vm/src/llvmir/src/runtime_bridge.inc with LLVM_IR_JIT + LLVM_IR_AOT."

	^ (self fromPrimitiveResult: {
			  #( 1 8 1 1 0 520 48 64
			     40 0 16 8 24 48
			     192 200 208 216 224
			     416 424 432
			     440 444 448 456 460 464
			     280 468 16rFFFFFFFF
			     7 64 ).
			  #( 'llvmir_rt_aot_events' 'llvmir_rt_aot_send_miss' 'llvmir_rt_return'
			     'llvmir_rt_generic' 'llvmir_aot_force_bail' ) })
		  preserveMostColdHelpers: true;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultOffline [

	^ self defaultNativeX86_64WithJIT
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> defaultWasm64EmscriptenAddress32: aBoolean [
	"Spur64 LLVMIRHotState offsets for WebAssembly64 Emscripten (Pass 3 AOT without Pass 2 JIT)."

	^ self defaultNativeX86_64NoJIT
		  targetTriple: 'wasm64-unknown-emscripten';
		  targetDataLayout:
			  'e-m:e-p:64:64-p10:8:8-p20:8:8-i64:64-i128:128-f128:64-n32:64-S128-ni:1:10:20';
		  callingConventionName: 'ccc';
		  isWasm: true;
		  address32: aBoolean == true;
		  preserveMostColdHelpers: false;
		  yourself
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> forArch: archSymbol os: osSymbol withJIT: jitBoolean [

	^ self
		  forArch: archSymbol
		  os: osSymbol
		  withJIT: jitBoolean
		  address32: false
]

{ #category : 'instance creation' }
LLVMTargetLayout class >> forArch: archSymbol os: osSymbol withJIT: jitBoolean address32: a32Boolean [
	"Construct a Spur64 target layout preset for (#x86_64|#aarch64|#wasm64) x (#linux|#darwin|#emscripten)."

	| arch os useJit |
	arch := archSymbol asString asLowercase asSymbol.
	arch == #arm64 ifTrue: [ arch := #aarch64 ].
	os := osSymbol asString asLowercase asSymbol.
	useJit := jitBoolean == true.

	(arch == #x86_64 and: [ os == #linux ]) ifTrue: [
		^ useJit
			  ifTrue: [ self defaultNativeX86_64LinuxWithJIT ]
			  ifFalse: [ self defaultNativeX86_64LinuxNoJIT ] ].
	(arch == #x86_64 and: [ os == #darwin ]) ifTrue: [
		^ useJit
			  ifTrue: [ self defaultNativeX86_64DarwinWithJIT ]
			  ifFalse: [ self defaultNativeX86_64DarwinNoJIT ] ].
	(arch == #aarch64 and: [ os == #linux ]) ifTrue: [
		^ useJit
			  ifTrue: [ self defaultNativeAArch64LinuxWithJIT ]
			  ifFalse: [ self defaultNativeAArch64LinuxNoJIT ] ].
	(arch == #aarch64 and: [ os == #darwin ]) ifTrue: [
		^ useJit
			  ifTrue: [ self defaultNativeAArch64DarwinWithJIT ]
			  ifFalse: [ self defaultNativeAArch64DarwinNoJIT ] ].
	(arch == #wasm64 and: [ os == #emscripten ]) ifTrue: [
		^ self defaultWasm64EmscriptenAddress32: a32Boolean ].

	self error:
		'Unsupported target arch/os combination: ' , archSymbol printString , ' / '
		, osSymbol printString
]

{ #category : 'testing' }
LLVMTargetLayout class >> isAArch64Triple: aTripleStringOrNil [

	| lower |
	aTripleStringOrNil ifNil: [ ^ false ].
	lower := aTripleStringOrNil asString asLowercase.
	^ (lower beginsWith: 'aarch64') or: [ lower beginsWith: 'arm64' ]
]

{ #category : 'constants' }
LLVMTargetLayout class >> expectedAbiVersion [

	^ 1
]

{ #category : 'constants' }
LLVMTargetLayout class >> supportedAbiVersions [

	^ #( 1 2 )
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
LLVMTargetLayout >> address32 [

	^ address32 == true
]

{ #category : 'accessing' }
LLVMTargetLayout >> address32: aBoolean [

	address32 := aBoolean == true
]

{ #category : 'accessing' }
LLVMTargetLayout >> callingConventionName [

	callingConventionName ifNotNil: [ ^ callingConventionName ].
	self isWasm ifTrue: [ ^ 'ccc' ].
	(self class isAArch64Triple: targetTriple) ifTrue: [ ^ 'preserve_nonecc' ].
	^ 'ghccc'
]

{ #category : 'accessing' }
LLVMTargetLayout >> callingConventionName: aStringOrNil [

	callingConventionName := aStringOrNil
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

{ #category : 'validation' }
LLVMTargetLayout >> computedLayoutHash [
	"Recompute the exact 64-bit FNV-1a hash of the 136-byte little-endian LLVMIRVMLayoutInfo struct (llvmir_orc_abi.h) with layout_hash = 0."

	| fields h prime mask |
	fields := {
		          abiVersion.
		          ptrSize.
		          (hasJit ifTrue: [ 1 ] ifFalse: [ 0 ]).
		          (hasAot ifTrue: [ 1 ] ifFalse: [ 0 ]).
		          0.
		          0.
		          hotStateSize.
		          aotEntrySize.
		          aotSlotSize.
		          offStackLimitPtr.
		          offNilObj.
		          offFalseObj.
		          offTrueObj.
		          offMethodCache.
		          offClassTableFirstPage.
		          offOutIp.
		          offOutSp.
		          offOutFp.
		          offOutMethod.
		          offOutTos.
		          offAotOutEntry.
		          offAotEpochPtr.
		          offAotOutPc.
		          offAotArrayClassIdx.
		          offAotByteArrayClassIdx.
		          offAotByteStringClassIdx.
		          offAotFloat32ArrayClassIdx.
		          offAotFloat64ArrayClassIdx.
		          offAotWordArrayClassIdx.
		          offAotFastFlagsPtr.
		          offAotSelFlagsPtr.
		          offAotInt32ArrayClassIdx.
		          aotBailoutSentinel.
		          aotMaxDepth }.
	h := 16rCBF29CE484222325.
	prime := 16r100000001B3.
	mask := 16rFFFFFFFFFFFFFFFF.
	fields do: [ :word32 |
		| u32 |
		u32 := word32 bitAnd: 16rFFFFFFFF.
		0 to: 3 do: [ :byteIdx |
			| b |
			b := (u32 bitShift: byteIdx * -8) bitAnd: 16rFF.
			h := ((h bitXor: b) * prime) bitAnd: mask ] ].
	^ h
]

{ #category : 'accessing' }
LLVMTargetLayout >> hasAot [

	^ hasAot
]

{ #category : 'validation' }
LLVMTargetLayout >> hasExactLayoutHash [

	^ layoutHash = self computedLayoutHash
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
	symbolNameSet := symbolNames asSet.
	address32 := false.
	isWasm := nil.
	callingConventionName := nil.
	preserveMostColdHelpers := false
]

{ #category : 'accessing' }
LLVMTargetLayout >> isWasm [

	isWasm == true ifTrue: [ ^ true ].
	isWasm == false ifTrue: [ ^ false ].
	targetTriple ifNotNil: [ :tr |
		(tr asString asLowercase includesSubstring: 'wasm') ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'accessing' }
LLVMTargetLayout >> isWasm: aBoolean [

	isWasm := aBoolean == true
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

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offArgumentCountPtr [

	^ 80
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offAssocClassIdx [

	^ 284
]

{ #category : 'accessing' }
LLVMTargetLayout >> offClassTableFirstPage [

	^ offClassTableFirstPage
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offCleanClosureClassIdx [

	^ 288
]

{ #category : 'accessing' }
LLVMTargetLayout >> offFalseObj [

	^ offFalseObj
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offFreeStartPtr [

	^ 64
]

{ #category : 'accessing' }
LLVMTargetLayout >> offHiddenRoots [
	"The object whose first fields are the pages of the class table."

	^ 48
]

{ #category : 'accessing' }
LLVMTargetLayout >> offMethodCache [

	^ offMethodCache
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offNewSpaceMask [

	^ 104
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offNewSpaceStart [

	^ 112
]

{ #category : 'accessing' }
LLVMTargetLayout >> offNilObj [

	^ offNilObj
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offOldSpaceMask [

	^ 96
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

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPermSpaceStart [

	^ 120
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPointHeader [

	^ 232
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimAsFloat [

	^ offAotSelFlagsPtr + 12
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimAt [

	^ 160
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimAtPut [

	^ 176
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimBitXor [

	^ offAotSelFlagsPtr + 4
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimClass [

	^ 136
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimFullClosureValue [

	^ 128
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimFullClosureValueNoCS [

	^ 272
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimIdHash [

	^ 264
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimIdentical [

	^ 144
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimIntegerAt [

	^ offAotSelFlagsPtr + 28
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimIntegerAtPut [

	^ offAotSelFlagsPtr + 36
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimMakePoint [

	^ 240
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimNew [

	^ 152
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimNewWithArg [

	^ 256
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimSize [

	^ 248
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimSmallFloatSqrt [

	^ offAotSelFlagsPtr + 20
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimStringAt [

	^ 168
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offPrimStringAtPut [

	^ 184
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offScavengeThreshPtr [

	^ 72
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offSpaceMaskToUse [

	^ 88
]

{ #category : 'accessing - hotstate' }
LLVMTargetLayout >> offSpecialSelectorsOop [

	^ 56
]

{ #category : 'accessing' }
LLVMTargetLayout >> offStackLimitPtr [

	^ offStackLimitPtr
]

{ #category : 'accessing' }
LLVMTargetLayout >> offTrueObj [

	^ offTrueObj
]

{ #category : 'accessing' }
LLVMTargetLayout >> preserveMostColdHelpers [
	"Answer whether the 7 AOT-only cold runtime helpers use preserve_mostcc (fail-closed false on Wasm or when unset)."

	^ preserveMostColdHelpers == true and: [ self isWasm not ]
]

{ #category : 'accessing' }
LLVMTargetLayout >> preserveMostColdHelpers: aBoolean [

	preserveMostColdHelpers := aBoolean == true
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

	(self class supportedAbiVersions includes: abiVersion) ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage:
				'LLVMOrcPlugin ABI version mismatch: expected one of '
				, self class supportedAbiVersions printString , ', got '
				, abiVersion asString ].
	^ self
]

{ #category : 'validation' }
LLVMTargetLayout >> validateLiveLayout [

	self validateAbiVersion.
	ptrSize = 8 ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage: 'Unsupported VM pointer size: expected 8 (Spur64), got ' , ptrSize printString ].
	hasAot == true ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage: 'VM does not have Pass 3 AOT enabled (hasAot = false)' ].
	(layoutHash isInteger and: [ layoutHash ~= 0 ]) ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage: 'Invalid VM layout hash (expected non-zero layoutHash)' ].
	^ self
]

{ #category : 'validation' }
LLVMTargetLayout >> validateStrictLiveLayout [

	self validateLiveLayout.
	self hasExactLayoutHash ifFalse: [
		LLVMOrcError
			signalPrimitive: 'primitiveVMLayout'
			errorCode: nil
			pluginMessage:
				'VM layout FNV-1a hash mismatch: expected '
				, (self computedLayoutHash printStringBase: 16) , ', got '
				, (layoutHash printStringBase: 16) ].
	^ self
]

"
I encapsulate the exact Spur64 `StackInterpreter` `StackPage` frame layout, method header decoding, and object slot offsets shared with `pharo-vm/src/llvmir/tools/lower_pass3_aot.py`.

Frame layout relative to `%fp`:
- `fp + 8 + (numArgs - i) * 8` : argument `i` (`0 <= i < numArgs`)
- `fp + 8`  (`FoxCallerSavedIP`)  : caller instruction pointer
- `fp + 0`  (`FoxSavedFP`)        : caller frame pointer (`NULL` on base frame)
- `fp - 8`  (`FoxMethod`)         : current `CompiledMethod` oop
- `fp - 16` (`FoxThisContext`)    : married `Context` oop (if married)
- `fp - 24` (`FoxIFrameFlags`)    : flags word (`*(uint8_t*)(fp - 22) != 0` iff married!)
- `fp - 32` (`FoxIFReceiver`)     : receiver oop
- `fp - 40 - (i - numArgs) * 8`   : local temp `i` (`i >= numArgs`)
- `spBase = fp - 32 - max(0, numTemps - numArgs) * 8`
- expression stack slot `s` (`0 <= s < depth`): `spBase - (s + 1) * 8`
"
Class {
	#name : 'LLVMAOTFrameModel',
	#superclass : 'Object',
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'method layout' }
LLVMAOTFrameModel class >> bcStartForHeaderOop: headerOop [
	"Byte offset of bytecode 0 from the start of a Spur64 CompiledMethod oop."

	^ (headerOop bitAnd: 16r3FFF8) + 16
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> aotSelFlagsRangeHigh [
	"Exclusive upper bound for vm->aotSelFlags (uint32_t bitmask of <= 16 known-selector bits matching llvmir_aot_ksel[16] / LLVMIR_KSEL_COUNT = 11)."

	^ 65536
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxCallerIP [

	^ 8
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxIFReceiver [

	^ -32
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxIFrameFlags [

	^ -24
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxIFrameHasContextByteOffset [
	"Little-endian byte offset of IFrameHasContextBit (0x10000 -> bit 16 -> byte 2 of FoxIFrameFlags at fp - 24)."

	^ -22
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxIFrameHasContextRangeHigh [
	"Exclusive upper bound for *(uint8_t*)(fp - 22): strictly 0 (unmarried) or 1 (married via setIFrameHasContext:)."

	^ 2
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxIFrameIsBlockByteOffset [

	^ -21
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxMethod [

	^ -8
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxSavedFP [

	^ 0
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxThisContext [

	^ -16
]

{ #category : 'method layout' }
LLVMAOTFrameModel class >> headerOopForMethod: aCompiledMethod [
	"Canonical 64-bit tagged SmallInteger header oop of a Spur64 CompiledMethod: the word at offset +8 with bit 63 (the former secondary-bytecode-set flag, no longer set by Pharo 15 since 2026-11-28) always 1. Equal to LLVMIR_METHOD_KEY_HEADER in spur64_types.h."

	^ ((aCompiledMethod header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 16r8000000000000001
]

{ #category : 'object layout' }
LLVMAOTFrameModel class >> ivarByteOffset: zeroBasedIvarIndex [

	^ 8 + (zeroBasedIvarIndex * 8)
]

{ #category : 'method layout' }
LLVMAOTFrameModel class >> literalByteOffset: zeroBasedLiteralIndex [
	"Spur64 CompiledMethod: +0 base header, +8 method header oop, +16 literal 0."

	^ 16 + (zeroBasedLiteralIndex * 8)
]

{ #category : 'frame layout' }
LLVMAOTFrameModel class >> spBaseFpOffsetForNumArgs: numArgs numTemps: numTemps [

	| numNils |
	numNils := (numTemps - numArgs) max: 0.
	^ (32 + (numNils * 8)) negated
]

{ #category : 'frame layout' }
LLVMAOTFrameModel class >> spOffsetFromSpBaseForDepth: depth [

	^ (depth * 8) negated
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurCharTag [

	^ 2
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurClassContextIndex [

	^ 36
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurClassIndexMask [

	^ 16r3FFFFF
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurFwdMask [
	"Spur64 SPUR_CLASS_INDEX_MASK - SPUR_FWD_PUN (0x3FFFF7): (hdr32 & mask) == 0 iff free chunk (0) or forwarder (8)."

	^ 16r3FFFF7
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurSmiTag [

	^ 1
]

{ #category : 'frame layout' }
LLVMAOTFrameModel class >> stackSlotOffsetFromSpBase: zeroBasedSlotIndex [

	^ ((zeroBasedSlotIndex + 1) * 8) negated
]

{ #category : 'frame layout' }
LLVMAOTFrameModel class >> tempFpOffset: zeroBasedTempIndex numArgs: numArgs [
	"Exact StackInterpreter StackPage frame byte offset for temp/arg index (matches lower_pass3_aot.py>>temp_fp_offset)."

	zeroBasedTempIndex < numArgs ifTrue: [
		^ 8 + ((numArgs - zeroBasedTempIndex) * 8) ].
	^ -40 - ((zeroBasedTempIndex - numArgs) * 8)
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> f64ExactIntBias [
	"2^52 bias for unsigned exact-integer double conversion range check [-2^52, 2^52 - 1]."

	^ 4503599627370496
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> f64ExactIntLimit [
	"2^53 unsigned range limit after adding f64ExactIntBias for [-2^52, 2^52 - 1]."

	^ 9007199254740992
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxMethodHeaderMask [
	"Mask on Spur64 CompiledMethod header oop yielding (bcStart - 16) = numLiterals * 8."

	^ 16r3FFF8
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> foxPrimitiveBit [
	"Bit in Spur64 CompiledMethod header oop indicating the method has a primitive."

	^ 16r80000
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurArrayPureHeader32Mask [
	"32-bit header mask covering format bits [24..28] and classIndex bits [0..21] ((0x1F << 24) | 0x3FFFFF)."

	^ 16r1F3FFFFF
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurArrayPureHeader32Value [
	"Exact masked 32-bit header value for a pure indexable pointer Array ((2 << 24) | 51)."

	^ 33554483
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurClassArrayIndex [

	^ 51
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurClassByteArrayIndex [

	^ 50
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurClassByteStringIndex [

	^ 52
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurClassFloatIndex [

	^ 34
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurClassFullBlockClosureIndex [

	^ 38
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurFormatMask [

	^ 16r1F
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurFormatShift [

	^ 24
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurImmutableBit [

	^ 16r800000
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurMethodArgShift [

	^ 27
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurOverflowNumSlotsMask [
	"56-bit mask on the Spur64 overflow slot-count word stored at [obj - 8]."

	^ 16r00FFFFFFFFFFFFFF
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurRememberedBit [

	^ 16r20000000
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurSmallFloatBiasShift53 [
	"Spur64 SmallFloat64 exponent bias shifted left 53 bits (896 << 53 = 0x7000000000000000)."

	^ 8070450532247928832
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurSmallFloatEncRangeLimit [
	"Upper bound ((1 << 61) - 2) for fast normalized Spur64 SmallFloat64 encoding range check."

	^ 2305843009213693950
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurSmallFloatExpBias [

	^ 896
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurSmallFloatTag [

	^ 4
]

{ #category : 'constants' }
LLVMAOTFrameModel class >> spurTagMask [

	^ 7
]

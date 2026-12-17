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
	"Little-endian byte offset of IFrameHasContextBit (0x20000 -> bit 17 -> byte 2 of FoxIFrameFlags at fp - 24)."

	^ -22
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
	"Exact 64-bit tagged SmallInteger header oop stored at offset +8 of a Spur64 CompiledMethod."

	^ ((aCompiledMethod header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 1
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

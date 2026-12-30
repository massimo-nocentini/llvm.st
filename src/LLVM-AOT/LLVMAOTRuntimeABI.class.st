"
I define the exact VM runtime ABI shared between Smalltalk-generated LLVM IR modules and `pharo-vm`'s Pass 3 AOT / `LLVMOrcPlugin` runtime:
- exact external helper declarations (`llvmir_rt_aot_events`, `llvmir_rt_aot_send_miss`, `llvmir_rt_return`, `llvmir_rt_generic`, optional `@llvmir_aot_force_bail`);
- exact `dpc` decoding (`depth = dpc & 255`, `osrTag = dpc >> 8`, `startPc = osrTag - 1`);
- exact 64-bit FNV-1a content hash over `(header_oop LE 8B, bc_len LE 4B, bc_bytes)`;
- exact StackPage spill, reload, direct tag-7 bailout, and OSR entry dispatch helpers.
"
Class {
	#name : 'LLVMAOTRuntimeABI',
	#superclass : 'Object',
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> aotColdHelperCallingConvFor: anLLVMModule [
	"Return 'preserve_mostcc' ONLY when anLLVMModule explicitly enables preserveMostColdHelpers and is not WebAssembly; fail closed to nil (standard ccc) otherwise."

	(anLLVMModule notNil and: [
		 (self isWasmModule: anLLVMModule) not and: [
			 anLLVMModule preserveMostColdHelpers == true ] ]) ifTrue: [
		^ 'preserve_mostcc' ].
	^ nil
]

{ #category : 'constants' }
LLVMAOTRuntimeABI class >> aotColdHelperNames [
	"The exact 7 AOT-only cold runtime helpers that use preserve_mostcc on native Clang x86-64/AArch64 (NEVER helpers shared with Pass 1/Pass 2 stencils)."

	^ #( 'llvmir_rt_aot_events' 'llvmir_rt_aot_prim' 'llvmir_rt_aot_send_miss'
	     'llvmir_rt_aot_tierup_jit' 'llvmir_aot_verify_ksel'
	     'llvmir_aot_try_adopt_word_ci' 'llvmir_aot_is_bitxor_sel' )
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> applyAotEntryParameterAttributesTo: anLLVMFunction layout: aTargetLayoutOrNil [
	"Attach sound Spur64 AOT parameter attributes:
	 - %vm (arg 1): noalias nonnull align 64 [dereferenceable(<hotStateSize>)] noundef
	 - %sp (arg 2): nonnull align 8 noundef (NEVER mutually noalias with %fp; both share StackPage)
	 - %fp (arg 3): nonnull align 8 noundef
	 - %method (arg 4): noundef
	 - %dpc (arg 5): noundef"

	| hotSize vmAttrs |
	hotSize := aTargetLayoutOrNil ifNotNil: [ :l | l hotStateSize ].
	vmAttrs := (hotSize isInteger and: [ hotSize > 0 ])
		           ifTrue: [
			           'noalias nonnull align 64 dereferenceable(' , hotSize asString
			           , ') noundef' ]
		           ifFalse: [ 'noalias nonnull align 64 noundef' ].
	anLLVMFunction setParameterAttributes: vmAttrs at: 1.
	anLLVMFunction setParameterAttributes: 'nonnull align 8 noundef' at: 2.
	anLLVMFunction setParameterAttributes: 'nonnull align 8 noundef' at: 3.
	anLLVMFunction arguments size >= 4 ifTrue: [
		anLLVMFunction setParameterAttributes: 'noundef' at: 4 ].
	anLLVMFunction arguments size >= 5 ifTrue: [
		anLLVMFunction setParameterAttributes: 'noundef' at: 5 ]
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> coldHelperAttributesFor: anLLVMModule [

	^ (self isWasmModule: anLLVMModule)
		  ifTrue: [ 'cold noinline' ]
		  ifFalse: [ 'cold noinline nounwind' ]
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareAotEventsOn: anLLVMModule [

	^ self
		  declareAotOnlyColdHelperNamed: 'llvmir_rt_aot_events'
		  returnType: LLVMType i32
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareAotSendMissOn: anLLVMModule [

	^ self
		  declareAotOnlyColdHelperNamed: 'llvmir_rt_aot_send_miss'
		  returnType: LLVMType i32
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i64.
				  LLVMType i32.
				  LLVMType i32.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareForceBailGlobalOn: anLLVMModule [

	^ anLLVMModule
		  declareExternalGlobal: 'llvmir_aot_force_bail'
		  type: LLVMType i32
		  align: 4
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareGenericOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_generic'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareReturnOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_return'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i64.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'lowering' }
LLVMAOTRuntimeABI class >> emitStackLimitOrWasmHeartbeatCheckOn: builder module: mod layout: targetLayout spCur: spCur limPtr: limPtr decrement: stepInt [
	"Return an `i1` indicating event/heartbeat poll is due.
	 On Wasm (`isWasm`), decrement global `@ioHeartbeatPollCountdown` by `stepInt` and OR `(< 0)` with non-volatile `stackLimitPtr` check;
	 on native, emit volatile `load volatile ptr` from `stackLimitPtr`."

	| tbaaVm lim ovf |
	tbaaVm := mod ifNotNil: [ mod tbaaVmHotStateId ].
	targetLayout isWasm ifTrue: [
		| hbGlobal hbc hbd hbdue |
		hbGlobal := mod
			            declareExternalGlobal: 'ioHeartbeatPollCountdown'
			            type: LLVMType i32
			            align: 4.
		hbc := builder load: LLVMType i32 from: hbGlobal align: 4.
		hbd := builder sub: hbc and: (LLVMValue i32: stepInt).
		builder store: hbd to: hbGlobal align: 4.
		hbdue := builder icmp: #slt lhs: hbd rhs: (LLVMValue i32: 0).
		lim := builder load: LLVMType ptr from: limPtr align: 8 tbaa: tbaaVm.
		ovf := builder icmp: #ult lhs: spCur rhs: lim.
		^ builder or: hbdue and: ovf ].
	lim := builder loadVolatile: LLVMType ptr from: limPtr align: 8 tbaa: tbaaVm.
	^ builder icmp: #ult lhs: spCur rhs: lim
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> fnv1a64ForHeaderOop: headerOop bytecodes: aByteArray [
	"Exact 64-bit FNV-1a key matching pharo-vm Pass 3 AOT and LLVMOrcPlugin."

	| h prime mask bcLen |
	h := 16rCBF29CE484222325.
	prime := 16r100000001B3.
	mask := 16rFFFFFFFFFFFFFFFF.
	0 to: 7 do: [ :i |
		| b |
		b := (headerOop bitShift: i * -8) bitAnd: 16rFF.
		h := ((h bitXor: b) * prime) bitAnd: mask ].
	bcLen := aByteArray size.
	0 to: 3 do: [ :i |
		| b |
		b := (bcLen bitShift: i * -8) bitAnd: 16rFF.
		h := ((h bitXor: b) * prime) bitAnd: mask ].
	aByteArray do: [ :b |
		h := ((h bitXor: b) * prime) bitAnd: mask ].
	^ h
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> immediateOopFor: anObject [
	"Return the exact 64-bit unsigned Spur64 immediate Oop for SmallInteger, Character, or SmallFloat64, or nil for heap objects. Uses mirror primitive objectClass: so ProtoObject proxies never receive #isKindOf: or #class."

	| cls |
	cls := thisContext objectClass: anObject.
	cls == SmallInteger ifTrue: [
		^ ((anObject bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag)
			  bitAnd: 16rFFFFFFFFFFFFFFFF ].
	cls == Character ifTrue: [
		^ ((anObject codePoint bitShift: 3) bitOr: LLVMAOTFrameModel spurCharTag)
			  bitAnd: 16rFFFFFFFFFFFFFFFF ].
	(self isSmallFloat64Class: cls) ifTrue: [
		^ self smallFloat64OopFor: anObject ].
	^ nil
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> isImmediateObject: anObject [

	| cls |
	cls := thisContext objectClass: anObject.
	^ cls == SmallInteger
		  or: [ cls == Character
		  or: [ self isSmallFloat64Class: cls ] ]
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> isSmallFloat64Class: aBehavior [

	| sfClass |
	aBehavior == nil ifTrue: [ ^ false ].
	sfClass := Smalltalk globals at: #SmallFloat64 ifAbsent: [ nil ].
	sfClass ifNotNil: [ ^ aBehavior == sfClass ].
	^ aBehavior name == #SmallFloat64
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> isSmallFloat64Object: anObject [

	anObject == nil ifTrue: [ ^ false ].
	^ self isSmallFloat64Class: (thisContext objectClass: anObject)
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> smallFloat64OopFor: aSmallFloat [
	"Encode a SmallFloat64 into its exact 64-bit unsigned Spur64 immediate Oop (+0.0 -> 4, -0.0 -> 12)."

	| hi lo ieee64 rot subv |
	hi := (aSmallFloat at: 1) bitAnd: 16rFFFFFFFF.
	lo := (aSmallFloat at: 2) bitAnd: 16rFFFFFFFF.
	ieee64 := (hi bitShift: 32) bitOr: lo.
	rot := ((ieee64 bitShift: 1) bitAnd: 16rFFFFFFFFFFFFFFFF)
		       bitOr: (ieee64 bitShift: -63).
	rot <= 1 ifTrue: [
		^ ((rot bitShift: 3) bitOr: LLVMAOTFrameModel spurSmallFloatTag)
			  bitAnd: 16rFFFFFFFFFFFFFFFF ].
	subv := (rot - LLVMAOTFrameModel spurSmallFloatBiasShift53)
		        bitAnd: 16rFFFFFFFFFFFFFFFF.
	^ ((subv bitShift: 3) bitOr: LLVMAOTFrameModel spurSmallFloatTag)
		  bitAnd: 16rFFFFFFFFFFFFFFFF
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> spurNumSlotsFor: anObject [
	"Compute the exact Spur64 64-bit slot count for any heap object matching the Spur object header numSlots."

	| cls spec |
	cls := anObject class.
	spec := cls instSpec.
	spec <= 5 ifTrue: [ ^ cls instSize + anObject basicSize ].
	spec = 9 ifTrue: [ ^ anObject basicSize ].
	(spec between: 10 and: 11) ifTrue: [ ^ (anObject basicSize + 1) // 2 ].
	(spec between: 12 and: 15) ifTrue: [ ^ (anObject basicSize + 3) // 4 ].
	(spec between: 16 and: 31) ifTrue: [ ^ (anObject basicSize + 7) // 8 ].
	^ cls instSize + anObject basicSize
]

{ #category : 'hashing' }
LLVMAOTRuntimeABI class >> literalHashForMethod: aCompiledMethod [
	"Compute the exact GC-invariant 64-bit FNV-1a literal hash matching pharo-vm C `llvmir_aot_compute_lit_hash`."

	| h prime mask feedByte feedU32 feedU64 rawBasicAt numLits |
	(aCompiledMethod notNil and: [ aCompiledMethod isCompiledMethod ]) ifFalse: [ ^ 0 ].
	h := 16rCBF29CE484222325.
	prime := 16r100000001B3.
	mask := 16rFFFFFFFFFFFFFFFF.
	feedByte := [ :b |
		h := ((h bitXor: (b bitAnd: 16rFF)) * prime) bitAnd: mask ].
	feedU32 := [ :v |
		| u32 |
		u32 := v bitAnd: 16rFFFFFFFF.
		0 to: 3 do: [ :shiftIdx |
			feedByte value: (u32 bitShift: shiftIdx * -8) ] ].
	feedU64 := [ :v |
		| u64 |
		u64 := v bitAnd: mask.
		0 to: 7 do: [ :shiftIdx |
			feedByte value: (u64 bitShift: shiftIdx * -8) ] ].
	rawBasicAt := Object >> #basicAt:.

	numLits := aCompiledMethod numLiterals.
	feedU32 value: numLits.

	1 to: numLits do: [ :i |
		| lit handled immOop spec |
		lit := aCompiledMethod literalAt: i.
		handled := false.
		immOop := self immediateOopFor: lit.
		immOop ifNotNil: [
			feedByte value: 16r01.
			feedU64 value: immOop.
			handled := true ].
		handled ifFalse: [
			spec := lit class instSpec.
			(spec between: 16 and: 23) ifTrue: [
				| byteLen limit useRawAt |
				byteLen := lit basicSize.
				feedByte value: 16r02.
				feedU32 value: byteLen.
				limit := byteLen < 65536
					         ifTrue: [ byteLen ]
					         ifFalse: [ 65536 ].
				useRawAt := (lit class lookupSelector: #basicAt:) ~~ rawBasicAt.
				1 to: limit do: [ :k |
					feedByte value: (useRawAt
							 ifTrue: [ rawBasicAt valueWithReceiver: lit arguments: { k } ]
							 ifFalse: [ lit basicAt: k ]) ].
				handled := true ] ].
		handled ifFalse: [
			(spec between: 10 and: 11) ifTrue: [
				| wordLen limit useRawAt |
				wordLen := lit basicSize.
				feedByte value: 16r06.
				feedU32 value: wordLen.
				limit := wordLen < 16384
					         ifTrue: [ wordLen ]
					         ifFalse: [ 16384 ].
				useRawAt := (lit class lookupSelector: #basicAt:) ~~ rawBasicAt.
				1 to: limit do: [ :k |
					feedU32 value: (useRawAt
							 ifTrue: [ rawBasicAt valueWithReceiver: lit arguments: { k } ]
							 ifFalse: [ lit basicAt: k ]) ].
				handled := true ] ].
		(handled not and: [ i = numLits ]) ifTrue: [
			(spec <= 5 and: [ (self spurNumSlotsFor: lit) >= 2 ]) ifTrue: [
				| val |
				val := lit class instSize >= 2
					       ifTrue: [ lit instVarAt: 2 ]
					       ifFalse: [ lit basicAt: 2 - lit class instSize ].
				(val notNil and: [ (self isImmediateObject: val) not ]) ifTrue: [
					feedByte value: 16r04.
					feedU32 value: (val basicIdentityHash bitAnd: LLVMAOTFrameModel spurClassIndexMask).
					handled := true ] ] ].
		(handled not and: [ i = (numLits - 1) ]) ifTrue: [
			(spec <= 5 and: [ (self spurNumSlotsFor: lit) >= 2 ]) ifTrue: [
				| sel |
				sel := lit class instSize >= 2
					       ifTrue: [ lit instVarAt: 2 ]
					       ifFalse: [ lit basicAt: 2 - lit class instSize ].
				(sel notNil and: [ (self isImmediateObject: sel) not ]) ifTrue: [
					| selSpec |
					selSpec := sel class instSpec.
					(selSpec between: 16 and: 23)
						ifTrue: [
							| selLen limit useRawAt |
							selLen := sel basicSize.
							feedByte value: 16r03.
							feedU32 value: selLen.
							limit := selLen < 65536
								         ifTrue: [ selLen ]
								         ifFalse: [ 65536 ].
							useRawAt := (sel class lookupSelector: #basicAt:) ~~ rawBasicAt.
							1 to: limit do: [ :k |
								feedByte value: (useRawAt
										 ifTrue: [ rawBasicAt valueWithReceiver: sel arguments: { k } ]
										 ifFalse: [ sel basicAt: k ]) ].
							handled := true ]
						ifFalse: [
							(selSpec between: 10 and: 11) ifTrue: [
								| selWordLen limit useRawAt |
								selWordLen := sel basicSize.
								feedByte value: 16r07.
								feedU32 value: selWordLen.
								limit := selWordLen < 16384
									         ifTrue: [ selWordLen ]
									         ifFalse: [ 16384 ].
								useRawAt := (sel class lookupSelector: #basicAt:) ~~ rawBasicAt.
								1 to: limit do: [ :k |
									feedU32 value: (useRawAt
											 ifTrue: [ rawBasicAt valueWithReceiver: sel arguments: { k } ]
											 ifFalse: [ sel basicAt: k ]) ].
								handled := true ] ] ] ] ].
		handled ifFalse: [
			feedByte value: 16r05.
			feedU32 value: (lit class basicIdentityHash bitAnd: LLVMAOTFrameModel spurClassIndexMask).
			feedU32 value: (self spurNumSlotsFor: lit) ] ].

	^ h = 0
		  ifTrue: [ 1 ]
		  ifFalse: [ h ]
]

{ #category : 'formatting' }
LLVMAOTRuntimeABI class >> hex64: anUnsigned64BitInteger [

	^ '0x' , ((anUnsigned64BitInteger bitAnd: 16rFFFFFFFFFFFFFFFF)
		   printStringBase: 16
		   length: 16
		   padded: true) asLowercase
]

{ #category : 'formatting' }
LLVMAOTRuntimeABI class >> sanitizeFunctionNameFor: aMethodOrSpec hashHex: aHashHexString [

	| rawClass rawName sanitized shortHash |
	rawClass := (aMethodOrSpec isKindOf: LLVMAOTMethodSpec)
		            ifTrue: [
			            aMethodOrSpec className isEmpty
				            ifTrue: [ 'anon' ]
				            ifFalse: [
					            aMethodOrSpec className , (aMethodOrSpec isClassSide
						             ifTrue: [ ' class' ]
						             ifFalse: [ '' ]) ] ]
		            ifFalse: [
			            aMethodOrSpec methodClass
				            ifNil: [ 'anon' ]
				            ifNotNil: [ :cls | cls name asString ] ].
	rawName := rawClass , '_' , aMethodOrSpec selector asString.
	sanitized := String streamContents: [ :s |
		             rawName do: [ :ch |
			             (ch isAlphaNumeric and: [ ch codePoint < 128 ])
				             ifTrue: [ s nextPut: ch ]
				             ifFalse: [ s nextPut: $_ ] ] ].
	sanitized size > 40 ifTrue: [ sanitized := sanitized copyFrom: 1 to: 40 ].
	shortHash := aHashHexString copyFrom: 3 to: (10 min: aHashHexString size).
	^ 'orc_' , sanitized , '_' , shortHash
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitLoadAotEpochPtrOn: builder vm: vmArg layout: layout [
	"Load the VM-lifetime-immutable pointer `vm->aotEpochPtr` (`&g_aot_epoch`, runtime_bridge.inc:2932) with `!invariant.load`.
	 Callers MUST dereference the returned `ptr` with a normal (non-invariant) `load i64` because `*aotEpochPtr` increments on invalidation."

	| tbaaVm epPtrAddr |
	tbaaVm := builder currentModule ifNotNil: [ :m | m tbaaVmHotStateId ].
	epPtrAddr := builder gepI8: vmArg offset: layout offAotEpochPtr.
	^ builder
		  loadInvariant: LLVMType ptr
		  from: epPtrAddr
		  align: 8
		  tbaa: tbaaVm
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitLoadAotSelFlagsOn: builder vm: vmArg layout: layout [
	"Load mutable `vm->aotSelFlags` (uint32_t bitmask of <= 16 known-selector bits) with sound `!range !{i32 0, i32 65536}` and NO `!invariant.load`."

	| mod tbaaVm rangeId sfPtr |
	mod := builder currentModule.
	tbaaVm := mod ifNotNil: [ mod tbaaVmHotStateId ].
	rangeId := mod ifNotNil: [
		           mod
			           ensureRangeIdLow: 0
			           high: LLVMAOTFrameModel aotSelFlagsRangeHigh
			           bitWidth: 32 ].
	sfPtr := builder gepI8: vmArg offset: layout offAotSelFlagsPtr.
	^ builder
		  load: LLVMType i32
		  from: sfPtr
		  align: 4
		  tbaa: tbaaVm
		  range: rangeId
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitReloadOn: builder fp: fpVal spBase: spBasePtr methodSlot: methodSlot rcvrSlot: rcvrSlot tempSlots: tempSlots stackSlots: stackSlots numArgs: numArgs stackDepth: reloadDepth [
	"Reload all live Oops from the StackPage after a safepoint (send/events/GC/become), laundering Spur64 header invariant groups on native targets."

	| tbaaSf mPtr newM rPtr newR |
	tbaaSf := builder currentModule ifNotNil: [ :m | m tbaaStackFrameId ].
	mPtr := builder gepI8: fpVal offset: LLVMAOTFrameModel foxMethod.
	newM := builder launderInvariantGroupOop:
		        (builder load: LLVMType i64 from: mPtr align: 8 tbaa: tbaaSf).
	builder store: newM to: methodSlot align: 8.

	rPtr := builder gepI8: fpVal offset: LLVMAOTFrameModel foxIFReceiver.
	newR := builder launderInvariantGroupOop:
		        (builder load: LLVMType i64 from: rPtr align: 8 tbaa: tbaaSf).
	builder store: newR to: rcvrSlot align: 8.

	0 to: tempSlots size - 1 do: [ :ti |
		| tOff tPtr tVal |
		tOff := LLVMAOTFrameModel tempFpOffset: ti numArgs: numArgs.
		tPtr := builder gepI8: fpVal offset: tOff.
		tVal := builder launderInvariantGroupOop:
			        (builder load: LLVMType i64 from: tPtr align: 8 tbaa: tbaaSf).
		builder store: tVal to: (tempSlots at: ti + 1) align: 8 ].

	0 to: reloadDepth - 1 do: [ :s |
		| sOff sPtr sVal |
		sOff := LLVMAOTFrameModel stackSlotOffsetFromSpBase: s.
		sPtr := builder gepI8: spBasePtr offset: sOff.
		sVal := builder launderInvariantGroupOop:
			        (builder load: LLVMType i64 from: sPtr align: 8 tbaa: tbaaSf).
		builder store: sVal to: (stackSlots at: s + 1) align: 8 ]
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitSpillStackOn: builder spBase: spBasePtr stackSlots: stackSlots depth: curDepth [
	"Spill expression stack slots 0..curDepth-1 to StackPage and return current %sp ptr."

	| tbaaSf |
	tbaaSf := builder currentModule ifNotNil: [ :m | m tbaaStackFrameId ].
	0 to: curDepth - 1 do: [ :s |
		| val off dstPtr |
		val := builder load: LLVMType i64 from: (stackSlots at: s + 1) align: 8.
		off := LLVMAOTFrameModel stackSlotOffsetFromSpBase: s.
		dstPtr := builder gepI8: spBasePtr offset: off.
		builder store: val to: dstPtr align: 8 tbaa: tbaaSf ].
	curDepth = 0 ifTrue: [ ^ spBasePtr ].
	^ builder
		  gepI8: spBasePtr
		  offset: (LLVMAOTFrameModel spOffsetFromSpBaseForDepth: curDepth)
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitSpillTempsOn: builder fp: fpVal tempSlots: tempSlots numArgs: numArgs [
	"Spill all temp/arg allocas back to their exact StackPage frame offsets."

	| tbaaSf |
	tbaaSf := builder currentModule ifNotNil: [ :m | m tbaaStackFrameId ].
	0 to: tempSlots size - 1 do: [ :ti |
		| val off dstPtr |
		val := builder load: LLVMType i64 from: (tempSlots at: ti + 1) align: 8.
		off := LLVMAOTFrameModel tempFpOffset: ti numArgs: numArgs.
		dstPtr := builder gepI8: fpVal offset: off.
		builder store: val to: dstPtr align: 8 tbaa: tbaaSf ]
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitDirectBailoutOn: builder vm: vmArg fp: fpArg spBase: spBasePtr methodSlot: methodSlot tempSlots: tempSlots stackSlots: stackSlots numArgs: numArgs bcStart: bcStart pc: curPc depth: curDepth layout: layout [
	"Spill frame state to StackPage, populate st->out_{ip,sp,fp,method,tos}, and return AOT_BAILOUT_SENTINEL (7)."

	| tbaaVm spCur curMethod methodPtr bailIp outIpPtr outSpPtr outFpPtr outMethodPtr outTosPtr |
	tbaaVm := builder currentModule ifNotNil: [ :m | m tbaaVmHotStateId ].
	self
		emitSpillTempsOn: builder
		fp: fpArg
		tempSlots: tempSlots
		numArgs: numArgs.
	spCur := self
		         emitSpillStackOn: builder
		         spBase: spBasePtr
		         stackSlots: stackSlots
		         depth: curDepth.
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	methodPtr := builder intToPtr: curMethod type: LLVMType ptr.
	bailIp := builder gepI8: methodPtr offset: bcStart + curPc.

	outIpPtr := builder gepI8: vmArg offset: layout offOutIp.
	builder store: bailIp to: outIpPtr align: 8 tbaa: tbaaVm.
	outSpPtr := builder gepI8: vmArg offset: layout offOutSp.
	builder store: spCur to: outSpPtr align: 8 tbaa: tbaaVm.
	outFpPtr := builder gepI8: vmArg offset: layout offOutFp.
	builder store: fpArg to: outFpPtr align: 8 tbaa: tbaaVm.
	outMethodPtr := builder gepI8: vmArg offset: layout offOutMethod.
	builder store: curMethod to: outMethodPtr align: 8 tbaa: tbaaVm.
	outTosPtr := builder gepI8: vmArg offset: layout offOutTos.
	builder store: (LLVMValue i64: 0) to: outTosPtr align: 8 tbaa: tbaaVm.
	builder ret: (LLVMValue i64: layout aotBailoutSentinel)
]

{ #category : 'private' }
LLVMAOTRuntimeABI class >> declareAotOnlyColdHelperNamed: aNameString returnType: aReturnType paramTypes: aParamTypesArray extraAttributes: extraAttrsOrNil on: anLLVMModule [

	| baseAttrs fullAttrs |
	baseAttrs := self coldHelperAttributesFor: anLLVMModule.
	fullAttrs := (extraAttrsOrNil notNil and: [ extraAttrsOrNil isNotEmpty ])
		             ifTrue: [ baseAttrs , ' ' , extraAttrsOrNil ]
		             ifFalse: [ baseAttrs ].
	^ anLLVMModule
		  declareFunction: aNameString
		  callingConv: (self aotColdHelperCallingConvFor: anLLVMModule)
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  attributes: fullAttrs
]

{ #category : 'private' }
LLVMAOTRuntimeABI class >> declareAotOnlyColdHelperNamed: aNameString returnType: aReturnType paramTypes: aParamTypesArray on: anLLVMModule [

	^ self
		  declareAotOnlyColdHelperNamed: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  extraAttributes: nil
		  on: anLLVMModule
]

{ #category : 'private' }
LLVMAOTRuntimeABI class >> declareColdHelperNamed: aNameString returnType: aReturnType paramTypes: aParamTypesArray extraAttributes: extraAttrsOrNil on: anLLVMModule [

	| baseAttrs fullAttrs |
	baseAttrs := self coldHelperAttributesFor: anLLVMModule.
	fullAttrs := (extraAttrsOrNil notNil and: [ extraAttrsOrNil isNotEmpty ])
		             ifTrue: [ baseAttrs , ' ' , extraAttrsOrNil ]
		             ifFalse: [ baseAttrs ].
	^ anLLVMModule
		  declareFunction: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  attributes: fullAttrs
]

{ #category : 'private' }
LLVMAOTRuntimeABI class >> declareColdHelperNamed: aNameString returnType: aReturnType paramTypes: aParamTypesArray on: anLLVMModule [

	^ self
		  declareColdHelperNamed: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  extraAttributes: nil
		  on: anLLVMModule
]

{ #category : 'private' }
LLVMAOTRuntimeABI class >> resolveE0CC: ccSymbolOrNil on: anLLVMModule [

	| normalized |
	ccSymbolOrNil ifNil: [
		^ (self isAArch64Triple: anLLVMModule targetTriple)
			  ifTrue: [ 'preserve_nonecc' ]
			  ifFalse: [ 'ghccc' ] ].
	normalized := ccSymbolOrNil asString asLowercase.
	(#( 'preserve_none' 'preserve_nonecc' 'preservenone' ) includes: normalized) ifTrue: [
		^ 'preserve_nonecc' ].
	(#( 'ghccc' 'ghc' ) includes: normalized) ifTrue: [ ^ 'ghccc' ].
	self error: 'Unsupported e0CC calling convention: ' , ccSymbolOrNil printString
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareAotPrimOn: anLLVMModule [

	^ self
		  declareAotOnlyColdHelperNamed: 'llvmir_rt_aot_prim'
		  returnType: LLVMType i32
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType ptr.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareAotTierupJitOn: anLLVMModule [

	^ self
		  declareAotOnlyColdHelperNamed: 'llvmir_rt_aot_tierup_jit'
		  returnType: LLVMType i32
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType ptr.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareArithMixedOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_arith_mixed'
		  returnType: LLVMType i32
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareChunksGlobalOn: anLLVMModule [
	"Declare @llvmir_aot_chunks = external global [256 x ptr], align 8. Callers MUST only emit this when layout hasJit."

	^ anLLVMModule
		  declareExternalGlobal: 'llvmir_aot_chunks'
		  type: (LLVMType array: 256 of: LLVMType ptr)
		  align: 8
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareContextIvarOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_context_ivar'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareExecE0On: anLLVMModule hasJit: hasJitBool e0CC: ccSymbolOrNil [
	"Declare @llvmir_aot_exec_e0 ONLY when hasJitBool is true. ccSymbolOrNil may be #ghccc, #preserve_none, #preserve_nonecc, or nil (auto-detected from module targetTriple)."

	| ccIR retTypeWithCC |
	hasJitBool == true ifFalse: [ ^ nil ].
	ccIR := self resolveE0CC: ccSymbolOrNil on: anLLVMModule.
	retTypeWithCC := LLVMType new
		                 initializePrimitive: #integer
		                 bitWidth: 64
		                 irString: ccIR , ' i64';
		                 yourself.
	^ anLLVMModule
		  declareFunction: 'llvmir_aot_exec_e0'
		  returnType: retTypeWithCC
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i64 }
		  attributes: ((self isWasmModule: anLLVMModule)
				   ifTrue: [ '' ]
				   ifFalse: [ 'nounwind' ])
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareExecMethodOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_exec_method'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType ptr.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareFloatBoxOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_float_box'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType double }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareIsBitXorSelOn: anLLVMModule [
	"Audited against pharo-vm/src/llvmir/src/runtime_bridge.inc:
	 - NOT memory(read): updates static cache globals (g_aot_bitxor_sel, g_aot_bitxor_fgc) and via llvmir_aot_ensure_fast_flags() may refresh fast flags & clear @llvmir_aot_ksel;
	 - SOUND memory(readwrite, argmem: none): ignores `st` (`(void)st;`) and never reads or writes `%vm` directly or indirectly."

	^ self
		  declareAotOnlyColdHelperNamed: 'llvmir_aot_is_bitxor_sel'
		  returnType: LLVMType i32
		  paramTypes: {
				  'ptr captures(none)'.
				  LLVMType i64 }
		  extraAttributes: 'memory(readwrite, argmem: none)'
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareKselGlobalOn: anLLVMModule [

	^ anLLVMModule
		  declareExternalGlobal: 'llvmir_aot_ksel'
		  type: (LLVMType array: 16 of: LLVMType i64)
		  align: 8
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareMarryForClosureOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_marry_for_closure'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareMarryThisContextOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_marry_this_context'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareOverflowOn: anLLVMModule [

	^ self
		  declareColdHelperNamed: 'llvmir_rt_overflow'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareTryAdoptWordCiOn: anLLVMModule [

	^ self
		  declareAotOnlyColdHelperNamed: 'llvmir_aot_try_adopt_word_ci'
		  returnType: LLVMType i32
		  paramTypes: {
				  'ptr captures(none)'.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareVerifyKselOn: anLLVMModule [

	^ self
		  declareAotOnlyColdHelperNamed: 'llvmir_aot_verify_ksel'
		  returnType: LLVMType i32
		  paramTypes: {
				  'ptr captures(none)'.
				  LLVMType i64.
				  LLVMType i32 }
		  on: anLLVMModule
]

{ #category : 'constants' }
LLVMAOTRuntimeABI class >> e0CallingConventionForLayout: aTargetLayout [

	^ (self isAArch64Triple: (aTargetLayout ifNotNil: [ aTargetLayout targetTriple ]))
		  ifTrue: [ #preserve_none ]
		  ifFalse: [ #ghccc ]
]

{ #category : 'constants' }
LLVMAOTRuntimeABI class >> isAArch64Triple: aTripleStringOrNil [

	| lower |
	aTripleStringOrNil ifNil: [ ^ false ].
	lower := aTripleStringOrNil asString asLowercase.
	^ (lower beginsWith: 'aarch64') or: [ lower beginsWith: 'arm64' ]
]

{ #category : 'testing' }
LLVMAOTRuntimeABI class >> isWasmModule: anLLVMModule [

	| tr |
	anLLVMModule ifNil: [ ^ false ].
	tr := anLLVMModule targetTriple.
	^ tr notNil and: [ tr asString asLowercase includesSubstring: 'wasm' ]
]

{ #category : 'constants' }
LLVMAOTRuntimeABI class >> knownSendKindForSelector: aSymbol [
	"Return `kindId -> expectedNArgs` for a whitelisted M7 selector symbol, or nil if unknown."

	self knownSendKinds do: [ :assoc |
		assoc key == aSymbol ifTrue: [ ^ assoc value ] ].
	^ nil
]

{ #category : 'constants' }
LLVMAOTRuntimeABI class >> knownSendKinds [
	"Ordered 11-entry array of `#selector -> (kindId -> expectedNArgs)` matching KNOWN_SEND_KINDS (ids 0..10) in pharo-vm/src/llvmir/src/runtime_bridge.inc and lower_pass3_aot.py."

	^ {
		  (#byteAt: -> (0 -> 1)).
		  (#basicAt: -> (1 -> 1)).
		  (#basicAt:put: -> (2 -> 2)).
		  (#byteAt:put: -> (3 -> 2)).
		  (#bitXor: -> (4 -> 1)).
		  (#min: -> (5 -> 1)).
		  (#max: -> (6 -> 1)).
		  (#between:and: -> (7 -> 2)).
		  (#sqrt -> (8 -> 0)).
		  (#squared -> (9 -> 0)).
		  (#asFloat -> (10 -> 0)) }
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitDecodeSmallFloat64On: builder value: oopVal [
	"Decode a tagged Spur64 SmallFloat64 i64 Oop into an IEEE-754 double LLVMValue (matches lower_pass3_aot.py>>emit_sfloat_decode_ir)."

	| rot0 gt1 addv rot1 shl63 shr1 bits |
	rot0 := builder lshr: oopVal by: (LLVMValue i64: 3).
	gt1 := builder icmp: #ugt lhs: rot0 rhs: (LLVMValue i64: 1).
	addv := builder add: rot0 and: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatBiasShift53).
	rot1 := builder select: gt1 then: addv else: rot0.
	shl63 := builder shl: rot1 by: (LLVMValue i64: 63).
	shr1 := builder lshr: rot1 by: (LLVMValue i64: 1).
	bits := builder or: shl63 and: shr1.
	^ builder bitcast: bits to: LLVMType double
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitEncodeSmallFloat64On: builder function: fn value: dblVal zeroOkBranchHint: branchOrNil failBlock: failBlock [
	"Encode an IEEE-754 double into a tagged Spur64 SmallFloat64 i64 Oop (+0.0 -> 4, -0.0 -> 12), branching to failBlock on overflow/subnormal/Inf/NaN."

	| bits shl1 shr63 rot subv subm2 inRng fastBlk chkZBlk zeroBlk okBlk fsh foop isZ bwId zsh zoop |
	bits := builder bitcast: dblVal to: LLVMType i64.
	shl1 := builder shl: bits by: (LLVMValue i64: 1).
	shr63 := builder lshr: bits by: (LLVMValue i64: 63).
	rot := builder or: shl1 and: shr63.
	subv := builder sub: rot and: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatBiasShift53).
	subm2 := builder sub: subv and: (LLVMValue i64: 2).
	inRng := builder
		         icmp: #ult
		         lhs: subm2
		         rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatEncRangeLimit).

	fastBlk := fn appendBlock: 'sf_fast'.
	chkZBlk := fn appendBlock: 'sf_chkz'.
	zeroBlk := fn appendBlock: 'sf_zero'.
	okBlk := fn appendBlock: 'sf_ok'.
	builder condBrLikely: inRng trueBlock: fastBlk falseBlock: chkZBlk.

	builder positionAtEnd: fastBlk.
	fsh := builder shl: subv by: (LLVMValue i64: 3).
	foop := builder or: fsh and: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag).
	builder br: okBlk.

	builder positionAtEnd: chkZBlk.
	isZ := builder icmp: #ule lhs: rot rhs: (LLVMValue i64: 1).
	bwId := branchOrNil isInteger
		        ifTrue: [ branchOrNil ]
		        ifFalse: [
			        ((branchOrNil == true or: [ branchOrNil == false ]) and: [ fn module notNil ])
				        ifTrue: [
					        branchOrNil == true
						        ifTrue: [ fn module ensureLikelyBranchWeightsId ]
						        ifFalse: [ fn module ensureUnlikelyBranchWeightsId ] ]
				        ifFalse: [ nil ] ].
	builder condBr: isZ then: zeroBlk else: failBlock branchWeights: bwId.

	builder positionAtEnd: zeroBlk.
	zsh := builder shl: rot by: (LLVMValue i64: 3).
	zoop := builder or: zsh and: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag).
	builder br: okBlk.

	builder positionAtEnd: okBlk.
	^ builder
		  phi: LLVMType i64
		  incoming: {
				  foop -> fastBlk.
				  zoop -> zeroBlk }
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitIsBoxedFloatOn: builder function: fn value: oopVal allowSmi: allowSmiBool checkSmiExact: checkSmiExactBool failBlock: failBlock [
	"Unbox SmallFloat64 (tag == 4), BoxedFloat64 (tag == 0, ci == 34, double at [ptr + 8]), or optionally SmallInteger (tag == 1, optionally checked within exact [-2^52, 2^52 - 1]) to an IEEE-754 double LLVMValue."

	| tbaaHdr tbaaPay tag isSf sfBlk notSfBlk bChkBlk boxBlk doneBlk dSf isPtr smiChkBlk boxPtr bhdr bci isBf dblPtr dBox phiIncoming |
	tbaaHdr := fn module ifNotNil: [ :m | m tbaaSpurHeaderId ].
	tbaaPay := fn module ifNotNil: [ :m | m tbaaSpurPayloadId ].
	tag := builder and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isSf := builder icmp: #eq lhs: tag rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag).
	sfBlk := fn appendBlock: 'uf_sf'.
	notSfBlk := fn appendBlock: 'uf_nsf'.
	bChkBlk := fn appendBlock: 'uf_bchk'.
	boxBlk := fn appendBlock: 'uf_box'.
	doneBlk := fn appendBlock: 'uf_dn'.
	builder condBrLikely: isSf trueBlock: sfBlk falseBlock: notSfBlk.

	builder positionAtEnd: sfBlk.
	dSf := self emitDecodeSmallFloat64On: builder value: oopVal.
	builder br: doneBlk.

	builder positionAtEnd: notSfBlk.
	isPtr := builder icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	smiChkBlk := allowSmiBool == true
		             ifTrue: [ fn appendBlock: 'uf_schk' ]
		             ifFalse: [ failBlock ].
	builder condBr: isPtr then: bChkBlk else: smiChkBlk.

	builder positionAtEnd: bChkBlk.
	boxPtr := builder intToPtr: oopVal type: LLVMType ptr.
	bhdr := builder load: LLVMType i32 from: boxPtr align: 4 tbaa: tbaaHdr.
	bci := builder and: bhdr and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	isBf := builder icmp: #eq lhs: bci rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassFloatIndex).
	builder condBrLikely: isBf trueBlock: boxBlk falseBlock: failBlock.

	builder positionAtEnd: boxBlk.
	dblPtr := builder gepI8: boxPtr offset: 8.
	dBox := builder load: LLVMType double from: dblPtr align: 8 tbaa: tbaaPay.
	builder br: doneBlk.

	phiIncoming := OrderedCollection
		               with: dSf -> sfBlk
		               with: dBox -> boxBlk.

	allowSmiBool == true ifTrue: [
		| smiBlk isSmi kv smiEndBlk dSmi |
		smiBlk := fn appendBlock: 'uf_smi'.
		builder positionAtEnd: smiChkBlk.
		isSmi := builder icmp: #eq lhs: tag rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag).
		builder condBrLikely: isSmi trueBlock: smiBlk falseBlock: failBlock.

		builder positionAtEnd: smiBlk.
		kv := builder ashr: oopVal by: (LLVMValue i64: 3).
		smiEndBlk := smiBlk.
		checkSmiExactBool == true ifTrue: [
			| scvBlk koff kok |
			scvBlk := fn appendBlock: 'uf_scv'.
			koff := builder add: kv and: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntBias).
			kok := builder icmp: #ult lhs: koff rhs: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntLimit).
			builder condBrLikely: kok trueBlock: scvBlk falseBlock: failBlock.
			builder positionAtEnd: scvBlk.
			smiEndBlk := scvBlk ].
		dSmi := builder sitofp: kv to: LLVMType double.
		builder br: doneBlk.
		phiIncoming add: dSmi -> smiEndBlk ].

	builder positionAtEnd: doneBlk.
	^ builder phi: LLVMType double incoming: phiIncoming asArray
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitIsBoxedFloatOn: builder function: fn value: oopVal allowSmi: allowSmiBool failBlock: failBlock [
	"Unbox SmallFloat64, BoxedFloat64, or (when allowSmiBool is true) exact SmallInteger [-2^52, 2^52 - 1] to double."

	^ self
		  emitIsBoxedFloatOn: builder
		  function: fn
		  value: oopVal
		  allowSmi: allowSmiBool
		  checkSmiExact: allowSmiBool == true
		  failBlock: failBlock
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitIsBoxedFloatOn: builder function: fn value: oopVal failBlock: failBlock [
	"Unbox SmallFloat64 (tag == 4) or BoxedFloat64 (tag == 0, ci == 34) to double, branching to failBlock otherwise."

	^ self
		  emitIsBoxedFloatOn: builder
		  function: fn
		  value: oopVal
		  allowSmi: false
		  checkSmiExact: false
		  failBlock: failBlock
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitNeedsWriteBarrierOn: builder function: fn layout: layout vm: vmArg receiver: rcvrVal header32: hdr32Val value: storedVal [
	"Emit Spur64 write-barrier predicate returning i1 (skips young receivers, skips immediates on non-PermSpace, unconditionally triggers on PermSpace, checks old->new & unremembered)."

	| tbaaVm tbaaHdr curBlock smask omask pstart ra rold rperm chkSlow slowBlk doneBlk nmask nstart vt vp va vnew vlo vInNew hdr32 rem notRem c1 c2 c3 c4 |
	tbaaVm := fn module ifNotNil: [ :m | m tbaaVmHotStateId ].
	tbaaHdr := fn module ifNotNil: [ :m | m tbaaSpurHeaderId ].
	curBlock := builder currentBlock.
	smask := builder
		         load: LLVMType i64
		         from: (builder gepI8: vmArg offset: layout offSpaceMaskToUse)
		         align: 8
		         tbaa: tbaaVm.
	omask := builder
		         load: LLVMType i64
		         from: (builder gepI8: vmArg offset: layout offOldSpaceMask)
		         align: 8
		         tbaa: tbaaVm.
	pstart := builder
		          load: LLVMType i64
		          from: (builder gepI8: vmArg offset: layout offPermSpaceStart)
		          align: 8
		          tbaa: tbaaVm.
	ra := builder and: rcvrVal and: smask.
	rold := builder icmp: #eq lhs: ra rhs: omask.
	rperm := builder icmp: #uge lhs: rcvrVal rhs: pstart.
	chkSlow := builder or: rold and: rperm.

	slowBlk := fn appendBlock: 'wb_slow'.
	doneBlk := fn appendBlock: 'wb_done'.
	builder condBrUnlikely: chkSlow trueBlock: slowBlk falseBlock: doneBlk.

	builder positionAtEnd: slowBlk.
	nmask := builder
		         load: LLVMType i64
		         from: (builder gepI8: vmArg offset: layout offNewSpaceMask)
		         align: 8
		         tbaa: tbaaVm.
	nstart := builder
		          load: LLVMType i64
		          from: (builder gepI8: vmArg offset: layout offNewSpaceStart)
		          align: 8
		          tbaa: tbaaVm.
	vt := builder and: storedVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	vp := builder icmp: #eq lhs: vt rhs: (LLVMValue i64: 0).
	va := builder and: storedVal and: smask.
	vnew := builder icmp: #eq lhs: va rhs: nmask.
	vlo := builder icmp: #uge lhs: storedVal rhs: nstart.
	vInNew := builder and: vnew and: vlo.
	hdr32 := hdr32Val ifNil: [
		         builder
			         load: LLVMType i32
			         from: (builder intToPtr: rcvrVal type: LLVMType ptr)
			         align: 4
			         tbaa: tbaaHdr ].
	rem := builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurRememberedBit).
	notRem := builder icmp: #eq lhs: rem rhs: (LLVMValue i32: 0).
	c1 := builder and: vp and: rold.
	c2 := builder and: c1 and: vInNew.
	c3 := builder and: c2 and: notRem.
	c4 := builder or: c3 and: rperm.
	builder br: doneBlk.

	builder positionAtEnd: doneBlk.
	^ builder
		  phi: LLVMType i1
		  incoming: {
				  (LLVMValue i1: false) -> curBlock.
				  c4 -> slowBlk }
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitSpurNumSlotsOn: builder function: fn objectPtr: objPtr header64: hdr64Val [
	"Compute exact Spur64 slot count (i64) from 64-bit object header, handling >= 255 overflow word at [objPtr - 8]."

	| tbaaHdr hdr64 curBlock nsRaw isOvf ovfBlk joinBlk ovfPtr ovfWord nsOvf |
	tbaaHdr := fn module ifNotNil: [ :m | m tbaaSpurHeaderId ].
	hdr64 := hdr64Val ifNil: [ builder load: LLVMType i64 from: objPtr align: 8 tbaa: tbaaHdr ].
	curBlock := builder currentBlock.
	nsRaw := builder lshr: hdr64 by: (LLVMValue i64: 56).
	isOvf := builder icmp: #eq lhs: nsRaw rhs: (LLVMValue i64: 255).
	ovfBlk := fn appendBlock: 'sp_ovf'.
	joinBlk := fn appendBlock: 'sp_ns'.
	builder condBrUnlikely: isOvf trueBlock: ovfBlk falseBlock: joinBlk.

	builder positionAtEnd: ovfBlk.
	ovfPtr := builder gepI8: objPtr offset: -8.
	ovfWord := builder load: LLVMType i64 from: ovfPtr align: 8 tbaa: tbaaHdr.
	nsOvf := builder
		         and: ovfWord
		         and: (LLVMValue i64: LLVMAOTFrameModel spurOverflowNumSlotsMask).
	builder br: joinBlk.

	builder positionAtEnd: joinBlk.
	^ builder
		  phi: LLVMType i64
		  incoming: {
				  nsRaw -> curBlock.
				  nsOvf -> ovfBlk }
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitSpurCollectionLengthForType: typeStr header64: hdr64 numSlots: ns on: builder [
	"Compute the exact non-negative Spur64 indexable element count from `hdr64` and `ns` (`[0, 2^56 - 1]`):
	 - 64-bit (`Array`, `Float64Array`): `ns`;
	 - 32-bit (`Float32Array`, `WordArray`, `Int32Array`): `sub nuw nsw (umax(shl nuw nsw ns, 1, odd), odd)` (canonicalized by LLVM 23 InstCombine to `@llvm.usub.sat.i64` with exact `[0, 2^57 - 1)` range while passing `LLVMOrcPlugin` pre-opt intrinsic validation);
	 - 8-bit (`ByteArray`, `ByteString`, `ByteSymbol`): `sub nuw nsw (umax(shl nuw nsw ns, 3, odd), odd)` (`[0, 2^59 - 7)`, saturating malformed `ns = 0, odd > 0` headers to `0` without unsigned wrap)."

	| ty fsh odd scaled clamped |
	ty := typeStr asString.
	(ty = 'Array' or: [ ty = 'Float64Array' ]) ifTrue: [ ^ ns ].
	fsh := builder lshr: hdr64 by: (LLVMValue i64: LLVMAOTFrameModel spurFormatShift).
	(ty = 'Float32Array' or: [ ty = 'WordArray' or: [ ty = 'Int32Array' ] ]) ifTrue: [
		odd := builder and: fsh and: (LLVMValue i64: 1).
		scaled := builder shlNuwNsw: ns by: (LLVMValue i64: 1).
		clamped := builder umax: scaled and: odd.
		^ builder subNuwNsw: clamped and: odd ].
	(ty = 'ByteArray' or: [ ty = 'ByteString' or: [ ty = 'ByteSymbol' ] ]) ifTrue: [
		odd := builder and: fsh and: (LLVMValue i64: 7).
		scaled := builder shlNuwNsw: ns by: (LLVMValue i64: 3).
		clamped := builder umax: scaled and: odd.
		^ builder subNuwNsw: clamped and: odd ].
	self error: 'Unsupported Spur64 indexable collection type: ' , ty
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitSpurPayloadElementPtr: objPtr elementType: elemLLVMType index0: idx0 on: builder [
	"Emit typed `getelementptr inbounds nuw` payload addressing for a verified non-forwarded Spur64 heap object after unsigned `icmp ult idx0, len` bounds check."

	| pay |
	pay := builder gepI8InboundsNuw: objPtr offset: 8.
	^ builder gepTypedInboundsNuw: elemLLVMType ptr: pay index: idx0
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitOneBasedSmiToZeroBasedIndex0: idxSmiVal on: builder [
	"Unbox a verified 1-based Spur64 SmallInteger Oop to a 0-based `i64` index (`[-2^60 - 1, 2^60 - 2]`, unconditionally `nsw`-safe)."

	| raw1 |
	raw1 := builder ashr: idxSmiVal by: (LLVMValue i64: 3).
	^ builder subNsw: raw1 and: (LLVMValue i64: 1)
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitTaggedSmiFromSignedRawI64: rawI64 on: builder [
	"Tag a signed 61-bit raw `i64` (`[-2^60, 2^60 - 1]`) as a Spur64 SmallInteger Oop (`shl nsw` + `or disjoint`)."

	| sh |
	sh := builder shlNsw: rawI64 by: (LLVMValue i64: 3).
	^ builder orDisjoint: sh and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag)
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitTaggedNonNegSmiFromRawI64: rawI64 on: builder [
	"Tag a verified non-negative 60-bit raw `i64` (`[0, 2^60 - 1]`) as a Spur64 SmallInteger Oop (`shl nuw nsw` + `or disjoint`)."

	| sh |
	sh := builder shlNuwNsw: rawI64 by: (LLVMValue i64: 3).
	^ builder orDisjoint: sh and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag)
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitTaggedCharFromRawI64: rawI64 on: builder [
	"Tag a verified non-negative codepoint `i64` (`[0, 2^30 - 1]`) as a Spur64 Character Oop (`shl nuw nsw` + `or disjoint`)."

	| sh |
	sh := builder shlNuwNsw: rawI64 by: (LLVMValue i64: 3).
	^ builder orDisjoint: sh and: (LLVMValue i64: LLVMAOTFrameModel spurCharTag)
]

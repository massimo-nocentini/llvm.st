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
LLVMAOTRuntimeABI class >> declareAotEventsOn: anLLVMModule [

	^ anLLVMModule
		  declareFunction: 'llvmir_rt_aot_events'
		  returnType: LLVMType i32
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i32 }
		  attributes: 'cold noinline nounwind'
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareAotSendMissOn: anLLVMModule [

	^ anLLVMModule
		  declareFunction: 'llvmir_rt_aot_send_miss'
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
		  attributes: 'cold noinline nounwind'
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

	^ anLLVMModule
		  declareFunction: 'llvmir_rt_generic'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64 }
		  attributes: 'cold noinline nounwind'
]

{ #category : 'declarations' }
LLVMAOTRuntimeABI class >> declareReturnOn: anLLVMModule [

	^ anLLVMModule
		  declareFunction: 'llvmir_rt_return'
		  returnType: LLVMType void
		  paramTypes: {
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType ptr.
				  LLVMType i64.
				  LLVMType i64.
				  LLVMType i32 }
		  attributes: 'cold noinline nounwind'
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

{ #category : 'formatting' }
LLVMAOTRuntimeABI class >> hex64: anUnsigned64BitInteger [

	^ '0x' , ((anUnsigned64BitInteger bitAnd: 16rFFFFFFFFFFFFFFFF)
		   printStringBase: 16
		   length: 16
		   padded: true) asLowercase
]

{ #category : 'formatting' }
LLVMAOTRuntimeABI class >> sanitizeFunctionNameFor: aCompiledMethod hashHex: aHashHexString [

	| rawName sanitized shortHash |
	rawName := (aCompiledMethod methodClass
		            ifNil: [ 'anon' ]
		            ifNotNil: [ :cls | cls name asString ]) , '_'
	           , aCompiledMethod selector asString.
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
LLVMAOTRuntimeABI class >> emitReloadOn: builder fp: fpVal spBase: spBasePtr methodSlot: methodSlot rcvrSlot: rcvrSlot tempSlots: tempSlots stackSlots: stackSlots numArgs: numArgs stackDepth: reloadDepth [
	"Reload all live Oops from the StackPage after a safepoint (send/events/GC/become)."

	| mPtr newM rPtr newR |
	mPtr := builder gepI8: fpVal offset: LLVMAOTFrameModel foxMethod.
	newM := builder load: LLVMType i64 from: mPtr align: 8.
	builder store: newM to: methodSlot align: 8.

	rPtr := builder gepI8: fpVal offset: LLVMAOTFrameModel foxIFReceiver.
	newR := builder load: LLVMType i64 from: rPtr align: 8.
	builder store: newR to: rcvrSlot align: 8.

	0 to: tempSlots size - 1 do: [ :ti |
		| tOff tPtr tVal |
		tOff := LLVMAOTFrameModel tempFpOffset: ti numArgs: numArgs.
		tPtr := builder gepI8: fpVal offset: tOff.
		tVal := builder load: LLVMType i64 from: tPtr align: 8.
		builder store: tVal to: (tempSlots at: ti + 1) align: 8 ].

	0 to: reloadDepth - 1 do: [ :s |
		| sOff sPtr sVal |
		sOff := LLVMAOTFrameModel stackSlotOffsetFromSpBase: s.
		sPtr := builder gepI8: spBasePtr offset: sOff.
		sVal := builder load: LLVMType i64 from: sPtr align: 8.
		builder store: sVal to: (stackSlots at: s + 1) align: 8 ]
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitSpillStackOn: builder spBase: spBasePtr stackSlots: stackSlots depth: curDepth [
	"Spill expression stack slots 0..curDepth-1 to StackPage and return current %sp ptr."

	0 to: curDepth - 1 do: [ :s |
		| val off dstPtr |
		val := builder load: LLVMType i64 from: (stackSlots at: s + 1) align: 8.
		off := LLVMAOTFrameModel stackSlotOffsetFromSpBase: s.
		dstPtr := builder gepI8: spBasePtr offset: off.
		builder store: val to: dstPtr align: 8 ].
	curDepth = 0 ifTrue: [ ^ spBasePtr ].
	^ builder
		  gepI8: spBasePtr
		  offset: (LLVMAOTFrameModel spOffsetFromSpBaseForDepth: curDepth)
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitSpillTempsOn: builder fp: fpVal tempSlots: tempSlots numArgs: numArgs [
	"Spill all temp/arg allocas back to their exact StackPage frame offsets."

	0 to: tempSlots size - 1 do: [ :ti |
		| val off dstPtr |
		val := builder load: LLVMType i64 from: (tempSlots at: ti + 1) align: 8.
		off := LLVMAOTFrameModel tempFpOffset: ti numArgs: numArgs.
		dstPtr := builder gepI8: fpVal offset: off.
		builder store: val to: dstPtr align: 8 ]
]

{ #category : 'lowering helpers' }
LLVMAOTRuntimeABI class >> emitDirectBailoutOn: builder vm: vmArg fp: fpArg spBase: spBasePtr methodSlot: methodSlot tempSlots: tempSlots stackSlots: stackSlots numArgs: numArgs bcStart: bcStart pc: curPc depth: curDepth layout: layout [
	"Spill frame state to StackPage, populate st->out_{ip,sp,fp,method,tos}, and return AOT_BAILOUT_SENTINEL (7)."

	| spCur curMethod methodPtr bailIp outIpPtr outSpPtr outFpPtr outMethodPtr outTosPtr |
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
	builder store: bailIp to: outIpPtr align: 8.
	outSpPtr := builder gepI8: vmArg offset: layout offOutSp.
	builder store: spCur to: outSpPtr align: 8.
	outFpPtr := builder gepI8: vmArg offset: layout offOutFp.
	builder store: fpArg to: outFpPtr align: 8.
	outMethodPtr := builder gepI8: vmArg offset: layout offOutMethod.
	builder store: curMethod to: outMethodPtr align: 8.
	outTosPtr := builder gepI8: vmArg offset: layout offOutTos.
	builder store: (LLVMValue i64: 0) to: outTosPtr align: 8.
	builder ret: (LLVMValue i64: layout aotBailoutSentinel)
]

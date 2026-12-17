"
I lower a pure-Smalltalk SistaV1 `CompiledMethod` within the Milestone M9a vertical slice into a standalone textual LLVM IR `LLVMModule` (`LLVMAOTCompiledArtifact`) matching `pharo-vm`'s exact Pass 3 AOT / `LLVMOrcPlugin` runtime ABI.

Supported M9a vertical slice:
- Pushes: ivars (`0..15`, `226`), literal vars (`16..31`, `227`), literal constants (`32..63`, `228`), temps (`64..75`, `229`), receiver (`76`), `true` (`77`), `false` (`78`), `nil` (`79`), `0` (`80`), `1` (`81`), `dup` (`83`), SmallInt (`232` + `extB`), Character (`233` + `extA`);
- Store/pop: pop-store temp (`208..215`, `242`), store temp (`245`), pop (`216`), `extNop` (`95`);
- Special sends: SmallInteger `+ - < > <= >= = ~= *` (`96..104`) with overflow/non-Smi clean bailout, `bitAnd:` (`110`), `bitOr:` (`111`), `==` (`118`), `class` (`119`), `~~` (`120`);
- General literal sends (`128..175`, `234`) via `llvmir_rt_aot_send_miss` safepoint callout with full spill, epoch/fp-guarded stay, and GC-safe reload;
- Jumps: short & extended (`176..199`, `237..239`) with back-edge `stackLimitPtr` volatile poll + `llvmir_rt_aot_events` safepoint & OSR entry switch;
- Returns (`88..92`) with married-frame (`*(i8*)(fp - 22) != 0`) and base-frame (`*(ptr*)fp == null`) guard calling `llvmir_rt_return`;
- Optional `forceBailSupport: true` (`@llvmir_aot_force_bail` check at every PC) and `forceBailAtPC: aPc` for per-PC differential testing;
- Clean `LLVMOrcUnsupportedMethod` rejection for primitives, closures/blocks, `thisContext`, non-local returns, and unsupported opcodes.
"
Class {
	#name : 'LLVMAOTSliceLowering',
	#superclass : 'Object',
	#instVars : [
		'method',
		'targetLayout',
		'forceBailSupport',
		'forceBailAtPC',
		'functionNameOverride',
		'decoder',
		'headerOop',
		'headerOopHex',
		'bytecodes',
		'bcStart',
		'fnv1a64',
		'fnv1a64Hex',
		'numArgs',
		'numTemps',
		'module',
		'function',
		'builder',
		'vmArg',
		'spArg',
		'fpArg',
		'methodArg',
		'dpcArg',
		'depthVal',
		'spBasePtr',
		'vmNil',
		'vmTrue',
		'vmFalse',
		'vmLimPtr',
		'methodSlot',
		'rcvrSlot',
		'tempSlots',
		'stackSlots',
		'pcEntryBlocks',
		'bailBlocksByPc',
		'forceBailGlobal'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> lowerMethod: aCompiledMethod [

	^ self new lowerMethod: aCompiledMethod
]

{ #category : 'lowering' }
LLVMAOTSliceLowering class >> lowerMethod: aCompiledMethod layout: aTargetLayout [

	^ self new
		  targetLayout: aTargetLayout;
		  lowerMethod: aCompiledMethod
]

{ #category : 'constants' }
LLVMAOTSliceLowering class >> supportedExtAOpcodes [

	^ #( 226 227 228 233 234 )
]

{ #category : 'constants' }
LLVMAOTSliceLowering class >> supportedExtBOpcodes [

	^ #( 232 234 237 238 239 )
]

{ #category : 'constants' }
LLVMAOTSliceLowering class >> supportedSliceOpcodes [

	| set |
	set := Set new.
	0 to: 81 do: [ :op | set add: op ].
	set add: 83.
	88 to: 92 do: [ :op | set add: op ].
	set add: 95.
	96 to: 104 do: [ :op | set add: op ].
	#( 110 111 118 119 120 ) do: [ :op | set add: op ].
	128 to: 199 do: [ :op | set add: op ].
	208 to: 216 do: [ :op | set add: op ].
	#( 226 227 228 229 232 233 234 237 238 239 242 245 ) do: [ :op | set add: op ].
	^ set
]

{ #category : 'private' }
LLVMAOTSliceLowering >> bailBlockForPc: curPc depth: curDepth [

	^ bailBlocksByPc at: curPc ifAbsentPut: [
		  | savedBlock bailBlock |
		  savedBlock := builder currentBlock.
		  bailBlock := function appendBlock: 'bail_pc_' , curPc asString.
		  builder positionAtEnd: bailBlock.
		  LLVMAOTRuntimeABI
			  emitDirectBailoutOn: builder
			  vm: vmArg
			  fp: fpArg
			  spBase: spBasePtr
			  methodSlot: methodSlot
			  tempSlots: tempSlots
			  stackSlots: stackSlots
			  numArgs: numArgs
			  bcStart: bcStart
			  pc: curPc
			  depth: curDepth
			  layout: targetLayout.
		  builder positionAtEnd: savedBlock.
		  bailBlock ]
]

{ #category : 'private' }
LLVMAOTSliceLowering >> computeEntryFlags [
	"Bit 0 = has OSR targets, Bit 1 = has loop/back-edge, Bit 2 = eligible root for 1st-call interception."

	| flags |
	flags := 4.
	decoder osrPCs isNotEmpty ifTrue: [ flags := flags bitOr: 1 ].
	decoder hasBackwardJump ifTrue: [ flags := flags bitOr: 2 ].
	^ flags
]

{ #category : 'private' }
LLVMAOTSliceLowering >> emitBackEdgeTo: targetPc depth: curDepth [
	"Emit volatile stackLimitPtr check and llvmir_rt_aot_events safepoint on a backward branch."

	| targetBlock spCur lim ovf evBlock stayBlock bailRetBlock evSp curMethod methodPtr evIp evRc evOk |
	LLVMAOTRuntimeABI declareAotEventsOn: module.
	targetBlock := pcEntryBlocks at: targetPc.
	spCur := curDepth = 0
		         ifTrue: [ spBasePtr ]
		         ifFalse: [
			         builder
				         gepI8: spBasePtr
				         offset: (LLVMAOTFrameModel spOffsetFromSpBaseForDepth: curDepth) ].
	lim := builder loadVolatile: LLVMType ptr from: vmLimPtr align: 8.
	ovf := builder icmp: #ult lhs: spCur rhs: lim.
	evBlock := function appendBlock: 'ev_chk'.
	stayBlock := function appendBlock: 'ev_stay'.
	bailRetBlock := function appendBlock: 'ev_bail'.
	builder condBr: ovf then: evBlock else: targetBlock.

	builder positionAtEnd: evBlock.
	LLVMAOTRuntimeABI
		emitSpillTempsOn: builder
		fp: fpArg
		tempSlots: tempSlots
		numArgs: numArgs.
	evSp := LLVMAOTRuntimeABI
		        emitSpillStackOn: builder
		        spBase: spBasePtr
		        stackSlots: stackSlots
		        depth: curDepth.
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	methodPtr := builder intToPtr: curMethod type: LLVMType ptr.
	evIp := builder gepI8: methodPtr offset: bcStart + targetPc.
	evRc := builder
		        call: 'llvmir_rt_aot_events'
		        returnType: LLVMType i32
		        args: {
				        vmArg.
				        evIp.
				        evSp.
				        fpArg.
				        curMethod.
				        (LLVMValue i32: bcStart + targetPc) }
		        name: 'evrc'.
	evOk := builder icmp: #ne lhs: evRc rhs: (LLVMValue i32: 0).
	builder condBr: evOk then: stayBlock else: bailRetBlock.

	builder positionAtEnd: stayBlock.
	LLVMAOTRuntimeABI
		emitReloadOn: builder
		fp: fpArg
		spBase: spBasePtr
		methodSlot: methodSlot
		rcvrSlot: rcvrSlot
		tempSlots: tempSlots
		stackSlots: stackSlots
		numArgs: numArgs
		stackDepth: curDepth.
	builder br: targetBlock.

	builder positionAtEnd: bailRetBlock.
	builder ret: (LLVMValue i64: targetLayout aotBailoutSentinel)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> emitEntryAndOSRProlog [

	| entryBlock normalBlock osrBlock osrMissBlock osrTag isOsr startPc rcvrPtr rcvr0 osrPCs switchCases |
	entryBlock := function appendBlock: 'entry'.
	normalBlock := function appendBlock: 'normal_entry'.
	osrBlock := function appendBlock: 'osr_entry'.

	"Create entry blocks for all reachable PCs after 'entry:' so forward/backward jumps resolve cleanly."
	decoder reachableInstructions do: [ :ins |
		pcEntryBlocks
			at: ins pc
			put: (function appendBlock: 'pc_' , ins pc asString , '_entry') ].

	builder positionAtEnd: entryBlock.
	depthVal := builder and: dpcArg and: (LLVMValue i32: 255) name: 'depth'.
	osrTag := builder lshr: dpcArg by: (LLVMValue i32: 8).

	"Entry-block allocas for SSA promotion by LLVM mem2reg."
	methodSlot := builder alloca: LLVMType i64 name: 'method.slot' align: 8.
	rcvrSlot := builder alloca: LLVMType i64 name: 'rcvr.slot' align: 8.
	tempSlots := (0 to: numTemps - 1) collect: [ :i |
		             builder alloca: LLVMType i64 name: 'tmp.' , i asString align: 8 ].
	stackSlots := (0 to: decoder maxStackDepth) collect: [ :s |
		              builder alloca: LLVMType i64 name: 'stk.' , s asString align: 8 ].

	"Frame base and immutable hot VM pointers."
	spBasePtr := builder
		             gepI8: fpArg
		             offset: (LLVMAOTFrameModel spBaseFpOffsetForNumArgs: numArgs numTemps: numTemps).
	vmNil := builder
		         load: LLVMType i64
		         from: (builder gepI8: vmArg offset: targetLayout offNilObj)
		         align: 8.
	vmTrue := builder
		          load: LLVMType i64
		          from: (builder gepI8: vmArg offset: targetLayout offTrueObj)
		          align: 8.
	vmFalse := builder
		           load: LLVMType i64
		           from: (builder gepI8: vmArg offset: targetLayout offFalseObj)
		           align: 8.
	vmLimPtr := builder
		            load: LLVMType ptr
		            from: (builder gepI8: vmArg offset: targetLayout offStackLimitPtr)
		            align: 8.

	builder store: methodArg to: methodSlot align: 8.
	rcvrPtr := builder gepI8: fpArg offset: LLVMAOTFrameModel foxIFReceiver.
	rcvr0 := builder load: LLVMType i64 from: rcvrPtr align: 8.
	builder store: rcvr0 to: rcvrSlot align: 8.

	isOsr := builder icmp: #ne lhs: osrTag rhs: (LLVMValue i32: 0).
	builder condBr: isOsr then: osrBlock else: normalBlock.

	"Normal method entry: load args from StackPage, nil-init local temps, jump to PC 0."
	builder positionAtEnd: normalBlock.
	0 to: numArgs - 1 do: [ :i |
		| aPtr aVal |
		aPtr := builder
			        gepI8: fpArg
			        offset: (LLVMAOTFrameModel tempFpOffset: i numArgs: numArgs).
		aVal := builder load: LLVMType i64 from: aPtr align: 8.
		builder store: aVal to: (tempSlots at: i + 1) align: 8 ].
	numArgs to: numTemps - 1 do: [ :i |
		builder store: vmNil to: (tempSlots at: i + 1) align: 8 ].
	builder br: (pcEntryBlocks at: 0).

	"OSR entry: startPc = osrTag - 1; load all temps & switch to matching loop-header PC."
	builder positionAtEnd: osrBlock.
	startPc := builder sub: osrTag and: (LLVMValue i32: 1).
	osrPCs := decoder osrPCs.
	osrMissBlock := function appendBlock: 'osr_miss'.
	osrPCs isEmpty
		ifTrue: [ builder br: osrMissBlock ]
		ifFalse: [
			0 to: numTemps - 1 do: [ :i |
				| tPtr tVal |
				tPtr := builder
					        gepI8: fpArg
					        offset: (LLVMAOTFrameModel tempFpOffset: i numArgs: numArgs).
				tVal := builder load: LLVMType i64 from: tPtr align: 8.
				builder store: tVal to: (tempSlots at: i + 1) align: 8 ].
			switchCases := osrPCs collect: [ :opc |
				               opc -> (function appendBlock: 'osr_pc_' , opc asString) ].
			builder switch: startPc default: osrMissBlock cases: switchCases.
			switchCases do: [ :pair |
				| opc osrTargetBlock od |
				opc := pair key.
				osrTargetBlock := pair value.
				od := decoder depthAtPc: opc.
				builder positionAtEnd: osrTargetBlock.
				0 to: od - 1 do: [ :s |
					| sPtr sVal |
					sPtr := builder
						        gepI8: spBasePtr
						        offset: (LLVMAOTFrameModel stackSlotOffsetFromSpBase: s).
					sVal := builder load: LLVMType i64 from: sPtr align: 8.
					builder store: sVal to: (stackSlots at: s + 1) align: 8 ].
				builder br: (pcEntryBlocks at: opc) ] ].

	"OSR miss: write st->out_{ip,sp,fp,method} and return bailout sentinel (7)."
	builder positionAtEnd: osrMissBlock.
	self emitOSRMissUsingStartPc: startPc
]

{ #category : 'private' }
LLVMAOTSliceLowering >> emitOSRMissUsingStartPc: startPcVal [

	| mp bo bo64 osrIp |
	mp := builder intToPtr: methodArg type: LLVMType ptr.
	bo := builder add: startPcVal and: (LLVMValue i32: bcStart).
	bo64 := builder zext: bo to: LLVMType i64.
	osrIp := builder gepI8: mp offset: bo64.
	builder
		store: osrIp
		to: (builder gepI8: vmArg offset: targetLayout offOutIp)
		align: 8.
	builder
		store: spArg
		to: (builder gepI8: vmArg offset: targetLayout offOutSp)
		align: 8.
	builder
		store: fpArg
		to: (builder gepI8: vmArg offset: targetLayout offOutFp)
		align: 8.
	builder
		store: methodArg
		to: (builder gepI8: vmArg offset: targetLayout offOutMethod)
		align: 8.
	builder
		store: (LLVMValue i64: 0)
		to: (builder gepI8: vmArg offset: targetLayout offOutTos)
		align: 8.
	builder ret: (LLVMValue i64: targetLayout aotBailoutSentinel)
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> forceBailAtPC [

	^ forceBailAtPC
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> forceBailAtPC: anIntegerOrNil [

	forceBailAtPC := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> forceBailSupport [

	^ forceBailSupport == true
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> forceBailSupport: aBoolean [

	forceBailSupport := aBoolean
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> functionNameOverride [

	^ functionNameOverride
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> functionNameOverride: aStringOrNil [

	functionNameOverride := aStringOrNil
]

{ #category : 'initialization' }
LLVMAOTSliceLowering >> initialize [

	super initialize.
	targetLayout := LLVMTargetLayout defaultOffline.
	forceBailSupport := false.
	forceBailAtPC := nil
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerConditionalJump: ins inDepth: inDepth wantTrue: wantTrue [

	| cond matchVal otherVal isMatch isOther checkOtherBlock takenBlock fallBlock bailBlock targetPc |
	cond := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
	matchVal := wantTrue
		            ifTrue: [ vmTrue ]
		            ifFalse: [ vmFalse ].
	otherVal := wantTrue
		            ifTrue: [ vmFalse ]
		            ifFalse: [ vmTrue ].
	targetPc := ins jumpTarget.
	fallBlock := pcEntryBlocks at: ins nextPc.
	bailBlock := self bailBlockForPc: ins pc depth: inDepth.
	checkOtherBlock := function appendBlock: 'cj_chk'.

	isMatch := builder icmp: #eq lhs: cond rhs: matchVal.
	ins isBackwardJump
		ifTrue: [
			takenBlock := function appendBlock: 'cj_back'.
			builder condBr: isMatch then: takenBlock else: checkOtherBlock.
			builder positionAtEnd: takenBlock.
			self emitBackEdgeTo: targetPc depth: inDepth - 1 ]
		ifFalse: [
			builder
				condBr: isMatch
				then: (pcEntryBlocks at: targetPc)
				else: checkOtherBlock ].

	builder positionAtEnd: checkOtherBlock.
	isOther := builder icmp: #eq lhs: cond rhs: otherVal.
	builder condBr: isOther then: fallBlock else: bailBlock
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerIdentical: ins inDepth: inDepth isEqual: isEqual [
	"Lower == (118) or ~~ (120): check neither operand is forwarded, else bail."

	| argVal rcvrVal bailBlock rTag rIsPtr chkRFwd rDone aTag aIsPtr chkAFwd aDone rPtr rHdr rCi rNotFwd aPtr aHdr aCi aNotFwd cmp res |
	argVal := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
	rcvrVal := builder load: LLVMType i64 from: (stackSlots at: inDepth - 1) align: 8.
	bailBlock := self bailBlockForPc: ins pc depth: inDepth.

	chkRFwd := function appendBlock: 'id_rfwd'.
	rDone := function appendBlock: 'id_rdn'.
	rTag := builder and: rcvrVal and: (LLVMValue i64: 7).
	rIsPtr := builder icmp: #eq lhs: rTag rhs: (LLVMValue i64: 0).
	builder condBr: rIsPtr then: chkRFwd else: rDone.

	builder positionAtEnd: chkRFwd.
	rPtr := builder intToPtr: rcvrVal type: LLVMType ptr.
	rHdr := builder load: LLVMType i32 from: rPtr align: 4.
	rCi := builder and: rHdr and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask).
	rNotFwd := builder icmp: #ne lhs: rCi rhs: (LLVMValue i32: 0).
	builder condBr: rNotFwd then: rDone else: bailBlock.

	builder positionAtEnd: rDone.
	chkAFwd := function appendBlock: 'id_afwd'.
	aDone := function appendBlock: 'id_adn'.
	aTag := builder and: argVal and: (LLVMValue i64: 7).
	aIsPtr := builder icmp: #eq lhs: aTag rhs: (LLVMValue i64: 0).
	builder condBr: aIsPtr then: chkAFwd else: aDone.

	builder positionAtEnd: chkAFwd.
	aPtr := builder intToPtr: argVal type: LLVMType ptr.
	aHdr := builder load: LLVMType i32 from: aPtr align: 4.
	aCi := builder and: aHdr and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask).
	aNotFwd := builder icmp: #ne lhs: aCi rhs: (LLVMValue i32: 0).
	builder condBr: aNotFwd then: aDone else: bailBlock.

	builder positionAtEnd: aDone.
	cmp := builder
		       icmp: (isEqual ifTrue: [ #eq ] ifFalse: [ #ne ])
		       lhs: rcvrVal
		       rhs: argVal.
	res := builder select: cmp then: vmTrue else: vmFalse.
	builder store: res to: (stackSlots at: inDepth - 1) align: 8.
	builder br: (pcEntryBlocks at: ins nextPc)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerInstruction: ins inDepth: inDepth [

	| op |
	op := ins opcode.

	"Push receiver ivar (0..15, 226)"
	(op between: 0 and: 15) ifTrue: [
		^ self lowerPushIvar: ins index: op inDepth: inDepth ].
	op = 226 ifTrue: [
		| idx |
		idx := ins operand + (ins hasExtA ifTrue: [ ins extA bitShift: 8 ] ifFalse: [ 0 ]).
		^ self lowerPushIvar: ins index: idx inDepth: inDepth ].

	"Push literal variable (16..31, 227)"
	(op between: 16 and: 31) ifTrue: [
		^ self lowerPushLitVar: ins index: op - 16 inDepth: inDepth ].
	op = 227 ifTrue: [
		| idx |
		idx := ins operand + (ins hasExtA ifTrue: [ ins extA bitShift: 8 ] ifFalse: [ 0 ]).
		^ self lowerPushLitVar: ins index: idx inDepth: inDepth ].

	"Push literal constant (32..63, 228)"
	(op between: 32 and: 63) ifTrue: [
		^ self lowerPushLiteral: ins index: op - 32 inDepth: inDepth ].
	op = 228 ifTrue: [
		| idx |
		idx := ins operand + (ins hasExtA ifTrue: [ ins extA bitShift: 8 ] ifFalse: [ 0 ]).
		^ self lowerPushLiteral: ins index: idx inDepth: inDepth ].

	"Push temp (64..75, 229)"
	(op between: 64 and: 75) ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (tempSlots at: op - 64 + 1) align: 8.
		builder store: val to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 229 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (tempSlots at: ins operand + 1) align: 8.
		builder store: val to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	"Push receiver, true, false, nil, 0, 1, dup"
	op = 76 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: rcvrSlot align: 8.
		builder store: val to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 77 ifTrue: [
		builder store: vmTrue to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 78 ifTrue: [
		builder store: vmFalse to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 79 ifTrue: [
		builder store: vmNil to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 80 ifTrue: [
		builder store: (LLVMValue i64: 1) to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 81 ifTrue: [
		builder store: (LLVMValue i64: 9) to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 83 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
		builder store: val to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	"Push SmallInt (232) & Character (233)"
	op = 232 ifTrue: [
		| imm smi |
		imm := ins operand + (ins hasExtB ifTrue: [ ins extB bitShift: 8 ] ifFalse: [ 0 ]).
		smi := (imm bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag.
		builder store: (LLVMValue i64: smi) to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 233 ifTrue: [
		| cp chOop |
		cp := ins operand + (ins hasExtA ifTrue: [ ins extA bitShift: 8 ] ifFalse: [ 0 ]).
		chOop := (cp bitShift: 3) bitOr: LLVMAOTFrameModel spurCharTag.
		builder store: (LLVMValue i64: chOop) to: (stackSlots at: inDepth + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	"Returns (88..92)"
	op = 88 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: rcvrSlot align: 8.
		^ self lowerReturn: ins value: val inDepth: inDepth ].
	op = 89 ifTrue: [ ^ self lowerReturn: ins value: vmTrue inDepth: inDepth ].
	op = 90 ifTrue: [ ^ self lowerReturn: ins value: vmFalse inDepth: inDepth ].
	op = 91 ifTrue: [ ^ self lowerReturn: ins value: vmNil inDepth: inDepth ].
	op = 92 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
		^ self lowerReturn: ins value: val inDepth: inDepth ].

	"extNop (95)"
	op = 95 ifTrue: [ ^ builder br: (pcEntryBlocks at: ins nextPc) ].

	"Special sends (96..104, 110, 111, 118, 119, 120)"
	((op between: 96 and: 104) or: [ #( 110 111 118 119 120 ) includes: op ]) ifTrue: [
		^ self lowerSpecialSend: ins inDepth: inDepth ].

	"General literal sends (128..175, 234)"
	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		^ self lowerLiteralSend: ins inDepth: inDepth ].

	"Jumps (176..199, 237..239)"
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
		^ self lowerUnconditionalJump: ins inDepth: inDepth ].
	((op between: 184 and: 191) or: [ op = 238 ]) ifTrue: [
		^ self lowerConditionalJump: ins inDepth: inDepth wantTrue: true ].
	((op between: 192 and: 199) or: [ op = 239 ]) ifTrue: [
		^ self lowerConditionalJump: ins inDepth: inDepth wantTrue: false ].

	"Store / pop temp & pop (208..216, 242, 245)"
	(op between: 208 and: 215) ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
		builder store: val to: (tempSlots at: op - 208 + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 216 ifTrue: [ ^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 242 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
		builder store: val to: (tempSlots at: ins operand + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].
	op = 245 ifTrue: [
		| val |
		val := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
		builder store: val to: (tempSlots at: ins operand + 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	LLVMOrcUnsupportedMethod
		signalFor: method
		reason: 'Unsupported SistaV1 opcode ' , op asString , ' at pc ' , ins pc asString
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerLiteralSend: ins inDepth: inDepth [
	"Lower general literal sends (128..175, 234) via llvmir_rt_aot_send_miss safepoint callout."

	| litIdx nargs surviving curMethod methodPtr selPtr sel rcvr tag64 isImm immBlock ptrBlock callBlock stayBlock bailRetBlock bailBlock ctagImm rcvrPtr hdr32 ctagPtr notFwd ctag sdSp sdIp smRc isStay outTosPtr resVal |
	LLVMAOTRuntimeABI declareAotSendMissOn: module.
	litIdx := ins sendLiteralIndex.
	nargs := ins sendNumArgs.
	surviving := inDepth - nargs - 1.

	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	methodPtr := builder intToPtr: curMethod type: LLVMType ptr.
	selPtr := builder gepI8: methodPtr offset: (LLVMAOTFrameModel literalByteOffset: litIdx).
	sel := builder load: LLVMType i64 from: selPtr align: 8.

	rcvr := builder load: LLVMType i64 from: (stackSlots at: surviving + 1) align: 8.
	bailBlock := self bailBlockForPc: ins pc depth: inDepth.
	immBlock := function appendBlock: 'snd_imm'.
	ptrBlock := function appendBlock: 'snd_ptr'.
	callBlock := function appendBlock: 'snd_call'.
	stayBlock := function appendBlock: 'snd_stay'.
	bailRetBlock := function appendBlock: 'snd_bail'.

	tag64 := builder and: rcvr and: (LLVMValue i64: 7).
	isImm := builder icmp: #ne lhs: tag64 rhs: (LLVMValue i64: 0).
	builder condBr: isImm then: immBlock else: ptrBlock.

	builder positionAtEnd: immBlock.
	ctagImm := builder trunc: tag64 to: LLVMType i32.
	builder br: callBlock.

	builder positionAtEnd: ptrBlock.
	rcvrPtr := builder intToPtr: rcvr type: LLVMType ptr.
	hdr32 := builder load: LLVMType i32 from: rcvrPtr align: 4.
	ctagPtr := builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	notFwd := builder
		          icmp: #ne
		          lhs: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	builder condBr: notFwd then: callBlock else: bailBlock.

	builder positionAtEnd: callBlock.
	ctag := builder
		        phi: LLVMType i32
		        incoming: {
				        ctagImm -> immBlock.
				        ctagPtr -> ptrBlock }.
	LLVMAOTRuntimeABI
		emitSpillTempsOn: builder
		fp: fpArg
		tempSlots: tempSlots
		numArgs: numArgs.
	sdSp := LLVMAOTRuntimeABI
		        emitSpillStackOn: builder
		        spBase: spBasePtr
		        stackSlots: stackSlots
		        depth: inDepth.
	"Exact VM ABI: sd_ip points to the LAST byte of the send instruction."
	sdIp := builder gepI8: methodPtr offset: bcStart + ins pc + ins byteLength - 1.
	smRc := builder
		        call: 'llvmir_rt_aot_send_miss'
		        returnType: LLVMType i32
		        args: {
				        vmArg.
				        sdIp.
				        sdSp.
				        fpArg.
				        curMethod.
				        sel.
				        ctag.
				        (LLVMValue i32: nargs).
				        depthVal }
		        name: 'smrc'.
	isStay := builder icmp: #eq lhs: smRc rhs: (LLVMValue i32: 1).
	builder condBr: isStay then: stayBlock else: bailRetBlock.

	builder positionAtEnd: stayBlock.
	outTosPtr := builder gepI8: vmArg offset: targetLayout offOutTos.
	resVal := builder load: LLVMType i64 from: outTosPtr align: 8.
	LLVMAOTRuntimeABI
		emitReloadOn: builder
		fp: fpArg
		spBase: spBasePtr
		methodSlot: methodSlot
		rcvrSlot: rcvrSlot
		tempSlots: tempSlots
		stackSlots: stackSlots
		numArgs: numArgs
		stackDepth: surviving.
	builder store: resVal to: (stackSlots at: surviving + 1) align: 8.
	builder br: (pcEntryBlocks at: ins nextPc).

	builder positionAtEnd: bailRetBlock.
	builder ret: (LLVMValue i64: targetLayout aotBailoutSentinel)
]

{ #category : 'lowering' }
LLVMAOTSliceLowering >> lowerMethod: aCompiledMethod [

	| fnName flags artifact |
	method := aCompiledMethod.
	self validateMethod.

	fnName := functionNameOverride ifNil: [
		          LLVMAOTRuntimeABI
			          sanitizeFunctionNameFor: method
			          hashHex: fnv1a64Hex ].
	module := LLVMModule named: fnName.
	targetLayout targetDataLayout ifNotNil: [ :dl | module targetDataLayout: dl ].
	targetLayout targetTriple ifNotNil: [ :tr | module targetTriple: tr ].

	self forceBailSupport ifTrue: [
		forceBailGlobal := LLVMAOTRuntimeABI declareForceBailGlobalOn: module ].

	function := module
		            defineFunction: fnName
		            returnType: LLVMType i64
		            paramTypes: {
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType i64.
				            LLVMType i32 }
		            paramNames: #( 'vm' 'sp' 'fp' 'method' 'dpc' )
		            attributes: 'nounwind'.

	vmArg := function argumentAt: 1.
	spArg := function argumentAt: 2.
	fpArg := function argumentAt: 3.
	methodArg := function argumentAt: 4.
	dpcArg := function argumentAt: 5.

	builder := LLVMIRBuilder new.
	bailBlocksByPc := Dictionary new.
	pcEntryBlocks := Dictionary new.

	"Emit entry/normal/OSR prolog FIRST so 'entry:' is always the function's entry block."
	self emitEntryAndOSRProlog.

	decoder reachableInstructions do: [ :ins |
		| curPc inDepth entryBlk |
		curPc := ins pc.
		inDepth := decoder depthAtPc: curPc.
		entryBlk := pcEntryBlocks at: curPc.
		builder positionAtEnd: entryBlk.
		forceBailAtPC = curPc
			ifTrue: [
				builder br: (self bailBlockForPc: curPc depth: inDepth) ]
			ifFalse: [
				self forceBailSupport ifTrue: [
					| fbVal fbNz bodyBlk |
					fbVal := builder loadVolatile: LLVMType i32 from: forceBailGlobal align: 4.
					fbNz := builder icmp: #ne lhs: fbVal rhs: (LLVMValue i32: 0).
					bodyBlk := function appendBlock: 'pc_' , curPc asString , '_body'.
					builder
						condBr: fbNz
						then: (self bailBlockForPc: curPc depth: inDepth)
						else: bodyBlk.
					builder positionAtEnd: bodyBlk ].
				self lowerInstruction: ins inDepth: inDepth ] ].

	module
		addAotEntryNamed: fnName
		headerOopHex: headerOopHex
		fnv1a64Hex: fnv1a64Hex
		bcLen: bytecodes size.

	flags := self computeEntryFlags.
	artifact := LLVMAOTCompiledArtifact new
		            method: method;
		            module: module;
		            irString: module printIR;
		            functionName: fnName;
		            headerOop: headerOop;
		            headerOopHex: headerOopHex;
		            fnv1a64: fnv1a64;
		            fnv1a64Hex: fnv1a64Hex;
		            bytecodeSize: bytecodes size;
		            flags: flags;
		            osrPCs: decoder osrPCs;
		            reachablePCs: decoder reachablePCs asArray;
		            yourself.
	^ artifact
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerPushIvar: ins index: ivarIdx inDepth: inDepth [

	| rcvr tag isPtr hdrBlock loadBlock bailBlock rPtr hdr32 ci notFwd notCtx ok ivarPtr val |
	rcvr := builder load: LLVMType i64 from: rcvrSlot align: 8.
	bailBlock := self bailBlockForPc: ins pc depth: inDepth.
	hdrBlock := function appendBlock: 'iv_hdr'.
	loadBlock := function appendBlock: 'iv_ld'.

	tag := builder and: rcvr and: (LLVMValue i64: 7).
	isPtr := builder icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	builder condBr: isPtr then: hdrBlock else: bailBlock.

	builder positionAtEnd: hdrBlock.
	rPtr := builder intToPtr: rcvr type: LLVMType ptr.
	hdr32 := builder load: LLVMType i32 from: rPtr align: 4.
	ci := builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	notFwd := builder
		          icmp: #ne
		          lhs: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	notCtx := builder icmp: #ne lhs: ci rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassContextIndex).
	ok := builder and: notFwd and: notCtx.
	builder condBr: ok then: loadBlock else: bailBlock.

	builder positionAtEnd: loadBlock.
	ivarPtr := builder gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ivarIdx).
	val := builder load: LLVMType i64 from: ivarPtr align: 8.
	builder store: val to: (stackSlots at: inDepth + 1) align: 8.
	builder br: (pcEntryBlocks at: ins nextPc)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerPushLitVar: ins index: litIdx inDepth: inDepth [

	| curMethod mPtr lvPtr lv tag isPtr hdrBlock loadBlock bailBlock lvObjPtr hdr32 notFwd valPtr val |
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	mPtr := builder intToPtr: curMethod type: LLVMType ptr.
	lvPtr := builder gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: litIdx).
	lv := builder load: LLVMType i64 from: lvPtr align: 8.

	bailBlock := self bailBlockForPc: ins pc depth: inDepth.
	hdrBlock := function appendBlock: 'lv_hdr'.
	loadBlock := function appendBlock: 'lv_ld'.

	tag := builder and: lv and: (LLVMValue i64: 7).
	isPtr := builder icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	builder condBr: isPtr then: hdrBlock else: bailBlock.

	builder positionAtEnd: hdrBlock.
	lvObjPtr := builder intToPtr: lv type: LLVMType ptr.
	hdr32 := builder load: LLVMType i32 from: lvObjPtr align: 4.
	notFwd := builder
		          icmp: #ne
		          lhs: (builder and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	builder condBr: notFwd then: loadBlock else: bailBlock.

	builder positionAtEnd: loadBlock.
	valPtr := builder gepI8: lvObjPtr offset: 16.
	val := builder load: LLVMType i64 from: valPtr align: 8.
	builder store: val to: (stackSlots at: inDepth + 1) align: 8.
	builder br: (pcEntryBlocks at: ins nextPc)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerPushLiteral: ins index: litIdx inDepth: inDepth [

	| curMethod mPtr litPtr val |
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	mPtr := builder intToPtr: curMethod type: LLVMType ptr.
	litPtr := builder gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: litIdx).
	val := builder load: LLVMType i64 from: litPtr align: 8.
	builder store: val to: (stackSlots at: inDepth + 1) align: 8.
	builder br: (pcEntryBlocks at: ins nextPc)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerReturn: ins value: retVal inDepth: inDepth [
	"Always guard married frames (*(i8*)(fp - 22) != 0) and base frames (*(ptr*)fp == null)."

	| hcPtr hcByte isUnmarried callerFp notBase isFast fastBlock slowBlock retSp curMethod mPtr retIp |
	LLVMAOTRuntimeABI declareReturnOn: module.
	hcPtr := builder gepI8: fpArg offset: LLVMAOTFrameModel foxIFrameHasContextByteOffset.
	hcByte := builder load: LLVMType i8 from: hcPtr align: 1.
	isUnmarried := builder icmp: #eq lhs: hcByte rhs: (LLVMValue i8: 0).
	callerFp := builder load: LLVMType ptr from: fpArg align: 8.
	notBase := builder icmp: #ne lhs: callerFp rhs: LLVMValue nullPtr.
	isFast := builder and: isUnmarried and: notBase.

	fastBlock := function appendBlock: 'ret_fast'.
	slowBlock := function appendBlock: 'ret_slow'.
	builder condBr: isFast then: fastBlock else: slowBlock.

	builder positionAtEnd: fastBlock.
	builder ret: retVal.

	builder positionAtEnd: slowBlock.
	LLVMAOTRuntimeABI
		emitSpillTempsOn: builder
		fp: fpArg
		tempSlots: tempSlots
		numArgs: numArgs.
	retSp := LLVMAOTRuntimeABI
		         emitSpillStackOn: builder
		         spBase: spBasePtr
		         stackSlots: stackSlots
		         depth: inDepth.
	curMethod := builder load: LLVMType i64 from: methodSlot align: 8.
	mPtr := builder intToPtr: curMethod type: LLVMType ptr.
	retIp := builder gepI8: mPtr offset: bcStart + ins pc.
	builder
		call: 'llvmir_rt_return'
		returnType: LLVMType void
		args: {
				vmArg.
				retIp.
				retSp.
				fpArg.
				curMethod.
				retVal.
				(LLVMValue i32: 0) }.
	builder ret: (LLVMValue i64: targetLayout aotBailoutSentinel)
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerSpecialSend: ins inDepth: inDepth [

	| op argVal rcvrVal bothSmi fastBlock bailBlock |
	op := ins opcode.

	"118 == , 120 ~~"
	op = 118 ifTrue: [ ^ self lowerIdentical: ins inDepth: inDepth isEqual: true ].
	op = 120 ifTrue: [ ^ self lowerIdentical: ins inDepth: inDepth isEqual: false ].
	"119 class: bail cleanly to Pass 1 handler for 100% class-table fidelity."
	op = 119 ifTrue: [ ^ builder br: (self bailBlockForPc: ins pc depth: inDepth) ].

	"Binary SmallInteger ops: 96..104 (+ - < > <= >= = ~= *), 110 bitAnd:, 111 bitOr:"
	argVal := builder load: LLVMType i64 from: (stackSlots at: inDepth) align: 8.
	rcvrVal := builder load: LLVMType i64 from: (stackSlots at: inDepth - 1) align: 8.
	bailBlock := self bailBlockForPc: ins pc depth: inDepth.
	fastBlock := function appendBlock: 'smi_fast'.

	bothSmi := builder
		           icmp: #ne
		           lhs: (builder and: (builder and: rcvrVal and: argVal) and: (LLVMValue i64: 1))
		           rhs: (LLVMValue i64: 0).
	builder condBr: bothSmi then: fastBlock else: bailBlock.

	builder positionAtEnd: fastBlock.
	op = 96 ifTrue: [
		| aUntagged ovPair sumVal ovBit okBlock |
		aUntagged := builder sub: argVal and: (LLVMValue i64: 1).
		ovPair := builder saddWithOverflow: rcvrVal and: aUntagged.
		sumVal := builder extractValue: ovPair index: 0.
		ovBit := builder extractValue: ovPair index: 1.
		okBlock := function appendBlock: 'add_ok'.
		builder condBr: ovBit then: bailBlock else: okBlock.
		builder positionAtEnd: okBlock.
		builder store: sumVal to: (stackSlots at: inDepth - 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	op = 97 ifTrue: [
		| aUntagged ovPair diffVal ovBit okBlock |
		aUntagged := builder sub: argVal and: (LLVMValue i64: 1).
		ovPair := builder ssubWithOverflow: rcvrVal and: aUntagged.
		diffVal := builder extractValue: ovPair index: 0.
		ovBit := builder extractValue: ovPair index: 1.
		okBlock := function appendBlock: 'sub_ok'.
		builder condBr: ovBit then: bailBlock else: okBlock.
		builder positionAtEnd: okBlock.
		builder store: diffVal to: (stackSlots at: inDepth - 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	op = 104 ifTrue: [
		| rUnboxed aShifted ovPair prodShifted ovBit okBlock res |
		rUnboxed := builder ashr: rcvrVal by: (LLVMValue i64: 3).
		aShifted := builder sub: argVal and: (LLVMValue i64: 1).
		ovPair := builder smulWithOverflow: rUnboxed and: aShifted.
		prodShifted := builder extractValue: ovPair index: 0.
		ovBit := builder extractValue: ovPair index: 1.
		okBlock := function appendBlock: 'mul_ok'.
		builder condBr: ovBit then: bailBlock else: okBlock.
		builder positionAtEnd: okBlock.
		res := builder or: prodShifted and: (LLVMValue i64: 1).
		builder store: res to: (stackSlots at: inDepth - 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	(op between: 98 and: 103) ifTrue: [
		| pred cmp res |
		pred := #( slt sgt sle sge eq ne ) at: op - 97.
		cmp := builder icmp: pred lhs: rcvrVal rhs: argVal.
		res := builder select: cmp then: vmTrue else: vmFalse.
		builder store: res to: (stackSlots at: inDepth - 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	op = 110 ifTrue: [
		| res |
		res := builder and: rcvrVal and: argVal.
		builder store: res to: (stackSlots at: inDepth - 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	op = 111 ifTrue: [
		| res |
		res := builder or: rcvrVal and: argVal.
		builder store: res to: (stackSlots at: inDepth - 1) align: 8.
		^ builder br: (pcEntryBlocks at: ins nextPc) ].

	builder br: bailBlock
]

{ #category : 'private' }
LLVMAOTSliceLowering >> lowerUnconditionalJump: ins inDepth: inDepth [

	ins isBackwardJump ifTrue: [
		^ self emitBackEdgeTo: ins jumpTarget depth: inDepth ].
	builder br: (pcEntryBlocks at: ins jumpTarget)
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> targetLayout [

	^ targetLayout
]

{ #category : 'accessing' }
LLVMAOTSliceLowering >> targetLayout: anLLVMTargetLayout [

	targetLayout := anLLVMTargetLayout
]

{ #category : 'private' }
LLVMAOTSliceLowering >> validateMethod [

	| supported extAOps extBOps start end |
	(method isCompiledMethod) ifFalse: [
		LLVMOrcUnsupportedMethod signalFor: method reason: 'Target is not a CompiledMethod' ].
	(method respondsTo: #isCompiledBlock) ifTrue: [
		method isCompiledBlock ifTrue: [
			LLVMOrcUnsupportedMethod signalFor: method reason: 'CompiledBlock is not supported standalone' ] ].

	headerOop := LLVMAOTFrameModel headerOopForMethod: method.
	headerOopHex := LLVMAOTRuntimeABI hex64: headerOop.

	(method signFlag not or: [ (headerOop bitShift: -63) ~= 1 ]) ifTrue: [
		LLVMOrcUnsupportedMethod signalFor: method reason: 'Method does not use the SistaV1 bytecode set' ].
	(method primitive ~= 0 or: [ (headerOop bitAnd: 16r80000) ~= 0 ]) ifTrue: [
		LLVMOrcUnsupportedMethod
			signalFor: method
			reason: 'Method has primitive ' , method primitive asString , ' (pure Smalltalk only)' ].
	(method basicSize - method endPC) ~= 5 ifTrue: [
		LLVMOrcUnsupportedMethod
			signalFor: method
			reason: 'Unexpected method trailer size ' , (method basicSize - method endPC) asString ].

	bcStart := LLVMAOTFrameModel bcStartForHeaderOop: headerOop.
	bcStart ~= (method initialPC + 7) ifTrue: [
		LLVMOrcUnsupportedMethod signalFor: method reason: 'Method header bcStart mismatch' ].

	start := method initialPC.
	end := method endPC.
	(end < start or: [ end - start + 1 > 1024 ]) ifTrue: [
		LLVMOrcUnsupportedMethod signalFor: method reason: 'Bytecode length outside 1..1024' ].
	bytecodes := ByteArray new: end - start + 1.
	start to: end do: [ :i | bytecodes at: i - start + 1 put: (method at: i) ].

	fnv1a64 := LLVMAOTRuntimeABI fnv1a64ForHeaderOop: headerOop bytecodes: bytecodes.
	fnv1a64Hex := LLVMAOTRuntimeABI hex64: fnv1a64.
	numArgs := method numArgs.
	numTemps := method numTemps.

	decoder := LLVMSistaDecoder decodeBytecodes: bytecodes.
	supported := self class supportedSliceOpcodes.
	extAOps := self class supportedExtAOpcodes.
	extBOps := self class supportedExtBOpcodes.

	decoder reachableInstructions do: [ :ins |
		| op |
		op := ins opcode.
		(supported includes: op) ifFalse: [
			LLVMOrcUnsupportedMethod
				signalFor: method
				reason: 'Opcode ' , op asString , ' at pc ' , ins pc asString , ' is outside the M9a vertical slice' ].
		(ins hasExtA and: [ (extAOps includes: op) not ]) ifTrue: [
			LLVMOrcUnsupportedMethod
				signalFor: method
				reason: 'Unsupported extA on opcode ' , op asString , ' at pc ' , ins pc asString ].
		(ins hasExtB and: [ (extBOps includes: op) not ]) ifTrue: [
			LLVMOrcUnsupportedMethod
				signalFor: method
				reason: 'Unsupported extB on opcode ' , op asString , ' at pc ' , ins pc asString ] ]
]

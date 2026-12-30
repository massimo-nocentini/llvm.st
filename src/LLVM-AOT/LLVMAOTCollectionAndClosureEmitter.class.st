"
I lower Spur64 SistaV1 collection/point special sends (`@`, `at:`, `at:put:`, `size`, `x`, `y`), literal-variable pushes, instance-variable stores, `thisContext` (`82`), array construction (`231`), `FullBlockClosure` creation (`249`), and remote temp vector accesses (`251..253`) into standalone LLVM IR using `LLVMAOTRuntimeABI` and `LLVMTargetLayout`.
"
Class {
	#name : 'LLVMAOTCollectionAndClosureEmitter',
	#superclass : 'LLVMAOTEmitterBase',
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'lowering' }
LLVMAOTCollectionAndClosureEmitter >> lowerPushActiveContext: ins inDepth: inDepth nextBlock: nextBlk [
	"Lower pushActiveContext (82): fast-path married frame load, clean bailout to Pass 1 if unmarried."

	| b tbaaSf bailBlk hcPtr hcByte hasCtx pushBlk ctxPtr ctxVal |
	b := self builder.
	tbaaSf := self module tbaaStackFrameId.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	hcPtr := b gepI8: self fpArg offset: LLVMAOTFrameModel foxIFrameHasContextByteOffset.
	hcByte := b load: LLVMType i8 from: hcPtr align: 1 tbaa: tbaaSf.
	hasCtx := b icmp: #ne lhs: hcByte rhs: (LLVMValue i8: 0).

	pushBlk := self function appendBlock: 'tc_push'.
	b condBrLikely: hasCtx trueBlock: pushBlk falseBlock: bailBlk.

	b positionAtEnd: pushBlk.
	ctxPtr := b gepI8: self fpArg offset: LLVMAOTFrameModel foxThisContext.
	ctxVal := b load: LLVMType i64 from: ctxPtr align: 8 tbaa: tbaaSf.
	self store: ctxVal toStackAt: inDepth + 1.
	b br: nextBlk
]

{ #category : 'lowering' }
LLVMAOTCollectionAndClosureEmitter >> lowerPushFullClosure: ins inDepth: inDepth nextBlock: nextBlk [
	"Lower pushFullClosure (249): verify compiledBlock, obtain context (or bail if unmarried), bump-alloc with 512B headroom."

	| b bailBlk litIdx nc popRec ignCtx popCount cb ctxVal fs |
	b := self builder.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	litIdx := ins literalIndex.
	nc := ins closureCopyCount.
	popRec := ins closurePopReceiver.
	ignCtx := ins closureIgnoreContext.
	popCount := ins closurePopCount.

	cb := self emitVerifiedLiteralPtrAt: litIdx prefix: 'fc_cb' failBlock: bailBlk.
	ctxVal := ignCtx
		          ifTrue: [ self vmNil ]
		          ifFalse: [ self emitLoadMarriedContextOrBail: bailBlk ].

	fs := self
		      emitEdenAllocBytes: 8 + ((nc + 4) * 8)
		      headroom: 512
		      labelPrefix: 'fc'
		      failBlock: bailBlk.

	self
		emitPopulateClosureAt: fs
		context: ctxVal
		compiledBlock: cb
		copyCount: nc
		popReceiver: popRec
		inDepth: inDepth.

	self store: fs toStackAt: inDepth - popCount + 1.
	b br: nextBlk
]

{ #category : 'lowering' }
LLVMAOTCollectionAndClosureEmitter >> lowerPushLitVar: ins index: litIdx inDepth: inDepth nextBlock: nextBlk [
	"Lower pushLiteralVariable (16..31, 227): verify non-forwarded pointer literal and load Association value at +16."

	| b bailBlk lvObjPtr val |
	b := self builder.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	lvObjPtr := self emitVerifiedLiteralPtrAt: litIdx prefix: 'lv' failBlock: bailBlk.
	val := b load: LLVMType i64 from: (b gepI8: lvObjPtr offset: 16) align: 8 tbaa: self module tbaaSpurPayloadId.
	self store: val toStackAt: inDepth + 1.
	b br: nextBlk
]

{ #category : 'lowering' }
LLVMAOTCollectionAndClosureEmitter >> lowerPushNewArray: ins inDepth: inDepth nextBlock: nextBlk [
	"Lower pushNewArray (231): Eden bump-allocate Spur64 Array and populate from stack or nil."

	| b tbaaHdr tbaaPay bailBlk k popVals allocSlots fs arrPtr hdrWord resultIdx |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	k := ins pushNewArrayCount.
	popVals := ins pushNewArrayPopValues.
	allocSlots := k max: 1.

	fs := self
		      emitEdenAllocBytes: 8 + (allocSlots * 8)
		      headroom: 0
		      labelPrefix: 'na'
		      failBlock: bailBlk.

	arrPtr := b intToPtr: fs type: LLVMType ptr.
	hdrWord := ((k bitShift: 56) bitOr: (2 bitShift: LLVMAOTFrameModel spurFormatShift))
		           bitOr: LLVMAOTFrameModel spurClassArrayIndex.
	b store: (LLVMValue i64: hdrWord) to: arrPtr align: 8 tbaa: tbaaHdr.

	popVals
		ifTrue: [
			k = 0
				ifTrue: [ b store: self vmNil to: (b gepI8: arrPtr offset: 8) align: 8 tbaa: tbaaPay ]
				ifFalse: [
					0 to: k - 1 do: [ :i |
						| elem |
						elem := self loadStackAt: inDepth - k + 1 + i.
						b store: elem to: (b gepI8: arrPtr offset: 8 + (i * 8)) align: 8 tbaa: tbaaPay ] ] ]
		ifFalse: [
			0 to: allocSlots - 1 do: [ :i |
				b store: self vmNil to: (b gepI8: arrPtr offset: 8 + (i * 8)) align: 8 tbaa: tbaaPay ] ].

	resultIdx := popVals
		             ifTrue: [ inDepth - k + 1 ]
		             ifFalse: [ inDepth + 1 ].
	self store: fs toStackAt: resultIdx.
	b br: nextBlk
]

{ #category : 'lowering' }
LLVMAOTCollectionAndClosureEmitter >> lowerRemoteTemp: ins inDepth: inDepth nextBlock: nextBlk [
	"Lower pushRemoteTemp (251), storeRemoteTemp (252), and popIntoRemoteTemp (253)."

	| op b tbaaPay bailBlk ri vi vec vecPtr hdrBlk hdr64 hdr32 notFwd ok nsChkBlk ns inBounds opBlk slotPtr |
	op := ins opcode.
	(op between: 251 and: 253) ifFalse: [
		LLVMOrcUnsupportedMethod signalFor: self method reason: 'Expected remote temp opcode 251..253' ].

	b := self builder.
	tbaaPay := self module tbaaSpurPayloadId.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	ri := ins remoteTempSlotIndex.
	vi := ins remoteTempVectorIndex.
	vec := self loadTempAt: vi.

	hdrBlk := self function appendBlock: 'rt_hdr'.
	self emitBranchIfPointer: vec then: hdrBlk else: bailBlk.

	b positionAtEnd: hdrBlk.
	vecPtr := b intToPtr: vec type: LLVMType ptr.
	hdr64 := self emitLoadHeader64FromPtr: vecPtr.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	notFwd := self emitIsNotForwardedHeader32: hdr32.
	ok := op = 251
		      ifTrue: [ notFwd ]
		      ifFalse: [ b and: notFwd and: (self emitIsMutableHeader32: hdr32) ].

	nsChkBlk := self function appendBlock: 'rt_ns'.
	b condBrLikely: ok trueBlock: nsChkBlk falseBlock: bailBlk.

	b positionAtEnd: nsChkBlk.
	ns := self emitSpurNumSlotsForPtr: vecPtr header64: hdr64.
	inBounds := b icmp: #ult lhs: (LLVMValue i64: ri) rhs: ns.
	opBlk := self function appendBlock: 'rt_op'.
	b condBrLikely: inBounds trueBlock: opBlk falseBlock: bailBlk.

	b positionAtEnd: opBlk.
	slotPtr := b gepI8: vecPtr offset: 8 + (ri * 8).
	op = 251
		ifTrue: [
			| loaded |
			loaded := b load: LLVMType i64 from: slotPtr align: 8 tbaa: tbaaPay.
			self store: loaded toStackAt: inDepth + 1.
			b br: nextBlk ]
		ifFalse: [
			| storedVal wbNeeded stBlk |
			storedVal := self loadStackAt: inDepth.
			wbNeeded := LLVMAOTRuntimeABI
				            emitNeedsWriteBarrierOn: b
				            function: self function
				            layout: self targetLayout
				            vm: self vmArg
				            receiver: vec
				            header32: hdr32
				            value: storedVal.
			stBlk := self function appendBlock: 'rt_st'.
			b condBrUnlikely: wbNeeded trueBlock: bailBlk falseBlock: stBlk.
			b positionAtEnd: stBlk.
			b store: storedVal to: slotPtr align: 8 tbaa: tbaaPay.
			b br: nextBlk ]
]

{ #category : 'lowering' }
LLVMAOTCollectionAndClosureEmitter >> lowerStoreIvar: ins index: ivarIdx pop: isPop checkContext: checkContextBool inDepth: inDepth nextBlock: nextBlk [
	"Lower popStoreIvar (200..207, 240) and storeIvar (243) with immutability, optional Context, and write-barrier checks."

	| b bailBlk rcvr val hdrBlk rPtr hdr32 ok wbBlk wbNeeded stBlk |
	b := self builder.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	rcvr := self loadReceiver.
	val := self loadStackAt: inDepth.

	hdrBlk := self function appendBlock: 'siv_hdr'.
	self emitBranchIfPointer: rcvr then: hdrBlk else: bailBlk.

	b positionAtEnd: hdrBlk.
	rPtr := b intToPtr: rcvr type: LLVMType ptr.
	hdr32 := self emitLoadHeader32FromPtr: rPtr.
	ok := b and: (self emitIsNotForwardedHeader32: hdr32) and: (self emitIsMutableHeader32: hdr32).
	checkContextBool == true ifTrue: [
		| ci notCtx |
		ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
		notCtx := b icmp: #ne lhs: ci rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassContextIndex).
		ok := b and: ok and: notCtx ].

	wbBlk := self function appendBlock: 'siv_wb'.
	b condBrLikely: ok trueBlock: wbBlk falseBlock: bailBlk.

	b positionAtEnd: wbBlk.
	wbNeeded := LLVMAOTRuntimeABI
		            emitNeedsWriteBarrierOn: b
		            function: self function
		            layout: self targetLayout
		            vm: self vmArg
		            receiver: rcvr
		            header32: hdr32
		            value: val.
	stBlk := self function appendBlock: 'siv_st'.
	b condBrUnlikely: wbNeeded trueBlock: bailBlk falseBlock: stBlk.

	b positionAtEnd: stBlk.
	b
		store: val
		to: (b gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ivarIdx))
		align: 8
		tbaa: self module tbaaSpurPayloadId.
	b br: nextBlk
]

{ #category : 'lowering' }
LLVMAOTCollectionAndClosureEmitter >> tryLowerCollectionOrPointSend: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rcvrTypeOrNil argTypes: argTypesArrayOrNil fallbackBlock: fallbackBlockOrNil [
	"Emit fast inline IR for special collection/point sends (107, 112, 113, 114, 126, 127). Return false if not handled."

	| op |
	op := ins opcode.
	op = 112 ifTrue: [
		self
			lowerAtSend: ins
			inDepth: inDepth
			nextBlock: nextBlk
			rcvrType: rcvrTypeOrNil
			argTypes: argTypesArrayOrNil
			fallbackBlock: fallbackBlockOrNil.
		^ true ].
	op = 113 ifTrue: [
		self
			lowerAtPutSend: ins
			inDepth: inDepth
			nextBlock: nextBlk
			rcvrType: rcvrTypeOrNil
			argTypes: argTypesArrayOrNil
			fallbackBlock: fallbackBlockOrNil.
		^ true ].
	op = 114 ifTrue: [
		self
			lowerSizeSend: ins
			inDepth: inDepth
			nextBlock: nextBlk
			rcvrType: rcvrTypeOrNil
			fallbackBlock: fallbackBlockOrNil.
		^ true ].
	op = 107 ifTrue: [
		self
			lowerMakePointSend: ins
			inDepth: inDepth
			nextBlock: nextBlk
			fallbackBlock: fallbackBlockOrNil.
		^ true ].
	(op = 126 or: [ op = 127 ]) ifTrue: [
		self
			lowerPointCoordSend: ins
			isY: op = 127
			inDepth: inDepth
			nextBlock: nextBlk
			fallbackBlock: fallbackBlockOrNil.
		^ true ].
	^ false
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> argTypeAt: oneBasedIndex in: argTypesArrayOrNil [

	argTypesArrayOrNil ifNil: [ ^ nil ].
	(oneBasedIndex between: 1 and: argTypesArrayOrNil size) ifFalse: [ ^ nil ].
	^ (argTypesArrayOrNil at: oneBasedIndex) ifNotNil: [ :t | t asString ]
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitBoundsCheck: idx0Val length: lenVal label: blkName failBlock: failBlk [

	| b inBounds okBlk |
	b := self builder.
	inBounds := b icmp: #ult lhs: idx0Val rhs: lenVal.
	okBlk := self function appendBlock: blkName.
	b condBrLikely: inBounds trueBlock: okBlk falseBlock: failBlk.
	b positionAtEnd: okBlk
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitBranchIfPointer: oopVal then: ptrBlk else: failBlk [

	| b tag isPtr |
	b := self builder.
	tag := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	b condBrLikely: isPtr trueBlock: ptrBlk falseBlock: failBlk
]

{ #category : 'private - points' }
LLVMAOTCollectionAndClosureEmitter >> emitCheckPointCoord: coordVal label: prefixString failBlock: failBlk [

	| b fastTag isFast chkPtrBlk okBlk tag isPtr chkHdrBlk vPtr hdr32 notFwd ci isFloat coordOk |
	b := self builder.
	fastTag := b and: coordVal and: (LLVMValue i64: (LLVMAOTFrameModel spurSmiTag bitOr: LLVMAOTFrameModel spurSmallFloatTag)).
	isFast := b icmp: #ne lhs: fastTag rhs: (LLVMValue i64: 0).
	chkPtrBlk := self function appendBlock: prefixString , '_ptr'.
	okBlk := self function appendBlock: prefixString , '_ok'.
	b condBrLikely: isFast trueBlock: okBlk falseBlock: chkPtrBlk.

	b positionAtEnd: chkPtrBlk.
	tag := b and: coordVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	chkHdrBlk := self function appendBlock: prefixString , '_hdr'.
	b condBrLikely: isPtr trueBlock: chkHdrBlk falseBlock: failBlk.

	b positionAtEnd: chkHdrBlk.
	vPtr := b intToPtr: coordVal type: LLVMType ptr.
	hdr32 := self emitLoadHeader32FromPtr: vPtr.
	notFwd := self emitIsNotForwardedHeader32: hdr32.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	isFloat := b icmp: #eq lhs: ci rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassFloatIndex).
	coordOk := b and: notFwd and: isFloat.
	b condBrLikely: coordOk trueBlock: okBlk falseBlock: failBlk.

	b positionAtEnd: okBlk
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitCheckSmiValue: oopVal knownType: typeStrOrNil label: prefixString failBlock: failBlk [

	| b bit isSmi okBlk |
	typeStrOrNil = 'SmallInteger' ifTrue: [ ^ self ].
	b := self builder.
	bit := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag).
	isSmi := b icmp: #ne lhs: bit rhs: (LLVMValue i64: 0).
	okBlk := self function appendBlock: prefixString , '_smi'.
	b condBrLikely: isSmi trueBlock: okBlk falseBlock: failBlk.
	b positionAtEnd: okBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitCollectionLengthForType: typeStr header64: hdr64 numSlots: ns [

	^ LLVMAOTRuntimeABI
		  emitSpurCollectionLengthForType: typeStr
		  header64: hdr64
		  numSlots: ns
		  on: self builder
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitEdenAllocBytes: byteSizeInt headroom: headroomInt labelPrefix: prefixString failBlock: failBlk [

	| b tbaaVm layout fsPtr thrPtr fs thr newFs chkVal fits allocBlk |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	layout := self targetLayout.
	fsPtr := b load: LLVMType ptr from: (b gepI8: self vmArg offset: layout offFreeStartPtr) align: 8 tbaa: tbaaVm.
	thrPtr := b load: LLVMType ptr from: (b gepI8: self vmArg offset: layout offScavengeThreshPtr) align: 8 tbaa: tbaaVm.
	fs := b load: LLVMType i64 from: fsPtr align: 8 tbaa: tbaaVm.
	thr := b load: LLVMType i64 from: thrPtr align: 8 tbaa: tbaaVm.
	newFs := b add: fs and: (LLVMValue i64: byteSizeInt).
	chkVal := headroomInt > 0
		          ifTrue: [ b add: newFs and: (LLVMValue i64: headroomInt) ]
		          ifFalse: [ newFs ].
	fits := b icmp: #ule lhs: chkVal rhs: thr.
	allocBlk := self function appendBlock: prefixString , '_alloc'.
	b condBrLikely: fits trueBlock: allocBlk falseBlock: failBlk.

	b positionAtEnd: allocBlk.
	b store: newFs to: fsPtr align: 8 tbaa: tbaaVm.
	^ fs
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementReadForType: typeStr objPtr: rPtr index0: idx0 failBlock: failBlk [

	| b tbaaPay ep |
	b := self builder.
	tbaaPay := self module tbaaSpurPayloadId.
	typeStr = 'Array' ifTrue: [
		ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i64 index0: idx0 on: b.
		^ b load: LLVMType i64 from: ep align: 8 tbaa: tbaaPay ].
	typeStr = 'ByteArray' ifTrue: [
		| b8 |
		ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i8 index0: idx0 on: b.
		b8 := b load: LLVMType i8 from: ep align: 1 tbaa: tbaaPay.
		^ self emitTaggedSmiFromRawI64: (b zext: b8 to: LLVMType i64) ].
	typeStr = 'ByteString' ifTrue: [
		| b8 |
		ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i8 index0: idx0 on: b.
		b8 := b load: LLVMType i8 from: ep align: 1 tbaa: tbaaPay.
		^ self emitTaggedCharFromRawI64: (b zext: b8 to: LLVMType i64) ].
	typeStr = 'WordArray' ifTrue: [
		| w32 |
		ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i32 index0: idx0 on: b.
		w32 := b load: LLVMType i32 from: ep align: 4 tbaa: tbaaPay.
		^ self emitTaggedSmiFromRawI64: (b zext: w32 to: LLVMType i64) ].
	typeStr = 'Float32Array' ifTrue: [
		| f32 f64 |
		ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType float index0: idx0 on: b.
		f32 := b load: LLVMType float from: ep align: 4 tbaa: tbaaPay.
		f64 := b fpext: f32 to: LLVMType double.
		^ LLVMAOTRuntimeABI
			  emitEncodeSmallFloat64On: b
			  function: self function
			  value: f64
			  zeroOkBranchHint: nil
			  failBlock: failBlk ].
	ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType double index0: idx0 on: b.
	^ LLVMAOTRuntimeABI
		  emitEncodeSmallFloat64On: b
		  function: self function
		  value: (b load: LLVMType double from: ep align: 8 tbaa: tbaaPay)
		  zeroOkBranchHint: nil
		  failBlock: failBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementWriteArrayOop: rcvrOop ptr: rPtr header32: hdr32 index0: idx0 value: valVal failBlock: failBlk [

	| b wbNeeded stBlk ep |
	b := self builder.
	wbNeeded := LLVMAOTRuntimeABI
		            emitNeedsWriteBarrierOn: b
		            function: self function
		            layout: self targetLayout
		            vm: self vmArg
		            receiver: rcvrOop
		            header32: hdr32
		            value: valVal.
	stBlk := self function appendBlock: 'ap_arr_st'.
	b condBrUnlikely: wbNeeded trueBlock: failBlk falseBlock: stBlk.
	b positionAtEnd: stBlk.
	ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i64 index0: idx0 on: b.
	b store: valVal to: ep align: 8 tbaa: self module tbaaSpurPayloadId
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementWriteByteArrayPtr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk [

	| b vn ok stBlk vb ep |
	b := self builder.
	self emitCheckSmiValue: valVal knownType: valTypeOrNil label: 'ap_ba' failBlock: failBlk.
	vn := b ashr: valVal by: (LLVMValue i64: 3).
	ok := b icmp: #ult lhs: vn rhs: (LLVMValue i64: 256).
	stBlk := self function appendBlock: 'ap_ba_st'.
	b condBrLikely: ok trueBlock: stBlk falseBlock: failBlk.
	b positionAtEnd: stBlk.
	vb := b trunc: vn to: LLVMType i8.
	ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i8 index0: idx0 on: b.
	b store: vb to: ep align: 1 tbaa: self module tbaaSpurPayloadId
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementWriteByteStringPtr: rPtr index0: idx0 value: valVal failBlock: failBlk [

	| b tag isChr cpBlk cp ok stBlk vb ep |
	b := self builder.
	tag := b and: valVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isChr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: LLVMAOTFrameModel spurCharTag).
	cpBlk := self function appendBlock: 'ap_bs_cp'.
	b condBrLikely: isChr trueBlock: cpBlk falseBlock: failBlk.

	b positionAtEnd: cpBlk.
	cp := b lshr: valVal by: (LLVMValue i64: 3).
	ok := b icmp: #ult lhs: cp rhs: (LLVMValue i64: 256).
	stBlk := self function appendBlock: 'ap_bs_st'.
	b condBrLikely: ok trueBlock: stBlk falseBlock: failBlk.

	b positionAtEnd: stBlk.
	vb := b trunc: cp to: LLVMType i8.
	ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i8 index0: idx0 on: b.
	b store: vb to: ep align: 1 tbaa: self module tbaaSpurPayloadId
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementWriteFloat32Ptr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk [

	| b dbl f32 ep |
	b := self builder.
	dbl := self emitUnboxFloatInput: valVal knownType: valTypeOrNil allowSmi: true failBlock: failBlk.
	f32 := b fptrunc: dbl to: LLVMType float.
	ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType float index0: idx0 on: b.
	b store: f32 to: ep align: 4 tbaa: self module tbaaSpurPayloadId
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementWriteFloat64Ptr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk [

	| b dbl ep |
	b := self builder.
	valTypeOrNil = 'SmallInteger' ifTrue: [
		b br: failBlk.
		^ false ].
	dbl := self emitUnboxFloatInput: valVal knownType: valTypeOrNil allowSmi: false failBlock: failBlk.
	ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType double index0: idx0 on: b.
	b store: dbl to: ep align: 8 tbaa: self module tbaaSpurPayloadId.
	^ true
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementWriteForType: typeStr rcvrOop: rcvrOop ptr: rPtr header32: hdr32 index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk [
	"Emit value validation and element store for typeStr. Return false iff execution terminated directly into failBlk."

	typeStr = 'Array' ifTrue: [
		self emitElementWriteArrayOop: rcvrOop ptr: rPtr header32: hdr32 index0: idx0 value: valVal failBlock: failBlk.
		^ true ].
	typeStr = 'ByteArray' ifTrue: [
		self emitElementWriteByteArrayPtr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk.
		^ true ].
	typeStr = 'ByteString' ifTrue: [
		self emitElementWriteByteStringPtr: rPtr index0: idx0 value: valVal failBlock: failBlk.
		^ true ].
	typeStr = 'WordArray' ifTrue: [
		self emitElementWriteWordArrayPtr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk.
		^ true ].
	typeStr = 'Float32Array' ifTrue: [
		self emitElementWriteFloat32Ptr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk.
		^ true ].
	^ self emitElementWriteFloat64Ptr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitElementWriteWordArrayPtr: rPtr index0: idx0 value: valVal valType: valTypeOrNil failBlock: failBlk [

	| b vn ok stBlk vw ep |
	b := self builder.
	self emitCheckSmiValue: valVal knownType: valTypeOrNil label: 'ap_wa' failBlock: failBlk.
	vn := b ashr: valVal by: (LLVMValue i64: 3).
	ok := b icmp: #ule lhs: vn rhs: (LLVMValue i64: 4294967295).
	stBlk := self function appendBlock: 'ap_wa_st'.
	b condBrLikely: ok trueBlock: stBlk falseBlock: failBlk.
	b positionAtEnd: stBlk.
	vw := b trunc: vn to: LLVMType i32.
	ep := LLVMAOTRuntimeABI emitSpurPayloadElementPtr: rPtr elementType: LLVMType i32 index0: idx0 on: b.
	b store: vw to: ep align: 4 tbaa: self module tbaaSpurPayloadId
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitGenericClassDispatchCi: ci header32: hdr32 prefix: prefixString failBlock: failBlk [
	"Emit dynamic classIndex cascade against LLVMTargetLayout slots (reordering & weighting the hot branch when Pass 2 PIC telemetry observed a monomorphic collection class, and lazily adopting WordArray on format 10..11). Return Dictionary { typeName -> block }."

	| b fn layout blocks fixedSpecs site hotType polyWeights hotWeights wordCi isWord wordMissBlk |
	b := self builder.
	fn := self function.
	layout := self targetLayout.
	blocks := Dictionary new.
	self heapCollectionTypeNames do: [ :name |
		blocks at: name put: (fn appendBlock: prefixString , '_' , name) ].

	fixedSpecs := OrderedCollection
		              with: 'Array' -> layout offAotArrayClassIdx
		              with: 'ByteArray' -> layout offAotByteArrayClassIdx
		              with: 'ByteString' -> layout offAotByteStringClassIdx
		              with: 'Float32Array' -> layout offAotFloat32ArrayClassIdx
		              with: 'Float64Array' -> layout offAotFloat64ArrayClassIdx.

	site := self lowering ifNotNil: [ :l | l currentPicSite ].
	hotType := nil.
	polyWeights := nil.
	hotWeights := nil.
	site ifNotNil: [
		site isPolymorphic
			ifTrue: [ polyWeights := self module addBranchWeightsLikely: 64 unlikely: 64 ]
			ifFalse: [
				site isMonomorphic ifTrue: [
					hotType := LLVMAOTSpecializationAndVectorPass
						           typeNameForSpurClassIndex: site rcvrClassIdx.
					hotType ifNotNil: [
						hotWeights := self module addBranchWeightsLikely: 4096 unlikely: 1 ] ] ] ].
	hotType ifNotNil: [
		(fixedSpecs detect: [ :p | p key = hotType ] ifNone: [ nil ]) ifNotNil: [ :hitPair |
			fixedSpecs remove: hitPair.
			fixedSpecs addFirst: hitPair ] ].

	fixedSpecs do: [ :pair |
		| clsName expCi notUnset eqCi isMatch nextBlk wid |
		clsName := pair key.
		expCi := self loadHotStateI32At: pair value.
		notUnset := b icmp: #ne lhs: expCi rhs: (LLVMValue i32: -1).
		eqCi := b icmp: #eq lhs: ci rhs: expCi.
		isMatch := b and: notUnset and: eqCi.
		nextBlk := fn appendBlock: prefixString , '_chk_' , clsName.
		wid := polyWeights ifNil: [
			       clsName = hotType
				       ifTrue: [ hotWeights ]
				       ifFalse: [ nil ] ].
		wid
			ifNil: [ b condBr: isMatch then: (blocks at: clsName) else: nextBlk ]
			ifNotNil: [ b condBr: isMatch then: (blocks at: clsName) else: nextBlk branchWeights: wid ].
		b positionAtEnd: nextBlk ].

	wordCi := self loadHotStateI32At: layout offAotWordArrayClassIdx.
	isWord := b
		          and: (b icmp: #ne lhs: wordCi rhs: (LLVMValue i32: -1))
		          and: (b icmp: #eq lhs: ci rhs: wordCi).
	wordMissBlk := fn appendBlock: prefixString , '_wmiss'.
	(polyWeights ifNil: [
		 hotType = 'WordArray'
			 ifTrue: [ hotWeights ]
			 ifFalse: [ nil ] ])
		ifNil: [ b condBr: isWord then: (blocks at: 'WordArray') else: wordMissBlk ]
		ifNotNil: [ :wid |
			b condBr: isWord then: (blocks at: 'WordArray') else: wordMissBlk branchWeights: wid ].

	self
		emitWordArrayAdoptIn: wordMissBlk
		wordCi: wordCi
		ci: ci
		header32: hdr32
		prefix: prefixString
		wordBlock: (blocks at: 'WordArray')
		failBlock: failBlk.

	^ blocks
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitIsMutableHeader32: hdr32Val [

	| b immBit |
	b := self builder.
	immBit := b and: hdr32Val and: (LLVMValue i32: LLVMAOTFrameModel spurImmutableBit).
	^ b icmp: #eq lhs: immBit rhs: (LLVMValue i32: 0)
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitIsNotForwardedHeader32: hdr32Val [

	| b masked |
	b := self builder.
	masked := b and: hdr32Val and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask).
	^ b icmp: #ne lhs: masked rhs: (LLVMValue i32: 0)
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitLoadHeader32FromPtr: objPtr [

	self builder assumeSpurObjectPtr: objPtr.
	^ self builder load: LLVMType i32 from: objPtr align: 8 tbaa: self module tbaaSpurHeaderId
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitLoadHeader64FromPtr: objPtr [

	self builder assumeSpurObjectPtr: objPtr.
	^ self builder load: LLVMType i64 from: objPtr align: 8 tbaa: self module tbaaSpurHeaderId
]

{ #category : 'private - closures' }
LLVMAOTCollectionAndClosureEmitter >> emitLoadMarriedContextOrBail: bailBlk [

	| b tbaaSf hcPtr hcByte hasCtx ctxBlk ctxPtr |
	b := self builder.
	tbaaSf := self module tbaaStackFrameId.
	hcPtr := b gepI8: self fpArg offset: LLVMAOTFrameModel foxIFrameHasContextByteOffset.
	hcByte := b load: LLVMType i8 from: hcPtr align: 1 tbaa: tbaaSf.
	hasCtx := b icmp: #ne lhs: hcByte rhs: (LLVMValue i8: 0).
	ctxBlk := self function appendBlock: 'fc_ctx'.
	b condBrLikely: hasCtx trueBlock: ctxBlk falseBlock: bailBlk.

	b positionAtEnd: ctxBlk.
	ctxPtr := b gepI8: self fpArg offset: LLVMAOTFrameModel foxThisContext.
	^ b load: LLVMType i64 from: ctxPtr align: 8 tbaa: tbaaSf
]

{ #category : 'private - closures' }
LLVMAOTCollectionAndClosureEmitter >> emitPopulateClosureAt: fs context: ctxVal compiledBlock: cbPtr copyCount: nc popReceiver: popRec inDepth: inDepth [

	| b tbaaHdr tbaaPay objPtr numSlots hdrWord cbOop cbHd naShift na numArgsSmi |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	objPtr := b intToPtr: fs type: LLVMType ptr.
	numSlots := nc + 4.
	hdrWord := ((numSlots bitShift: 56) bitOr: (3 bitShift: LLVMAOTFrameModel spurFormatShift))
		           bitOr: LLVMAOTFrameModel spurClassFullBlockClosureIndex.
	b store: (LLVMValue i64: hdrWord) to: objPtr align: 8 tbaa: tbaaHdr.
	b store: ctxVal to: (b gepI8: objPtr offset: 8) align: 8 tbaa: tbaaPay.

	cbOop := b ptrToInt: cbPtr type: LLVMType i64.
	b store: cbOop to: (b gepI8: objPtr offset: 16) align: 8 tbaa: tbaaPay.

	cbHd := b load: LLVMType i64 from: (b gepI8: cbPtr offset: 8) align: 8 tbaa: self module tbaaSpurMethodLiteralId.
	naShift := b lshr: cbHd by: (LLVMValue i64: LLVMAOTFrameModel spurMethodArgShift).
	na := b and: naShift and: (LLVMValue i64: 15).
	numArgsSmi := self emitTaggedSmiFromRawI64: na.
	b store: numArgsSmi to: (b gepI8: objPtr offset: 24) align: 8 tbaa: tbaaPay.

	popRec
		ifTrue: [
			0 to: nc do: [ :i |
				| elem |
				elem := self loadStackAt: inDepth - nc + i.
				b store: elem to: (b gepI8: objPtr offset: 32 + (i * 8)) align: 8 tbaa: tbaaPay ] ]
		ifFalse: [
			b store: self loadReceiver to: (b gepI8: objPtr offset: 32) align: 8 tbaa: tbaaPay.
			0 to: nc - 1 do: [ :i |
				| elem |
				elem := self loadStackAt: inDepth - nc + 1 + i.
				b store: elem to: (b gepI8: objPtr offset: 40 + (i * 8)) align: 8 tbaa: tbaaPay ] ]
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitScaledElementPtr: rPtr index0: idx0 shift: shiftInt [

	| elemTy |
	elemTy := shiftInt = 0
		          ifTrue: [ LLVMType i8 ]
		          ifFalse: [
			          shiftInt = 2
				          ifTrue: [ LLVMType i32 ]
				          ifFalse: [ LLVMType i64 ] ].
	^ LLVMAOTRuntimeABI
		  emitSpurPayloadElementPtr: rPtr
		  elementType: elemTy
		  index0: idx0
		  on: self builder
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitSpurNumSlotsForPtr: objPtr header64: hdr64Val [

	^ LLVMAOTRuntimeABI
		  emitSpurNumSlotsOn: self builder
		  function: self function
		  objectPtr: objPtr
		  header64: hdr64Val
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitTaggedCharFromRawI64: rawI64 [

	^ LLVMAOTRuntimeABI emitTaggedCharFromRawI64: rawI64 on: self builder
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitTaggedSmiFromRawI64: rawI64 [

	^ LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: rawI64 on: self builder
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitUnboxFloatInput: valVal knownType: valTypeOrNil allowSmi: allowSmiBool failBlock: failBlk [

	valTypeOrNil = 'SmallFloat64' ifTrue: [
		^ LLVMAOTRuntimeABI emitDecodeSmallFloat64On: self builder value: valVal ].
	(allowSmiBool and: [ valTypeOrNil = 'SmallInteger' ]) ifTrue: [
		| b kv |
		b := self builder.
		kv := b ashr: valVal by: (LLVMValue i64: 3).
		^ b sitofp: kv to: LLVMType double ].
	^ LLVMAOTRuntimeABI
		  emitIsBoxedFloatOn: self builder
		  function: self function
		  value: valVal
		  allowSmi: allowSmiBool
		  checkSmiExact: false
		  failBlock: failBlk
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> emitVerifiedLiteralPtrAt: litIdx prefix: prefixString failBlock: failBlk [
	"Load literal at litIdx, verify non-forwarded pointer, and return ptr positioned in verified block."

	| b curMethod mPtr litPtr litVal hdrBlk objPtr hdr32 notFwd okBlk |
	b := self builder.
	curMethod := self loadMethod.
	mPtr := b intToPtr: curMethod type: LLVMType ptr.
	litPtr := b gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: litIdx).
	litVal := b load: LLVMType i64 from: litPtr align: 8 tbaa: self module tbaaSpurMethodLiteralId.

	hdrBlk := self function appendBlock: prefixString , '_hdr'.
	self emitBranchIfPointer: litVal then: hdrBlk else: failBlk.

	b positionAtEnd: hdrBlk.
	objPtr := b intToPtr: litVal type: LLVMType ptr.
	hdr32 := self emitLoadHeader32FromPtr: objPtr.
	notFwd := self emitIsNotForwardedHeader32: hdr32.
	okBlk := self function appendBlock: prefixString , '_ok'.
	b condBrLikely: notFwd trueBlock: okBlk falseBlock: failBlk.

	b positionAtEnd: okBlk.
	^ objPtr
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitWordArrayAdoptIn: wordMissBlk wordCi: wordCi ci: ci header32: hdr32 prefix: prefixString wordBlock: wordBlk failBlock: failBlk [

	| b fn isUnres fmtChkBlk fmt fmtOff isWordFmt adoptBlk adopted adoptOk |
	b := self builder.
	fn := self function.
	b positionAtEnd: wordMissBlk.
	isUnres := b icmp: #eq lhs: wordCi rhs: (LLVMValue i32: -1).
	fmtChkBlk := fn appendBlock: prefixString , '_wfmt'.
	b condBrUnlikely: isUnres trueBlock: fmtChkBlk falseBlock: failBlk.

	b positionAtEnd: fmtChkBlk.
	fmt := b
		       and: (b lshr: hdr32 by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	fmtOff := b sub: fmt and: (LLVMValue i32: 10).
	isWordFmt := b icmp: #ule lhs: fmtOff rhs: (LLVMValue i32: 1).
	adoptBlk := fn appendBlock: prefixString , '_wadopt'.
	b condBrUnlikely: isWordFmt trueBlock: adoptBlk falseBlock: failBlk.

	b positionAtEnd: adoptBlk.
	LLVMAOTRuntimeABI declareTryAdoptWordCiOn: self module.
	adopted := b
		           call: 'llvmir_aot_try_adopt_word_ci'
		           returnType: LLVMType i32
		           args: {
				           self vmArg.
				           ci }
		           name: 'wadopt'.
	adoptOk := b icmp: #eq lhs: ci rhs: adopted.
	b condBrLikely: adoptOk trueBlock: wordBlk falseBlock: failBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> emitZeroBasedIndexFromSmi: smiVal [

	^ LLVMAOTRuntimeABI emitOneBasedSmiToZeroBasedIndex0: smiVal on: self builder
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> heapCollectionTypeNames [

	^ #( 'Array' 'ByteArray' 'ByteString' 'Float32Array' 'Float64Array' 'WordArray' )
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> isKnownHeapCollectionType: aTypeOrNil [

	aTypeOrNil ifNil: [ ^ false ].
	^ self heapCollectionTypeNames includes: aTypeOrNil asString
]

{ #category : 'private - heap' }
LLVMAOTCollectionAndClosureEmitter >> loadHotStateI32At: byteOffset [

	| b |
	b := self builder.
	^ b
		  load: LLVMType i32
		  from: (b gepI8: self vmArg offset: byteOffset)
		  align: 4
		  tbaa: self module tbaaVmHotStateId
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerAtPutSend: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rcvrTypeOrNil argTypes: argTypesArrayOrNil fallbackBlock: fallbackBlockOrNil [

	| b failBlk ixType valType vv ixv rv |
	b := self builder.
	failBlk := self resolveFailBlock: fallbackBlockOrNil for: ins depth: inDepth.
	ixType := self argTypeAt: 1 in: argTypesArrayOrNil.
	valType := self argTypeAt: 2 in: argTypesArrayOrNil.
	vv := self loadStackAt: inDepth.
	ixv := self loadStackAt: inDepth - 1.
	rv := self loadStackAt: inDepth - 2.

	(self isKnownHeapCollectionType: rcvrTypeOrNil) ifTrue: [
		^ self
			  lowerSpecializedAtPut: rcvrTypeOrNil asString
			  rcvr: rv
			  indexVal: ixv
			  indexType: ixType
			  storedVal: vv
			  valType: valType
			  inDepth: inDepth
			  nextBlock: nextBlk
			  failBlock: failBlk ].

	self
		lowerGenericAtPutRcvr: rv
		indexVal: ixv
		storedVal: vv
		valType: valType
		inDepth: inDepth
		nextBlock: nextBlk
		failBlock: failBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerAtSend: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rcvrTypeOrNil argTypes: argTypesArrayOrNil fallbackBlock: fallbackBlockOrNil [

	| failBlk ixType ixv rv |
	failBlk := self resolveFailBlock: fallbackBlockOrNil for: ins depth: inDepth.
	ixType := self argTypeAt: 1 in: argTypesArrayOrNil.
	ixv := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.

	(self isKnownHeapCollectionType: rcvrTypeOrNil) ifTrue: [
		^ self
			  lowerSpecializedAt: rcvrTypeOrNil asString
			  rcvr: rv
			  indexVal: ixv
			  indexType: ixType
			  inDepth: inDepth
			  nextBlock: nextBlk
			  failBlock: failBlk ].

	self
		lowerGenericAtRcvr: rv
		indexVal: ixv
		inDepth: inDepth
		nextBlock: nextBlk
		failBlock: failBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerGenericAtPutRcvr: rv indexVal: ixv storedVal: vv valType: valTypeOrNil inDepth: inDepth nextBlock: nextBlk failBlock: failBlk [

	| b hdrBlk rPtr hdr64 hdr32 ok mutBlk idx0 ci ns classBlocks |
	b := self builder.
	self emitCheckSmiValue: ixv knownType: nil label: 'gap' failBlock: failBlk.
	hdrBlk := self function appendBlock: 'gap_hdr'.
	self emitBranchIfPointer: rv then: hdrBlk else: failBlk.

	b positionAtEnd: hdrBlk.
	rPtr := b intToPtr: rv type: LLVMType ptr.
	hdr64 := self emitLoadHeader64FromPtr: rPtr.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	ok := b and: (self emitIsNotForwardedHeader32: hdr32) and: (self emitIsMutableHeader32: hdr32).
	mutBlk := self function appendBlock: 'gap_mut'.
	b condBrLikely: ok trueBlock: mutBlk falseBlock: failBlk.

	b positionAtEnd: mutBlk.
	idx0 := self emitZeroBasedIndexFromSmi: ixv.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ns := self emitSpurNumSlotsForPtr: rPtr header64: hdr64.
	classBlocks := self
		               emitGenericClassDispatchCi: ci
		               header32: hdr32
		               prefix: 'gap'
		               failBlock: failBlk.

	classBlocks keysAndValuesDo: [ :clsName :clsBlk |
		| len storedOk |
		b positionAtEnd: clsBlk.
		len := self emitCollectionLengthForType: clsName header64: hdr64 numSlots: ns.
		self emitBoundsCheck: idx0 length: len label: 'gap_inb_' , clsName failBlock: failBlk.
		storedOk := self
			            emitElementWriteForType: clsName
			            rcvrOop: rv
			            ptr: rPtr
			            header32: hdr32
			            index0: idx0
			            value: vv
			            valType: valTypeOrNil
			            failBlock: failBlk.
		storedOk ifTrue: [
			self store: vv toStackAt: inDepth - 2.
			b br: nextBlk ] ]
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerGenericAtRcvr: rv indexVal: ixv inDepth: inDepth nextBlock: nextBlk failBlock: failBlk [

	| b hdrBlk rPtr hdr64 hdr32 notFwd okBlk idx0 ci ns classBlocks |
	b := self builder.
	self emitCheckSmiValue: ixv knownType: nil label: 'gat' failBlock: failBlk.
	hdrBlk := self function appendBlock: 'gat_hdr'.
	self emitBranchIfPointer: rv then: hdrBlk else: failBlk.

	b positionAtEnd: hdrBlk.
	rPtr := b intToPtr: rv type: LLVMType ptr.
	hdr64 := self emitLoadHeader64FromPtr: rPtr.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	notFwd := self emitIsNotForwardedHeader32: hdr32.
	okBlk := self function appendBlock: 'gat_ok'.
	b condBrLikely: notFwd trueBlock: okBlk falseBlock: failBlk.

	b positionAtEnd: okBlk.
	idx0 := self emitZeroBasedIndexFromSmi: ixv.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ns := self emitSpurNumSlotsForPtr: rPtr header64: hdr64.
	classBlocks := self
		               emitGenericClassDispatchCi: ci
		               header32: hdr32
		               prefix: 'gat'
		               failBlock: failBlk.

	classBlocks keysAndValuesDo: [ :clsName :clsBlk |
		| len elem |
		b positionAtEnd: clsBlk.
		len := self emitCollectionLengthForType: clsName header64: hdr64 numSlots: ns.
		self emitBoundsCheck: idx0 length: len label: 'gat_inb_' , clsName failBlock: failBlk.
		elem := self emitElementReadForType: clsName objPtr: rPtr index0: idx0 failBlock: failBlk.
		self store: elem toStackAt: inDepth - 1.
		b br: nextBlk ]
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerGenericSizeRcvr: rv inDepth: inDepth nextBlock: nextBlk failBlock: failBlk [

	| b hdrBlk rPtr hdr64 hdr32 notFwd okBlk ci ns classBlocks |
	b := self builder.
	hdrBlk := self function appendBlock: 'gsz_hdr'.
	self emitBranchIfPointer: rv then: hdrBlk else: failBlk.

	b positionAtEnd: hdrBlk.
	rPtr := b intToPtr: rv type: LLVMType ptr.
	hdr64 := self emitLoadHeader64FromPtr: rPtr.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	notFwd := self emitIsNotForwardedHeader32: hdr32.
	okBlk := self function appendBlock: 'gsz_ok'.
	b condBrLikely: notFwd trueBlock: okBlk falseBlock: failBlk.

	b positionAtEnd: okBlk.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ns := self emitSpurNumSlotsForPtr: rPtr header64: hdr64.
	classBlocks := self
		               emitGenericClassDispatchCi: ci
		               header32: hdr32
		               prefix: 'gsz'
		               failBlock: failBlk.

	classBlocks keysAndValuesDo: [ :clsName :clsBlk |
		| len smi |
		b positionAtEnd: clsBlk.
		len := self emitCollectionLengthForType: clsName header64: hdr64 numSlots: ns.
		smi := self emitTaggedSmiFromRawI64: len.
		self store: smi toStackAt: inDepth.
		b br: nextBlk ]
]

{ #category : 'private - points' }
LLVMAOTCollectionAndClosureEmitter >> lowerMakePointSend: ins inDepth: inDepth nextBlock: nextBlk fallbackBlock: fallbackBlockOrNil [

	| b tbaaHdr tbaaPay failBlk y x phdr phdrOk chkBlk fs ptPtr |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	failBlk := self resolveFailBlock: fallbackBlockOrNil for: ins depth: inDepth.
	y := self loadStackAt: inDepth.
	x := self loadStackAt: inDepth - 1.

	phdr := b
		        load: LLVMType i64
		        from: (b gepI8: self vmArg offset: self targetLayout offPointHeader)
		        align: 8
		        tbaa: self module tbaaVmHotStateId.
	phdrOk := b icmp: #ne lhs: phdr rhs: (LLVMValue i64: 0).
	chkBlk := self function appendBlock: 'mp_chk'.
	b condBrLikely: phdrOk trueBlock: chkBlk falseBlock: failBlk.

	b positionAtEnd: chkBlk.
	self emitCheckPointCoord: x label: 'mpx' failBlock: failBlk.
	self emitCheckPointCoord: y label: 'mpy' failBlock: failBlk.

	fs := self emitEdenAllocBytes: 24 headroom: 0 labelPrefix: 'mp' failBlock: failBlk.
	ptPtr := b intToPtr: fs type: LLVMType ptr.
	b store: phdr to: ptPtr align: 8 tbaa: tbaaHdr.
	b store: x to: (b gepI8: ptPtr offset: 8) align: 8 tbaa: tbaaPay.
	b store: y to: (b gepI8: ptPtr offset: 16) align: 8 tbaa: tbaaPay.
	self store: fs toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - points' }
LLVMAOTCollectionAndClosureEmitter >> lowerPointCoordSend: ins isY: isYBool inDepth: inDepth nextBlock: nextBlk fallbackBlock: fallbackBlockOrNil [

	| b failBlk rv phdr phdrOk ptrOk ok0 chkBlk rPtr hdr32 notFwd ci pCi isPt okLd ldBlk slotOff coord |
	b := self builder.
	failBlk := self resolveFailBlock: fallbackBlockOrNil for: ins depth: inDepth.
	rv := self loadStackAt: inDepth.

	phdr := b
		        load: LLVMType i64
		        from: (b gepI8: self vmArg offset: self targetLayout offPointHeader)
		        align: 8
		        tbaa: self module tbaaVmHotStateId.
	phdrOk := b icmp: #ne lhs: phdr rhs: (LLVMValue i64: 0).
	ptrOk := b icmp: #eq lhs: (b and: rv and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask)) rhs: (LLVMValue i64: 0).
	ok0 := b and: phdrOk and: ptrOk.
	chkBlk := self function appendBlock: 'px_chk'.
	b condBrLikely: ok0 trueBlock: chkBlk falseBlock: failBlk.

	b positionAtEnd: chkBlk.
	rPtr := b intToPtr: rv type: LLVMType ptr.
	hdr32 := self emitLoadHeader32FromPtr: rPtr.
	notFwd := self emitIsNotForwardedHeader32: hdr32.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	pCi := b and: (b trunc: phdr to: LLVMType i32) and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	isPt := b icmp: #eq lhs: ci rhs: pCi.
	okLd := b and: notFwd and: isPt.
	ldBlk := self function appendBlock: 'px_ld'.
	b condBrLikely: okLd trueBlock: ldBlk falseBlock: failBlk.

	b positionAtEnd: ldBlk.
	slotOff := isYBool
		           ifTrue: [ 16 ]
		           ifFalse: [ 8 ].
	coord := b load: LLVMType i64 from: (b gepI8: rPtr offset: slotOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	self store: coord toStackAt: inDepth.
	b br: nextBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerSizeSend: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rcvrTypeOrNil fallbackBlock: fallbackBlockOrNil [

	| b failBlk rv |
	b := self builder.
	failBlk := self resolveFailBlock: fallbackBlockOrNil for: ins depth: inDepth.
	rv := self loadStackAt: inDepth.

	(self isKnownHeapCollectionType: rcvrTypeOrNil) ifTrue: [
		| rPtr hdr64 ns len smi |
		rPtr := b intToPtr: rv type: LLVMType ptr.
		hdr64 := self emitLoadHeader64FromPtr: rPtr.
		ns := self emitSpurNumSlotsForPtr: rPtr header64: hdr64.
		len := self emitCollectionLengthForType: rcvrTypeOrNil asString header64: hdr64 numSlots: ns.
		smi := self emitTaggedSmiFromRawI64: len.
		self store: smi toStackAt: inDepth.
		^ b br: nextBlk ].

	self lowerGenericSizeRcvr: rv inDepth: inDepth nextBlock: nextBlk failBlock: failBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerSpecializedAt: typeStr rcvr: rv indexVal: ixv indexType: ixTypeOrNil inDepth: inDepth nextBlock: nextBlk failBlock: failBlk [

	| b rPtr hdr64 ns len idx0 elem |
	b := self builder.
	self emitCheckSmiValue: ixv knownType: ixTypeOrNil label: 'sat' failBlock: failBlk.
	rPtr := b intToPtr: rv type: LLVMType ptr.
	hdr64 := self emitLoadHeader64FromPtr: rPtr.
	ns := self emitSpurNumSlotsForPtr: rPtr header64: hdr64.
	len := self emitCollectionLengthForType: typeStr header64: hdr64 numSlots: ns.
	idx0 := self emitZeroBasedIndexFromSmi: ixv.
	self emitBoundsCheck: idx0 length: len label: 'sat_inb' failBlock: failBlk.
	elem := self emitElementReadForType: typeStr objPtr: rPtr index0: idx0 failBlock: failBlk.
	self store: elem toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> lowerSpecializedAtPut: typeStr rcvr: rv indexVal: ixv indexType: ixTypeOrNil storedVal: vv valType: valTypeOrNil inDepth: inDepth nextBlock: nextBlk failBlock: failBlk [

	| b rPtr hdr64 hdr32 ns len mutBlk idx0 storedOk |
	b := self builder.
	(typeStr = 'Float64Array' and: [ valTypeOrNil = 'SmallInteger' ]) ifTrue: [
		^ b br: failBlk ].
	self emitCheckSmiValue: ixv knownType: ixTypeOrNil label: 'sap' failBlock: failBlk.
	rPtr := b intToPtr: rv type: LLVMType ptr.
	hdr64 := self emitLoadHeader64FromPtr: rPtr.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	mutBlk := self function appendBlock: 'sap_mut'.
	b condBrLikely: (self emitIsMutableHeader32: hdr32) trueBlock: mutBlk falseBlock: failBlk.

	b positionAtEnd: mutBlk.
	ns := self emitSpurNumSlotsForPtr: rPtr header64: hdr64.
	len := self emitCollectionLengthForType: typeStr header64: hdr64 numSlots: ns.
	idx0 := self emitZeroBasedIndexFromSmi: ixv.
	self emitBoundsCheck: idx0 length: len label: 'sap_inb' failBlock: failBlk.
	storedOk := self
		            emitElementWriteForType: typeStr
		            rcvrOop: rv
		            ptr: rPtr
		            header32: hdr32
		            index0: idx0
		            value: vv
		            valType: valTypeOrNil
		            failBlock: failBlk.
	storedOk ifTrue: [
		self store: vv toStackAt: inDepth - 2.
		b br: nextBlk ]
]

{ #category : 'private - collections' }
LLVMAOTCollectionAndClosureEmitter >> resolveFailBlock: fallbackBlockOrNil for: ins depth: inDepth [

	^ fallbackBlockOrNil ifNil: [ self bailBlockForPc: ins pc depth: inDepth ]
]

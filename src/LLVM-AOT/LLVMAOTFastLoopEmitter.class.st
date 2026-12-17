"
I emit inline, Reflectivity-safe, transactional fast-loop entry specializations for pure-Smalltalk SistaV1 methods inside `LLVMAOTSliceLowering`:
- `Collection>>#inject:into:` Pattern-1 zero-call register loop for binary SmallInteger leaf blocks (`acc + x`, `x + acc`, `acc - x`, `acc * x`, `x * acc`) with exact outer/inner `CompiledBlock` and `#value:value:` verification, pure `Array` guard, `256`-iteration `stackLimitPtr` heartbeat (`@llvmir_rt_aot_events`) + GC/safepoint reload, married/base-frame return guard, and clean overflow/custom-block rollback to `pc_0_entry`;
- `SequenceableCollection>>#do:` / `ArrayedCollection>>#do:` fast loop for 1-arg SmallInteger arithmetic accumulator blocks (`s := s + x`, `s := x + s`, `s := s - x`, `s := s * x`, `s := x * s`, `s := s + 1`) and trivial pure element-read blocks (`[:x | ]`, `[:x | x]`, `[:x | x + 1]`) with transactional commit, `256`-iteration heartbeat + reload, mid-loop yield to `pc_6_entry`, and entry fallback to `pc_0_entry`.

All helpers and guards are self-contained inline SSA IR using only `LLVMIRHotState` offsets and exported `LLVMOrcPlugin` runtime helpers (`llvmir_rt_aot_events`, `llvmir_rt_return`).
"
Class {
	#name : 'LLVMAOTFastLoopEmitter',
	#superclass : 'LLVMAOTEmitterBase',
	#instVars : [
		'hasFastLoop',
		'matchedPattern',
		'likelyWeightsId',
		'unlikelyWeightsId'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> injectIntoInnerBlockBytecodes [
	"Exact SistaV1 bytecodes of [:each | nextValue := binaryBlock value: nextValue value: each] in Collection>>#inject:into: across Pharo 12..15."

	^ #[ 65 251 0 2 64 160 252 0 2 94 ]
]

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> injectIntoMethodBytecodes [
	"Exact SistaV1 bytecodes of Collection>>#inject:into: across Pharo 12..15."

	^ #[ 231 1 210 64 253 0 2 76 65 66 249 0 2 123 216 251 0 2 92 ]
]

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> maxFastArraySlots [
	"Upper bound ensuring array length fits signed Spur64 SmallInteger and bounded fast-loop execution."

	^ 16r3FFFFFFF
]

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> sequenceableDoMethodBytecodes [
	"Exact SistaV1 bytecodes of SequenceableCollection>>#do: across Pharo 12..15."

	^ #[ 76 114 209 81 245 2 66 65 100 239 14 64 76 66 112 122 216 66 81 96 210 225 255 237 237 216 88 ]
]

{ #category : 'accessing' }
LLVMAOTFastLoopEmitter >> hasFastLoop [

	^ hasFastLoop == true
]

{ #category : 'initialization' }
LLVMAOTFastLoopEmitter >> initialize [

	super initialize.
	hasFastLoop := false.
	matchedPattern := nil
]

{ #category : 'testing' }
LLVMAOTFastLoopEmitter >> isInjectIntoCandidate [

	| m innerCb |
	m := self method.
	m selector == #inject:into: ifFalse: [ ^ false ].
	(self numArgs = 2 and: [ self numTemps = 3 ]) ifFalse: [ ^ false ].
	self decoder bytecodes = self class injectIntoMethodBytecodes ifFalse: [ ^ false ].
	m numLiterals >= 1 ifFalse: [ ^ false ].
	innerCb := m literalAt: 1.
	((innerCb respondsTo: #isCompiledBlock) and: [ innerCb isCompiledBlock ]) ifFalse: [ ^ false ].
	(innerCb numArgs = 1 and: [ innerCb numTemps = 3 and: [ innerCb primitive = 0 ] ]) ifFalse: [ ^ false ].
	(self bytecodesOfCompiledCode: innerCb) = self class injectIntoInnerBlockBytecodes ifFalse: [ ^ false ].
	(innerCb numLiterals >= 1 and: [ (innerCb literalAt: 1) == #value:value: ]) ifFalse: [ ^ false ].
	^ true
]

{ #category : 'testing' }
LLVMAOTFastLoopEmitter >> isSequenceableDoCandidate [

	| m |
	m := self method.
	m selector == #do: ifFalse: [ ^ false ].
	(self numArgs = 1 and: [ self numTemps = 3 ]) ifFalse: [ ^ false ].
	self decoder bytecodes = self class sequenceableDoMethodBytecodes ifFalse: [ ^ false ].
	m numLiterals >= 1 ifFalse: [ ^ false ].
	(m literalAt: 1) == #to:do: ifFalse: [ ^ false ].
	^ true
]

{ #category : 'accessing' }
LLVMAOTFastLoopEmitter >> matchedPattern [

	^ matchedPattern
]

{ #category : 'public' }
LLVMAOTFastLoopEmitter >> tryEmitEntryFastLoopFallbackTo: pc0Block [
	"If the current method matches an eligible fast-loop pattern, emit its guarded entry blocks
	falling back to `pc0Block` and answer the fast-loop entry `LLVMBasicBlock`. Otherwise answer nil."

	hasFastLoop := false.
	matchedPattern := nil.
	self isInjectIntoCandidate ifTrue: [
		hasFastLoop := true.
		matchedPattern := #injectInto.
		^ self emitInjectIntoFastLoopFallbackTo: pc0Block ].
	self isSequenceableDoCandidate ifTrue: [
		hasFastLoop := true.
		matchedPattern := #sequenceableDo.
		^ self emitSequenceableDoFastLoopFallbackTo: pc0Block ].
	^ nil
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> bytecodesOfCompiledCode: aCompiledCode [

	| s e bytes |
	s := aCompiledCode initialPC.
	e := aCompiledCode endPC.
	e < s ifTrue: [ ^ ByteArray new ].
	bytes := ByteArray new: e - s + 1.
	s to: e do: [ :idx | bytes at: idx - s + 1 put: (aCompiledCode at: idx) ].
	^ bytes
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitBranchWeightsLikely [

	^ likelyWeightsId ifNil: [
		  likelyWeightsId := self module addBranchWeightsLikely: 2000 unlikely: 1 ]
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitBranchWeightsUnlikely [

	^ unlikelyWeightsId ifNil: [
		  unlikelyWeightsId := self module addBranchWeightsLikely: 1 unlikely: 2000 ]
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitByteSymbolMatch: symOop string: targetString prefix: pfx failBlock: failBlk okBlock: okBlk [
	"Verify `symOop` is a ByteSymbol/ByteString with exact bytes `targetString`."

	| b targetBytes n hdrBlk sa sh sns fmt blen hok cmpBlk |
	b := self builder.
	targetBytes := targetString utf8Encoded.
	n := targetBytes size.
	n = 12 ifFalse: [ self error: 'Unsupported symbol match length ' , n asString ].

	hdrBlk := self function appendBlock: pfx , '_hdr'.
	self emitHeapPtrCheck: symOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	sa := b intToPtr: symOop type: LLVMType ptr.
	sh := b load: LLVMType i32 from: sa align: 4.
	sns := b load: LLVMType i8 from: (b gepI8: sa offset: 7) align: 1.
	fmt := b
		       and: (b lshr: sh by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	blen := b
		        sub: (b shl: (b zext: sns to: LLVMType i32) by: (LLVMValue i32: 3))
		        and: (b and: fmt and: (LLVMValue i32: 7)).
	hok := b
		       and: (b
				        and: (b icmp: #uge lhs: fmt rhs: (LLVMValue i32: 16))
				        and: (b icmp: #ule lhs: fmt rhs: (LLVMValue i32: 23)))
		       and: (b
				        and: (b icmp: #ne lhs: sns rhs: (LLVMValue i8: 255))
				        and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: n))).
	cmpBlk := self function appendBlock: pfx , '_cmp'.
	b condBr: hok then: cmpBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: cmpBlk.
	b
		condBr: (b
				 and: (b
						  icmp: #eq
						  lhs: (b load: LLVMType i64 from: (b gepI8: sa offset: 8) align: 1)
						  rhs: (LLVMValue i64: (self signedIntFromLEBytes: targetBytes start: 1 count: 8)))
				 and: (b
						  icmp: #eq
						  lhs: (b load: LLVMType i32 from: (b gepI8: sa offset: 16) align: 1)
						  rhs: (LLVMValue i32: (self signedIntFromLEBytes: targetBytes start: 9 count: 4))))
		then: okBlk
		else: failBlk
		branchWeights: self emitBranchWeightsLikely
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitCheckedSmiBinaryOpIsAdd: isAdd isSub: isSub acc: accVal elemOop: elemOop prefix: pfx [
	"Emit checked SmallInteger +, -, or * on tagged `accVal` and `elemOop`, returning `{ nextAcc. overflowI1 }`."

	| b fn e0 doAdd chkSub doSub doMul ovfJoin ova sa fa ovs ss fs araw ovm pm sm fm resPhi flPhi |
	b := self builder.
	fn := self function.
	e0 := b add: elemOop and: (LLVMValue i64: -1).

	doAdd := fn appendBlock: pfx , '_doadd'.
	chkSub := fn appendBlock: pfx , '_chksub'.
	doSub := fn appendBlock: pfx , '_dosub'.
	doMul := fn appendBlock: pfx , '_domul'.
	ovfJoin := fn appendBlock: pfx , '_ovf'.

	b condBr: isAdd then: doAdd else: chkSub branchWeights: self emitBranchWeightsLikely.
	b positionAtEnd: chkSub.
	b condBr: isSub then: doSub else: doMul branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: doAdd.
	ova := b saddWithOverflow: accVal and: e0.
	sa := b extractValue: ova index: 0.
	fa := b extractValue: ova index: 1.
	b br: ovfJoin.

	b positionAtEnd: doSub.
	ovs := b ssubWithOverflow: accVal and: e0.
	ss := b extractValue: ovs index: 0.
	fs := b extractValue: ovs index: 1.
	b br: ovfJoin.

	b positionAtEnd: doMul.
	araw := b ashr: accVal by: (LLVMValue i64: 3).
	ovm := b smulWithOverflow: araw and: e0.
	pm := b extractValue: ovm index: 0.
	sm := b or: pm and: (LLVMValue i64: 1).
	fm := b extractValue: ovm index: 1.
	b br: ovfJoin.

	b positionAtEnd: ovfJoin.
	resPhi := b phi: LLVMType i64 incoming: {
			          sa -> doAdd.
			          ss -> doSub.
			          sm -> doMul }.
	flPhi := b phi: LLVMType i1 incoming: {
			         fa -> doAdd.
			         fs -> doSub.
			         fm -> doMul }.
	^ { resPhi. flPhi }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitEventsHeartbeatCallAtPc: pcOffset methodValue: curMVal spPtr: spCheckPtr okBlock: okBlk bailBlock: bailBlk [
	"Poll `@llvmir_rt_aot_events` at `bcStart + pcOffset`; branch to `okBlk` on continue or return sentinel in `bailBlk`."

	| b evIp evRc evOk |
	b := self builder.
	evIp := b gepI8: (b intToPtr: curMVal type: LLVMType ptr) offset: self bcStart + pcOffset.
	evRc := b
		        call: 'llvmir_rt_aot_events'
		        returnType: LLVMType i32
		        args: {
				        self vmArg.
				        evIp.
				        spCheckPtr.
				        self fpArg.
				        curMVal.
				        (LLVMValue i32: self bcStart + pcOffset) }
		        name: 'evrc'.
	evOk := b icmp: #ne lhs: evRc rhs: (LLVMValue i32: 0).
	b condBr: evOk then: okBlk else: bailBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: bailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitFastLoopReturn: retVal atPc: retPc methodValue: curMethod prefix: pfx [
	"Return `retVal` directly on an unmarried non-base frame, or delegate to `llvmir_rt_return`."

	| b fn hcPtr hcByte callerFp isFast fastBlk slowBlk mPtr retIp retSp |
	b := self builder.
	fn := self function.
	LLVMAOTRuntimeABI declareReturnOn: self module.

	hcPtr := b gepI8: self fpArg offset: LLVMAOTFrameModel foxIFrameHasContextByteOffset.
	hcByte := b load: LLVMType i8 from: hcPtr align: 1.
	callerFp := b load: LLVMType ptr from: self fpArg align: 8.
	isFast := b
		          and: (b icmp: #eq lhs: hcByte rhs: (LLVMValue i8: 0))
		          and: (b icmp: #ne lhs: callerFp rhs: LLVMValue nullPtr).

	fastBlk := fn appendBlock: pfx , '_ret_fast'.
	slowBlk := fn appendBlock: pfx , '_ret_slow'.
	b condBr: isFast then: fastBlk else: slowBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: fastBlk.
	b ret: retVal.

	b positionAtEnd: slowBlk.
	self emitSpillTemps.
	(retPc > 0 and: [
		 (self lowering decoder byPc at: retPc ifAbsent: [ nil ])
			 ifNotNil: [ :ins | ins opcode = 92 ]
			 ifNil: [ false ] ])
		ifTrue: [
			b store: retVal to: (self stackSlotAt: 1) align: 8.
			retSp := self emitSpillStackDepth: 1 ]
		ifFalse: [ retSp := self spBasePtr ].
	mPtr := b intToPtr: curMethod type: LLVMType ptr.
	retIp := b gepI8: mPtr offset: self bcStart + retPc.
	b
		call: 'llvmir_rt_return'
		returnType: LLVMType void
		args: {
				self vmArg.
				retIp.
				retSp.
				self fpArg.
				curMethod.
				retVal.
				(LLVMValue i32: 0) }.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitHeapPtrCheck: anOop thenBlock: thenBlk failBlock: failBlk [

	| b tag isPtr |
	b := self builder.
	tag := b and: anOop and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	b condBr: isPtr then: thenBlk else: failBlk branchWeights: self emitBranchWeightsLikely
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitHeartbeatGateForIndex: idxVal spPtr: spCheckPtr prefix: pfx callBlock: callBlk bodyBlock: bodyBlk [
	"Check `(idx & 255) == 0 && idx ~= 0` and volatile `stackLimitPtr` before calling `@llvmir_rt_aot_events`."

	| b fn doHb hbBlk lim ovf |
	b := self builder.
	fn := self function.
	hbBlk := fn appendBlock: pfx , '_hb'.

	doHb := b
		        and: (b icmp: #ne lhs: idxVal rhs: (LLVMValue i64: 0))
		        and: (b icmp: #eq lhs: (b and: idxVal and: (LLVMValue i64: 255)) rhs: (LLVMValue i64: 0)).
	b condBr: doHb then: hbBlk else: bodyBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: hbBlk.
	ovf := LLVMAOTRuntimeABI
		       emitStackLimitOrWasmHeartbeatCheckOn: b
		       module: self module
		       layout: self targetLayout
		       spCur: spCheckPtr
		       limPtr: self vmLimPtr
		       decrement: 256.
	b condBr: ovf then: callBlk else: bodyBlk branchWeights: self emitBranchWeightsUnlikely.
	^ hbBlk
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitInnerCompiledBlockMatch10: cbOop expectedBytes: expectedByteArray prefix: pfx failBlock: failBlk okBlock: okBlk [
	"Verify `cbOop` is a SistaV1 CompiledBlock with `hasPrim == 0` and exact 10-byte bytecode sequence; answer its `ptr`."

	| b hdrBlk ca ch cns chd cfmt clen bcs blen ok cmpBlk bcPtr q0 h1 |
	b := self builder.
	expectedByteArray size = 10 ifFalse: [ self error: 'Expected 10-byte inner CompiledBlock' ].
	hdrBlk := self function appendBlock: pfx , '_hdr'.
	self emitHeapPtrCheck: cbOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	ca := b intToPtr: cbOop type: LLVMType ptr.
	ch := b load: LLVMType i32 from: ca align: 4.
	cns := b load: LLVMType i8 from: (b gepI8: ca offset: 7) align: 1.
	chd := b load: LLVMType i64 from: (b gepI8: ca offset: 8) align: 8.
	cfmt := b
		        and: (b lshr: ch by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		        and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	clen := b
		        sub: (b add: (b shl: (b zext: cns to: LLVMType i32) by: (LLVMValue i32: 3)) and: (LLVMValue i32: 8))
		        and: (b and: cfmt and: (LLVMValue i32: 7)).
	bcs := b
		       add: (b trunc: (b and: chd and: (LLVMValue i64: LLVMAOTFrameModel foxMethodHeaderMask)) to: LLVMType i32)
		       and: (LLVMValue i32: 16).
	blen := b sub: clen and: bcs.
	ok := b
		      and: (b
				       and: (b
						        and: (b icmp: #ne lhs: (b and: ch and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
						        and: (b icmp: #uge lhs: cfmt rhs: (LLVMValue i32: 24)))
				       and: (b
						        and: (b icmp: #slt lhs: chd rhs: (LLVMValue i64: 0))
						        and: (b icmp: #eq lhs: (b and: chd and: (LLVMValue i64: LLVMAOTFrameModel foxPrimitiveBit)) rhs: (LLVMValue i64: 0))))
		      and: (b
				       and: (b icmp: #ne lhs: cns rhs: (LLVMValue i8: 255))
				       and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: 10))).
	cmpBlk := self function appendBlock: pfx , '_cmp'.
	b condBr: ok then: cmpBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: cmpBlk.
	bcPtr := b gepI8: ca offset: (b zext: bcs to: LLVMType i64).
	q0 := b load: LLVMType i64 from: bcPtr align: 1.
	h1 := b load: LLVMType i16 from: (b gepI8: bcPtr offset: 8) align: 1.
	b
		condBr: (b
				 and: (b
						  icmp: #eq
						  lhs: q0
						  rhs: (LLVMValue i64: (self signedIntFromLEBytes: expectedByteArray start: 1 count: 8)))
				 and: (b
						  icmp: #eq
						  lhs: h1
						  rhs: (LLVMValue i16: (self signedIntFromLEBytes: expectedByteArray start: 9 count: 2))))
		then: okBlk
		else: failBlk
		branchWeights: self emitBranchWeightsLikely.
	^ ca
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitLoadObjectNumSlotsForPtr: objPtr ns8: ns8Val prefix: pfx [
	"Decode Spur64 slot count from `ns8Val` (or hidden overflow word at `[objPtr - 8]`)."

	| b fn isOv ovBlk smbBlk gotBlk abig asm |
	b := self builder.
	fn := self function.
	isOv := b icmp: #eq lhs: ns8Val rhs: (LLVMValue i8: 255).
	ovBlk := fn appendBlock: pfx , '_ovb'.
	smbBlk := fn appendBlock: pfx , '_smb'.
	gotBlk := fn appendBlock: pfx , '_got'.
	b condBr: isOv then: ovBlk else: smbBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: ovBlk.
	abig := b
		        and: (b load: LLVMType i64 from: (b gepI8: objPtr offset: -8) align: 8)
		        and: (LLVMValue i64: LLVMAOTFrameModel spurOverflowNumSlotsMask).
	b br: gotBlk.

	b positionAtEnd: smbBlk.
	asm := b zext: ns8Val to: LLVMType i64.
	b br: gotBlk.

	b positionAtEnd: gotBlk.
	^ b phi: LLVMType i64 incoming: {
			  abig -> ovBlk.
			  asm -> smbBlk }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitPureArrayCheckOn: arrOop prefix: pfx failBlock: failBlk [
	"Verify `arrOop` is a non-forwarded pure `Array` (format 2, classIndex == vm->aotArrayClassIdx)
	with bounded slot count. Returns `{ arrPtr. nsVal. expArrCi }`."

	| b fn hdrBlk aa ahdr ans8 expArrCi fmt ci ok ansBlk nsPhi lenOk okBlk |
	b := self builder.
	fn := self function.
	hdrBlk := fn appendBlock: pfx , '_ahdr'.
	self emitHeapPtrCheck: arrOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	aa := b intToPtr: arrOop type: LLVMType ptr.
	ahdr := b load: LLVMType i32 from: aa align: 4.
	ans8 := b load: LLVMType i8 from: (b gepI8: aa offset: 7) align: 1.
	expArrCi := b
		            load: LLVMType i32
		            from: (b gepI8: self vmArg offset: self targetLayout offAotArrayClassIdx)
		            align: 4.
	fmt := b
		       and: (b lshr: ahdr by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	ci := b and: ahdr and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ok := b
		      and: (b
				       and: (b icmp: #ne lhs: expArrCi rhs: (LLVMValue i32: -1))
				       and: (b icmp: #ne lhs: (b and: ahdr and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0)))
		      and: (b
				       and: (b icmp: #eq lhs: fmt rhs: (LLVMValue i32: 2))
				       and: (b icmp: #eq lhs: ci rhs: expArrCi)).
	ansBlk := fn appendBlock: pfx , '_ans'.
	b condBr: ok then: ansBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: ansBlk.
	nsPhi := self emitLoadObjectNumSlotsForPtr: aa ns8: ans8 prefix: pfx , '_a'.
	lenOk := b icmp: #ule lhs: nsPhi rhs: (LLVMValue i64: self class maxFastArraySlots).
	okBlk := fn appendBlock: pfx , '_aok'.
	b condBr: lenOk then: okBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: okBlk.
	^ { aa. nsPhi. expArrCi }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitReloadFrameMethodAndRcvrAndArgsCount: nArgs [
	"Reload current method, receiver, and the first `nArgs` frame arguments into local allocas after `@llvmir_rt_aot_events`."

	| b mRl rRl |
	b := self builder.
	mRl := b load: LLVMType i64 from: (b gepI8: self fpArg offset: LLVMAOTFrameModel foxMethod) align: 8.
	b store: mRl to: self methodSlot align: 8.
	rRl := b load: LLVMType i64 from: (b gepI8: self fpArg offset: LLVMAOTFrameModel foxIFReceiver) align: 8.
	b store: rRl to: self rcvrSlot align: 8.
	0 to: nArgs - 1 do: [ :i |
		| tRl |
		tRl := b
			       load: LLVMType i64
			       from: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: i numArgs: nArgs))
			       align: 8.
		self store: tRl toTempAt: i ].
	^ { mRl. rRl }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitReverifyPureArray: rcvrOop expectedCi: expArrCi expectedSlots: expectedNs prefix: pfx okBlock: okBlk failBlock: failBlk [
	"Re-check `rcvrOop` after a safepoint/preemption so `becomeForward:` cannot break bounds or element typing."

	| b fn hdrBlk aa ahdr ans8 fmt ci ok nsBlk nsPhi nsEq |
	b := self builder.
	fn := self function.
	hdrBlk := fn appendBlock: pfx , '_revhdr'.
	self emitHeapPtrCheck: rcvrOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	aa := b intToPtr: rcvrOop type: LLVMType ptr.
	ahdr := b load: LLVMType i32 from: aa align: 4.
	ans8 := b load: LLVMType i8 from: (b gepI8: aa offset: 7) align: 1.
	fmt := b
		       and: (b lshr: ahdr by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	ci := b and: ahdr and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ok := b
		      and: (b icmp: #ne lhs: (b and: ahdr and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
		      and: (b
				       and: (b icmp: #eq lhs: fmt rhs: (LLVMValue i32: 2))
				       and: (b icmp: #eq lhs: ci rhs: expArrCi)).
	nsBlk := fn appendBlock: pfx , '_revns'.
	b condBr: ok then: nsBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: nsBlk.
	nsPhi := self emitLoadObjectNumSlotsForPtr: aa ns8: ans8 prefix: pfx , '_rev'.
	nsEq := b icmp: #eq lhs: nsPhi rhs: expectedNs.
	b condBr: nsEq then: okBlk else: failBlk branchWeights: self emitBranchWeightsLikely
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitVerifyLeafClosureHeaderAndGetBlock: blkOop expectedNumArgs: expNargs minCopied: minNc maxCopied: maxNc fastFlags: ffVal prefix: pfx failBlock: failBlk [
	"Verify `blkOop` is a `FullBlockClosure` (ci 38) or `CleanBlockClosure` (ci == vm->cleanClosureClassIdx)
	with `aotFastFlags` permission for `expNargs`, `minNc <= copied <= maxNc`, and a valid SistaV1 CompiledBlock.
	Returns `{ blkPtr. blkNs32. cbPtr. bcs32. cbLen32 }`."

	| b fn clBlk ba bh bns bna ci isFcl fclOk cclCi isCcl cclOk clsOk naOk cbOop cbBlk cbPtr cbh cbns cbhd cbfmt okCbHeader nt nc cbLen bcs cbOk prepBlk |
	b := self builder.
	fn := self function.
	clBlk := fn appendBlock: pfx , '_cl'.
	self emitHeapPtrCheck: blkOop thenBlock: clBlk failBlock: failBlk.

	b positionAtEnd: clBlk.
	ba := b intToPtr: blkOop type: LLVMType ptr.
	bh := b load: LLVMType i32 from: ba align: 4.
	bns := b zext: (b load: LLVMType i8 from: (b gepI8: ba offset: 7) align: 1) to: LLVMType i32.
	bna := b load: LLVMType i64 from: (b gepI8: ba offset: 24) align: 8.
	cbOop := b load: LLVMType i64 from: (b gepI8: ba offset: 16) align: 8.

	ci := b and: bh and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	isFcl := b icmp: #eq lhs: ci rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassFullBlockClosureIndex).
	fclOk := b
		         and: isFcl
		         and: (b
				          icmp: #ne
				          lhs: (b and: ffVal and: (LLVMValue i32: (expNargs = 2 ifTrue: [ 4 ] ifFalse: [ 2 ])))
				          rhs: (LLVMValue i32: 0)).
	cclCi := b
		         load: LLVMType i32
		         from: (b gepI8: self vmArg offset: self targetLayout offCleanClosureClassIdx)
		         align: 4.
	isCcl := b
		         and: (b icmp: #ne lhs: cclCi rhs: (LLVMValue i32: 0))
		         and: (b icmp: #eq lhs: ci rhs: cclCi).
	cclOk := expNargs = 2
		         ifTrue: [
			         b
				         and: isCcl
				         and: (b icmp: #ne lhs: (b and: ffVal and: (LLVMValue i32: 128)) rhs: (LLVMValue i32: 0)) ]
		         ifFalse: [ isCcl ].
	clsOk := b or: fclOk and: cclOk.

	naOk := b icmp: #eq lhs: bna rhs: (LLVMValue i64: ((expNargs bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag)).
	cbBlk := fn appendBlock: pfx , '_cb'.
	b
		condBr: (b
				 and: (b and: clsOk and: naOk)
				 and: (b
						  and: (b
								   and: (b icmp: #uge lhs: bns rhs: (LLVMValue i32: 4 + minNc))
								   and: (b icmp: #ule lhs: bns rhs: (LLVMValue i32: 4 + maxNc)))
						  and: (b icmp: #eq lhs: (b and: cbOop and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask)) rhs: (LLVMValue i64: 0))))
		then: cbBlk
		else: failBlk
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: cbBlk.
	cbPtr := b intToPtr: cbOop type: LLVMType ptr.
	cbh := b load: LLVMType i32 from: cbPtr align: 4.
	cbns := b load: LLVMType i8 from: (b gepI8: cbPtr offset: 7) align: 1.
	cbhd := b load: LLVMType i64 from: (b gepI8: cbPtr offset: 8) align: 8.
	cbfmt := b
		         and: (b lshr: cbh by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		         and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	okCbHeader := b
		              and: (b
				               and: (b icmp: #ne lhs: (b and: cbh and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
				               and: (b icmp: #uge lhs: cbfmt rhs: (LLVMValue i32: 24)))
		              and: (b
				               and: (b icmp: #slt lhs: cbhd rhs: (LLVMValue i64: 0))
				               and: (b icmp: #eq lhs: (b and: cbhd and: (LLVMValue i64: LLVMAOTFrameModel foxPrimitiveBit)) rhs: (LLVMValue i64: 0))).

	nt := b trunc: (b and: (b lshr: cbhd by: (LLVMValue i64: 21)) and: (LLVMValue i64: 63)) to: LLVMType i32.
	nc := b sub: bns and: (LLVMValue i32: 4).
	cbLen := b
		         sub: (b add: (b shl: (b zext: cbns to: LLVMType i32) by: (LLVMValue i32: 3)) and: (LLVMValue i32: 8))
		         and: (b and: cbfmt and: (LLVMValue i32: 7)).
	bcs := b
		       add: (b trunc: (b and: cbhd and: (LLVMValue i64: LLVMAOTFrameModel foxMethodHeaderMask)) to: LLVMType i32)
		       and: (LLVMValue i32: 16).
	cbOk := b
		        and: (b and: okCbHeader and: (b icmp: #ne lhs: cbns rhs: (LLVMValue i8: 255)))
		        and: (b
				         and: (b icmp: #uge lhs: nt rhs: (b add: nc and: (LLVMValue i32: expNargs)))
				         and: (b icmp: #ule lhs: bcs rhs: cbLen)).
	prepBlk := fn appendBlock: pfx , '_prep'.
	b condBr: cbOk then: prepBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: prepBlk.
	^ { ba. bns. cbPtr. bcs. cbLen }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitVerifyMutableRemoteTempVector: tvOop minSlotIndex: riVal prefix: pfx okBlock: okBlk failBlock: failBlk [
	"Verify `tvOop` is a non-forwarded, mutable, non-PermSpace format-2 Array with `riVal < numSlots`."

	| b fn hdrBlk tPtr hdr32 ns8 fmt pstart ok nsChkBlk nsPhi inBounds |
	b := self builder.
	fn := self function.
	hdrBlk := fn appendBlock: pfx , '_hdr'.
	self emitHeapPtrCheck: tvOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	tPtr := b intToPtr: tvOop type: LLVMType ptr.
	hdr32 := b load: LLVMType i32 from: tPtr align: 4.
	ns8 := b load: LLVMType i8 from: (b gepI8: tPtr offset: 7) align: 1.
	fmt := b
		       and: (b lshr: hdr32 by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	pstart := b
		          load: LLVMType i64
		          from: (b gepI8: self vmArg offset: self targetLayout offPermSpaceStart)
		          align: 8.
	ok := b
		      and: (b
				       and: (b icmp: #ne lhs: (b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
				       and: (b icmp: #eq lhs: fmt rhs: (LLVMValue i32: 2)))
		      and: (b
				       and: (b icmp: #eq lhs: (b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurImmutableBit)) rhs: (LLVMValue i32: 0))
				       and: (b icmp: #ult lhs: tvOop rhs: pstart)).
	nsChkBlk := fn appendBlock: pfx , '_ns'.
	b condBr: ok then: nsChkBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: nsChkBlk.
	nsPhi := self emitLoadObjectNumSlotsForPtr: tPtr ns8: ns8 prefix: pfx , '_tv'.
	inBounds := b icmp: #ult lhs: (b zext: riVal to: LLVMType i64) rhs: nsPhi.
	b condBr: inBounds then: okBlk else: failBlk branchWeights: self emitBranchWeightsLikely
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> patchPhiLineAt: lineIdx inBlock: block reg: reg type: anLLVMType incoming: pairsArray [

	| line |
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
				        nextPutAll: pair value labelOperand;
				        nextPutAll: ' ]' ] ].
	block instructions at: lineIdx put: line
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> signedIntFromLEBytes: aByteArray start: oneBasedStart count: byteCount [

	| unsigned bitWidth signBit |
	unsigned := 0.
	0 to: byteCount - 1 do: [ :i |
		unsigned := unsigned bitOr: ((aByteArray at: oneBasedStart + i) bitShift: i * 8) ].
	bitWidth := byteCount * 8.
	signBit := 1 bitShift: bitWidth - 1.
	^ (unsigned bitAnd: signBit) ~= 0
		  ifTrue: [ unsigned - (1 bitShift: bitWidth) ]
		  ifFalse: [ unsigned ]
]

{ #category : 'private - inject:into:' }
LLVMAOTFastLoopEmitter >> emitInjectIntoFastLoopFallbackTo: pc0Block [
	"Emit Pattern-1 zero-call register fast loop for Collection>>#inject:into:."

	| guards |
	LLVMAOTRuntimeABI declareAotEventsOn: self module.
	guards := self emitInjectIntoGuardsFallbackTo: pc0Block.
	self emitInjectIntoRegisterLoopFrom: guards pc0Block: pc0Block.
	^ guards at: #entryBlk
]

{ #category : 'private - inject:into:' }
LLVMAOTFastLoopEmitter >> emitInjectIntoGuardsFallbackTo: pc0Block [
	"Guard aotFastFlags (bits 3 & 6), inner CompiledBlock & #value:value:, pure Array, SmallInteger init acc, and 2-arg binary Smi block."

	| b fn chkBlk litBlk litSymBlk arrBlk rcvr0 ff mPtr lit0 icbPtr icbLit0 arrInfo acc0 blk clInfo cbPtr bcs cbLen p1ChkBlk w0 isAdd isSub isMul patOk hdrBlk preEndBlk |
	b := self builder.
	fn := self function.
	chkBlk := fn appendBlock: 'fl_inj_chk'.
	litBlk := fn appendBlock: 'fl_inj_lit'.
	litSymBlk := fn appendBlock: 'fl_inj_lit_sym'.
	arrBlk := fn appendBlock: 'fl_inj_arr'.

	"1. Verify aotFastFlags: bit 1 (2 = FullBlockClosure>>#value:), bit 3 (8 = Array>>#do:) and bit 6 (64 = Array>>#at:/at:put:/size)."
	b positionAtEnd: chkBlk.
	ff := b
		      load: LLVMType i32
		      from: (b gepI8: self vmArg offset: self targetLayout offAotFastFlagsPtr)
		      align: 4.
	b
		condBr: (b icmp: #eq lhs: (b and: ff and: (LLVMValue i32: 74)) rhs: (LLVMValue i32: 74))
		then: litBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	"2. Verify outer literal 0 CompiledBlock and its literal 0 (#value:value:) dynamically."
	b positionAtEnd: litBlk.
	mPtr := b intToPtr: self methodArg type: LLVMType ptr.
	lit0 := b load: LLVMType i64 from: (b gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: 0)) align: 8.
	icbPtr := self
		          emitInnerCompiledBlockMatch10: lit0
		          expectedBytes: self class injectIntoInnerBlockBytecodes
		          prefix: 'fi_icb'
		          failBlock: pc0Block
		          okBlock: litSymBlk.

	b positionAtEnd: litSymBlk.
	icbLit0 := b load: LLVMType i64 from: (b gepI8: icbPtr offset: (LLVMAOTFrameModel literalByteOffset: 0)) align: 8.
	self
		emitByteSymbolMatch: icbLit0
		string: 'value:value:'
		prefix: 'fi_vv'
		failBlock: pc0Block
		okBlock: arrBlk.

	"3. Guard pure Array receiver, SmallInteger initial accumulator, and 2-arg leaf closure."
	b positionAtEnd: arrBlk.
	rcvr0 := self loadReceiver.
	arrInfo := self emitPureArrayCheckOn: rcvr0 prefix: 'fi' failBlock: pc0Block.
	acc0 := self loadTempAt: 0.
	blk := self loadTempAt: 1.
	p1ChkBlk := fn appendBlock: 'fl_inj_p1_chk'.
	b
		condBr: (b icmp: #ne lhs: (b and: acc0 and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0))
		then: p1ChkBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: p1ChkBlk.
	clInfo := self
		          emitVerifyLeafClosureHeaderAndGetBlock: blk
		          expectedNumArgs: 2
		          minCopied: 0
		          maxCopied: 2
		          fastFlags: ff
		          prefix: 'fi'
		          failBlock: pc0Block.
	cbPtr := clInfo third.
	bcs := clInfo fourth.
	cbLen := clInfo fifth.

	"4. Match exact 4-byte binary SmallInteger block: acc+x, x+acc, acc-x, acc*x, x*acc."
	w0 := b load: LLVMType i32 from: (b gepI8: cbPtr offset: (b zext: bcs to: LLVMType i64)) align: 1.
	isAdd := b
		         or: (b icmp: #eq lhs: w0 rhs: (LLVMValue i32: 1583366464))
		         and: (b icmp: #eq lhs: w0 rhs: (LLVMValue i32: 1583366209)).
	isSub := b icmp: #eq lhs: w0 rhs: (LLVMValue i32: 1583432000).
	isMul := b
		         or: (b icmp: #eq lhs: w0 rhs: (LLVMValue i32: 1583890752))
		         and: (b icmp: #eq lhs: w0 rhs: (LLVMValue i32: 1583890497)).
	patOk := b
		         and: (b icmp: #eq lhs: (b add: bcs and: (LLVMValue i32: 4)) rhs: cbLen)
		         and: (b or: (b or: isAdd and: isSub) and: isMul).

	hdrBlk := fn appendBlock: 'fl_inj_p1_hdr'.
	preEndBlk := b currentBlock.
	b condBr: patOk then: hdrBlk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	^ Dictionary new
		  at: #entryBlk put: chkBlk;
		  at: #preEndBlk put: preEndBlk;
		  at: #hdrBlk put: hdrBlk;
		  at: #rcvr0 put: rcvr0;
		  at: #expArrCi put: arrInfo third;
		  at: #nsVal put: arrInfo second;
		  at: #acc0 put: acc0;
		  at: #isAdd put: isAdd;
		  at: #isSub put: isSub;
		  yourself
]

{ #category : 'private - inject:into:' }
LLVMAOTFastLoopEmitter >> emitInjectIntoRegisterLoopFrom: guards pc0Block: pc0Block [
	"Emit Pattern-1 zero-call register loop for Collection>>#inject:into: with 256-iteration heartbeat and rollback."

	| b fn preEndBlk hdrBlk rcvr0 nsVal acc0 iPhi iPhiIdx accPhi accPhiIdx rcvrPhi rcvrPhiIdx curMPhi curMPhiIdx hb0Blk doneBlk hbCallBlk bodyBlk hbGateBlk hbOkBlk hbBailBlk rlPair reverifyOkBlk rcvrBody curMBody el arithBlk ovPair stepBlk i1 |
	b := self builder.
	fn := self function.
	preEndBlk := guards at: #preEndBlk.
	hdrBlk := guards at: #hdrBlk.
	rcvr0 := guards at: #rcvr0.
	nsVal := guards at: #nsVal.
	acc0 := guards at: #acc0.

	b positionAtEnd: hdrBlk.
	iPhi := b phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> preEndBlk }.
	iPhiIdx := hdrBlk instructions size.
	accPhi := b phi: LLVMType i64 incoming: { acc0 -> preEndBlk }.
	accPhiIdx := hdrBlk instructions size.
	rcvrPhi := b phi: LLVMType i64 incoming: { rcvr0 -> preEndBlk }.
	rcvrPhiIdx := hdrBlk instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> preEndBlk }.
	curMPhiIdx := hdrBlk instructions size.

	hb0Blk := fn appendBlock: 'fl_inj_p1_hb0'.
	doneBlk := fn appendBlock: 'fl_inj_p1_done'.
	b
		condBr: (b icmp: #ult lhs: iPhi rhs: nsVal)
		then: hb0Blk
		else: doneBlk
		branchWeights: self emitBranchWeightsLikely.

	hbCallBlk := fn appendBlock: 'fl_inj_p1_hb_call'.
	bodyBlk := fn appendBlock: 'fl_inj_p1_body'.
	b positionAtEnd: hb0Blk.
	hbGateBlk := self
		             emitHeartbeatGateForIndex: iPhi
		             spPtr: self spBasePtr
		             prefix: 'fip'
		             callBlock: hbCallBlk
		             bodyBlock: bodyBlk.

	hbOkBlk := fn appendBlock: 'fl_inj_p1_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_inj_p1_hb_bail'.
	b positionAtEnd: hbCallBlk.
	self emitSpillTemps.
	self
		emitEventsHeartbeatCallAtPc: 0
		methodValue: curMPhi
		spPtr: self spBasePtr
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	reverifyOkBlk := fn appendBlock: 'fl_inj_p1_rev_ok'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 2.
	self
		emitReverifyPureArray: rlPair second
		expectedCi: (guards at: #expArrCi)
		expectedSlots: nsVal
		prefix: 'fip'
		okBlock: reverifyOkBlk
		failBlock: pc0Block.

	b positionAtEnd: reverifyOkBlk.
	b br: bodyBlk.

	b positionAtEnd: bodyBlk.
	rcvrBody := b phi: LLVMType i64 incoming: {
			            rcvrPhi -> hb0Blk.
			            rcvrPhi -> hbGateBlk.
			            rlPair second -> reverifyOkBlk }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> hbGateBlk.
			            rlPair first -> reverifyOkBlk }.
	el := b
		      load: LLVMType i64
		      from: (b gepI8: (b intToPtr: rcvrBody type: LLVMType ptr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8.
	arithBlk := fn appendBlock: 'fl_inj_p1_arith'.
	b
		condBr: (b icmp: #ne lhs: (b and: el and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0))
		then: arithBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: arithBlk.
	ovPair := self
		          emitCheckedSmiBinaryOpIsAdd: (guards at: #isAdd)
		          isSub: (guards at: #isSub)
		          acc: accPhi
		          elemOop: el
		          prefix: 'fip'.
	stepBlk := fn appendBlock: 'fl_inj_p1_step'.
	b condBr: ovPair second then: pc0Block else: stepBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	i1 := b addNuw: iPhi and: (LLVMValue i64: 1).
	b br: hdrBlk.

	self patchPhiLineAt: iPhiIdx inBlock: hdrBlk reg: iPhi type: LLVMType i64 incoming: {
			(LLVMValue i64: 0) -> preEndBlk.
			i1 -> stepBlk }.
	self patchPhiLineAt: accPhiIdx inBlock: hdrBlk reg: accPhi type: LLVMType i64 incoming: {
			acc0 -> preEndBlk.
			ovPair first -> stepBlk }.
	self patchPhiLineAt: rcvrPhiIdx inBlock: hdrBlk reg: rcvrPhi type: LLVMType i64 incoming: {
			rcvr0 -> preEndBlk.
			rcvrBody -> stepBlk }.
	self patchPhiLineAt: curMPhiIdx inBlock: hdrBlk reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> preEndBlk.
			curMBody -> stepBlk }.

	b positionAtEnd: doneBlk.
	self emitFastLoopReturn: accPhi atPc: 18 methodValue: curMPhi prefix: 'fip'
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitDoAccumHeartbeatAtIndex: iPhi spec: spec [
	"Emit 256-iteration heartbeat call + GC/safepoint reload & re-verification for SequenceableCollection>>#do: accumulator loop.
	Returns `{ hbGateBlk. reverifyOkBlk. mRl. rRl. tvRl }`."

	| b fn hbCallBlk hbOkBlk hbBailBlk nsSmi i1Smi revFailBlk reverifyTvBlk reverifyOkBlk rlPair tvRl |
	b := self builder.
	fn := self function.
	hbCallBlk := fn appendBlock: 'fl_do_p2_hb_call'.
	hbOkBlk := fn appendBlock: 'fl_do_p2_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_do_p2_hb_bail'.

	b positionAtEnd: (spec at: #hb0Blk).
	spec at: #hbGateBlk put: (self
			 emitHeartbeatGateForIndex: iPhi
			 spPtr: (b gepI8: self spBasePtr offset: -8)
			 prefix: 'fdp'
			 callBlock: hbCallBlk
			 bodyBlock: (spec at: #bodyBlk)).

	b positionAtEnd: hbCallBlk.
	b
		store: (spec at: #accPhi)
		to: (b gepI8: (b intToPtr: (spec at: #tvPhi) type: LLVMType ptr) offset: (spec at: #riOff))
		align: 8.
	nsSmi := spec at: #nsSmi.
	i1Smi := b or: (b shl: (b addNuw: iPhi and: (LLVMValue i64: 1)) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	b store: nsSmi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 1 numArgs: 1)) align: 8.
	b store: i1Smi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 2 numArgs: 1)) align: 8.
	b store: (LLVMValue i64: 9) to: (b gepI8: self spBasePtr offset: -8) align: 8.
	self
		emitEventsHeartbeatCallAtPc: 6
		methodValue: (spec at: #curMPhi)
		spPtr: (b gepI8: self spBasePtr offset: -8)
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	reverifyTvBlk := fn appendBlock: 'fl_do_p2_rev_tv'.
	reverifyOkBlk := fn appendBlock: 'fl_do_p2_rev_ok'.
	revFailBlk := fn appendBlock: 'fl_do_p2_rev_fail'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 1.
	tvRl := b
		        load: LLVMType i64
		        from: (b gepI8: (b intToPtr: (self loadTempAt: 0) type: LLVMType ptr) offset: (spec at: #tvOff))
		        align: 8.
	self
		emitReverifyPureArray: rlPair second
		expectedCi: (spec at: #expArrCi)
		expectedSlots: (spec at: #nsVal)
		prefix: 'fdp_r'
		okBlock: reverifyTvBlk
		failBlock: revFailBlk.

	b positionAtEnd: reverifyTvBlk.
	self
		emitVerifyMutableRemoteTempVector: tvRl
		minSlotIndex: (spec at: #riVal)
		prefix: 'fdp_tv'
		okBlock: reverifyOkBlk
		failBlock: revFailBlk.

	b positionAtEnd: revFailBlk.
	self emitDoYieldStateToPc6: (spec at: #pc6Blk) nsSmi: nsSmi indexSmi: i1Smi.

	b positionAtEnd: reverifyOkBlk.
	b br: (spec at: #bodyBlk).
	^ { rlPair first. rlPair second. tvRl. reverifyOkBlk }
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitDoAccumLoopFrom: spec [
	"Emit transactional Pattern-2 register accumulator loop for SequenceableCollection>>#do:
	with 256-iteration heartbeat, GC/safepoint reload, and mid-loop yield to `pc_6_entry`."

	| b fn preEndBlk pc6Blk nsVal nsSmi riOff hdrBlk iPhi iPhiIdx accPhi accPhiIdx rcvrPhi rcvrPhiIdx tvPhi tvPhiIdx curMPhi curMPhiIdx hb0Blk doneBlk bodyBlk hbInfo rcvrBody curMBody tvBody el useElem arithBlk rhsOop ovPair stepBlk yieldBlk i1 i1Smi |
	b := self builder.
	fn := self function.
	preEndBlk := spec at: #preEndBlk.
	pc6Blk := self pcEntryBlockAt: 6.
	nsVal := spec at: #nsVal.
	riOff := b add: (b shl: (b zext: (spec at: #riVal) to: LLVMType i64) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8).
	nsSmi := b or: (b shl: nsVal by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).

	hdrBlk := fn appendBlock: 'fl_do_p2_hdr'.
	b br: hdrBlk.

	b positionAtEnd: hdrBlk.
	iPhi := b phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> preEndBlk }.
	iPhiIdx := hdrBlk instructions size.
	accPhi := b phi: LLVMType i64 incoming: { (spec at: #acc0) -> preEndBlk }.
	accPhiIdx := hdrBlk instructions size.
	rcvrPhi := b phi: LLVMType i64 incoming: { (spec at: #rcvr0) -> preEndBlk }.
	rcvrPhiIdx := hdrBlk instructions size.
	tvPhi := b phi: LLVMType i64 incoming: { (spec at: #tv0) -> preEndBlk }.
	tvPhiIdx := hdrBlk instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> preEndBlk }.
	curMPhiIdx := hdrBlk instructions size.

	hb0Blk := fn appendBlock: 'fl_do_p2_hb0'.
	doneBlk := fn appendBlock: 'fl_do_p2_done'.
	bodyBlk := fn appendBlock: 'fl_do_p2_body'.
	b condBr: (b icmp: #ult lhs: iPhi rhs: nsVal) then: hb0Blk else: doneBlk branchWeights: self emitBranchWeightsLikely.

	spec
		at: #hb0Blk put: hb0Blk;
		at: #bodyBlk put: bodyBlk;
		at: #pc6Blk put: pc6Blk;
		at: #accPhi put: accPhi;
		at: #tvPhi put: tvPhi;
		at: #curMPhi put: curMPhi;
		at: #riOff put: riOff;
		at: #nsSmi put: nsSmi.
	hbInfo := self emitDoAccumHeartbeatAtIndex: iPhi spec: spec.

	b positionAtEnd: bodyBlk.
	rcvrBody := b phi: LLVMType i64 incoming: {
			            rcvrPhi -> hb0Blk.
			            rcvrPhi -> (spec at: #hbGateBlk).
			            hbInfo second -> hbInfo fourth }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> (spec at: #hbGateBlk).
			            hbInfo first -> hbInfo fourth }.
	tvBody := b phi: LLVMType i64 incoming: {
			          tvPhi -> hb0Blk.
			          tvPhi -> (spec at: #hbGateBlk).
			          hbInfo third -> hbInfo fourth }.

	el := b
		      load: LLVMType i64
		      from: (b gepI8: (b intToPtr: rcvrBody type: LLVMType ptr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8.
	useElem := b
		           or: (spec at: #isConstOne)
		           and: (b icmp: #ne lhs: (b and: el and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0)).
	arithBlk := fn appendBlock: 'fl_do_p2_arith'.
	yieldBlk := fn appendBlock: 'fl_do_p2_yield'.
	b condBr: useElem then: arithBlk else: yieldBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: arithBlk.
	rhsOop := b select: (spec at: #isConstOne) then: (LLVMValue i64: 9) else: el.
	ovPair := self
		          emitCheckedSmiBinaryOpIsAdd: (spec at: #isAdd)
		          isSub: (spec at: #isSub)
		          acc: accPhi
		          elemOop: rhsOop
		          prefix: 'fdp'.
	stepBlk := fn appendBlock: 'fl_do_p2_step'.
	b condBr: ovPair second then: yieldBlk else: stepBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	i1 := b addNuw: iPhi and: (LLVMValue i64: 1).
	b br: hdrBlk.

	self patchPhiLineAt: iPhiIdx inBlock: hdrBlk reg: iPhi type: LLVMType i64 incoming: {
			(LLVMValue i64: 0) -> preEndBlk.
			i1 -> stepBlk }.
	self patchPhiLineAt: accPhiIdx inBlock: hdrBlk reg: accPhi type: LLVMType i64 incoming: {
			(spec at: #acc0) -> preEndBlk.
			ovPair first -> stepBlk }.
	self patchPhiLineAt: rcvrPhiIdx inBlock: hdrBlk reg: rcvrPhi type: LLVMType i64 incoming: {
			(spec at: #rcvr0) -> preEndBlk.
			rcvrBody -> stepBlk }.
	self patchPhiLineAt: tvPhiIdx inBlock: hdrBlk reg: tvPhi type: LLVMType i64 incoming: {
			(spec at: #tv0) -> preEndBlk.
			tvBody -> stepBlk }.
	self patchPhiLineAt: curMPhiIdx inBlock: hdrBlk reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> preEndBlk.
			curMBody -> stepBlk }.

	b positionAtEnd: yieldBlk.
	b store: accPhi to: (b gepI8: (b intToPtr: tvBody type: LLVMType ptr) offset: riOff) align: 8.
	i1Smi := b or: (b shl: (b addNuw: iPhi and: (LLVMValue i64: 1)) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	self emitDoYieldStateToPc6: pc6Blk nsSmi: nsSmi indexSmi: i1Smi.

	b positionAtEnd: doneBlk.
	b store: accPhi to: (b gepI8: (b intToPtr: tvPhi type: LLVMType ptr) offset: riOff) align: 8.
	self emitFastLoopReturn: rcvrPhi atPc: 26 methodValue: curMPhi prefix: 'fdp'
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitDoAccumMatchAndInitFrom: p2ChkBlk blkNs: blkNs blkPtr: blkPtr bcPtr: bcPtr arrInfo: arrInfo rcvr0: rcvr0 pc0Block: pc0Block [
	"Match 9-byte Pattern-2 remote-temp accumulator block and emit loop if matched."

	| b fn w0 b0 b1 b2 b3 b4 b5 b6 b7 b8 isFormA isFormB riVal tiVal isAdd isSub opOk retOk formOk p2InitBlk tvOff tv0 tvReadyBlk acc0 accReadyBlk spec |
	b := self builder.
	fn := self function.
	b positionAtEnd: p2ChkBlk.
	w0 := b load: LLVMType i32 from: bcPtr align: 1.
	b4 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 4) align: 1) to: LLVMType i32.
	b5 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 5) align: 1) to: LLVMType i32.
	b6 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 6) align: 1) to: LLVMType i32.
	b7 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 7) align: 1) to: LLVMType i32.
	b8 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 8) align: 1) to: LLVMType i32.
	b0 := b and: w0 and: (LLVMValue i32: 255).
	b1 := b and: (b lshr: w0 by: (LLVMValue i32: 8)) and: (LLVMValue i32: 255).
	b2 := b and: (b lshr: w0 by: (LLVMValue i32: 16)) and: (LLVMValue i32: 255).
	b3 := b and: (b lshr: w0 by: (LLVMValue i32: 24)) and: (LLVMValue i32: 255).

	isFormA := b
		           and: (b icmp: #eq lhs: b0 rhs: (LLVMValue i32: 251))
		           and: (b or: (b icmp: #eq lhs: b3 rhs: (LLVMValue i32: 64)) and: (b icmp: #eq lhs: b3 rhs: (LLVMValue i32: 81))).
	isFormB := b
		           and: (b icmp: #eq lhs: b0 rhs: (LLVMValue i32: 64))
		           and: (b icmp: #eq lhs: b1 rhs: (LLVMValue i32: 251)).

	riVal := b select: isFormA then: b1 else: b2.
	tiVal := b select: isFormA then: b2 else: b3.
	isAdd := b icmp: #eq lhs: b4 rhs: (LLVMValue i32: 96).
	isSub := b and: isFormA and: (b icmp: #eq lhs: b4 rhs: (LLVMValue i32: 97)).
	opOk := b or: (b or: isAdd and: isSub) and: (b icmp: #eq lhs: b4 rhs: (LLVMValue i32: 104)).
	retOk := b
		         or: (b and: (b icmp: #eq lhs: b5 rhs: (LLVMValue i32: 253)) and: (b icmp: #eq lhs: b8 rhs: (LLVMValue i32: 93)))
		         and: (b and: (b icmp: #eq lhs: b5 rhs: (LLVMValue i32: 252)) and: (b icmp: #eq lhs: b8 rhs: (LLVMValue i32: 94))).
	formOk := b
		          and: (b and: (b or: isFormA and: isFormB) and: opOk)
		          and: (b
				           and: (b and: (b icmp: #eq lhs: b6 rhs: riVal) and: (b icmp: #eq lhs: b7 rhs: tiVal))
				           and: (b
						            and: retOk
						            and: (b
								             and: (b icmp: #uge lhs: tiVal rhs: (LLVMValue i32: 1))
								             and: (b icmp: #ule lhs: tiVal rhs: (b sub: blkNs and: (LLVMValue i32: 4)))))).

	p2InitBlk := fn appendBlock: 'fl_do_p2_init'.
	b condBr: formOk then: p2InitBlk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: p2InitBlk.
	tvOff := b add: (b shl: (b zext: tiVal to: LLVMType i64) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 32).
	tv0 := b load: LLVMType i64 from: (b gepI8: blkPtr offset: tvOff) align: 8.
	tvReadyBlk := fn appendBlock: 'fl_do_p2_tv_ok'.
	self emitVerifyMutableRemoteTempVector: tv0 minSlotIndex: riVal prefix: 'fd_tv0' okBlock: tvReadyBlk failBlock: pc0Block.

	b positionAtEnd: tvReadyBlk.
	acc0 := b
		        load: LLVMType i64
		        from: (b gepI8: (b intToPtr: tv0 type: LLVMType ptr) offset: (b add: (b shl: (b zext: riVal to: LLVMType i64) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		        align: 8.
	accReadyBlk := fn appendBlock: 'fl_do_p2_ready'.
	b
		condBr: (b icmp: #ne lhs: (b and: acc0 and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0))
		then: accReadyBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: accReadyBlk.
	spec := Dictionary new.
	spec
		at: #preEndBlk put: b currentBlock;
		at: #rcvr0 put: rcvr0;
		at: #expArrCi put: arrInfo third;
		at: #nsVal put: arrInfo second;
		at: #tvOff put: tvOff;
		at: #tv0 put: tv0;
		at: #acc0 put: acc0;
		at: #riVal put: riVal;
		at: #isConstOne put: (b select: isFormA then: (b icmp: #eq lhs: b3 rhs: (LLVMValue i32: 81)) else: (LLVMValue i1: false));
		at: #isAdd put: isAdd;
		at: #isSub put: isSub.
	self emitDoAccumLoopFrom: spec
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitDoPureReadLoopFrom: preEndBlk rcvr0: rcvr0 expArrCi: expArrCi nsVal: nsVal checkPlusOneI1: checkPlusOne [
	"Emit fast loop for trivial 1-arg pure element-read / no-op blocks: `[:x | ]`, `[:x | x]`, `[:x | x + 1]`."

	| b fn pc6Blk nsSmi hdrBlk iPhi iPhiIdx rcvrPhi rcvrPhiIdx curMPhi curMPhiIdx hb0Blk doneBlk hbCallBlk bodyBlk hbGateBlk hbOkBlk hbBailBlk rlPair reverifyOkBlk revFailBlk rcvrBody curMBody checkBlk el stepBlk yieldBlk i1 i1Smi ovRes ovFl |
	b := self builder.
	fn := self function.
	pc6Blk := self pcEntryBlockAt: 6.
	nsSmi := b or: (b shl: nsVal by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).

	hdrBlk := fn appendBlock: 'fl_do_pr_hdr'.
	b br: hdrBlk.

	b positionAtEnd: hdrBlk.
	iPhi := b phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> preEndBlk }.
	iPhiIdx := hdrBlk instructions size.
	rcvrPhi := b phi: LLVMType i64 incoming: { rcvr0 -> preEndBlk }.
	rcvrPhiIdx := hdrBlk instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> preEndBlk }.
	curMPhiIdx := hdrBlk instructions size.

	hb0Blk := fn appendBlock: 'fl_do_pr_hb0'.
	doneBlk := fn appendBlock: 'fl_do_pr_done'.
	b condBr: (b icmp: #ult lhs: iPhi rhs: nsVal) then: hb0Blk else: doneBlk branchWeights: self emitBranchWeightsLikely.

	hbCallBlk := fn appendBlock: 'fl_do_pr_hb_call'.
	bodyBlk := fn appendBlock: 'fl_do_pr_body'.
	b positionAtEnd: hb0Blk.
	hbGateBlk := self
		             emitHeartbeatGateForIndex: iPhi
		             spPtr: (b gepI8: self spBasePtr offset: -8)
		             prefix: 'fdpr'
		             callBlock: hbCallBlk
		             bodyBlock: bodyBlk.

	hbOkBlk := fn appendBlock: 'fl_do_pr_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_do_pr_hb_bail'.
	b positionAtEnd: hbCallBlk.
	i1Smi := b or: (b shl: (b addNuw: iPhi and: (LLVMValue i64: 1)) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	b store: nsSmi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 1 numArgs: 1)) align: 8.
	b store: i1Smi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 2 numArgs: 1)) align: 8.
	b store: (LLVMValue i64: 9) to: (b gepI8: self spBasePtr offset: -8) align: 8.
	self
		emitEventsHeartbeatCallAtPc: 6
		methodValue: curMPhi
		spPtr: (b gepI8: self spBasePtr offset: -8)
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	reverifyOkBlk := fn appendBlock: 'fl_do_pr_rev_ok'.
	revFailBlk := fn appendBlock: 'fl_do_pr_rev_fail'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 1.
	self
		emitReverifyPureArray: rlPair second
		expectedCi: expArrCi
		expectedSlots: nsVal
		prefix: 'fdpr_r'
		okBlock: reverifyOkBlk
		failBlock: revFailBlk.

	b positionAtEnd: revFailBlk.
	self emitDoYieldStateToPc6: pc6Blk nsSmi: nsSmi indexSmi: i1Smi.

	b positionAtEnd: reverifyOkBlk.
	b br: bodyBlk.

	b positionAtEnd: bodyBlk.
	rcvrBody := b phi: LLVMType i64 incoming: {
			            rcvrPhi -> hb0Blk.
			            rcvrPhi -> hbGateBlk.
			            rlPair second -> reverifyOkBlk }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> hbGateBlk.
			            rlPair first -> reverifyOkBlk }.
	checkBlk := fn appendBlock: 'fl_do_pr_chk1'.
	stepBlk := fn appendBlock: 'fl_do_pr_step'.
	yieldBlk := fn appendBlock: 'fl_do_pr_yield'.
	b condBr: checkPlusOne then: checkBlk else: stepBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: checkBlk.
	el := b
		      load: LLVMType i64
		      from: (b gepI8: (b intToPtr: rcvrBody type: LLVMType ptr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8.
	ovRes := b saddWithOverflow: el and: (LLVMValue i64: 8).
	ovFl := b extractValue: ovRes index: 1.
	b
		condBr: (b
				 and: (b icmp: #ne lhs: (b and: el and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0))
				 and: (b xor: ovFl and: (LLVMValue i1: true)))
		then: stepBlk
		else: yieldBlk
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: yieldBlk.
	self
		emitDoYieldStateToPc6: pc6Blk
		nsSmi: nsSmi
		indexSmi: (b or: (b shl: (b addNuw: iPhi and: (LLVMValue i64: 1)) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1)).

	b positionAtEnd: stepBlk.
	i1 := b addNuw: iPhi and: (LLVMValue i64: 1).
	b br: hdrBlk.

	self patchPhiLineAt: iPhiIdx inBlock: hdrBlk reg: iPhi type: LLVMType i64 incoming: {
			(LLVMValue i64: 0) -> preEndBlk.
			i1 -> stepBlk }.
	self patchPhiLineAt: rcvrPhiIdx inBlock: hdrBlk reg: rcvrPhi type: LLVMType i64 incoming: {
			rcvr0 -> preEndBlk.
			rcvrBody -> stepBlk }.
	self patchPhiLineAt: curMPhiIdx inBlock: hdrBlk reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> preEndBlk.
			curMBody -> stepBlk }.

	b positionAtEnd: doneBlk.
	self emitFastLoopReturn: rcvrPhi atPc: 26 methodValue: curMPhi prefix: 'fdpr'
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitDoYieldStateToPc6: pc6Blk nsSmi: nsSmi indexSmi: i1Smi [
	"Spill `SequenceableCollection>>#do:` loop temps & stack slot 1 for `pc_6_entry` resume and branch."

	self store: nsSmi toTempAt: 1.
	self store: i1Smi toTempAt: 2.
	self store: (LLVMValue i64: 9) toStackAt: 1.
	self builder br: pc6Blk
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitSequenceableDoFastLoopFallbackTo: pc0Block [
	"Emit fast-loop specialization for SequenceableCollection>>#do: / ArrayedCollection>>#do:."

	| b fn chkBlk arrBlk emptyBlk nonEmptyBlk clChkBlk ff rcvr0 arrInfo nsVal blk clInfo cbPtr bcs cbLen bcPtr blen p2ChkBlk pureChkBlk isNoop isReadId isReadPlusOne purePreEndBlk |
	b := self builder.
	fn := self function.
	LLVMAOTRuntimeABI declareAotEventsOn: self module.

	chkBlk := fn appendBlock: 'fl_do_chk'.
	arrBlk := fn appendBlock: 'fl_do_arr'.
	emptyBlk := fn appendBlock: 'fl_do_empty'.
	nonEmptyBlk := fn appendBlock: 'fl_do_nonempty'.

	"1. Verify aotFastFlags bit 6 (64 = Array>>#at:/at:put:/size verified)."
	b positionAtEnd: chkBlk.
	ff := b
		      load: LLVMType i32
		      from: (b gepI8: self vmArg offset: self targetLayout offAotFastFlagsPtr)
		      align: 4.
	b
		condBr: (b icmp: #eq lhs: (b and: ff and: (LLVMValue i32: 64)) rhs: (LLVMValue i32: 64))
		then: arrBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	"2. Guard pure Array receiver; empty array returns self immediately."
	b positionAtEnd: arrBlk.
	rcvr0 := self loadReceiver.
	arrInfo := self emitPureArrayCheckOn: rcvr0 prefix: 'fd' failBlock: pc0Block.
	nsVal := arrInfo second.
	b
		condBr: (b icmp: #eq lhs: nsVal rhs: (LLVMValue i64: 0))
		then: emptyBlk
		else: nonEmptyBlk
		branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: emptyBlk.
	self emitFastLoopReturn: rcvr0 atPc: 26 methodValue: self methodArg prefix: 'fd_empty'.

	"3. Verify 1-arg leaf closure (FullBlockClosure or CleanBlockClosure)."
	b positionAtEnd: nonEmptyBlk.
	blk := self loadTempAt: 0.
	clChkBlk := fn appendBlock: 'fl_do_clchk'.
	b br: clChkBlk.
	b positionAtEnd: clChkBlk.
	clInfo := self
		          emitVerifyLeafClosureHeaderAndGetBlock: blk
		          expectedNumArgs: 1
		          minCopied: 0
		          maxCopied: 4
		          fastFlags: ff
		          prefix: 'fd'
		          failBlock: pc0Block.
	cbPtr := clInfo third.
	bcs := clInfo fourth.
	cbLen := clInfo fifth.

	bcPtr := b gepI8: cbPtr offset: (b zext: bcs to: LLVMType i64).
	blen := b sub: cbLen and: bcs.
	p2ChkBlk := fn appendBlock: 'fl_do_p2_chk'.
	pureChkBlk := fn appendBlock: 'fl_do_pr_chk'.
	b
		condBr: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: 9))
		then: p2ChkBlk
		else: pureChkBlk
		branchWeights: self emitBranchWeightsLikely.

	"4a. Pattern 2: 9-byte remote-temp SmallInteger accumulator block."
	self
		emitDoAccumMatchAndInitFrom: p2ChkBlk
		blkNs: clInfo second
		blkPtr: clInfo first
		bcPtr: bcPtr
		arrInfo: arrInfo
		rcvr0: rcvr0
		pc0Block: pc0Block.

	"4b. Pure trivial 1-arg leaf blocks: [:x | ], [:x | x], [:x | x + 1]."
	b positionAtEnd: pureChkBlk.
	isNoop := b
		          and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: 1))
		          and: (b icmp: #eq lhs: (b zext: (b load: LLVMType i8 from: bcPtr align: 1) to: LLVMType i32) rhs: (LLVMValue i32: 93)).
	isReadId := b
		            and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: 2))
		            and: (b icmp: #eq lhs: (b zext: (b load: LLVMType i16 from: bcPtr align: 1) to: LLVMType i32) rhs: (LLVMValue i32: 24128)).
	isReadPlusOne := b
		                 and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: 4))
		                 and: (b icmp: #eq lhs: (b load: LLVMType i32 from: bcPtr align: 1) rhs: (LLVMValue i32: 1583370560)).
	purePreEndBlk := fn appendBlock: 'fl_do_pr_pre'.
	b
		condBr: (b or: (b or: isNoop and: isReadId) and: isReadPlusOne)
		then: purePreEndBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: purePreEndBlk.
	self
		emitDoPureReadLoopFrom: purePreEndBlk
		rcvr0: rcvr0
		expArrCi: arrInfo third
		nsVal: nsVal
		checkPlusOneI1: isReadPlusOne.

	^ chkBlk
]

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
LLVMAOTFastLoopEmitter class >> dictionaryAssociationsDoInnerBlockBytecodes [
	"Exact SistaV1 bytecodes of [:each | each ifNotNil: [aBlock value: each]] in Dictionary>>#associationsDo: across Pharo 12..15."

	^ #[ 64 83 79 118 187 216 65 64 122 94 ]
]

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> dictionaryAssociationsDoMethodBytecodes [
	"Exact SistaV1 bytecodes of Dictionary>>#associationsDo: across Pharo 12..15."

	^ #[ 0 80 102 192 88 79 216 1 64 249 0 1 123 216 88 ]
]

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> dictionaryKeysAndValuesDoInnerBlockBytecodes [
	"Exact SistaV1 bytecodes of [:assoc | aBlock value: assoc key value: assoc value] in Dictionary>>#keysAndValuesDo: across Pharo 12..15."

	^ #[ 65 64 128 64 121 161 94 ]
]

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> dictionaryKeysAndValuesDoMethodBytecodes [
	"Exact SistaV1 bytecodes of Dictionary>>#keysAndValuesDo: across Pharo 12..15."

	^ #[ 76 64 249 0 1 145 92 ]
]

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
LLVMAOTFastLoopEmitter class >> maxRollbackArraySlots [
	"Upper bound for pure-leaf rollback fast loops restarting at pc_0_entry on heartbeat."

	^ 65536
]

{ #category : 'constants' }
LLVMAOTFastLoopEmitter class >> numberToDoMethodBytecodes [
	"Exact SistaV1 bytecodes of Number>>#to:do: across Pharo 12..15."

	^ #[ 76 210 66 64 100 239 12 65 66 122 216 66 81 96 210 225 255 237 239 88 ]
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

{ #category : 'accessing' }
LLVMAOTFastLoopEmitter >> hasFastLoopPin [
	"Match lower_pass3_aot.py:11400 has_fast_loop_pin = fast_entry_lbl in ('fl_inj_chk', 'fl_ado_chk', 'fl_kvd_chk')."

	^ self hasFastLoop and: [
		  #( #injectInto #dictionaryAssociationsDo #dictionaryKeysAndValuesDo )
			  includes: matchedPattern ]
]

{ #category : 'initialization' }
LLVMAOTFastLoopEmitter >> initialize [

	super initialize.
	hasFastLoop := false.
	matchedPattern := nil
]

{ #category : 'testing - hints' }
LLVMAOTFastLoopEmitter >> isBranchlessEnabled [
	"Delegate to `lowering specializationPass` as the single cached source of truth."

	^ lowering notNil and: [
		  lowering specializationPass notNil and: [
			  lowering specializationPass isBranchlessEnabled ] ]
]

{ #category : 'testing - hints' }
LLVMAOTFastLoopEmitter >> isFastMathEnabled [
	"Delegate to `lowering specializationPass` as the single cached source of truth."

	^ lowering notNil and: [
		  lowering specializationPass notNil and: [
			  lowering specializationPass isFastMathEnabled ] ]
]

{ #category : 'testing' }
LLVMAOTFastLoopEmitter >> isDictionaryAssociationsDoCandidate [

	| m innerCb |
	m := self method.
	m selector asSymbol == #associationsDo: ifFalse: [ ^ false ].
	(self numArgs = 1 and: [ self numTemps = 1 ]) ifFalse: [ ^ false ].
	self decoder bytecodes = self class dictionaryAssociationsDoMethodBytecodes ifFalse: [ ^ false ].
	m isCompiledMethod ifFalse: [ ^ m numLiterals >= 3 ].
	m numLiterals >= 1 ifFalse: [ ^ false ].
	innerCb := m literalAt: 1.
	((innerCb respondsTo: #isCompiledBlock) and: [ innerCb isCompiledBlock ]) ifFalse: [ ^ false ].
	(innerCb numArgs = 1 and: [ innerCb numTemps = 2 and: [ innerCb primitive = 0 ] ]) ifFalse: [ ^ false ].
	(self bytecodesOfCompiledCode: innerCb) = self class dictionaryAssociationsDoInnerBlockBytecodes ifFalse: [
		^ false ].
	^ true
]

{ #category : 'testing' }
LLVMAOTFastLoopEmitter >> isDictionaryKeysAndValuesDoCandidate [

	| m innerCb |
	m := self method.
	m selector asSymbol == #keysAndValuesDo: ifFalse: [ ^ false ].
	(self numArgs = 1 and: [ self numTemps = 1 ]) ifFalse: [ ^ false ].
	self decoder bytecodes = self class dictionaryKeysAndValuesDoMethodBytecodes ifFalse: [ ^ false ].
	m isCompiledMethod ifFalse: [ ^ m numLiterals >= 4 ].
	m numLiterals >= 2 ifFalse: [ ^ false ].
	(m literalAt: 2) == #associationsDo: ifFalse: [ ^ false ].
	innerCb := m literalAt: 1.
	((innerCb respondsTo: #isCompiledBlock) and: [ innerCb isCompiledBlock ]) ifFalse: [ ^ false ].
	(innerCb numArgs = 1 and: [ innerCb numTemps = 2 and: [ innerCb primitive = 0 ] ]) ifFalse: [ ^ false ].
	(self bytecodesOfCompiledCode: innerCb) = self class dictionaryKeysAndValuesDoInnerBlockBytecodes ifFalse: [
		^ false ].
	(innerCb numLiterals >= 2 and: [
		 (innerCb literalAt: 1) == #key and: [ (innerCb literalAt: 2) == #value:value: ] ]) ifFalse: [
		^ false ].
	^ true
]

{ #category : 'testing' }
LLVMAOTFastLoopEmitter >> isInjectIntoCandidate [

	| m innerCb |
	m := self method.
	m selector asSymbol == #inject:into: ifFalse: [ ^ false ].
	(self numArgs = 2 and: [ self numTemps = 3 ]) ifFalse: [ ^ false ].
	self decoder bytecodes = self class injectIntoMethodBytecodes ifFalse: [ ^ false ].
	m isCompiledMethod ifFalse: [ ^ m numLiterals >= 3 ].
	m numLiterals >= 1 ifFalse: [ ^ false ].
	innerCb := m literalAt: 1.
	((innerCb respondsTo: #isCompiledBlock) and: [ innerCb isCompiledBlock ]) ifFalse: [ ^ false ].
	(innerCb numArgs = 1 and: [ innerCb numTemps = 3 and: [ innerCb primitive = 0 ] ]) ifFalse: [ ^ false ].
	(self bytecodesOfCompiledCode: innerCb) = self class injectIntoInnerBlockBytecodes ifFalse: [ ^ false ].
	(innerCb numLiterals >= 1 and: [ (innerCb literalAt: 1) == #value:value: ]) ifFalse: [ ^ false ].
	^ true
]

{ #category : 'testing' }
LLVMAOTFastLoopEmitter >> isNumberToDoCandidate [

	| m |
	m := self method.
	m selector asSymbol == #to:do: ifFalse: [ ^ false ].
	(self numArgs = 2 and: [ self numTemps = 3 ]) ifFalse: [ ^ false ].
	self decoder bytecodes = self class numberToDoMethodBytecodes ifFalse: [ ^ false ].
	m numLiterals >= 2 ifFalse: [ ^ false ].
	^ true
]

{ #category : 'testing' }
LLVMAOTFastLoopEmitter >> isSequenceableDoCandidate [

	| m |
	m := self method.
	m selector asSymbol == #do: ifFalse: [ ^ false ].
	(self numArgs = 1 and: [ self numTemps = 3 ]) ifFalse: [ ^ false ].
	self decoder bytecodes = self class sequenceableDoMethodBytecodes ifFalse: [ ^ false ].
	m isCompiledMethod ifFalse: [ ^ m numLiterals >= 3 ].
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
	self isNumberToDoCandidate ifTrue: [
		hasFastLoop := true.
		matchedPattern := #numberToDo.
		^ self emitNumberToDoFastLoopFallbackTo: pc0Block ].
	self isDictionaryAssociationsDoCandidate ifTrue: [
		hasFastLoop := true.
		matchedPattern := #dictionaryAssociationsDo.
		^ self emitDictionaryAssociationsDoFastLoopFallbackTo: pc0Block ].
	self isDictionaryKeysAndValuesDoCandidate ifTrue: [
		hasFastLoop := true.
		matchedPattern := #dictionaryKeysAndValuesDo.
		^ self emitDictionaryKeysAndValuesDoFastLoopFallbackTo: pc0Block ].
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
		  likelyWeightsId := self module ensureLikelyBranchWeightsId ]
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitBranchWeightsUnlikely [

	^ unlikelyWeightsId ifNil: [
		  unlikelyWeightsId := self module ensureUnlikelyBranchWeightsId ]
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitByteSymbolMatch: symOop string: targetString prefix: pfx failBlock: failBlk okBlock: okBlk [
	"Verify `symOop` is a ByteSymbol/ByteString with exact bytes `targetString` (lengths 3, 7, 12, or 15)."

	| b tbaaHdr tbaaPay targetBytes n hdrBlk sa sh sns fmt blen hok cmpBlk cmpCond |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	targetBytes := targetString utf8Encoded.
	n := targetBytes size.
	(#( 3 7 12 15 ) includes: n) ifFalse: [
		self error: 'Unsupported symbol match length ' , n asString ].

	hdrBlk := self function appendBlock: pfx , '_hdr'.
	self emitHeapPtrCheck: symOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	sa := b intToPtr: symOop type: LLVMType ptr.
	sh := b load: LLVMType i32 from: sa align: 4 tbaa: tbaaHdr.
	sns := b load: LLVMType i8 from: (b gepI8: sa offset: 7) align: 1 tbaa: tbaaHdr.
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
	n = 3 ifTrue: [
		cmpCond := b
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i16 from: (b gepI8: sa offset: 8) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i16: (self signedIntFromLEBytes: targetBytes start: 1 count: 2)))
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i8 from: (b gepI8: sa offset: 10) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i8: (self signedIntFromLEBytes: targetBytes start: 3 count: 1))) ].
	n = 7 ifTrue: [
		cmpCond := b
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i32 from: (b gepI8: sa offset: 8) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i32: (self signedIntFromLEBytes: targetBytes start: 1 count: 4)))
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i32 from: (b gepI8: sa offset: 11) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i32: (self signedIntFromLEBytes: targetBytes start: 4 count: 4))) ].
	n = 12 ifTrue: [
		cmpCond := b
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i64 from: (b gepI8: sa offset: 8) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i64: (self signedIntFromLEBytes: targetBytes start: 1 count: 8)))
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i32 from: (b gepI8: sa offset: 16) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i32: (self signedIntFromLEBytes: targetBytes start: 9 count: 4))) ].
	n = 15 ifTrue: [
		cmpCond := b
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i64 from: (b gepI8: sa offset: 8) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i64: (self signedIntFromLEBytes: targetBytes start: 1 count: 8)))
			           and: (b
					            icmp: #eq
					            lhs: (b load: LLVMType i64 from: (b gepI8: sa offset: 15) align: 1 tbaa: tbaaPay)
					            rhs: (LLVMValue i64: (self signedIntFromLEBytes: targetBytes start: 8 count: 8))) ].
	b
		condBr: cmpCond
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
	ova := b saddWithOverflow64: accVal and: e0.
	sa := b extractValue: ova index: 0.
	fa := b extractValue: ova index: 1.
	b br: ovfJoin.

	b positionAtEnd: doSub.
	ovs := b ssubWithOverflow64: accVal and: e0.
	ss := b extractValue: ovs index: 0.
	fs := b extractValue: ovs index: 1.
	b br: ovfJoin.

	b positionAtEnd: doMul.
	araw := b ashr: accVal by: (LLVMValue i64: 3).
	ovm := b smulWithOverflow64: araw and: e0.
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
LLVMAOTFastLoopEmitter >> declareFastLoopAotEvents [

	| attrs |
	attrs := (self targetLayout isWasm or: [ LLVMAOTRuntimeABI isWasmModule: self module ])
		         ifTrue: [ 'cold noinline' ]
		         ifFalse: [ 'cold noinline nounwind' ].
	self module
		declareFunction: 'llvmir_rt_aot_events'
		returnType: LLVMType i32
		paramTypes: {
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType i64.
				LLVMType i32 }
		attributes: attrs
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> declareFastLoopReturn [

	| attrs |
	attrs := (self targetLayout isWasm or: [ LLVMAOTRuntimeABI isWasmModule: self module ])
		         ifTrue: [ 'cold noinline' ]
		         ifFalse: [ 'cold noinline nounwind' ].
	self module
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
		attributes: attrs
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitFastLoopReturn: retVal atPc: retPc methodValue: curMethod prefix: pfx [
	"Return `retVal` directly on an unmarried non-base frame, or delegate to `llvmir_rt_return`."

	| b tbaaSf fn hcPtr hcByte callerFp isFast fastBlk slowBlk mPtr retIp retSp |
	b := self builder.
	tbaaSf := self module tbaaStackFrameId.
	fn := self function.
	self declareFastLoopReturn.

	hcPtr := b gepI8: self fpArg offset: LLVMAOTFrameModel foxIFrameHasContextByteOffset.
	hcByte := b load: LLVMType i8 from: hcPtr align: 1 tbaa: tbaaSf.
	callerFp := b load: LLVMType ptr from: self fpArg align: 8 tbaa: tbaaSf.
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

	expectedByteArray size = 10 ifFalse: [ self error: 'Expected 10-byte inner CompiledBlock' ].
	^ self
		  emitInnerCompiledBlockMatch: cbOop
		  expectedBytes: expectedByteArray
		  prefix: pfx
		  failBlock: failBlk
		  okBlock: okBlk
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitInnerCompiledBlockMatch: cbOop expectedBytes: expectedByteArray prefix: pfx failBlock: failBlk okBlock: okBlk [
	"Verify `cbOop` is a SistaV1 CompiledBlock with `hasPrim == 0` and exact 7- or 10-byte bytecode sequence; answer its `ptr`."

	| b tbaaHdr tbaaPay n hdrBlk ca ch cns chd cfmt clen bcs blen ok cmpBlk bcPtr cmpCond |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	n := expectedByteArray size.
	(#( 7 10 ) includes: n) ifFalse: [
		self error: 'Unsupported inner CompiledBlock length ' , n asString ].
	hdrBlk := self function appendBlock: pfx , '_hdr'.
	self emitHeapPtrCheck: cbOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	ca := b intToPtr: cbOop type: LLVMType ptr.
	ch := b load: LLVMType i32 from: ca align: 4 tbaa: tbaaHdr.
	cns := b load: LLVMType i8 from: (b gepI8: ca offset: 7) align: 1 tbaa: tbaaHdr.
	chd := b load: LLVMType i64 from: (b gepI8: ca offset: 8) align: 8 tbaa: tbaaPay.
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
				       and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: n))).
	cmpBlk := self function appendBlock: pfx , '_cmp'.
	b condBr: ok then: cmpBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: cmpBlk.
	bcPtr := b gepI8: ca offset: (b zext: bcs to: LLVMType i64).
	n = 10
		ifTrue: [
			| q0 h1 |
			q0 := b load: LLVMType i64 from: bcPtr align: 1 tbaa: tbaaPay.
			h1 := b load: LLVMType i16 from: (b gepI8: bcPtr offset: 8) align: 1 tbaa: tbaaPay.
			cmpCond := b
				           and: (b
						            icmp: #eq
						            lhs: q0
						            rhs: (LLVMValue i64: (self signedIntFromLEBytes: expectedByteArray start: 1 count: 8)))
				           and: (b
						            icmp: #eq
						            lhs: h1
						            rhs: (LLVMValue i16: (self signedIntFromLEBytes: expectedByteArray start: 9 count: 2))) ]
		ifFalse: [
			| w0 w1 |
			w0 := b load: LLVMType i32 from: bcPtr align: 1 tbaa: tbaaPay.
			w1 := b load: LLVMType i32 from: (b gepI8: bcPtr offset: 3) align: 1 tbaa: tbaaPay.
			cmpCond := b
				           and: (b
						            icmp: #eq
						            lhs: w0
						            rhs: (LLVMValue i32: (self signedIntFromLEBytes: expectedByteArray start: 1 count: 4)))
				           and: (b
						            icmp: #eq
						            lhs: w1
						            rhs: (LLVMValue i32: (self signedIntFromLEBytes: expectedByteArray start: 4 count: 4))) ].
	b
		condBr: cmpCond
		then: okBlk
		else: failBlk
		branchWeights: self emitBranchWeightsLikely.
	^ ca
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitLoadClosurePartsFor: blkOop prefix: pfx [
	"Extract `{ cbOop. brOop. c0Oop. c1Oop. joinBlk }` from a verified closure `blkOop` (0..2 copied values)."

	| b tbaaHdr tbaaPay fn ba cb br ns8 lc0Blk lc1Blk nc0Blk nc1Blk c0Val c1Val c0Phi c1Phi |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	fn := self function.
	ba := b intToPtr: blkOop type: LLVMType ptr.
	cb := b load: LLVMType i64 from: (b gepI8: ba offset: 16) align: 8 tbaa: tbaaPay.
	br := b load: LLVMType i64 from: (b gepI8: ba offset: 32) align: 8 tbaa: tbaaPay.
	ns8 := b load: LLVMType i8 from: (b gepI8: ba offset: 7) align: 1 tbaa: tbaaHdr.

	lc0Blk := fn appendBlock: pfx , '_lc0'.
	lc1Blk := fn appendBlock: pfx , '_lc1'.
	nc0Blk := fn appendBlock: pfx , '_nc0'.
	nc1Blk := fn appendBlock: pfx , '_nc1'.
	b condBr: (b icmp: #uge lhs: ns8 rhs: (LLVMValue i8: 5)) then: lc0Blk else: nc0Blk.

	b positionAtEnd: lc0Blk.
	c0Val := b load: LLVMType i64 from: (b gepI8: ba offset: 40) align: 8 tbaa: tbaaPay.
	b condBr: (b icmp: #uge lhs: ns8 rhs: (LLVMValue i8: 6)) then: lc1Blk else: nc1Blk.

	b positionAtEnd: lc1Blk.
	c1Val := b load: LLVMType i64 from: (b gepI8: ba offset: 48) align: 8 tbaa: tbaaPay.
	b br: nc1Blk.

	b positionAtEnd: nc0Blk.
	b br: nc1Blk.

	b positionAtEnd: nc1Blk.
	c0Phi := b phi: LLVMType i64 incoming: {
			         self vmNil -> nc0Blk.
			         c0Val -> lc0Blk.
			         c0Val -> lc1Blk }.
	c1Phi := b phi: LLVMType i64 incoming: {
			         self vmNil -> nc0Blk.
			         self vmNil -> lc0Blk.
			         c1Val -> lc1Blk }.
	^ { cb. br. c0Phi. c1Phi. nc1Blk }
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
		        and: (b load: LLVMType i64 from: (b gepI8: objPtr offset: -8) align: 8 tbaa: self module tbaaSpurHeaderId)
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
LLVMAOTFastLoopEmitter >> emitLoadSpurIdentityHash22FromPtr: objPtr [
	"Extract the 22-bit Spur64 header identityHash (`hdr32Hi & 0x3FFFFF` at byte offset +4), preserved across moving GC."

	| b hi32 |
	b := self builder.
	hi32 := b load: LLVMType i32 from: (b gepI8: objPtr offset: 4) align: 4 tbaa: self module tbaaSpurHeaderId.
	^ b and: hi32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask)
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitReloadRemoteTempAndAccFromClosure: blkOop tvByteOffset: tvOffVal minSlotIndex: riVal accByteOffset: riOffVal prefix: pfx okBlock: okBlk failBlock: failBlk [
	"After `@llvmir_rt_aot_events`, verify reloaded `blkOop` is a non-forwarded format-2 closure
	containing `tvOffVal`, verify its remote temp vector `tvRl` is mutable & in-bounds, reload `accRl`
	from `tvRl + riOffVal`, and check `(accRl & 7) == 1` (`SmallInteger`). Answer `{ tvRl. accRl }`."

	| b tbaaHdr tbaaPay fn clBlk ba bh bns8 fmt clOk tvBlk tvRl accBlk accRl isSmi |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	fn := self function.
	clBlk := fn appendBlock: pfx , '_cl'.
	self emitHeapPtrCheck: blkOop thenBlock: clBlk failBlock: failBlk.

	b positionAtEnd: clBlk.
	ba := b intToPtr: blkOop type: LLVMType ptr.
	bh := b load: LLVMType i32 from: ba align: 4 tbaa: tbaaHdr.
	bns8 := b load: LLVMType i8 from: (b gepI8: ba offset: 7) align: 1 tbaa: tbaaHdr.
	fmt := b
		       and: (b lshr: bh by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	clOk := b
		        and: (b
				         and: (b icmp: #ne lhs: (b and: bh and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
				         and: (b icmp: #eq lhs: fmt rhs: (LLVMValue i32: 2)))
		        and: (b
				         and: (b icmp: #ne lhs: bns8 rhs: (LLVMValue i8: 255))
				         and: (b icmp: #ule lhs: tvOffVal rhs: (b shl: (b zext: bns8 to: LLVMType i64) by: (LLVMValue i64: 3)))).
	tvBlk := fn appendBlock: pfx , '_tv'.
	b condBr: clOk then: tvBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: tvBlk.
	tvRl := b load: LLVMType i64 from: (b gepI8: ba offset: tvOffVal) align: 8 tbaa: tbaaPay.
	accBlk := fn appendBlock: pfx , '_acc'.
	self
		emitVerifyMutableRemoteTempVector: tvRl
		minSlotIndex: riVal
		prefix: pfx , '_tvv'
		okBlock: accBlk
		failBlock: failBlk.

	b positionAtEnd: accBlk.
	accRl := b
		         load: LLVMType i64
		         from: (b gepI8: (b intToPtr: tvRl type: LLVMType ptr) offset: riOffVal)
		         align: 8
		         tbaa: tbaaPay.
	isSmi := b
		         icmp: #eq
		         lhs: (b and: accRl and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
		         rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag).
	b condBr: isSmi then: okBlk else: failBlk branchWeights: self emitBranchWeightsLikely.
	^ { tvRl. accRl }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitReverifyDictionaryAfterHeartbeat: dictOop expectedDictCi: expDictCi preTally: preTallyVal expectedArrCi: expArrCi preArrNs: preArrNsVal preArrHash: preArrHashVal prefix: pfx okBlock: okBlk failBlock: failBlk [
	"After `@llvmir_rt_aot_events`, verify `preArrHashVal ~= 0`, reloaded `dictOop` is non-forwarded with
	matching `classIndex` and `tally == preTallyVal`, and reloaded `dict->array` is a non-forwarded pure `Array`
	with `newArrNs == preArrNsVal` and `newArrHash == preArrHashVal`. Answer `{ darrRl. darrPtrRl }`."

	| b tbaaHdr tbaaPay fn hashNz isPtr revDictBlk daRl dhRl dnsRl dtallyRl darrRl dfRl dictOk revArrBlk revHashBlk darrPtrRl newArrHash |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	fn := self function.
	hashNz := b icmp: #ne lhs: preArrHashVal rhs: (LLVMValue i32: 0).
	isPtr := b
		         icmp: #eq
		         lhs: (b and: dictOop and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
		         rhs: (LLVMValue i64: 0).
	revDictBlk := fn appendBlock: pfx , '_dict'.
	b condBr: (b and: hashNz and: isPtr) then: revDictBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: revDictBlk.
	daRl := b intToPtr: dictOop type: LLVMType ptr.
	dhRl := b load: LLVMType i32 from: daRl align: 4 tbaa: tbaaHdr.
	dnsRl := b load: LLVMType i8 from: (b gepI8: daRl offset: 7) align: 1 tbaa: tbaaHdr.
	dtallyRl := b load: LLVMType i64 from: (b gepI8: daRl offset: 8) align: 8 tbaa: tbaaPay.
	darrRl := b load: LLVMType i64 from: (b gepI8: daRl offset: 16) align: 8 tbaa: tbaaPay.
	dfRl := b
		        and: (b lshr: dhRl by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		        and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	dictOk := b
		          and: (b
				           and: (b icmp: #ne lhs: (b and: dhRl and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
				           and: (b icmp: #eq lhs: (b and: dhRl and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask)) rhs: expDictCi))
		          and: (b
				           and: (b
						            and: (b icmp: #ule lhs: dfRl rhs: (LLVMValue i32: 5))
						            and: (b icmp: #uge lhs: dnsRl rhs: (LLVMValue i8: 2)))
				           and: (b icmp: #eq lhs: dtallyRl rhs: preTallyVal)).
	revArrBlk := fn appendBlock: pfx , '_arr'.
	b condBr: dictOk then: revArrBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: revArrBlk.
	revHashBlk := fn appendBlock: pfx , '_hash'.
	self
		emitReverifyPureArray: darrRl
		expectedCi: expArrCi
		expectedSlots: preArrNsVal
		prefix: pfx , '_da'
		okBlock: revHashBlk
		failBlock: failBlk.

	b positionAtEnd: revHashBlk.
	darrPtrRl := b intToPtr: darrRl type: LLVMType ptr.
	newArrHash := self emitLoadSpurIdentityHash22FromPtr: darrPtrRl.
	b
		condBr: (b icmp: #eq lhs: newArrHash rhs: preArrHashVal)
		then: okBlk
		else: failBlk
		branchWeights: self emitBranchWeightsLikely.
	^ { darrRl. darrPtrRl }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitPureArrayCheckOn: arrOop prefix: pfx failBlock: failBlk [

	^ self
		  emitPureArrayCheckOn: arrOop
		  maxSlots: self class maxFastArraySlots
		  prefix: pfx
		  failBlock: failBlk
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitPureArrayCheckOn: arrOop maxSlots: maxSlotsInt prefix: pfx failBlock: failBlk [
	"Verify `arrOop` is a non-forwarded pure `Array` (format 2, classIndex == vm->aotArrayClassIdx)
	with `numSlots <= maxSlotsInt`. Returns `{ arrPtr. nsVal. expArrCi }`."

	| b fn hdrBlk aa ahdr ans8 expArrCi fmt ci ok ansBlk nsPhi lenOk okBlk |
	b := self builder.
	fn := self function.
	hdrBlk := fn appendBlock: pfx , '_ahdr'.
	self emitHeapPtrCheck: arrOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	aa := b intToPtr: arrOop type: LLVMType ptr.
	ahdr := b load: LLVMType i32 from: aa align: 4 tbaa: self module tbaaSpurHeaderId.
	ans8 := b load: LLVMType i8 from: (b gepI8: aa offset: 7) align: 1 tbaa: self module tbaaSpurHeaderId.
	expArrCi := b
		            load: LLVMType i32
		            from: (b gepI8: self vmArg offset: self targetLayout offAotArrayClassIdx)
		            align: 4
		            tbaa: self module tbaaVmHotStateId.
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
	lenOk := b icmp: #ule lhs: nsPhi rhs: (LLVMValue i64: maxSlotsInt).
	okBlk := fn appendBlock: pfx , '_aok'.
	b condBr: lenOk then: okBlk else: failBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: okBlk.
	^ { aa. nsPhi. expArrCi }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitReloadFrameMethodAndRcvrAndArgsCount: nArgs [
	"Reload current method, receiver, and the first `nArgs` frame arguments into local allocas after `@llvmir_rt_aot_events`."

	| b tbaaSf mRl rRl |
	b := self builder.
	tbaaSf := self module tbaaStackFrameId.
	mRl := b load: LLVMType i64 from: (b gepI8: self fpArg offset: LLVMAOTFrameModel foxMethod) align: 8 tbaa: tbaaSf.
	b store: mRl to: self methodSlot align: 8.
	rRl := b load: LLVMType i64 from: (b gepI8: self fpArg offset: LLVMAOTFrameModel foxIFReceiver) align: 8 tbaa: tbaaSf.
	b store: rRl to: self rcvrSlot align: 8.
	0 to: nArgs - 1 do: [ :i |
		| tRl |
		tRl := b
			       load: LLVMType i64
			       from: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: i numArgs: nArgs))
			       align: 8
			       tbaa: tbaaSf.
		self store: tRl toTempAt: i ].
	^ { mRl. rRl }
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitReverifyPureArray: rcvrOop expectedCi: expArrCi expectedSlots: expectedNs prefix: pfx okBlock: okBlk failBlock: failBlk [
	"Re-check `rcvrOop` after a safepoint/preemption so `becomeForward:` cannot break bounds or element typing."

	| b tbaaHdr fn hdrBlk aa ahdr ans8 fmt ci ok nsBlk nsPhi nsEq |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	fn := self function.
	hdrBlk := fn appendBlock: pfx , '_revhdr'.
	self emitHeapPtrCheck: rcvrOop thenBlock: hdrBlk failBlock: failBlk.

	b positionAtEnd: hdrBlk.
	aa := b intToPtr: rcvrOop type: LLVMType ptr.
	ahdr := b load: LLVMType i32 from: aa align: 4 tbaa: tbaaHdr.
	ans8 := b load: LLVMType i8 from: (b gepI8: aa offset: 7) align: 1 tbaa: tbaaHdr.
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

	| b tbaaVm tbaaHdr tbaaPay fn clBlk ba bh bns bna ci isFcl fclOk cclCi isCcl cclOk clsOk naOk cbOop cbBlk cbPtr cbh cbns cbhd cbfmt okCbHeader nt nc cbLen bcs cbOk prepBlk |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	fn := self function.
	clBlk := fn appendBlock: pfx , '_cl'.
	self emitHeapPtrCheck: blkOop thenBlock: clBlk failBlock: failBlk.

	b positionAtEnd: clBlk.
	ba := b intToPtr: blkOop type: LLVMType ptr.
	bh := b load: LLVMType i32 from: ba align: 4 tbaa: tbaaHdr.
	bns := b zext: (b load: LLVMType i8 from: (b gepI8: ba offset: 7) align: 1 tbaa: tbaaHdr) to: LLVMType i32.
	bna := b load: LLVMType i64 from: (b gepI8: ba offset: 24) align: 8 tbaa: tbaaPay.
	cbOop := b load: LLVMType i64 from: (b gepI8: ba offset: 16) align: 8 tbaa: tbaaPay.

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
		         align: 4
		         tbaa: tbaaVm.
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
	cbh := b load: LLVMType i32 from: cbPtr align: 4 tbaa: tbaaHdr.
	cbns := b load: LLVMType i8 from: (b gepI8: cbPtr offset: 7) align: 1 tbaa: tbaaHdr.
	cbhd := b load: LLVMType i64 from: (b gepI8: cbPtr offset: 8) align: 8 tbaa: tbaaPay.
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
	hdr32 := b load: LLVMType i32 from: tPtr align: 4 tbaa: self module tbaaSpurHeaderId.
	ns8 := b load: LLVMType i8 from: (b gepI8: tPtr offset: 7) align: 1 tbaa: self module tbaaSpurHeaderId.
	fmt := b
		       and: (b lshr: hdr32 by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	pstart := b
		          load: LLVMType i64
		          from: (b gepI8: self vmArg offset: self targetLayout offPermSpaceStart)
		          align: 8
		          tbaa: self module tbaaVmHotStateId.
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
	"Emit Pattern-1 zero-call register fast loop and pure-leaf (`@llvmir_aot_scan_leaf` + `@llvmir_aot_eval_leaf`) fallback for Collection>>#inject:into:."

	| guards |
	self ensureLeafBlockHelpers.
	self declareFastLoopAotEvents.
	guards := self emitInjectIntoGuardsFallbackTo: pc0Block.
	self emitInjectIntoRegisterLoopFrom: guards pc0Block: pc0Block.
	self emitInjectIntoPureLeafLoopFrom: (guards at: #leafChkBlk) guards: guards pc0Block: pc0Block.
	^ guards at: #entryBlk
]

{ #category : 'private - inject:into:' }
LLVMAOTFastLoopEmitter >> emitInjectIntoGuardsFallbackTo: pc0Block [
	"Guard aotFastFlags (bits 1, 3 & 6), inner CompiledBlock & #value:value:, pure Array, Pattern-1 Smi binary block, or pure-leaf 2-arg block."

	| b fn chkBlk litBlk litSymBlk arrBlk leafChkBlk rcvr0 ff mPtr lit0 icbPtr icbLit0 arrInfo acc0 blk clInfo cbPtr bcs cbLen p1ChkBlk w0 isAdd isSub isMul patOk hdrBlk preEndBlk |
	b := self builder.
	fn := self function.
	chkBlk := fn appendBlock: 'fl_inj_chk'.
	litBlk := fn appendBlock: 'fl_inj_lit'.
	litSymBlk := fn appendBlock: 'fl_inj_lit_sym'.
	arrBlk := fn appendBlock: 'fl_inj_arr'.
	leafChkBlk := fn appendBlock: 'fl_inj_leaf_chk'.

	"1. Verify aotFastFlags: bit 1 (2 = FullBlockClosure>>#value:), bit 3 (8 = Array>>#do:) and bit 6 (64 = Array>>#at:/at:put:/size)."
	b positionAtEnd: chkBlk.
	ff := b
		      load: LLVMType i32
		      from: (b gepI8: self vmArg offset: self targetLayout offAotFastFlagsPtr)
		      align: 4
		      tbaa: self module tbaaVmHotStateId.
	b
		condBr: (b icmp: #eq lhs: (b and: ff and: (LLVMValue i32: 74)) rhs: (LLVMValue i32: 74))
		then: litBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	"2. Verify outer literal 0 CompiledBlock and its literal 0 (#value:value:) dynamically."
	b positionAtEnd: litBlk.
	mPtr := b intToPtr: self methodArg type: LLVMType ptr.
	lit0 := b load: LLVMType i64 from: (b gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: 0)) align: 8 tbaa: self module tbaaSpurPayloadId.
	icbPtr := self
		          emitInnerCompiledBlockMatch10: lit0
		          expectedBytes: self class injectIntoInnerBlockBytecodes
		          prefix: 'fi_icb'
		          failBlock: pc0Block
		          okBlock: litSymBlk.

	b positionAtEnd: litSymBlk.
	icbLit0 := b load: LLVMType i64 from: (b gepI8: icbPtr offset: (LLVMAOTFrameModel literalByteOffset: 0)) align: 8 tbaa: self module tbaaSpurPayloadId.
	self
		emitByteSymbolMatch: icbLit0
		string: 'value:value:'
		prefix: 'fi_vv'
		failBlock: pc0Block
		okBlock: arrBlk.

	"3. Guard pure Array receiver; check SmallInteger initial accumulator for Pattern-1, else try pure-leaf fallback."
	b positionAtEnd: arrBlk.
	rcvr0 := self loadReceiver.
	arrInfo := self emitPureArrayCheckOn: rcvr0 prefix: 'fi' failBlock: pc0Block.
	acc0 := self loadTempAt: 0.
	blk := self loadTempAt: 1.
	p1ChkBlk := fn appendBlock: 'fl_inj_p1_chk'.
	b
		condBr: (b
				 icmp: #eq
				 lhs: (b and: acc0 and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				 rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag))
		then: p1ChkBlk
		else: leafChkBlk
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

	"4. Match exact 4-byte binary SmallInteger block: acc+x, x+acc, acc-x, acc*x, x*acc; otherwise fall through to general pure-leaf scan."
	w0 := b load: LLVMType i32 from: (b gepI8: cbPtr offset: (b zext: bcs to: LLVMType i64)) align: 1 tbaa: self module tbaaSpurPayloadId.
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
	b condBr: patOk then: hdrBlk else: leafChkBlk branchWeights: self emitBranchWeightsLikely.

	^ Dictionary new
		  at: #entryBlk put: chkBlk;
		  at: #preEndBlk put: preEndBlk;
		  at: #hdrBlk put: hdrBlk;
		  at: #leafChkBlk put: leafChkBlk;
		  at: #rcvr0 put: rcvr0;
		  at: #arrPtr put: arrInfo first;
		  at: #expArrCi put: arrInfo third;
		  at: #nsVal put: arrInfo second;
		  at: #acc0 put: acc0;
		  at: #blk put: blk;
		  at: #isAdd put: isAdd;
		  at: #isSub put: isSub;
		  yourself
]

{ #category : 'private - inject:into:' }
LLVMAOTFastLoopEmitter >> emitInjectIntoPureLeafLoopFrom: leafChkBlk guards: guards pc0Block: pc0Block [
	"Emit transactional pure-leaf 2-arg `@llvmir_aot_scan_leaf` + `@llvmir_aot_eval_leaf` loop for Collection>>#inject:into:."

	| b fn nsVal leafScanBlk leafPrepBlk filBcs parts leafHdrBlk iPhi iPhiIdx accPhi accPhiIdx hb0Blk doneBlk bodyBlk stepBlk el evalRes i1 |
	b := self builder.
	fn := self function.
	nsVal := guards at: #nsVal.

	b positionAtEnd: leafChkBlk.
	leafScanBlk := fn appendBlock: 'fl_inj_leaf_scan'.
	b
		condBr: (b icmp: #ule lhs: nsVal rhs: (LLVMValue i64: self class maxRollbackArraySlots))
		then: leafScanBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: leafScanBlk.
	filBcs := b
		          call: 'llvmir_aot_scan_leaf'
		          returnType: LLVMType i32
		          args: {
				          self vmArg.
				          (guards at: #blk).
				          (LLVMValue i32: 2).
				          (LLVMValue i32: 1) }
		          name: 'fil_bcs'.
	leafPrepBlk := fn appendBlock: 'fl_inj_leaf_prep'.
	b
		condBr: (b icmp: #ne lhs: filBcs rhs: (LLVMValue i32: 0))
		then: leafPrepBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: leafPrepBlk.
	parts := self emitLoadClosurePartsFor: (guards at: #blk) prefix: 'fil'.
	leafHdrBlk := fn appendBlock: 'fl_inj_leaf_hdr'.
	b br: leafHdrBlk.

	b positionAtEnd: leafHdrBlk.
	iPhi := b phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> parts fifth }.
	iPhiIdx := leafHdrBlk instructions size.
	accPhi := b phi: LLVMType i64 incoming: { (guards at: #acc0) -> parts fifth }.
	accPhiIdx := leafHdrBlk instructions size.
	hb0Blk := fn appendBlock: 'fl_inj_leaf_hb0'.
	doneBlk := fn appendBlock: 'fl_inj_leaf_done'.
	b
		condBr: (b icmp: #ult lhs: iPhi rhs: nsVal)
		then: hb0Blk
		else: doneBlk
		branchWeights: self emitBranchWeightsLikely.

	bodyBlk := fn appendBlock: 'fl_inj_leaf_body'.
	b positionAtEnd: hb0Blk.
	self
		emitRollbackHeartbeatGateForIndex: iPhi
		prefix: 'fil'
		dueBlock: pc0Block
		bodyBlock: bodyBlk.

	b positionAtEnd: bodyBlk.
	el := b
		      load: LLVMType i64
		      from: (b gepI8: (guards at: #arrPtr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8
		      tbaa: self module tbaaSpurPayloadId.
	evalRes := b
		           call: 'llvmir_aot_eval_leaf'
		           returnType: LLVMType i64
		           args: {
				           self vmArg.
				           parts first.
				           parts second.
				           accPhi.
				           el.
				           parts third.
				           parts fourth.
				           filBcs }
		           name: 'fil_r'.
	stepBlk := fn appendBlock: 'fl_inj_leaf_step'.
	b
		condBr: (b icmp: #eq lhs: evalRes rhs: (LLVMValue i64: LLVMAOTSharedClosureHelpers aotDeclineSentinel))
		then: pc0Block
		else: stepBlk
		branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	i1 := b addNuw: iPhi and: (LLVMValue i64: 1).
	b br: leafHdrBlk.

	self patchPhiLineAt: iPhiIdx inBlock: leafHdrBlk reg: iPhi type: LLVMType i64 incoming: {
			(LLVMValue i64: 0) -> parts fifth.
			i1 -> stepBlk }.
	self patchPhiLineAt: accPhiIdx inBlock: leafHdrBlk reg: accPhi type: LLVMType i64 incoming: {
			(guards at: #acc0) -> parts fifth.
			evalRes -> stepBlk }.

	b positionAtEnd: doneBlk.
	self emitFastLoopReturn: accPhi atPc: 18 methodValue: self methodArg prefix: 'fil'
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
		      align: 8
		      tbaa: self module tbaaSpurPayloadId.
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
	Returns `{ mRl. rRl. tvRl. reverifyOkBlk. accRl }`."

	| b fn hbCallBlk hbOkBlk hbBailBlk nsSmi i1Smi revFailBlk reverifyTvBlk reverifyOkBlk rlPair tvAccPair |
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
		align: 8
		tbaa: self module tbaaSpurPayloadId.
	nsSmi := spec at: #nsSmi.
	i1Smi := b or: (b shl: (b addNuw: iPhi and: (LLVMValue i64: 1)) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	b store: nsSmi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 1 numArgs: 1)) align: 8 tbaa: self module tbaaStackFrameId.
	b store: i1Smi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 2 numArgs: 1)) align: 8 tbaa: self module tbaaStackFrameId.
	b store: (LLVMValue i64: 9) to: (b gepI8: self spBasePtr offset: -8) align: 8 tbaa: self module tbaaStackFrameId.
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
	self
		emitReverifyPureArray: rlPair second
		expectedCi: (spec at: #expArrCi)
		expectedSlots: (spec at: #nsVal)
		prefix: 'fdp_r'
		okBlock: reverifyTvBlk
		failBlock: revFailBlk.

	b positionAtEnd: reverifyTvBlk.
	tvAccPair := self
		             emitReloadRemoteTempAndAccFromClosure: (self loadTempAt: 0)
		             tvByteOffset: (spec at: #tvOff)
		             minSlotIndex: (spec at: #riVal)
		             accByteOffset: (spec at: #riOff)
		             prefix: 'fdp_tv'
		             okBlock: reverifyOkBlk
		             failBlock: revFailBlk.

	b positionAtEnd: revFailBlk.
	self emitDoYieldStateToPc6: (spec at: #pc6Blk) nsSmi: nsSmi indexSmi: i1Smi.

	b positionAtEnd: reverifyOkBlk.
	b br: (spec at: #bodyBlk).
	^ {
		  rlPair first.
		  rlPair second.
		  tvAccPair first.
		  reverifyOkBlk.
		  tvAccPair second }
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitDoAccumLoopFrom: spec [
	"Emit transactional Pattern-2 register accumulator loop for SequenceableCollection>>#do:
	with 256-iteration heartbeat, GC/safepoint reload, and mid-loop yield to `pc_6_entry`."

	| b fn preEndBlk pc6Blk nsVal nsSmi riOff hdrBlk iPhi iPhiIdx accPhi accPhiIdx rcvrPhi rcvrPhiIdx tvPhi tvPhiIdx curMPhi curMPhiIdx hb0Blk doneBlk bodyBlk hbInfo rcvrBody curMBody tvBody accBody el useElem arithBlk rhsOop ovPair stepBlk yieldBlk i1 i1Smi |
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
	accBody := b phi: LLVMType i64 incoming: {
			           accPhi -> hb0Blk.
			           accPhi -> (spec at: #hbGateBlk).
			           hbInfo fifth -> hbInfo fourth }.

	el := b
		      load: LLVMType i64
		      from: (b gepI8: (b intToPtr: rcvrBody type: LLVMType ptr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8
		      tbaa: self module tbaaSpurPayloadId.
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
		          acc: accBody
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
	b store: accBody to: (b gepI8: (b intToPtr: tvBody type: LLVMType ptr) offset: riOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	i1Smi := b or: (b shl: (b addNuw: iPhi and: (LLVMValue i64: 1)) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	self emitDoYieldStateToPc6: pc6Blk nsSmi: nsSmi indexSmi: i1Smi.

	b positionAtEnd: doneBlk.
	b store: accPhi to: (b gepI8: (b intToPtr: tvPhi type: LLVMType ptr) offset: riOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	self emitFastLoopReturn: rcvrPhi atPc: 26 methodValue: curMPhi prefix: 'fdp'
]

{ #category : 'private - SequenceableCollection>>#do:' }
LLVMAOTFastLoopEmitter >> emitDoAccumMatchAndInitFrom: p2ChkBlk blkNs: blkNs blkPtr: blkPtr bcPtr: bcPtr arrInfo: arrInfo rcvr0: rcvr0 pc0Block: pc0Block [
	"Match 9-byte Pattern-2 remote-temp accumulator block and emit loop if matched."

	| b tbaaPay fn w0 b0 b1 b2 b3 b4 b5 b6 b7 b8 isFormA isFormB riVal tiVal isAdd isSub opOk retOk formOk p2InitBlk tvOff tv0 tvReadyBlk acc0 accReadyBlk spec |
	b := self builder.
	tbaaPay := self module tbaaSpurPayloadId.
	fn := self function.
	b positionAtEnd: p2ChkBlk.
	w0 := b load: LLVMType i32 from: bcPtr align: 1 tbaa: tbaaPay.
	b4 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 4) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b5 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 5) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b6 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 6) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b7 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 7) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b8 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 8) align: 1 tbaa: tbaaPay) to: LLVMType i32.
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
	tv0 := b load: LLVMType i64 from: (b gepI8: blkPtr offset: tvOff) align: 8 tbaa: tbaaPay.
	tvReadyBlk := fn appendBlock: 'fl_do_p2_tv_ok'.
	self emitVerifyMutableRemoteTempVector: tv0 minSlotIndex: riVal prefix: 'fd_tv0' okBlock: tvReadyBlk failBlock: pc0Block.

	b positionAtEnd: tvReadyBlk.
	acc0 := b
		        load: LLVMType i64
		        from: (b gepI8: (b intToPtr: tv0 type: LLVMType ptr) offset: (b add: (b shl: (b zext: riVal to: LLVMType i64) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		        align: 8
		        tbaa: tbaaPay.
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
	b store: nsSmi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 1 numArgs: 1)) align: 8 tbaa: self module tbaaStackFrameId.
	b store: i1Smi to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 2 numArgs: 1)) align: 8 tbaa: self module tbaaStackFrameId.
	b store: (LLVMValue i64: 9) to: (b gepI8: self spBasePtr offset: -8) align: 8 tbaa: self module tbaaStackFrameId.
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
		      align: 8
		      tbaa: self module tbaaSpurPayloadId.
	ovRes := b saddWithOverflow64: el and: (LLVMValue i64: 8).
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
	self declareFastLoopAotEvents.

	chkBlk := fn appendBlock: 'fl_do_chk'.
	arrBlk := fn appendBlock: 'fl_do_arr'.
	emptyBlk := fn appendBlock: 'fl_do_empty'.
	nonEmptyBlk := fn appendBlock: 'fl_do_nonempty'.

	"1. Verify aotFastFlags bit 6 (64 = Array>>#at:/at:put:/size verified)."
	b positionAtEnd: chkBlk.
	ff := b
		      load: LLVMType i32
		      from: (b gepI8: self vmArg offset: self targetLayout offAotFastFlagsPtr)
		      align: 4
		      tbaa: self module tbaaVmHotStateId.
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
		          and: (b icmp: #eq lhs: (b zext: (b load: LLVMType i8 from: bcPtr align: 1 tbaa: self module tbaaSpurPayloadId) to: LLVMType i32) rhs: (LLVMValue i32: 93)).
	isReadId := b
		            and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: 2))
		            and: (b icmp: #eq lhs: (b zext: (b load: LLVMType i16 from: bcPtr align: 1 tbaa: self module tbaaSpurPayloadId) to: LLVMType i32) rhs: (LLVMValue i32: 24128)).
	isReadPlusOne := b
		                 and: (b icmp: #eq lhs: blen rhs: (LLVMValue i32: 4))
		                 and: (b icmp: #eq lhs: (b load: LLVMType i32 from: bcPtr align: 1 tbaa: self module tbaaSpurPayloadId) rhs: (LLVMValue i32: 1583370560)).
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

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitRollbackHeartbeatGateForIndex: idxVal prefix: pfx dueBlock: dueBlk bodyBlock: bodyBlk [
	"Periodic stride-256 gate (`idx ~= 0 && (idx & 255) == 0`) branching to a direct `%vm_limp` safepoint block that rolls back to `dueBlk` (`pc_0_entry`)."

	| b fn doHb hbBlk ovf |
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
		       spCur: self spBasePtr
		       limPtr: self vmLimPtr
		       decrement: 256.
	b condBr: ovf then: dueBlk else: bodyBlk branchWeights: self emitBranchWeightsUnlikely.
	^ hbBlk
]

{ #category : 'private - helpers' }
LLVMAOTFastLoopEmitter >> emitSmiStrideHeartbeatGateForCur: curSmiVal spPtr: spCheckPtr prefix: pfx callBlock: callBlk bodyBlock: bodyBlk [
	"Periodic stride-256 gate on a tagged SmallInteger counter (`(cur & 2040) == 0`, since 255 << 3 = 2040) branching to a direct `%vm_limp` safepoint block."

	| b fn doHb hbBlk ovf |
	b := self builder.
	fn := self function.
	hbBlk := fn appendBlock: pfx , '_hb'.

	doHb := b
		        icmp: #eq
		        lhs: (b and: curSmiVal and: (LLVMValue i64: 2040))
		        rhs: (LLVMValue i64: 0).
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
LLVMAOTFastLoopEmitter >> ensureLeafBlockHelpers [

	LLVMAOTSharedClosureHelpers emitScanLeafOn: self module layout: self targetLayout.
	LLVMAOTSharedClosureHelpers emitEvalLeafOn: self module layout: self targetLayout
]

{ #category : 'private - Number>>#to:do:' }
LLVMAOTFastLoopEmitter >> emitNumberToDoFastLoopFallbackTo: pc0Block [
	"Emit Reflectivity-safe fast loop for Number>>#to:do: (Pattern-2 register accumulator + general `@llvmir_aot_eval_leaf` loop)."

	| b fn chkBlk scanBlk prepBlk p2ChkBlk genPreBlk flTodoHdr ff rcvr0 stop0 blk0 cond ftBcs parts cbPtr cbh cbns cbLen preOk |
	b := self builder.
	fn := self function.
	self ensureLeafBlockHelpers.
	self declareFastLoopAotEvents.

	chkBlk := fn appendBlock: 'fl_todo_chk'.
	scanBlk := fn appendBlock: 'fl_todo_scan'.
	prepBlk := fn appendBlock: 'fl_todo_prep'.

	b positionAtEnd: chkBlk.
	ff := b
		      load: LLVMType i32
		      from: (b gepI8: self vmArg offset: self targetLayout offAotFastFlagsPtr)
		      align: 4
		      tbaa: self module tbaaVmHotStateId.
	rcvr0 := self loadReceiver.
	stop0 := self loadTempAt: 0.
	blk0 := self loadTempAt: 1.
	cond := b
		        and: (b icmp: #ne lhs: (b and: ff and: (LLVMValue i32: 2)) rhs: (LLVMValue i32: 0))
		        and: (b icmp: #ne lhs: (b and: (b and: rcvr0 and: stop0) and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0)).
	b condBr: cond then: scanBlk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: scanBlk.
	ftBcs := b
		         call: 'llvmir_aot_scan_leaf'
		         returnType: LLVMType i32
		         args: {
				         self vmArg.
				         blk0.
				         (LLVMValue i32: 1).
				         (LLVMValue i32: 0) }
		         name: 'ft_bcs'.
	b
		condBr: (b icmp: #ne lhs: ftBcs rhs: (LLVMValue i32: 0))
		then: prepBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: prepBlk.
	parts := self emitLoadClosurePartsFor: blk0 prefix: 'ft'.
	cbPtr := b intToPtr: parts first type: LLVMType ptr.
	cbh := b load: LLVMType i32 from: cbPtr align: 4 tbaa: self module tbaaSpurHeaderId.
	cbns := b load: LLVMType i8 from: (b gepI8: cbPtr offset: 7) align: 1 tbaa: self module tbaaSpurHeaderId.
	cbLen := b
		         sub: (b add: (b shl: (b zext: cbns to: LLVMType i32) by: (LLVMValue i32: 3)) and: (LLVMValue i32: 8))
		         and: (b and: (b lshr: cbh by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift)) and: (LLVMValue i32: 7)).
	preOk := b
		         and: (b icmp: #ule lhs: (b add: ftBcs and: (LLVMValue i32: 9)) rhs: cbLen)
		         and: (b icmp: #sle lhs: rcvr0 rhs: stop0).

	p2ChkBlk := fn appendBlock: 'fl_todo_p2_chk'.
	genPreBlk := fn appendBlock: 'fl_todo_gen_pre'.
	flTodoHdr := fn appendBlock: 'fl_todo_hdr'.
	b condBr: preOk then: p2ChkBlk else: genPreBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: genPreBlk.
	b br: flTodoHdr.

	self
		emitNumberToDoPattern2From: p2ChkBlk
		parts: parts
		cbPtr: cbPtr
		bcs: ftBcs
		rcvr0: rcvr0
		stop0: stop0
		fallbackBlock: genPreBlk.
	self
		emitNumberToDoGeneralLoopAt: flTodoHdr
		from: genPreBlk
		parts: parts
		bcs: ftBcs
		rcvr0: rcvr0
		stop0: stop0.
	^ chkBlk
]

{ #category : 'private - Number>>#to:do:' }
LLVMAOTFastLoopEmitter >> emitNumberToDoGeneralLoopAt: flTodoHdr from: genPreBlk parts: parts bcs: ftBcs rcvr0: rcvr0 stop0: stop0 [
	"Emit general zero-frame `@llvmir_aot_eval_leaf` loop for Number>>#to:do:."

	| b fn curPhi curPhiIdx cbPhi cbPhiIdx brPhi brPhiIdx c0Phi c0PhiIdx c1Phi c1PhiIdx curMPhi curMPhiIdx hb0Blk doneBlk hbCallBlk bodyBlk hbGateBlk hbOkBlk hbBailBlk hbPartsBlk yieldBlk yieldOvBlk stepBlk rlPair blkRl scanRl rlParts cbBody brBody c0Body c1Body curMBody evalRes iov nxt ifl |
	b := self builder.
	fn := self function.

	b positionAtEnd: flTodoHdr.
	curPhi := b phi: LLVMType i64 incoming: { rcvr0 -> genPreBlk }.
	curPhiIdx := flTodoHdr instructions size.
	cbPhi := b phi: LLVMType i64 incoming: { parts first -> genPreBlk }.
	cbPhiIdx := flTodoHdr instructions size.
	brPhi := b phi: LLVMType i64 incoming: { parts second -> genPreBlk }.
	brPhiIdx := flTodoHdr instructions size.
	c0Phi := b phi: LLVMType i64 incoming: { parts third -> genPreBlk }.
	c0PhiIdx := flTodoHdr instructions size.
	c1Phi := b phi: LLVMType i64 incoming: { parts fourth -> genPreBlk }.
	c1PhiIdx := flTodoHdr instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> genPreBlk }.
	curMPhiIdx := flTodoHdr instructions size.

	hb0Blk := fn appendBlock: 'fl_todo_hb0'.
	doneBlk := fn appendBlock: 'fl_todo_done'.
	b condBr: (b icmp: #sle lhs: curPhi rhs: stop0) then: hb0Blk else: doneBlk branchWeights: self emitBranchWeightsLikely.

	hbCallBlk := fn appendBlock: 'fl_todo_hb_call'.
	bodyBlk := fn appendBlock: 'fl_todo_body'.
	b positionAtEnd: hb0Blk.
	hbGateBlk := self
		             emitSmiStrideHeartbeatGateForCur: curPhi
		             spPtr: self spBasePtr
		             prefix: 'ft'
		             callBlock: hbCallBlk
		             bodyBlock: bodyBlk.

	hbOkBlk := fn appendBlock: 'fl_todo_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_todo_hb_bail'.
	b positionAtEnd: hbCallBlk.
	b
		store: curPhi
		to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 2 numArgs: 2))
		align: 8
		tbaa: self module tbaaStackFrameId.
	self
		emitEventsHeartbeatCallAtPc: 2
		methodValue: curMPhi
		spPtr: self spBasePtr
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	hbPartsBlk := fn appendBlock: 'fl_todo_hb_parts'.
	yieldBlk := fn appendBlock: 'fl_todo_yield'.
	yieldOvBlk := fn appendBlock: 'fl_todo_yield_ov'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 2.
	blkRl := self loadTempAt: 1.
	scanRl := b
		          call: 'llvmir_aot_scan_leaf'
		          returnType: LLVMType i32
		          args: {
				          self vmArg.
				          blkRl.
				          (LLVMValue i32: 1).
				          (LLVMValue i32: 0) }
		          name: 'ft_srl'.
	b condBr: (b icmp: #eq lhs: scanRl rhs: ftBcs) then: hbPartsBlk else: yieldBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: hbPartsBlk.
	rlParts := self emitLoadClosurePartsFor: blkRl prefix: 'ftrl'.
	b br: bodyBlk.

	b positionAtEnd: bodyBlk.
	cbBody := b phi: LLVMType i64 incoming: {
			          cbPhi -> hb0Blk.
			          cbPhi -> hbGateBlk.
			          rlParts first -> rlParts fifth }.
	brBody := b phi: LLVMType i64 incoming: {
			          brPhi -> hb0Blk.
			          brPhi -> hbGateBlk.
			          rlParts second -> rlParts fifth }.
	c0Body := b phi: LLVMType i64 incoming: {
			          c0Phi -> hb0Blk.
			          c0Phi -> hbGateBlk.
			          rlParts third -> rlParts fifth }.
	c1Body := b phi: LLVMType i64 incoming: {
			          c1Phi -> hb0Blk.
			          c1Phi -> hbGateBlk.
			          rlParts fourth -> rlParts fifth }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> hbGateBlk.
			            rlPair first -> rlParts fifth }.
	evalRes := b
		           call: 'llvmir_aot_eval_leaf'
		           returnType: LLVMType i64
		           args: {
				           self vmArg.
				           cbBody.
				           brBody.
				           curPhi.
				           c0Body.
				           c1Body.
				           self vmNil.
				           ftBcs }
		           name: 'ft_r'.
	stepBlk := fn appendBlock: 'fl_todo_step'.
	b
		condBr: (b icmp: #eq lhs: evalRes rhs: (LLVMValue i64: LLVMAOTSharedClosureHelpers aotDeclineSentinel))
		then: yieldBlk
		else: stepBlk
		branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	iov := b saddWithOverflow64: curPhi and: (LLVMValue i64: 8).
	nxt := b extractValue: iov index: 0.
	ifl := b extractValue: iov index: 1.
	b condBr: ifl then: yieldOvBlk else: flTodoHdr branchWeights: self emitBranchWeightsUnlikely.

	self patchPhiLineAt: curPhiIdx inBlock: flTodoHdr reg: curPhi type: LLVMType i64 incoming: {
			rcvr0 -> genPreBlk.
			nxt -> stepBlk }.
	self patchPhiLineAt: cbPhiIdx inBlock: flTodoHdr reg: cbPhi type: LLVMType i64 incoming: {
			parts first -> genPreBlk.
			cbBody -> stepBlk }.
	self patchPhiLineAt: brPhiIdx inBlock: flTodoHdr reg: brPhi type: LLVMType i64 incoming: {
			parts second -> genPreBlk.
			brBody -> stepBlk }.
	self patchPhiLineAt: c0PhiIdx inBlock: flTodoHdr reg: c0Phi type: LLVMType i64 incoming: {
			parts third -> genPreBlk.
			c0Body -> stepBlk }.
	self patchPhiLineAt: c1PhiIdx inBlock: flTodoHdr reg: c1Phi type: LLVMType i64 incoming: {
			parts fourth -> genPreBlk.
			c1Body -> stepBlk }.
	self patchPhiLineAt: curMPhiIdx inBlock: flTodoHdr reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> genPreBlk.
			curMBody -> stepBlk }.

	b positionAtEnd: yieldOvBlk.
	self store: curPhi toTempAt: 2.
	b br: (self pcEntryBlockAt: 11).

	b positionAtEnd: yieldBlk.
	self store: curPhi toTempAt: 2.
	b br: (self pcEntryBlockAt: 2).

	b positionAtEnd: doneBlk.
	self emitFastLoopReturn: rcvr0 atPc: 19 methodValue: curMPhi prefix: 'ft'
]

{ #category : 'private - Number>>#to:do:' }
LLVMAOTFastLoopEmitter >> emitNumberToDoPattern2From: p2ChkBlk parts: parts cbPtr: cbPtr bcs: ftBcs rcvr0: rcvr0 stop0: stop0 fallbackBlock: genPreBlk [
	"Match 9-byte Pattern-2 `[:i | s := s + i]` accumulator block and emit register loop."

	| b tbaaPay fn c0 bcPtr w0 b0 ri ti arg b4 b5 b6 b7 b8 patOk tvChkBlk p2InitBlk riOff s0 p2HdrBlk |
	b := self builder.
	tbaaPay := self module tbaaSpurPayloadId.
	fn := self function.
	c0 := parts third.

	b positionAtEnd: p2ChkBlk.
	bcPtr := b gepI8: cbPtr offset: (b zext: ftBcs to: LLVMType i64).
	w0 := b load: LLVMType i32 from: bcPtr align: 1 tbaa: tbaaPay.
	b4 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 4) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b5 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 5) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b6 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 6) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b7 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 7) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b8 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 8) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b0 := b and: w0 and: (LLVMValue i32: 255).
	ri := b and: (b lshr: w0 by: (LLVMValue i32: 8)) and: (LLVMValue i32: 255).
	ti := b and: (b lshr: w0 by: (LLVMValue i32: 16)) and: (LLVMValue i32: 255).
	arg := b lshr: w0 by: (LLVMValue i32: 24).

	patOk := b
		         and: (b
				          and: (b icmp: #eq lhs: b0 rhs: (LLVMValue i32: 251))
				          and: (b icmp: #eq lhs: b4 rhs: (LLVMValue i32: 96)))
		         and: (b
				          and: (b
						           and: (b or: (b icmp: #eq lhs: b5 rhs: (LLVMValue i32: 252)) and: (b icmp: #eq lhs: b5 rhs: (LLVMValue i32: 253)))
						           and: (b icmp: #eq lhs: b6 rhs: ri))
				          and: (b
						           and: (b
								            and: (b icmp: #eq lhs: b7 rhs: (LLVMValue i32: 1))
								            and: (b or: (b icmp: #eq lhs: b8 rhs: (LLVMValue i32: 94)) and: (b icmp: #eq lhs: b8 rhs: (LLVMValue i32: 93))))
						           and: (b
								            and: (b icmp: #eq lhs: arg rhs: (LLVMValue i32: 64))
								            and: (b icmp: #eq lhs: ti rhs: (LLVMValue i32: 1))))).

	tvChkBlk := fn appendBlock: 'fl_todo_p2_tvchk'.
	p2InitBlk := fn appendBlock: 'fl_todo_p2_init'.
	p2HdrBlk := fn appendBlock: 'fl_todo_p2_hdr'.
	b condBr: patOk then: tvChkBlk else: genPreBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: tvChkBlk.
	self
		emitVerifyMutableRemoteTempVector: c0
		minSlotIndex: ri
		prefix: 'ftp_tv0'
		okBlock: p2InitBlk
		failBlock: genPreBlk.

	b positionAtEnd: p2InitBlk.
	riOff := b add: (b shl: (b zext: ri to: LLVMType i64) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8).
	s0 := b load: LLVMType i64 from: (b gepI8: (b intToPtr: c0 type: LLVMType ptr) offset: riOff) align: 8 tbaa: tbaaPay.
	b
		condBr: (b icmp: #ne lhs: (b and: s0 and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0))
		then: p2HdrBlk
		else: genPreBlk
		branchWeights: self emitBranchWeightsLikely.

	self
		emitNumberToDoPattern2LoopAt: p2HdrBlk
		from: p2InitBlk
		c0: c0
		ri: ri
		riOff: riOff
		s0: s0
		rcvr0: rcvr0
		stop0: stop0
]

{ #category : 'private - Number>>#to:do:' }
LLVMAOTFastLoopEmitter >> emitNumberToDoPattern2LoopAt: p2HdrBlk from: p2InitBlk c0: c0 ri: ri riOff: riOff s0: s0 rcvr0: rcvr0 stop0: stop0 [
	"Emit register loop for Number>>#to:do: Pattern-2 accumulator."

	| b fn curPhi curPhiIdx accPhi accPhiIdx tvPhi tvPhiIdx curMPhi curMPhiIdx hb0Blk doneBlk hbCallBlk bodyBlk hbGateBlk hbOkBlk hbBailBlk rlPair revTvBlk revOkBlk revFailBlk tvAccPair tvBody accBody curMBody sov sum sfl stepBlk iov nxt ifl ovBlk iovBlk |
	b := self builder.
	fn := self function.
	b positionAtEnd: p2HdrBlk.
	curPhi := b phi: LLVMType i64 incoming: { rcvr0 -> p2InitBlk }.
	curPhiIdx := p2HdrBlk instructions size.
	accPhi := b phi: LLVMType i64 incoming: { s0 -> p2InitBlk }.
	accPhiIdx := p2HdrBlk instructions size.
	tvPhi := b phi: LLVMType i64 incoming: { c0 -> p2InitBlk }.
	tvPhiIdx := p2HdrBlk instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> p2InitBlk }.
	curMPhiIdx := p2HdrBlk instructions size.

	hb0Blk := fn appendBlock: 'fl_todo_p2_hb0'.
	doneBlk := fn appendBlock: 'fl_todo_p2_done'.
	b condBr: (b icmp: #sle lhs: curPhi rhs: stop0) then: hb0Blk else: doneBlk branchWeights: self emitBranchWeightsLikely.

	hbCallBlk := fn appendBlock: 'fl_todo_p2_hb_call'.
	bodyBlk := fn appendBlock: 'fl_todo_p2_body'.
	b positionAtEnd: hb0Blk.
	hbGateBlk := self
		             emitSmiStrideHeartbeatGateForCur: curPhi
		             spPtr: self spBasePtr
		             prefix: 'ftp'
		             callBlock: hbCallBlk
		             bodyBlock: bodyBlk.

	hbOkBlk := fn appendBlock: 'fl_todo_p2_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_todo_p2_hb_bail'.
	b positionAtEnd: hbCallBlk.
	b store: accPhi to: (b gepI8: (b intToPtr: tvPhi type: LLVMType ptr) offset: riOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	b
		store: curPhi
		to: (b gepI8: self fpArg offset: (LLVMAOTFrameModel tempFpOffset: 2 numArgs: 2))
		align: 8
		tbaa: self module tbaaStackFrameId.
	self
		emitEventsHeartbeatCallAtPc: 2
		methodValue: curMPhi
		spPtr: self spBasePtr
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	revTvBlk := fn appendBlock: 'fl_todo_p2_rev_tv'.
	revOkBlk := fn appendBlock: 'fl_todo_p2_rev_ok'.
	revFailBlk := fn appendBlock: 'fl_todo_p2_rev_fail'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 2.
	b
		condBr: (b
				 and: (b icmp: #eq lhs: rlPair second rhs: rcvr0)
				 and: (b icmp: #eq lhs: (self loadTempAt: 0) rhs: stop0))
		then: revTvBlk
		else: revFailBlk
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: revTvBlk.
	tvAccPair := self
		             emitReloadRemoteTempAndAccFromClosure: (self loadTempAt: 1)
		             tvByteOffset: (LLVMValue i64: 40)
		             minSlotIndex: ri
		             accByteOffset: riOff
		             prefix: 'ftp_tvr'
		             okBlock: revOkBlk
		             failBlock: revFailBlk.

	b positionAtEnd: revFailBlk.
	self store: curPhi toTempAt: 2.
	b br: (self pcEntryBlockAt: 2).

	b positionAtEnd: revOkBlk.
	b br: bodyBlk.

	b positionAtEnd: bodyBlk.
	tvBody := b phi: LLVMType i64 incoming: {
			          tvPhi -> hb0Blk.
			          tvPhi -> hbGateBlk.
			          tvAccPair first -> revOkBlk }.
	accBody := b phi: LLVMType i64 incoming: {
			           accPhi -> hb0Blk.
			           accPhi -> hbGateBlk.
			           tvAccPair second -> revOkBlk }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> hbGateBlk.
			            rlPair first -> revOkBlk }.
	sov := b saddWithOverflow64: accBody and: (b add: curPhi and: (LLVMValue i64: -1)).
	sum := b extractValue: sov index: 0.
	sfl := b extractValue: sov index: 1.
	stepBlk := fn appendBlock: 'fl_todo_p2_step'.
	ovBlk := fn appendBlock: 'fl_todo_p2_ov'.
	iovBlk := fn appendBlock: 'fl_todo_p2_iov'.
	b condBr: sfl then: ovBlk else: stepBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	iov := b saddWithOverflow64: curPhi and: (LLVMValue i64: 8).
	nxt := b extractValue: iov index: 0.
	ifl := b extractValue: iov index: 1.
	b condBr: ifl then: iovBlk else: p2HdrBlk branchWeights: self emitBranchWeightsUnlikely.

	self patchPhiLineAt: curPhiIdx inBlock: p2HdrBlk reg: curPhi type: LLVMType i64 incoming: {
			rcvr0 -> p2InitBlk.
			nxt -> stepBlk }.
	self patchPhiLineAt: accPhiIdx inBlock: p2HdrBlk reg: accPhi type: LLVMType i64 incoming: {
			s0 -> p2InitBlk.
			sum -> stepBlk }.
	self patchPhiLineAt: tvPhiIdx inBlock: p2HdrBlk reg: tvPhi type: LLVMType i64 incoming: {
			c0 -> p2InitBlk.
			tvBody -> stepBlk }.
	self patchPhiLineAt: curMPhiIdx inBlock: p2HdrBlk reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> p2InitBlk.
			curMBody -> stepBlk }.

	b positionAtEnd: ovBlk.
	b store: accBody to: (b gepI8: (b intToPtr: tvBody type: LLVMType ptr) offset: riOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	self store: curPhi toTempAt: 2.
	b br: (self pcEntryBlockAt: 2).

	b positionAtEnd: iovBlk.
	b store: sum to: (b gepI8: (b intToPtr: tvBody type: LLVMType ptr) offset: riOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	self store: curPhi toTempAt: 2.
	b br: (self pcEntryBlockAt: 11).

	b positionAtEnd: doneBlk.
	b store: accPhi to: (b gepI8: (b intToPtr: tvPhi type: LLVMType ptr) offset: riOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	self emitFastLoopReturn: rcvr0 atPc: 19 methodValue: curMPhi prefix: 'ftp'
]

{ #category : 'private - Dictionary>>#associationsDo:' }
LLVMAOTFastLoopEmitter >> emitAdoHeartbeatAt: hbCallBlk rcvr: rcvrPhi darr: darrPhi curM: curMPhi guards: guards bodyBlock: ldBlk pc0Block: pc0Block [
	"Emit heartbeat spill/call/reload/reverify for Dictionary>>#associationsDo: pure-leaf loop."

	| b fn hbOkBlk hbBailBlk preTally preArrHash rlPair dictRev revBlkBlk revPartsBlk blkRl scanRl rlParts |
	b := self builder.
	fn := self function.
	hbOkBlk := fn appendBlock: 'fl_ado_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_ado_hb_bail'.
	b positionAtEnd: hbCallBlk.
	self emitSpillTemps.
	preTally := b load: LLVMType i64 from: (b gepI8: (b intToPtr: rcvrPhi type: LLVMType ptr) offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
	preArrHash := self emitLoadSpurIdentityHash22FromPtr: (b intToPtr: darrPhi type: LLVMType ptr).
	self
		emitEventsHeartbeatCallAtPc: 0
		methodValue: curMPhi
		spPtr: self spBasePtr
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	revBlkBlk := fn appendBlock: 'fl_ado_rev_blk'.
	revPartsBlk := fn appendBlock: 'fl_ado_rev_parts'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 1.
	dictRev := self
		           emitReverifyDictionaryAfterHeartbeat: rlPair second
		           expectedDictCi: (guards at: #dci)
		           preTally: preTally
		           expectedArrCi: (guards at: #expArrCi)
		           preArrNs: (guards at: #nsVal)
		           preArrHash: preArrHash
		           prefix: 'fa_rev'
		           okBlock: revBlkBlk
		           failBlock: pc0Block.

	b positionAtEnd: revBlkBlk.
	blkRl := self loadTempAt: 0.
	scanRl := b
		          call: 'llvmir_aot_scan_leaf'
		          returnType: LLVMType i32
		          args: {
				          self vmArg.
				          blkRl.
				          (LLVMValue i32: 1).
				          (LLVMValue i32: 1) }
		          name: 'fa_srl'.
	b
		condBr: (b icmp: #eq lhs: scanRl rhs: (guards at: #faBcs))
		then: revPartsBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: revPartsBlk.
	rlParts := self emitLoadClosurePartsFor: blkRl prefix: 'farl'.
	b br: ldBlk.
	^ {
		  rlParts fifth.
		  rlPair first.
		  rlPair second.
		  dictRev first.
		  rlParts }
]

{ #category : 'private - Dictionary>>#associationsDo:' }
LLVMAOTFastLoopEmitter >> emitAdoPureLeafLoopWithGuards: guards doneBlock: doneBlk pc0Block: pc0Block [
	"Emit transactional pure-leaf loop for Dictionary>>#associationsDo:."

	| b fn parts hdrBlk phiIdxs iPhi rcvrPhi darrPhi cbPhi brPhi c0Phi c1Phi curMPhi hb0Blk hbCallBlk ldBlk hbGateBlk revInfo rlParts callBlk stepBlk rcvrBody darrBody cbBody brBody c0Body c1Body curMBody el evalRes i1 |
	b := self builder.
	fn := self function.
	parts := guards at: #parts.
	hdrBlk := fn appendBlock: 'fl_ado_hdr'.
	b br: hdrBlk.

	b positionAtEnd: hdrBlk.
	phiIdxs := OrderedCollection new: 8.
	iPhi := b phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.
	rcvrPhi := b phi: LLVMType i64 incoming: { (guards at: #rcvr0) -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.
	darrPhi := b phi: LLVMType i64 incoming: { (guards at: #darr) -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.
	cbPhi := b phi: LLVMType i64 incoming: { parts first -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.
	brPhi := b phi: LLVMType i64 incoming: { parts second -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.
	c0Phi := b phi: LLVMType i64 incoming: { parts third -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.
	c1Phi := b phi: LLVMType i64 incoming: { parts fourth -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> parts fifth }.
	phiIdxs add: hdrBlk instructions size.

	hb0Blk := fn appendBlock: 'fl_ado_hb0'.
	b
		condBr: (b icmp: #ult lhs: iPhi rhs: (guards at: #nsVal))
		then: hb0Blk
		else: doneBlk
		branchWeights: self emitBranchWeightsLikely.

	hbCallBlk := fn appendBlock: 'fl_ado_hb_call'.
	ldBlk := fn appendBlock: 'fl_ado_ld'.
	b positionAtEnd: hb0Blk.
	hbGateBlk := self
		             emitHeartbeatGateForIndex: iPhi
		             spPtr: self spBasePtr
		             prefix: 'fa'
		             callBlock: hbCallBlk
		             bodyBlock: ldBlk.
	revInfo := self
		           emitAdoHeartbeatAt: hbCallBlk
		           rcvr: rcvrPhi
		           darr: darrPhi
		           curM: curMPhi
		           guards: guards
		           bodyBlock: ldBlk
		           pc0Block: pc0Block.
	rlParts := revInfo fifth.

	callBlk := fn appendBlock: 'fl_ado_call'.
	stepBlk := fn appendBlock: 'fl_ado_step'.
	b positionAtEnd: ldBlk.
	rcvrBody := b phi: LLVMType i64 incoming: {
			            rcvrPhi -> hb0Blk.
			            rcvrPhi -> hbGateBlk.
			            revInfo third -> revInfo first }.
	darrBody := b phi: LLVMType i64 incoming: {
			            darrPhi -> hb0Blk.
			            darrPhi -> hbGateBlk.
			            revInfo fourth -> revInfo first }.
	cbBody := b phi: LLVMType i64 incoming: {
			          cbPhi -> hb0Blk.
			          cbPhi -> hbGateBlk.
			          rlParts first -> revInfo first }.
	brBody := b phi: LLVMType i64 incoming: {
			          brPhi -> hb0Blk.
			          brPhi -> hbGateBlk.
			          rlParts second -> revInfo first }.
	c0Body := b phi: LLVMType i64 incoming: {
			          c0Phi -> hb0Blk.
			          c0Phi -> hbGateBlk.
			          rlParts third -> revInfo first }.
	c1Body := b phi: LLVMType i64 incoming: {
			          c1Phi -> hb0Blk.
			          c1Phi -> hbGateBlk.
			          rlParts fourth -> revInfo first }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> hbGateBlk.
			            revInfo second -> revInfo first }.
	el := b
		      load: LLVMType i64
		      from: (b gepI8: (b intToPtr: darrBody type: LLVMType ptr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8
		      tbaa: self module tbaaSpurPayloadId.
	b
		condBr: (b icmp: #eq lhs: el rhs: self vmNil)
		trueBlock: stepBlk
		falseBlock: callBlk
		unpredictable: self isBranchlessEnabled.

	b positionAtEnd: callBlk.
	evalRes := b
		           call: 'llvmir_aot_eval_leaf'
		           returnType: LLVMType i64
		           args: {
				           self vmArg.
				           cbBody.
				           brBody.
				           el.
				           c0Body.
				           c1Body.
				           self vmNil.
				           (guards at: #faBcs) }
		           name: 'fa_r'.
	b
		condBr: (b icmp: #eq lhs: evalRes rhs: (LLVMValue i64: LLVMAOTSharedClosureHelpers aotDeclineSentinel))
		then: pc0Block
		else: stepBlk
		branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	i1 := b addNuw: iPhi and: (LLVMValue i64: 1).
	b br: hdrBlk.

	self patchPhiLineAt: (phiIdxs at: 1) inBlock: hdrBlk reg: iPhi type: LLVMType i64 incoming: {
			(LLVMValue i64: 0) -> parts fifth.
			i1 -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 2) inBlock: hdrBlk reg: rcvrPhi type: LLVMType i64 incoming: {
			(guards at: #rcvr0) -> parts fifth.
			rcvrBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 3) inBlock: hdrBlk reg: darrPhi type: LLVMType i64 incoming: {
			(guards at: #darr) -> parts fifth.
			darrBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 4) inBlock: hdrBlk reg: cbPhi type: LLVMType i64 incoming: {
			parts first -> parts fifth.
			cbBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 5) inBlock: hdrBlk reg: brPhi type: LLVMType i64 incoming: {
			parts second -> parts fifth.
			brBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 6) inBlock: hdrBlk reg: c0Phi type: LLVMType i64 incoming: {
			parts third -> parts fifth.
			c0Body -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 7) inBlock: hdrBlk reg: c1Phi type: LLVMType i64 incoming: {
			parts fourth -> parts fifth.
			c1Body -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 8) inBlock: hdrBlk reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> parts fifth.
			curMBody -> stepBlk }.

	b positionAtEnd: doneBlk.
	self emitFastLoopReturn: rcvrPhi atPc: 14 methodValue: curMPhi prefix: 'fado'
]

{ #category : 'private - Dictionary>>#associationsDo:' }
LLVMAOTFastLoopEmitter >> emitDictionaryAssociationsDoFastLoopFallbackTo: pc0Block [
	"Emit transactional pure-leaf fast loop for Dictionary>>#associationsDo:."

	| b fn chkBlk litBlk dictBlk tchkBlk emptyBlk arrBlk prepBlk doneBlk ff rcvr0 ok0 mPtr lit0 da dh dci dns dtally darr df dok arrInfo blk0 faBcs parts guards |
	b := self builder.
	fn := self function.
	self ensureLeafBlockHelpers.
	self declareFastLoopAotEvents.

	chkBlk := fn appendBlock: 'fl_ado_chk'.
	litBlk := fn appendBlock: 'fl_ado_lit'.
	dictBlk := fn appendBlock: 'fl_ado_dict'.
	tchkBlk := fn appendBlock: 'fl_ado_tchk'.
	emptyBlk := fn appendBlock: 'fl_ado_empty'.
	arrBlk := fn appendBlock: 'fl_ado_arr'.
	prepBlk := fn appendBlock: 'fl_ado_prep'.
	doneBlk := fn appendBlock: 'fl_ado_done'.

	b positionAtEnd: chkBlk.
	ff := b
		      load: LLVMType i32
		      from: (b gepI8: self vmArg offset: self targetLayout offAotFastFlagsPtr)
		      align: 4
		      tbaa: self module tbaaVmHotStateId.
	rcvr0 := self loadReceiver.
	ok0 := b
		       and: (b icmp: #eq lhs: (b and: ff and: (LLVMValue i32: 74)) rhs: (LLVMValue i32: 74))
		       and: (b icmp: #eq lhs: (b and: rcvr0 and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask)) rhs: (LLVMValue i64: 0)).
	b condBr: ok0 then: litBlk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: litBlk.
	mPtr := b intToPtr: self methodArg type: LLVMType ptr.
	lit0 := b load: LLVMType i64 from: (b gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: 0)) align: 8 tbaa: self module tbaaSpurPayloadId.
	self
		emitInnerCompiledBlockMatch10: lit0
		expectedBytes: self class dictionaryAssociationsDoInnerBlockBytecodes
		prefix: 'fa_icb'
		failBlock: pc0Block
		okBlock: dictBlk.

	b positionAtEnd: dictBlk.
	da := b intToPtr: rcvr0 type: LLVMType ptr.
	dh := b load: LLVMType i32 from: da align: 4 tbaa: self module tbaaSpurHeaderId.
	dci := b and: dh and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	dns := b load: LLVMType i8 from: (b gepI8: da offset: 7) align: 1 tbaa: self module tbaaSpurHeaderId.
	dtally := b load: LLVMType i64 from: (b gepI8: da offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
	darr := b load: LLVMType i64 from: (b gepI8: da offset: 16) align: 8 tbaa: self module tbaaSpurPayloadId.
	df := b
		      and: (b lshr: dh by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		      and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	dok := b
		       and: (b
				        and: (b icmp: #ne lhs: (b and: dh and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
				        and: (b
						         icmp: #eq
						         lhs: (b and: dtally and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
						         rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag)))
		       and: (b
				        and: (b icmp: #ule lhs: df rhs: (LLVMValue i32: 5))
				        and: (b icmp: #uge lhs: dns rhs: (LLVMValue i8: 2))).
	b condBr: dok then: tchkBlk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: tchkBlk.
	b condBr: (b icmp: #eq lhs: dtally rhs: (LLVMValue i64: 1)) then: emptyBlk else: arrBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: emptyBlk.
	self emitFastLoopReturn: rcvr0 atPc: 4 methodValue: self methodArg prefix: 'fado_empty'.

	b positionAtEnd: arrBlk.
	arrInfo := self
		           emitPureArrayCheckOn: darr
		           maxSlots: self class maxRollbackArraySlots
		           prefix: 'fa'
		           failBlock: pc0Block.
	blk0 := self loadTempAt: 0.
	faBcs := b
		         call: 'llvmir_aot_scan_leaf'
		         returnType: LLVMType i32
		         args: {
				         self vmArg.
				         blk0.
				         (LLVMValue i32: 1).
				         (LLVMValue i32: 1) }
		         name: 'fa_bcs'.
	b
		condBr: (b icmp: #ne lhs: faBcs rhs: (LLVMValue i32: 0))
		then: prepBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: prepBlk.
	parts := self emitLoadClosurePartsFor: blk0 prefix: 'fa'.
	guards := Dictionary new
		          at: #rcvr0 put: rcvr0;
		          at: #dci put: dci;
		          at: #darr put: darr;
		          at: #nsVal put: arrInfo second;
		          at: #expArrCi put: arrInfo third;
		          at: #faBcs put: faBcs;
		          at: #parts put: parts;
		          yourself.
	self emitAdoPureLeafLoopWithGuards: guards doneBlock: doneBlk pc0Block: pc0Block.
	^ chkBlk
]

{ #category : 'private - Dictionary>>#keysAndValuesDo:' }
LLVMAOTFastLoopEmitter >> emitDictionaryKeysAndValuesDoFastLoopFallbackTo: pc0Block [
	"Emit transactional fast loop for Dictionary>>#keysAndValuesDo: (Pattern-2 register accumulator + pure-leaf loop)."

	| guards p2ChkBlk chkPureBlk doneBlk |
	self ensureLeafBlockHelpers.
	self declareFastLoopAotEvents.

	guards := self emitKvdGuardsFallbackTo: pc0Block.
	p2ChkBlk := guards at: #p2ChkBlk.
	chkPureBlk := guards at: #chkPureBlk.
	doneBlk := guards at: #doneBlk.

	self emitKvdPattern2From: p2ChkBlk guards: guards fallbackPureBlock: chkPureBlk pc0Block: pc0Block.
	self emitKvdPureLeafLoopFrom: chkPureBlk guards: guards doneBlock: doneBlk pc0Block: pc0Block.
	^ guards at: #entryBlk
]

{ #category : 'private - Dictionary>>#keysAndValuesDo:' }
LLVMAOTFastLoopEmitter >> emitKvdGuardsFallbackTo: pc0Block [
	"Verify exact Dictionary class, Association classIdx, outer/inner literals, pure Array storage, and 2-arg leaf closure."

	| b fn chkBlk dictBlk lit1Blk lit0Blk icbKBlk icbVvBlk tchkBlk emptyBlk arrBlk prepBlk p2ChkBlk chkPureBlk doneBlk ff dci aci rcvr0 ok0 da dh dns dtally darr rci df dok mPtr lit1 lit0 icbPtr arrInfo blk0 fkBcs parts cbPtr cbh cbns cbLen |
	b := self builder.
	fn := self function.
	chkBlk := fn appendBlock: 'fl_kvd_chk'.
	dictBlk := fn appendBlock: 'fl_kvd_dict'.
	lit1Blk := fn appendBlock: 'fl_kvd_lit1'.
	lit0Blk := fn appendBlock: 'fl_kvd_lit0'.
	icbKBlk := fn appendBlock: 'fl_kvd_icb_k'.
	icbVvBlk := fn appendBlock: 'fl_kvd_icb_vv'.
	tchkBlk := fn appendBlock: 'fl_kvd_tchk'.
	emptyBlk := fn appendBlock: 'fl_kvd_empty'.
	arrBlk := fn appendBlock: 'fl_kvd_arr'.
	prepBlk := fn appendBlock: 'fl_kvd_prep'.
	p2ChkBlk := fn appendBlock: 'fl_kvd_p2_chk'.
	chkPureBlk := fn appendBlock: 'fl_kvd_chk_pure'.
	doneBlk := fn appendBlock: 'fl_kvd_done'.

	b positionAtEnd: chkBlk.
	ff := b
		      load: LLVMType i32
		      from: (b gepI8: self vmArg offset: self targetLayout offAotFastFlagsPtr)
		      align: 4
		      tbaa: self module tbaaVmHotStateId.
	dci := b lshr: ff by: (LLVMValue i32: 10).
	aci := b
		       load: LLVMType i32
		       from: (b gepI8: self vmArg offset: self targetLayout offAssocClassIdx)
		       align: 4
		       tbaa: self module tbaaVmHotStateId.
	rcvr0 := self loadReceiver.
	ok0 := b
		       and: (b
				        and: (b icmp: #eq lhs: (b and: ff and: (LLVMValue i32: 120)) rhs: (LLVMValue i32: 120))
				        and: (b icmp: #ne lhs: dci rhs: (LLVMValue i32: 0)))
		       and: (b
				        and: (b icmp: #ne lhs: aci rhs: (LLVMValue i32: -1))
				        and: (b icmp: #eq lhs: (b and: rcvr0 and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask)) rhs: (LLVMValue i64: 0))).
	b condBr: ok0 then: dictBlk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: dictBlk.
	da := b intToPtr: rcvr0 type: LLVMType ptr.
	dh := b load: LLVMType i32 from: da align: 4 tbaa: self module tbaaSpurHeaderId.
	dns := b load: LLVMType i8 from: (b gepI8: da offset: 7) align: 1 tbaa: self module tbaaSpurHeaderId.
	dtally := b load: LLVMType i64 from: (b gepI8: da offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
	darr := b load: LLVMType i64 from: (b gepI8: da offset: 16) align: 8 tbaa: self module tbaaSpurPayloadId.
	rci := b and: dh and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	df := b
		      and: (b lshr: dh by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		      and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	dok := b
		       and: (b
				        and: (b icmp: #eq lhs: rci rhs: dci)
				        and: (b
						         icmp: #eq
						         lhs: (b and: dtally and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
						         rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag)))
		       and: (b
				        and: (b icmp: #ule lhs: df rhs: (LLVMValue i32: 5))
				        and: (b icmp: #uge lhs: dns rhs: (LLVMValue i8: 2))).
	b condBr: dok then: lit1Blk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: lit1Blk.
	mPtr := b intToPtr: self methodArg type: LLVMType ptr.
	lit1 := b load: LLVMType i64 from: (b gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: 1)) align: 8 tbaa: self module tbaaSpurPayloadId.
	self
		emitByteSymbolMatch: lit1
		string: 'associationsDo:'
		prefix: 'fk_ado_sym'
		failBlock: pc0Block
		okBlock: lit0Blk.

	b positionAtEnd: lit0Blk.
	lit0 := b load: LLVMType i64 from: (b gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: 0)) align: 8 tbaa: self module tbaaSpurPayloadId.
	icbPtr := self
		          emitInnerCompiledBlockMatch: lit0
		          expectedBytes: self class dictionaryKeysAndValuesDoInnerBlockBytecodes
		          prefix: 'fk_icb'
		          failBlock: pc0Block
		          okBlock: icbKBlk.

	b positionAtEnd: icbKBlk.
	self
		emitByteSymbolMatch: (b load: LLVMType i64 from: (b gepI8: icbPtr offset: (LLVMAOTFrameModel literalByteOffset: 0)) align: 8 tbaa: self module tbaaSpurPayloadId)
		string: 'key'
		prefix: 'fk_ik'
		failBlock: pc0Block
		okBlock: icbVvBlk.

	b positionAtEnd: icbVvBlk.
	self
		emitByteSymbolMatch: (b load: LLVMType i64 from: (b gepI8: icbPtr offset: (LLVMAOTFrameModel literalByteOffset: 1)) align: 8 tbaa: self module tbaaSpurPayloadId)
		string: 'value:value:'
		prefix: 'fk_ivv'
		failBlock: pc0Block
		okBlock: tchkBlk.

	b positionAtEnd: tchkBlk.
	b condBr: (b icmp: #eq lhs: dtally rhs: (LLVMValue i64: 1)) then: emptyBlk else: arrBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: emptyBlk.
	self emitFastLoopReturn: rcvr0 atPc: 6 methodValue: self methodArg prefix: 'fkvd_empty'.

	b positionAtEnd: arrBlk.
	arrInfo := self
		           emitPureArrayCheckOn: darr
		           maxSlots: self class maxRollbackArraySlots
		           prefix: 'fk'
		           failBlock: pc0Block.
	blk0 := self loadTempAt: 0.
	fkBcs := b
		         call: 'llvmir_aot_scan_leaf'
		         returnType: LLVMType i32
		         args: {
				         self vmArg.
				         blk0.
				         (LLVMValue i32: 2).
				         (LLVMValue i32: 0) }
		         name: 'fk_bcs'.
	b
		condBr: (b icmp: #ne lhs: fkBcs rhs: (LLVMValue i32: 0))
		then: prepBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: prepBlk.
	parts := self emitLoadClosurePartsFor: blk0 prefix: 'fk'.
	cbPtr := b intToPtr: parts first type: LLVMType ptr.
	cbh := b load: LLVMType i32 from: cbPtr align: 4 tbaa: self module tbaaSpurHeaderId.
	cbns := b load: LLVMType i8 from: (b gepI8: cbPtr offset: 7) align: 1 tbaa: self module tbaaSpurHeaderId.
	cbLen := b
		         sub: (b add: (b shl: (b zext: cbns to: LLVMType i32) by: (LLVMValue i32: 3)) and: (LLVMValue i32: 8))
		         and: (b and: (b lshr: cbh by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift)) and: (LLVMValue i32: 7)).
	b
		condBr: (b icmp: #ule lhs: (b add: fkBcs and: (LLVMValue i32: 9)) rhs: cbLen)
		then: p2ChkBlk
		else: chkPureBlk
		branchWeights: self emitBranchWeightsLikely.

	^ Dictionary new
		  at: #entryBlk put: chkBlk;
		  at: #p2ChkBlk put: p2ChkBlk;
		  at: #chkPureBlk put: chkPureBlk;
		  at: #doneBlk put: doneBlk;
		  at: #rcvr0 put: rcvr0;
		  at: #dtally put: dtally;
		  at: #darr put: darr;
		  at: #dci put: dci;
		  at: #aci put: aci;
		  at: #arrPtr put: arrInfo first;
		  at: #nsVal put: arrInfo second;
		  at: #expArrCi put: arrInfo third;
		  at: #blk0 put: blk0;
		  at: #fkBcs put: fkBcs;
		  at: #parts put: parts;
		  at: #cbPtr put: cbPtr;
		  yourself
]

{ #category : 'private - Dictionary>>#keysAndValuesDo:' }
LLVMAOTFastLoopEmitter >> emitKvdPattern2From: p2ChkBlk guards: guards fallbackPureBlock: chkPureBlk pc0Block: pc0Block [
	"Match 9-byte Pattern-2 `[:k :v | s := s + v/k]` block and emit transactional register loop."

	| b tbaaPay fn parts c0 bcPtr w0 b0 ri ti arg b4 b5 b6 b7 b8 isKey patOk tvChkBlk p2InitBlk riOff s0 p2HdrBlk |
	b := self builder.
	tbaaPay := self module tbaaSpurPayloadId.
	fn := self function.
	parts := guards at: #parts.
	c0 := parts third.

	b positionAtEnd: p2ChkBlk.
	bcPtr := b gepI8: (guards at: #cbPtr) offset: (b zext: (guards at: #fkBcs) to: LLVMType i64).
	w0 := b load: LLVMType i32 from: bcPtr align: 1 tbaa: tbaaPay.
	b4 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 4) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b5 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 5) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b6 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 6) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b7 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 7) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b8 := b zext: (b load: LLVMType i8 from: (b gepI8: bcPtr offset: 8) align: 1 tbaa: tbaaPay) to: LLVMType i32.
	b0 := b and: w0 and: (LLVMValue i32: 255).
	ri := b and: (b lshr: w0 by: (LLVMValue i32: 8)) and: (LLVMValue i32: 255).
	ti := b and: (b lshr: w0 by: (LLVMValue i32: 16)) and: (LLVMValue i32: 255).
	arg := b lshr: w0 by: (LLVMValue i32: 24).
	isKey := b icmp: #eq lhs: arg rhs: (LLVMValue i32: 64).

	patOk := b
		         and: (b
				          and: (b icmp: #eq lhs: b0 rhs: (LLVMValue i32: 251))
				          and: (b icmp: #eq lhs: b4 rhs: (LLVMValue i32: 96)))
		         and: (b
				          and: (b
						           and: (b or: (b icmp: #eq lhs: b5 rhs: (LLVMValue i32: 252)) and: (b icmp: #eq lhs: b5 rhs: (LLVMValue i32: 253)))
						           and: (b and: (b icmp: #eq lhs: b6 rhs: ri) and: (b icmp: #eq lhs: b7 rhs: ti)))
				          and: (b
						           and: (b or: (b icmp: #eq lhs: b8 rhs: (LLVMValue i32: 94)) and: (b icmp: #eq lhs: b8 rhs: (LLVMValue i32: 93)))
						           and: (b
								            and: (b or: isKey and: (b icmp: #eq lhs: arg rhs: (LLVMValue i32: 65)))
								            and: (b icmp: #eq lhs: ti rhs: (LLVMValue i32: 2))))).

	tvChkBlk := fn appendBlock: 'fl_kvd_p2_tvchk'.
	p2InitBlk := fn appendBlock: 'fl_kvd_p2_init'.
	p2HdrBlk := fn appendBlock: 'fl_kvd_p2_hdr'.
	b condBr: patOk then: tvChkBlk else: chkPureBlk branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: tvChkBlk.
	self
		emitVerifyMutableRemoteTempVector: c0
		minSlotIndex: ri
		prefix: 'fkp_tv0'
		okBlock: p2InitBlk
		failBlock: pc0Block.

	b positionAtEnd: p2InitBlk.
	riOff := b add: (b shl: (b zext: ri to: LLVMType i64) by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8).
	s0 := b load: LLVMType i64 from: (b gepI8: (b intToPtr: c0 type: LLVMType ptr) offset: riOff) align: 8 tbaa: tbaaPay.
	b
		condBr: (b
				 icmp: #eq
				 lhs: (b and: s0 and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				 rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag))
		then: p2HdrBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	guards
		at: #p2HdrBlk put: p2HdrBlk;
		at: #p2InitBlk put: p2InitBlk;
		at: #c0 put: c0;
		at: #ri put: ri;
		at: #riOff put: riOff;
		at: #s0 put: s0;
		at: #isKey put: isKey.
	self emitKvdPattern2LoopWithGuards: guards pc0Block: pc0Block
]

{ #category : 'private - Dictionary>>#keysAndValuesDo:' }
LLVMAOTFastLoopEmitter >> emitKvdPattern2HeartbeatAt: hbCallBlk rcvr: rcvrPhi darr: darrPhi acc: accPhi curM: curMPhi guards: guards bodyBlock: ldBlk pc0Block: pc0Block [
	"Emit heartbeat spill/call/reload/reverify for Dictionary>>#keysAndValuesDo: Pattern-2 loop."

	| b fn hbOkBlk hbBailBlk revTvBlk revAccEqBlk revOkBlk preTally preArrHash rlPair rRl dictRev tvAccPair accStay |
	b := self builder.
	fn := self function.
	hbOkBlk := fn appendBlock: 'fl_kvd_p2_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_kvd_p2_hb_bail'.
	b positionAtEnd: hbCallBlk.
	self emitSpillTemps.
	preTally := b load: LLVMType i64 from: (b gepI8: (b intToPtr: rcvrPhi type: LLVMType ptr) offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
	preArrHash := self emitLoadSpurIdentityHash22FromPtr: (b intToPtr: darrPhi type: LLVMType ptr).
	self
		emitEventsHeartbeatCallAtPc: 0
		methodValue: curMPhi
		spPtr: self spBasePtr
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	revTvBlk := fn appendBlock: 'fl_kvd_p2_rev_tv'.
	revAccEqBlk := fn appendBlock: 'fl_kvd_p2_rev_acceq'.
	revOkBlk := fn appendBlock: 'fl_kvd_p2_rev_ok'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 1.
	rRl := rlPair second.
	dictRev := self
		           emitReverifyDictionaryAfterHeartbeat: rRl
		           expectedDictCi: (guards at: #dci)
		           preTally: preTally
		           expectedArrCi: (guards at: #expArrCi)
		           preArrNs: (guards at: #nsVal)
		           preArrHash: preArrHash
		           prefix: 'fkp_rev'
		           okBlock: revTvBlk
		           failBlock: pc0Block.

	b positionAtEnd: revTvBlk.
	tvAccPair := self
		             emitReloadRemoteTempAndAccFromClosure: (self loadTempAt: 0)
		             tvByteOffset: (LLVMValue i64: 40)
		             minSlotIndex: (guards at: #ri)
		             accByteOffset: (guards at: #riOff)
		             prefix: 'fkp_tvr'
		             okBlock: revAccEqBlk
		             failBlock: pc0Block.

	b positionAtEnd: revAccEqBlk.
	b
		condBr: (b icmp: #eq lhs: tvAccPair second rhs: (guards at: #s0))
		then: revOkBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: revOkBlk.
	accStay := b add: accPhi and: (b sub: tvAccPair second and: (guards at: #s0)).
	b br: ldBlk.
	^ {
		  revOkBlk.
		  rlPair first.
		  rRl.
		  dictRev first.
		  tvAccPair first.
		  accStay }
]

{ #category : 'private - Dictionary>>#keysAndValuesDo:' }
LLVMAOTFastLoopEmitter >> emitKvdPattern2LoopWithGuards: guards pc0Block: pc0Block [
	"Emit transactional register loop for Dictionary>>#keysAndValuesDo: Pattern-2 accumulator."

	| b fn p2HdrBlk p2InitBlk iPhi accPhi rcvrPhi darrPhi tvPhi curMPhi phiIdxs hb0Blk commitBlk hbCallBlk ldBlk hbGateBlk revInfo rcvrBody darrBody tvBody accBody curMBody el asBlk ashBlk addBlk sumBlk stepBlk asPtr ash valOff val ovPair sumVal accNext i1 |
	b := self builder.
	fn := self function.
	p2HdrBlk := guards at: #p2HdrBlk.
	p2InitBlk := guards at: #p2InitBlk.
	b positionAtEnd: p2HdrBlk.
	phiIdxs := OrderedCollection new: 6.
	iPhi := b phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> p2InitBlk }.
	phiIdxs add: p2HdrBlk instructions size.
	accPhi := b phi: LLVMType i64 incoming: { (guards at: #s0) -> p2InitBlk }.
	phiIdxs add: p2HdrBlk instructions size.
	rcvrPhi := b phi: LLVMType i64 incoming: { (guards at: #rcvr0) -> p2InitBlk }.
	phiIdxs add: p2HdrBlk instructions size.
	darrPhi := b phi: LLVMType i64 incoming: { (guards at: #darr) -> p2InitBlk }.
	phiIdxs add: p2HdrBlk instructions size.
	tvPhi := b phi: LLVMType i64 incoming: { (guards at: #c0) -> p2InitBlk }.
	phiIdxs add: p2HdrBlk instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> p2InitBlk }.
	phiIdxs add: p2HdrBlk instructions size.

	hb0Blk := fn appendBlock: 'fl_kvd_p2_hb0'.
	commitBlk := fn appendBlock: 'fl_kvd_p2_commit'.
	b
		condBr: (b icmp: #ult lhs: iPhi rhs: (guards at: #nsVal))
		then: hb0Blk
		else: commitBlk
		branchWeights: self emitBranchWeightsLikely.

	hbCallBlk := fn appendBlock: 'fl_kvd_p2_hb_call'.
	ldBlk := fn appendBlock: 'fl_kvd_p2_ld'.
	b positionAtEnd: hb0Blk.
	hbGateBlk := self
		             emitHeartbeatGateForIndex: iPhi
		             spPtr: self spBasePtr
		             prefix: 'fkp'
		             callBlock: hbCallBlk
		             bodyBlock: ldBlk.
	revInfo := self
		           emitKvdPattern2HeartbeatAt: hbCallBlk
		           rcvr: rcvrPhi
		           darr: darrPhi
		           acc: accPhi
		           curM: curMPhi
		           guards: guards
		           bodyBlock: ldBlk
		           pc0Block: pc0Block.

	b positionAtEnd: ldBlk.
	rcvrBody := b phi: LLVMType i64 incoming: {
			            rcvrPhi -> hb0Blk.
			            rcvrPhi -> hbGateBlk.
			            revInfo third -> revInfo first }.
	darrBody := b phi: LLVMType i64 incoming: {
			            darrPhi -> hb0Blk.
			            darrPhi -> hbGateBlk.
			            revInfo fourth -> revInfo first }.
	tvBody := b phi: LLVMType i64 incoming: {
			          tvPhi -> hb0Blk.
			          tvPhi -> hbGateBlk.
			          revInfo fifth -> revInfo first }.
	accBody := b phi: LLVMType i64 incoming: {
			           accPhi -> hb0Blk.
			           accPhi -> hbGateBlk.
			           revInfo sixth -> revInfo first }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> hbGateBlk.
			            revInfo second -> revInfo first }.
	el := b
		      load: LLVMType i64
		      from: (b gepI8: (b intToPtr: darrBody type: LLVMType ptr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8
		      tbaa: self module tbaaSpurPayloadId.
	asBlk := fn appendBlock: 'fl_kvd_p2_as'.
	ashBlk := fn appendBlock: 'fl_kvd_p2_ash'.
	addBlk := fn appendBlock: 'fl_kvd_p2_add'.
	sumBlk := fn appendBlock: 'fl_kvd_p2_sum'.
	stepBlk := fn appendBlock: 'fl_kvd_p2_step'.
	b
		condBr: (b icmp: #eq lhs: el rhs: self vmNil)
		trueBlock: stepBlk
		falseBlock: asBlk
		unpredictable: self isBranchlessEnabled.

	b positionAtEnd: asBlk.
	self emitHeapPtrCheck: el thenBlock: ashBlk failBlock: pc0Block.

	b positionAtEnd: ashBlk.
	asPtr := b intToPtr: el type: LLVMType ptr.
	ash := b load: LLVMType i32 from: asPtr align: 4 tbaa: self module tbaaSpurHeaderId.
	b
		condBr: (b icmp: #eq lhs: (b and: ash and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask)) rhs: (guards at: #aci))
		then: addBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: addBlk.
	valOff := b select: (guards at: #isKey) then: (LLVMValue i64: 8) else: (LLVMValue i64: 16).
	val := b load: LLVMType i64 from: (b gepI8: asPtr offset: valOff) align: 8 tbaa: self module tbaaSpurPayloadId.
	b
		condBr: (b icmp: #ne lhs: (b and: val and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0))
		then: sumBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: sumBlk.
	ovPair := b saddWithOverflow64: accBody and: (b add: val and: (LLVMValue i64: -1)).
	sumVal := b extractValue: ovPair index: 0.
	b condBr: (b extractValue: ovPair index: 1) then: pc0Block else: stepBlk branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	accNext := b phi: LLVMType i64 incoming: {
			           accBody -> ldBlk.
			           sumVal -> sumBlk }.
	i1 := b addNuw: iPhi and: (LLVMValue i64: 1).
	b br: p2HdrBlk.

	self patchPhiLineAt: (phiIdxs at: 1) inBlock: p2HdrBlk reg: iPhi type: LLVMType i64 incoming: {
			(LLVMValue i64: 0) -> p2InitBlk.
			i1 -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 2) inBlock: p2HdrBlk reg: accPhi type: LLVMType i64 incoming: {
			(guards at: #s0) -> p2InitBlk.
			accNext -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 3) inBlock: p2HdrBlk reg: rcvrPhi type: LLVMType i64 incoming: {
			(guards at: #rcvr0) -> p2InitBlk.
			rcvrBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 4) inBlock: p2HdrBlk reg: darrPhi type: LLVMType i64 incoming: {
			(guards at: #darr) -> p2InitBlk.
			darrBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 5) inBlock: p2HdrBlk reg: tvPhi type: LLVMType i64 incoming: {
			(guards at: #c0) -> p2InitBlk.
			tvBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 6) inBlock: p2HdrBlk reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> p2InitBlk.
			curMBody -> stepBlk }.

	b positionAtEnd: commitBlk.
	b store: accPhi to: (b gepI8: (b intToPtr: tvPhi type: LLVMType ptr) offset: (guards at: #riOff)) align: 8 tbaa: self module tbaaSpurPayloadId.
	self emitFastLoopReturn: rcvrPhi atPc: 6 methodValue: curMPhi prefix: 'fkp'
]

{ #category : 'private - Dictionary>>#keysAndValuesDo:' }
LLVMAOTFastLoopEmitter >> emitKvdPureLeafHeartbeatAt: hbCallBlk rcvr: rcvrPhi darr: darrPhi curM: curMPhi pbcs: pbcs guards: guards bodyBlock: ldBlk pc0Block: pc0Block [
	"Emit heartbeat spill/call/reload/reverify for Dictionary>>#keysAndValuesDo: pure-leaf loop."

	| b fn hbOkBlk hbBailBlk preTally preArrHash rlPair dictRev revBlkBlk revPartsBlk blkRl scanRl rlParts |
	b := self builder.
	fn := self function.
	hbOkBlk := fn appendBlock: 'fl_kvd_hb_ok'.
	hbBailBlk := fn appendBlock: 'fl_kvd_hb_bail'.
	b positionAtEnd: hbCallBlk.
	self emitSpillTemps.
	preTally := b load: LLVMType i64 from: (b gepI8: (b intToPtr: rcvrPhi type: LLVMType ptr) offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
	preArrHash := self emitLoadSpurIdentityHash22FromPtr: (b intToPtr: darrPhi type: LLVMType ptr).
	self
		emitEventsHeartbeatCallAtPc: 0
		methodValue: curMPhi
		spPtr: self spBasePtr
		okBlock: hbOkBlk
		bailBlock: hbBailBlk.

	revBlkBlk := fn appendBlock: 'fl_kvd_rev_blk'.
	revPartsBlk := fn appendBlock: 'fl_kvd_rev_parts'.
	b positionAtEnd: hbOkBlk.
	rlPair := self emitReloadFrameMethodAndRcvrAndArgsCount: 1.
	dictRev := self
		           emitReverifyDictionaryAfterHeartbeat: rlPair second
		           expectedDictCi: (guards at: #dci)
		           preTally: preTally
		           expectedArrCi: (guards at: #expArrCi)
		           preArrNs: (guards at: #nsVal)
		           preArrHash: preArrHash
		           prefix: 'fk_rev'
		           okBlock: revBlkBlk
		           failBlock: pc0Block.

	b positionAtEnd: revBlkBlk.
	blkRl := self loadTempAt: 0.
	scanRl := b
		          call: 'llvmir_aot_scan_leaf'
		          returnType: LLVMType i32
		          args: {
				          self vmArg.
				          blkRl.
				          (LLVMValue i32: 2).
				          (LLVMValue i32: 1) }
		          name: 'fk_psrl'.
	b condBr: (b icmp: #eq lhs: scanRl rhs: pbcs) then: revPartsBlk else: pc0Block branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: revPartsBlk.
	rlParts := self emitLoadClosurePartsFor: blkRl prefix: 'fkrl'.
	b br: ldBlk.
	^ {
		  rlParts fifth.
		  rlPair first.
		  rlPair second.
		  dictRev first.
		  rlParts }
]

{ #category : 'private - Dictionary>>#keysAndValuesDo:' }
LLVMAOTFastLoopEmitter >> emitKvdPureLeafLoopFrom: chkPureBlk guards: guards doneBlock: doneBlk pc0Block: pc0Block [
	"Emit transactional pure-leaf loop for Dictionary>>#keysAndValuesDo:."

	| b fn parts pbcs hdrBlk phiIdxs iPhi rcvrPhi darrPhi cbPhi brPhi c0Phi c1Phi curMPhi hb0Blk hbCallBlk hbGateBlk revInfo rlParts ldBlk rcvrBody darrBody cbBody brBody c0Body c1Body curMBody chkAsBlk ashBlk callBlk stepBlk el asPtr ash asK asV evalRes i1 |
	b := self builder.
	fn := self function.
	parts := guards at: #parts.

	b positionAtEnd: chkPureBlk.
	pbcs := b
		        call: 'llvmir_aot_scan_leaf'
		        returnType: LLVMType i32
		        args: {
				        self vmArg.
				        (guards at: #blk0).
				        (LLVMValue i32: 2).
				        (LLVMValue i32: 1) }
		        name: 'fk_pbcs'.
	hdrBlk := fn appendBlock: 'fl_kvd_hdr'.
	b
		condBr: (b icmp: #ne lhs: pbcs rhs: (LLVMValue i32: 0))
		then: hdrBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: hdrBlk.
	phiIdxs := OrderedCollection new: 8.
	iPhi := b phi: LLVMType i64 incoming: { (LLVMValue i64: 0) -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.
	rcvrPhi := b phi: LLVMType i64 incoming: { (guards at: #rcvr0) -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.
	darrPhi := b phi: LLVMType i64 incoming: { (guards at: #darr) -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.
	cbPhi := b phi: LLVMType i64 incoming: { parts first -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.
	brPhi := b phi: LLVMType i64 incoming: { parts second -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.
	c0Phi := b phi: LLVMType i64 incoming: { parts third -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.
	c1Phi := b phi: LLVMType i64 incoming: { parts fourth -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.
	curMPhi := b phi: LLVMType i64 incoming: { self methodArg -> chkPureBlk }.
	phiIdxs add: hdrBlk instructions size.

	hb0Blk := fn appendBlock: 'fl_kvd_hb0'.
	b
		condBr: (b icmp: #ult lhs: iPhi rhs: (guards at: #nsVal))
		then: hb0Blk
		else: doneBlk
		branchWeights: self emitBranchWeightsLikely.

	hbCallBlk := fn appendBlock: 'fl_kvd_hb_call'.
	ldBlk := fn appendBlock: 'fl_kvd_ld'.
	b positionAtEnd: hb0Blk.
	hbGateBlk := self
		             emitHeartbeatGateForIndex: iPhi
		             spPtr: self spBasePtr
		             prefix: 'fk'
		             callBlock: hbCallBlk
		             bodyBlock: ldBlk.
	revInfo := self
		           emitKvdPureLeafHeartbeatAt: hbCallBlk
		           rcvr: rcvrPhi
		           darr: darrPhi
		           curM: curMPhi
		           pbcs: pbcs
		           guards: guards
		           bodyBlock: ldBlk
		           pc0Block: pc0Block.
	rlParts := revInfo fifth.

	chkAsBlk := fn appendBlock: 'fl_kvd_chk_as'.
	ashBlk := fn appendBlock: 'fl_kvd_ashdr'.
	callBlk := fn appendBlock: 'fl_kvd_call'.
	stepBlk := fn appendBlock: 'fl_kvd_step'.
	b positionAtEnd: ldBlk.
	rcvrBody := b phi: LLVMType i64 incoming: {
			            rcvrPhi -> hb0Blk.
			            rcvrPhi -> hbGateBlk.
			            revInfo third -> revInfo first }.
	darrBody := b phi: LLVMType i64 incoming: {
			            darrPhi -> hb0Blk.
			            darrPhi -> hbGateBlk.
			            revInfo fourth -> revInfo first }.
	cbBody := b phi: LLVMType i64 incoming: {
			          cbPhi -> hb0Blk.
			          cbPhi -> hbGateBlk.
			          rlParts first -> revInfo first }.
	brBody := b phi: LLVMType i64 incoming: {
			          brPhi -> hb0Blk.
			          brPhi -> hbGateBlk.
			          rlParts second -> revInfo first }.
	c0Body := b phi: LLVMType i64 incoming: {
			          c0Phi -> hb0Blk.
			          c0Phi -> hbGateBlk.
			          rlParts third -> revInfo first }.
	c1Body := b phi: LLVMType i64 incoming: {
			          c1Phi -> hb0Blk.
			          c1Phi -> hbGateBlk.
			          rlParts fourth -> revInfo first }.
	curMBody := b phi: LLVMType i64 incoming: {
			            curMPhi -> hb0Blk.
			            curMPhi -> hbGateBlk.
			            revInfo second -> revInfo first }.
	el := b
		      load: LLVMType i64
		      from: (b gepI8: (b intToPtr: darrBody type: LLVMType ptr) offset: (b add: (b shl: iPhi by: (LLVMValue i64: 3)) and: (LLVMValue i64: 8)))
		      align: 8
		      tbaa: self module tbaaSpurPayloadId.
	b
		condBr: (b icmp: #eq lhs: el rhs: self vmNil)
		trueBlock: stepBlk
		falseBlock: chkAsBlk
		unpredictable: self isBranchlessEnabled.

	b positionAtEnd: chkAsBlk.
	self emitHeapPtrCheck: el thenBlock: ashBlk failBlock: pc0Block.

	b positionAtEnd: ashBlk.
	asPtr := b intToPtr: el type: LLVMType ptr.
	ash := b load: LLVMType i32 from: asPtr align: 4 tbaa: self module tbaaSpurHeaderId.
	b
		condBr: (b icmp: #eq lhs: (b and: ash and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask)) rhs: (guards at: #aci))
		then: callBlk
		else: pc0Block
		branchWeights: self emitBranchWeightsLikely.

	b positionAtEnd: callBlk.
	asK := b load: LLVMType i64 from: (b gepI8: asPtr offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
	asV := b load: LLVMType i64 from: (b gepI8: asPtr offset: 16) align: 8 tbaa: self module tbaaSpurPayloadId.
	evalRes := b
		           call: 'llvmir_aot_eval_leaf'
		           returnType: LLVMType i64
		           args: {
				           self vmArg.
				           cbBody.
				           brBody.
				           asK.
				           asV.
				           c0Body.
				           c1Body.
				           pbcs }
		           name: 'fk_r'.
	b
		condBr: (b icmp: #eq lhs: evalRes rhs: (LLVMValue i64: LLVMAOTSharedClosureHelpers aotDeclineSentinel))
		then: pc0Block
		else: stepBlk
		branchWeights: self emitBranchWeightsUnlikely.

	b positionAtEnd: stepBlk.
	i1 := b addNuw: iPhi and: (LLVMValue i64: 1).
	b br: hdrBlk.

	self patchPhiLineAt: (phiIdxs at: 1) inBlock: hdrBlk reg: iPhi type: LLVMType i64 incoming: {
			(LLVMValue i64: 0) -> chkPureBlk.
			i1 -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 2) inBlock: hdrBlk reg: rcvrPhi type: LLVMType i64 incoming: {
			(guards at: #rcvr0) -> chkPureBlk.
			rcvrBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 3) inBlock: hdrBlk reg: darrPhi type: LLVMType i64 incoming: {
			(guards at: #darr) -> chkPureBlk.
			darrBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 4) inBlock: hdrBlk reg: cbPhi type: LLVMType i64 incoming: {
			parts first -> chkPureBlk.
			cbBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 5) inBlock: hdrBlk reg: brPhi type: LLVMType i64 incoming: {
			parts second -> chkPureBlk.
			brBody -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 6) inBlock: hdrBlk reg: c0Phi type: LLVMType i64 incoming: {
			parts third -> chkPureBlk.
			c0Body -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 7) inBlock: hdrBlk reg: c1Phi type: LLVMType i64 incoming: {
			parts fourth -> chkPureBlk.
			c1Body -> stepBlk }.
	self patchPhiLineAt: (phiIdxs at: 8) inBlock: hdrBlk reg: curMPhi type: LLVMType i64 incoming: {
			self methodArg -> chkPureBlk.
			curMBody -> stepBlk }.

	b positionAtEnd: doneBlk.
	self emitFastLoopReturn: rcvrPhi atPc: 6 methodValue: curMPhi prefix: 'fkvd'
]

"
I emit guarded speculative monomorphic PIC inlining (`MONO_QUICK` quick primitives `256..519` and strictly pure side-effect-free `MONO_PURE` leaf callees) for live `LLVMOrcEngine` compilation inside `LLVMAOTSliceLowering`.

Every speculative site guards on BOTH:
1. `*vm->aotEpochPtr == speculativeEpoch` (TBAA `vm_hot_state`, `!prof 2000:1`), and
2. `ctag == picSite rcvrClassIdx` (`!prof 2000:1`).

Any guard miss, arithmetic overflow, non-SmallInteger/non-SmallFloat64 operand, or unexpected condition branches directly to the caller's exact standard `fallbackBlk` (`emitSendWithSelector:...`), preserving zero side effects and 100% exact fallback semantics (including LargeInteger promotion and polymorphic dispatch).
"
Class {
	#name : 'LLVMAOTSpeculativeInliner',
	#superclass : 'LLVMAOTEmitterBase',
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> extractBytecodesFrom: aCompiledMethod [

	| start end bcLen bytes |
	start := aCompiledMethod initialPC.
	end := aCompiledMethod endPC.
	bcLen := end - start + 1.
	(bcLen < 1 or: [ bcLen > 1024 ]) ifTrue: [ ^ nil ].
	bytes := ByteArray new: bcLen.
	start to: end do: [ :i | bytes at: i - start + 1 put: (aCompiledMethod at: i) ].
	^ bytes
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isAllowedInlineLiteral: anObject [
	"Only immediate values (SmallInteger, Character, SmallFloat64) and VM singletons (nil, true, false) are permitted in inlined callees — zero raw GC heap pointers and zero caller/callee %method confusion."

	^ anObject isNil
		  or: [ anObject == true
		  or: [ anObject == false
		  or: [ LLVMAOTRuntimeABI isImmediateObject: anObject ] ] ]
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isEligibleForSpeculativeLeafInline: calleeMethod nargs: expectedNargs rcvrClassIdx: rcvrClassIdx [
	"Strict side-effect-free, acyclic, immediate-literal-only leaf eligibility check for MONO_PURE speculative inlining."

	| bytes dec hasReturn |
	(calleeMethod notNil and: [ calleeMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	((calleeMethod respondsTo: #isCompiledBlock) and: [ calleeMethod isCompiledBlock ])
		ifTrue: [ ^ false ].
	calleeMethod signFlag ifFalse: [ ^ false ].
	calleeMethod primitive = 0 ifFalse: [ ^ false ].
	calleeMethod numArgs = expectedNargs ifFalse: [ ^ false ].
	calleeMethod numTemps <= 8 ifFalse: [ ^ false ].
	(calleeMethod basicSize - calleeMethod endPC) = 5 ifFalse: [ ^ false ].
	(rcvrClassIdx isInteger and: [ rcvrClassIdx > 0 ]) ifFalse: [ ^ false ].

	bytes := self extractBytecodesFrom: calleeMethod.
	(bytes isNil or: [ bytes size > 48 ]) ifTrue: [ ^ false ].

	dec := [ LLVMSistaDecoder decodeBytecodes: bytes ]
		       on: Error
		       do: [ :ignore | ^ false ].
	(dec reachableInstructions isEmpty or: [ dec maxStackDepth > 32 ]) ifTrue: [ ^ false ].

	hasReturn := false.
	dec reachableInstructions do: [ :ins |
		| op |
		op := ins opcode.
		(self isSupportedPureLeafOpcode: op) ifFalse: [ ^ false ].
		(ins hasExtA and: [ (op = 226 or: [ op = 228 or: [ op = 233 ] ]) not ]) ifTrue: [
			^ false ].
		(ins hasExtB and: [
			 (op = 232 or: [ op = 237 or: [ op = 238 or: [ op = 239 ] ] ]) not ]) ifTrue: [
			^ false ].

		"Reject receiver ivar loads on Context (married slots) or immediates."
		((op between: 0 and: 15) or: [ op = 226 ]) ifTrue: [
			(rcvrClassIdx = LLVMAOTFrameModel spurClassContextIndex or: [ rcvrClassIdx <= 7 ])
				ifTrue: [ ^ false ] ].

		"Reject any non-immediate pointer literal in callee."
		((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
			| litIdx lit |
			litIdx := ins literalIndex.
			(litIdx < 0 or: [ litIdx + 1 > calleeMethod numLiterals ]) ifTrue: [ ^ false ].
			lit := calleeMethod literalAt: litIdx + 1.
			(self isAllowedInlineLiteral: lit) ifFalse: [ ^ false ] ].

		"Validate temp indices."
		((op between: 64 and: 75) or: [
			 op = 229 or: [ (op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ] ] ])
			ifTrue: [
				| ti |
				ti := ins tempIndex.
				(ti < 0 or: [ ti >= calleeMethod numTemps ]) ifTrue: [ ^ false ] ].

		"Strictly forward acyclic jumps only."
		ins isJump ifTrue: [
			(ins isBackwardJump or: [
				 ins jumpTarget isNil or: [
					 ins jumpTarget <= ins pc or: [ (dec depthAt includesKey: ins jumpTarget) not ] ] ])
				ifTrue: [ ^ false ] ].

		(op between: 88 and: 92) ifTrue: [ hasReturn := true ] ].

	^ hasReturn
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isEligibleQuickSite: picSite nargs: nargs [

	(picSite notNil and: [ picSite isMonomorphicQuick ]) ifFalse: [ ^ false ].
	(nargs = 0 and: [ picSite nargs = 0 ]) ifFalse: [ ^ false ].
	(picSite rcvrClassIdx isInteger and: [ picSite rcvrClassIdx > 0 ]) ifFalse: [ ^ false ].
	(picSite calleePrimIdx isInteger and: [ picSite calleePrimIdx between: 256 and: 519 ])
		ifFalse: [ ^ false ].
	(picSite rcvrClassIdx = LLVMAOTFrameModel spurClassContextIndex
		 and: [ picSite calleePrimIdx between: 264 and: 266 ]) ifTrue: [ ^ false ].
	(picSite calleePrimIdx >= 264 and: [ picSite rcvrClassIdx <= 7 ]) ifTrue: [ ^ false ].
	^ true
]

{ #category : 'eligibility' }
LLVMAOTSpeculativeInliner class >> isSupportedPureLeafOpcode: op [

	(op between: 0 and: 15) ifTrue: [ ^ true ].
	op = 226 ifTrue: [ ^ true ].
	(op between: 32 and: 63) ifTrue: [ ^ true ].
	op = 228 ifTrue: [ ^ true ].
	(op between: 64 and: 75) ifTrue: [ ^ true ].
	op = 229 ifTrue: [ ^ true ].
	(op between: 76 and: 81) ifTrue: [ ^ true ].
	op = 83 ifTrue: [ ^ true ].
	(op = 232 or: [ op = 233 ]) ifTrue: [ ^ true ].
	(op between: 88 and: 92) ifTrue: [ ^ true ].
	op = 95 ifTrue: [ ^ true ].
	(op between: 96 and: 104) ifTrue: [ ^ true ].
	(#( 106 108 109 110 111 118 120 ) includes: op) ifTrue: [ ^ true ].
	(op between: 176 and: 199) ifTrue: [ ^ true ].
	(op between: 237 and: 239) ifTrue: [ ^ true ].
	(op between: 208 and: 216) ifTrue: [ ^ true ].
	(op = 242 or: [ op = 245 ]) ifTrue: [ ^ true ].
	^ false
]

{ #category : 'helpers' }
LLVMAOTSpeculativeInliner class >> signedI64ForUnsignedOop: anUnsigned64 [

	| masked |
	masked := anUnsigned64 bitAnd: 16rFFFFFFFFFFFFFFFF.
	^ masked >= 16r8000000000000000
		  ifTrue: [ masked - 16r10000000000000000 ]
		  ifFalse: [ masked ]
]

{ #category : 'public' }
LLVMAOTSpeculativeInliner >> tryLowerSpeculativeSend: ins rcvr: rcvr ctag: ctag nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Attempt to emit an epoch+classIndex guarded MONO_QUICK or MONO_PURE inline fast path at `ins pc`, branching to `fallbackBlk` on guard miss or overflow/type miss. Answers true if emitted."

	| picSite specEpoch callee |
	picSite := self lowering picSiteAtPc: ins pc.
	picSite ifNil: [ ^ false ].
	specEpoch := self lowering speculativeEpoch.
	(specEpoch isInteger and: [ specEpoch > 0 ]) ifFalse: [ ^ false ].

	(self class isEligibleQuickSite: picSite nargs: nargs) ifTrue: [
		self
			emitSpeculativeMonoQuick: picSite
			rcvr: rcvr
			ctag: ctag
			inDepth: inDepth
			fastNextBlock: fastNextBlk
			fallbackBlock: fallbackBlk.
		self lowering markUsedSpeculation.
		^ true ].

	callee := picSite resolvedCalleeMethod.
	(picSite isMonomorphicPure and: [
		 picSite nargs = nargs and: [
			 (picSite calleeLitHash isInteger and: [ picSite calleeLitHash ~= 0 ]) and: [
				 (self class
					  isEligibleForSpeculativeLeafInline: callee
					  nargs: nargs
					  rcvrClassIdx: picSite rcvrClassIdx) and: [
					 (LLVMAOTRuntimeABI literalHashForMethod: callee) = picSite calleeLitHash ] ] ] ])
		ifTrue: [
			self
				emitSpeculativeMonoPure: picSite
				rcvr: rcvr
				ctag: ctag
				nargs: nargs
				inDepth: inDepth
				fastNextBlock: fastNextBlk
				fallbackBlock: fallbackBlk.
			self lowering markUsedSpeculation.
			^ true ].

	^ false
]

{ #category : 'private - guards' }
LLVMAOTSpeculativeInliner >> emitEpochAndClassGuardForSite: picSite ctag: ctag fastBlock: fastBlk fallbackBlock: fallbackBlk [
	"Emit *vm->aotEpochPtr == speculativeEpoch (!prof 2000:1) followed by ctag == picSite rcvrClassIdx (!prof 2000:1)."

	| b tbaaVm epPtrPtr epPtr curEp epOk ciChkBlk ciOk |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	epPtrPtr := b gepI8: self vmArg offset: self targetLayout offAotEpochPtr.
	epPtr := b load: LLVMType ptr from: epPtrPtr align: 8 tbaa: tbaaVm.
	curEp := b load: LLVMType i64 from: epPtr align: 8 tbaa: tbaaVm.
	epOk := b icmp: #eq lhs: curEp rhs: (LLVMValue i64: self lowering speculativeEpoch).
	ciChkBlk := self function appendBlock: 'spec_ci'.
	b condBrLikely: epOk trueBlock: ciChkBlk falseBlock: fallbackBlk.

	b positionAtEnd: ciChkBlk.
	ciOk := b icmp: #eq lhs: ctag rhs: (LLVMValue i32: picSite rcvrClassIdx).
	b condBrLikely: ciOk trueBlock: fastBlk falseBlock: fallbackBlk
]

{ #category : 'private - mono quick' }
LLVMAOTSpeculativeInliner >> emitSpeculativeMonoQuick: picSite rcvr: rcvr ctag: ctag inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [

	| b fastBlk primIdx surviving res |
	b := self builder.
	surviving := inDepth - 1.
	fastBlk := self function appendBlock: 'spec_qk'.
	self
		emitEpochAndClassGuardForSite: picSite
		ctag: ctag
		fastBlock: fastBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: fastBlk.
	primIdx := picSite calleePrimIdx.
	res := self emitQuickPrimResultFor: primIdx rcvr: rcvr.
	self store: res toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - mono quick' }
LLVMAOTSpeculativeInliner >> emitQuickPrimResultFor: primIdx rcvr: rcvr [

	| b ivarIdx rPtr ivarPtr |
	primIdx = 256 ifTrue: [ ^ rcvr ].
	primIdx = 257 ifTrue: [ ^ self vmTrue ].
	primIdx = 258 ifTrue: [ ^ self vmFalse ].
	primIdx = 259 ifTrue: [ ^ self vmNil ].
	primIdx = 260 ifTrue: [ ^ LLVMValue i64: -7 ].
	primIdx = 261 ifTrue: [ ^ LLVMValue i64: 1 ].
	primIdx = 262 ifTrue: [ ^ LLVMValue i64: 9 ].
	primIdx = 263 ifTrue: [ ^ LLVMValue i64: 17 ].
	b := self builder.
	ivarIdx := primIdx - 264.
	rPtr := b intToPtr: rcvr type: LLVMType ptr.
	ivarPtr := b gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ivarIdx).
	^ b load: LLVMType i64 from: ivarPtr align: 8 tbaa: self module tbaaSpurPayloadId
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitSpeculativeMonoPure: picSite rcvr: rcvr ctag: ctag nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [

	| b callee bytes dec surviving inlineEntryBlk inlineDoneBlk inTempSlots inStackSlots inRetSlot calleePcBlocks retVal |
	b := self builder.
	callee := picSite resolvedCalleeMethod.
	bytes := self class extractBytecodesFrom: callee.
	dec := LLVMSistaDecoder decodeBytecodes: bytes.
	surviving := inDepth - nargs - 1.

	inlineEntryBlk := self function appendBlock: 'spec_inl'.
	inlineDoneBlk := self function appendBlock: 'spec_inl_dn'.
	self
		emitEpochAndClassGuardForSite: picSite
		ctag: ctag
		fastBlock: inlineEntryBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: inlineEntryBlk.
	inTempSlots := (0 to: callee numTemps - 1) collect: [ :ti |
		               b entryAlloca: LLVMType i64 name: 'inl.tmp.' , ti asString align: 8 ].
	inStackSlots := (0 to: dec maxStackDepth) collect: [ :si |
		                b entryAlloca: LLVMType i64 name: 'inl.stk.' , si asString align: 8 ].
	inRetSlot := b entryAlloca: LLVMType i64 name: 'inl.ret' align: 8.

	0 to: nargs - 1 do: [ :a |
		| argVal |
		argVal := self loadStackAt: surviving + 2 + a.
		b store: argVal to: (inTempSlots at: a + 1) align: 8 ].
	nargs to: callee numTemps - 1 do: [ :t |
		b store: self vmNil to: (inTempSlots at: t + 1) align: 8 ].

	calleePcBlocks := Dictionary new.
	dec reachableInstructions do: [ :cIns |
		calleePcBlocks
			at: cIns pc
			put: (self function appendBlock: 'inl_pc_' , cIns pc asString) ].
	b br: (calleePcBlocks at: 0).

	dec reachableInstructions do: [ :cIns |
		| cPc cInDepth cNextBlk |
		cPc := cIns pc.
		cInDepth := dec depthAtPc: cPc.
		cNextBlk := calleePcBlocks at: cIns nextPc ifAbsent: [ nil ].
		b positionAtEnd: (calleePcBlocks at: cPc).
		self
			emitInlinedInstruction: cIns
			callee: callee
			rcvr: rcvr
			inDepth: cInDepth
			tempSlots: inTempSlots
			stackSlots: inStackSlots
			retSlot: inRetSlot
			pcBlocks: calleePcBlocks
			nextBlock: cNextBlk
			doneBlock: inlineDoneBlk
			fallbackBlock: fallbackBlk ].

	b positionAtEnd: inlineDoneBlk.
	retVal := b load: LLVMType i64 from: inRetSlot align: 8.
	self store: retVal toStackAt: surviving + 1.
	b br: fastNextBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedInstruction: cIns callee: callee rcvr: rcvr inDepth: cInDepth tempSlots: inTempSlots stackSlots: inStackSlots retSlot: inRetSlot pcBlocks: calleePcBlocks nextBlock: cNextBlk doneBlock: inlineDoneBlk fallbackBlock: fallbackBlk [

	| b op |
	b := self builder.
	op := cIns opcode.

	"Push receiver ivar (0..15, 226) — rcvr is guaranteed non-forwarded heap pointer of exact rcvrClassIdx != Context."
	((op between: 0 and: 15) or: [ op = 226 ]) ifTrue: [
		| rPtr ivarPtr val |
		rPtr := b intToPtr: rcvr type: LLVMType ptr.
		ivarPtr := b gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: cIns ivarIndex).
		val := b load: LLVMType i64 from: ivarPtr align: 8 tbaa: self module tbaaSpurPayloadId.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Push immediate/singleton literal (32..63, 228)"
	((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
		| lit val |
		lit := callee literalAt: cIns literalIndex + 1.
		val := self llvmValueForInlineLiteral: lit.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Push temp (64..75, 229)"
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inTempSlots at: cIns tempIndex + 1) align: 8.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Push receiver, booleans, nil, 0, 1, dup (76..81, 83), constants (232, 233)"
	op = 76 ifTrue: [ b store: rcvr to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 77 ifTrue: [ b store: self vmTrue to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 78 ifTrue: [ b store: self vmFalse to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 79 ifTrue: [ b store: self vmNil to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 80 ifTrue: [ b store: (LLVMValue i64: 1) to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 81 ifTrue: [ b store: (LLVMValue i64: 9) to: (inStackSlots at: cInDepth + 1) align: 8. ^ b br: cNextBlk ].
	op = 83 ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		b store: val to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].
	op = 232 ifTrue: [
		| imm smi |
		imm := cIns operand + (cIns hasExtB ifTrue: [ cIns extB bitShift: 8 ] ifFalse: [ 0 ]).
		smi := (imm bitShift: 3) bitOr: LLVMAOTFrameModel spurSmiTag.
		b store: (LLVMValue i64: smi) to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].
	op = 233 ifTrue: [
		| cp chOop |
		cp := cIns operand + (cIns hasExtA ifTrue: [ cIns extA bitShift: 8 ] ifFalse: [ 0 ]).
		chOop := (cp bitShift: 3) bitOr: LLVMAOTFrameModel spurCharTag.
		b store: (LLVMValue i64: chOop) to: (inStackSlots at: cInDepth + 1) align: 8.
		^ b br: cNextBlk ].

	"Returns (88..92)"
	op = 88 ifTrue: [ b store: rcvr to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 89 ifTrue: [ b store: self vmTrue to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 90 ifTrue: [ b store: self vmFalse to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 91 ifTrue: [ b store: self vmNil to: inRetSlot align: 8. ^ b br: inlineDoneBlk ].
	op = 92 ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		b store: val to: inRetSlot align: 8.
		^ b br: inlineDoneBlk ].
	op = 95 ifTrue: [ ^ b br: cNextBlk ].

	"Pop/store temps & pop (208..216, 242, 245)"
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		| val |
		val := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		b store: val to: (inTempSlots at: cIns tempIndex + 1) align: 8.
		^ b br: cNextBlk ].
	op = 216 ifTrue: [ ^ b br: cNextBlk ].

	"Forward jumps (176..199, 237..239)"
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
		^ b br: (calleePcBlocks at: cIns jumpTarget) ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		| wantTrue cond matchVal otherVal chkOther isMatch isOther |
		wantTrue := (op between: 184 and: 191) or: [ op = 238 ].
		cond := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
		matchVal := wantTrue ifTrue: [ self vmTrue ] ifFalse: [ self vmFalse ].
		otherVal := wantTrue ifTrue: [ self vmFalse ] ifFalse: [ self vmTrue ].
		chkOther := self function appendBlock: 'inl_cj'.
		isMatch := b icmp: #eq lhs: cond rhs: matchVal.
		b condBr: isMatch then: (calleePcBlocks at: cIns jumpTarget) else: chkOther.
		b positionAtEnd: chkOther.
		isOther := b icmp: #eq lhs: cond rhs: otherVal.
		^ b condBrLikely: isOther trueBlock: cNextBlk falseBlock: fallbackBlk ].

	"Pure special sends (96..104, 106, 108..111, 118, 120)"
	self
		emitInlinedSpecialOp: op
		inDepth: cInDepth
		stackSlots: inStackSlots
		nextBlock: cNextBlk
		fallbackBlock: fallbackBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedSpecialOp: op inDepth: cInDepth stackSlots: inStackSlots nextBlock: cNextBlk fallbackBlock: fallbackBlk [

	| b av rv dstSlot |
	b := self builder.
	av := b load: LLVMType i64 from: (inStackSlots at: cInDepth) align: 8.
	rv := b load: LLVMType i64 from: (inStackSlots at: cInDepth - 1) align: 8.
	dstSlot := inStackSlots at: cInDepth - 1.

	(op = 118 or: [ op = 120 ]) ifTrue: [
		| cmp res |
		self emitCheckNotForwardedInline: rv failBlock: fallbackBlk.
		self emitCheckNotForwardedInline: av failBlock: fallbackBlk.
		cmp := b icmp: (op = 118 ifTrue: [ #eq ] ifFalse: [ #ne ]) lhs: rv rhs: av.
		res := b select: cmp then: self vmTrue else: self vmFalse.
		b store: res to: dstSlot align: 8.
		^ b br: cNextBlk ].

	(op between: 96 and: 104) ifTrue: [
		^ self
			  emitInlinedArithOrCmp: op
			  lhs: rv
			  rhs: av
			  dstSlot: dstSlot
			  nextBlock: cNextBlk
			  fallbackBlock: fallbackBlk ].

	(op = 110 or: [ op = 111 ]) ifTrue: [
		| smiOk smiBlk res |
		smiOk := b
			         icmp: #ne
			         lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
			         rhs: (LLVMValue i64: 0).
		smiBlk := self function appendBlock: 'inl_bit'.
		b condBrLikely: smiOk trueBlock: smiBlk falseBlock: fallbackBlk.
		b positionAtEnd: smiBlk.
		res := op = 110
			       ifTrue: [ b and: rv and: av ]
			       ifFalse: [ b or: rv and: av ].
		b store: res to: dstSlot align: 8.
		^ b br: cNextBlk ].

	(op = 106 or: [ op = 109 ]) ifTrue: [
		| smiOk smiBlk okPos okBlk n d qOrM res |
		smiOk := b
			         icmp: #ne
			         lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
			         rhs: (LLVMValue i64: 0).
		smiBlk := self function appendBlock: 'inl_md'.
		b condBrLikely: smiOk trueBlock: smiBlk falseBlock: fallbackBlk.
		b positionAtEnd: smiBlk.
		okPos := b
			         and: (b icmp: #sgt lhs: rv rhs: (LLVMValue i64: 0))
			         and: (b icmp: #sgt lhs: av rhs: (LLVMValue i64: 1)).
		okBlk := self function appendBlock: 'inl_mdok'.
		b condBrLikely: okPos trueBlock: okBlk falseBlock: fallbackBlk.
		b positionAtEnd: okBlk.
		n := b ashr: rv by: (LLVMValue i64: 3).
		d := b ashr: av by: (LLVMValue i64: 3).
		qOrM := op = 106
			        ifTrue: [ b srem: n and: d ]
			        ifFalse: [ b sdiv: n and: d ].
		res := b or: (b shl: qOrM by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
		b store: res to: dstSlot align: 8.
		^ b br: cNextBlk ].

	op = 108 ifTrue: [
		^ self
			  emitInlinedBitShift: rv
			  by: av
			  dstSlot: dstSlot
			  nextBlock: cNextBlk
			  fallbackBlock: fallbackBlk ].

	b br: fallbackBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedArithOrCmp: op lhs: rv rhs: av dstSlot: dstSlot nextBlock: cNextBlk fallbackBlock: fallbackBlk [

	| b bothSmi smiBlk nonSmiBlk sfBlk bothSf dx dy |
	b := self builder.
	bothSmi := b
		           icmp: #ne
		           lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
		           rhs: (LLVMValue i64: 0).
	smiBlk := self function appendBlock: 'inl_smi'.
	nonSmiBlk := self function appendBlock: 'inl_nsmi'.
	b condBrLikely: bothSmi trueBlock: smiBlk falseBlock: nonSmiBlk.

	"SmallInteger fast path with overflow -> fallbackBlk"
	b positionAtEnd: smiBlk.
	(op = 96 or: [ op = 97 ]) ifTrue: [
		| aUntagged ovPair val ovBit okBlk |
		aUntagged := b sub: av and: (LLVMValue i64: 1).
		ovPair := op = 96
			          ifTrue: [ b saddWithOverflow64: rv and: aUntagged ]
			          ifFalse: [ b ssubWithOverflow64: rv and: aUntagged ].
		val := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'inl_aok'.
		b condBrUnlikely: ovBit trueBlock: fallbackBlk falseBlock: okBlk.
		b positionAtEnd: okBlk.
		b store: val to: dstSlot align: 8.
		b br: cNextBlk ].
	op = 104 ifTrue: [
		| rUnboxed aShifted ovPair prod ovBit okBlk res |
		rUnboxed := b ashr: rv by: (LLVMValue i64: 3).
		aShifted := b sub: av and: (LLVMValue i64: 1).
		ovPair := b smulWithOverflow64: rUnboxed and: aShifted.
		prod := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'inl_mok'.
		b condBrUnlikely: ovBit trueBlock: fallbackBlk falseBlock: okBlk.
		b positionAtEnd: okBlk.
		res := b or: prod and: (LLVMValue i64: 1).
		b store: res to: dstSlot align: 8.
		b br: cNextBlk ].
	(op between: 98 and: 103) ifTrue: [
		| pred cmp res |
		pred := #( slt sgt sle sge eq ne ) at: op - 97.
		cmp := b icmp: pred lhs: rv rhs: av.
		res := b select: cmp then: self vmTrue else: self vmFalse.
		b store: res to: dstSlot align: 8.
		b br: cNextBlk ].

	"SmallFloat64 fast path; mixed / BoxedFloat64 / non-numeric -> fallbackBlk"
	b positionAtEnd: nonSmiBlk.
	bothSf := b
		          and: (b
				           icmp: #eq
				           lhs: (b and: rv and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				           rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag))
		          and: (b
				           icmp: #eq
				           lhs: (b and: av and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				           rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag)).
	sfBlk := self function appendBlock: 'inl_sf'.
	b condBrLikely: bothSf trueBlock: sfBlk falseBlock: fallbackBlk.

	b positionAtEnd: sfBlk.
	dx := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: rv.
	dy := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: av.
	(op between: 98 and: 103)
		ifTrue: [
			| fpred fcmp res |
			fpred := #( olt ogt ole oge oeq une ) at: op - 97.
			fcmp := b fcmp: fpred lhs: dx rhs: dy.
			res := b select: fcmp then: self vmTrue else: self vmFalse.
			b store: res to: dstSlot align: 8.
			b br: cNextBlk ]
		ifFalse: [
			| fres enc |
			fres := op = 96
				        ifTrue: [ b fadd: dx and: dy ]
				        ifFalse: [
					        op = 97
						        ifTrue: [ b fsub: dx and: dy ]
						        ifFalse: [ b fmul: dx and: dy ] ].
			enc := LLVMAOTRuntimeABI
				       emitEncodeSmallFloat64On: b
				       function: self function
				       value: fres
				       zeroOkBranchHint: true
				       failBlock: fallbackBlk.
			b store: enc to: dstSlot align: 8.
			b br: cNextBlk ]
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitInlinedBitShift: rv by: av dstSlot: dstSlot nextBlock: cNextBlk fallbackBlock: fallbackBlk [

	| b bothSmi smiBlk rraw nraw negBlk posBlk negOkBlk rs rRes posOkBlk posOk2Blk ls same top in61 lRes |
	b := self builder.
	bothSmi := b
		           icmp: #ne
		           lhs: (b and: (b and: rv and: av) and: (LLVMValue i64: 1))
		           rhs: (LLVMValue i64: 0).
	smiBlk := self function appendBlock: 'inl_bs'.
	b condBrLikely: bothSmi trueBlock: smiBlk falseBlock: fallbackBlk.

	b positionAtEnd: smiBlk.
	rraw := b ashr: rv by: (LLVMValue i64: 3).
	nraw := b ashr: av by: (LLVMValue i64: 3).
	negBlk := self function appendBlock: 'inl_bsn'.
	posBlk := self function appendBlock: 'inl_bsp'.
	b condBr: (b icmp: #slt lhs: nraw rhs: (LLVMValue i64: 0)) then: negBlk else: posBlk.

	b positionAtEnd: negBlk.
	negOkBlk := self function appendBlock: 'inl_bsnok'.
	b
		condBrLikely: (b icmp: #sge lhs: nraw rhs: (LLVMValue i64: -61))
		trueBlock: negOkBlk
		falseBlock: fallbackBlk.
	b positionAtEnd: negOkBlk.
	rs := b ashr: rraw by: (b sub: (LLVMValue i64: 0) and: nraw).
	rRes := b or: (b shl: rs by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	b store: rRes to: dstSlot align: 8.
	b br: cNextBlk.

	b positionAtEnd: posBlk.
	posOkBlk := self function appendBlock: 'inl_bspok'.
	posOk2Blk := self function appendBlock: 'inl_bspok2'.
	b
		condBrLikely: (b icmp: #ule lhs: nraw rhs: (LLVMValue i64: 60))
		trueBlock: posOkBlk
		falseBlock: fallbackBlk.
	b positionAtEnd: posOkBlk.
	ls := b shl: rraw by: nraw.
	same := b icmp: #eq lhs: (b ashr: ls by: nraw) rhs: rraw.
	top := b lshr: ls by: (LLVMValue i64: 60).
	in61 := b
		        icmp: #ule
		        lhs: (b and: (b add: top and: (LLVMValue i64: 1)) and: (LLVMValue i64: 15))
		        rhs: (LLVMValue i64: 1).
	b condBrLikely: (b and: same and: in61) trueBlock: posOk2Blk falseBlock: fallbackBlk.
	b positionAtEnd: posOk2Blk.
	lRes := b or: (b shl: ls by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	b store: lRes to: dstSlot align: 8.
	b br: cNextBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> emitCheckNotForwardedInline: oopVal failBlock: failBlk [

	| b tag isPtr chkBlk doneBlk ptr hdr32 ci notFwd |
	b := self builder.
	tag := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	chkBlk := self function appendBlock: 'inl_fwd'.
	doneBlk := self function appendBlock: 'inl_fok'.
	b condBr: isPtr then: chkBlk else: doneBlk.

	b positionAtEnd: chkBlk.
	ptr := b intToPtr: oopVal type: LLVMType ptr.
	hdr32 := b load: LLVMType i32 from: ptr align: 4 tbaa: self module tbaaSpurHeaderId.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask).
	notFwd := b icmp: #ne lhs: ci rhs: (LLVMValue i32: 0).
	b condBrLikely: notFwd trueBlock: doneBlk falseBlock: failBlk.

	b positionAtEnd: doneBlk
]

{ #category : 'private - mono pure' }
LLVMAOTSpeculativeInliner >> llvmValueForInlineLiteral: aLiteral [

	| oop |
	aLiteral isNil ifTrue: [ ^ self vmNil ].
	aLiteral == true ifTrue: [ ^ self vmTrue ].
	aLiteral == false ifTrue: [ ^ self vmFalse ].
	oop := LLVMAOTRuntimeABI immediateOopFor: aLiteral.
	^ LLVMValue i64: (self class signedI64ForUnsignedOop: oop)
]

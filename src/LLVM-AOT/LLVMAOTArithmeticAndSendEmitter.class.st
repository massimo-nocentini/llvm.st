"
I emit IR for SistaV1 special selector sends (`96..111`, `115..125`, and `107`, `112..114`, `126..127`), literal sends (`128..175`, `234`), and super sends (`235`) in `LLVMAOTMethodLowering`.

I support:
- static `SmallInteger` and `SmallFloat64` / mixed float specializations (omitting redundant runtime tag checks when statically proven);
- dynamic `SmallInteger` and inline `SmallFloat64` arithmetic/comparison fast paths with `@llvmir_rt_arith_mixed` epoch/frame-guarded fallback;
- exact positive 32-bit `/` (`105`), positive `\\` (`106`), positive `//` (`109`), `bitShift:` (`108`), `bitAnd:` (`110`), `bitOr:` (`111`), `==` (`118`), `~~` (`120`);
- module-internal `methodCache` fast probe (`@orc_send_probe`) dispatching quick primitives, C primitives (`@llvmir_rt_aot_prim`), and AOT-to-AOT calls (supporting both `hasJit` via `@llvmir_aot_chunks` and non-JIT via `mc[+56]`), falling back cleanly to `@llvmir_rt_aot_send_miss`.
"
Class {
	#name : 'LLVMAOTArithmeticAndSendEmitter',
	#superclass : 'LLVMAOTEmitterBase',
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'public' }
LLVMAOTArithmeticAndSendEmitter >> lowerLiteralSend: ins inDepth: inDepth nextBlock: nextBlk [
	"Lower normal literal sends (`128..175`, `234`) via receiver classTag + methodCache probe / `llvmir_rt_aot_send_miss`."

	| nargs surviving curMethod methodPtr selPtr sel rcvr bailBlk ctag |
	nargs := ins sendNumArgs.
	surviving := inDepth - nargs - 1.
	curMethod := self loadMethod.
	methodPtr := self builder intToPtr: curMethod type: LLVMType ptr.
	selPtr := self builder
		          gepI8: methodPtr
		          offset: (LLVMAOTFrameModel literalByteOffset: ins sendLiteralIndex).
	sel := self builder load: LLVMType i64 from: selPtr align: 8.

	rcvr := self loadStackAt: surviving + 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	ctag := self emitSendReceiverClassTag: rcvr bailBlock: bailBlk.
	self
		emitSendWithSelector: sel
		classTag: ctag
		nargs: nargs
		ins: ins
		inDepth: inDepth
		nextBlock: nextBlk
]

{ #category : 'public' }
LLVMAOTArithmeticAndSendEmitter >> lowerSpecialSend: ins inDepth: inDepth nextBlock: nextBlk [

	^ self
		  lowerSpecialSend: ins
		  inDepth: inDepth
		  nextBlock: nextBlk
		  rcvrType: nil
		  argTypes: nil
]

{ #category : 'public' }
LLVMAOTArithmeticAndSendEmitter >> lowerSpecialSend: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rcvrTypeOrNil argTypes: argTypesArrayOrNil [
	"Lower SistaV1 special selector sends (`96..111`, `115..125`, and remaining `107`, `112..114`, `126..127`)."

	| op rType aType |
	op := ins opcode.
	rType := rcvrTypeOrNil ifNotNil: [ :t | t asString ].
	aType := (argTypesArrayOrNil notNil and: [ argTypesArrayOrNil isNotEmpty ])
		         ifTrue: [ argTypesArrayOrNil first ifNotNil: [ :t | t asString ] ]
		         ifFalse: [ nil ].

	op = 118 ifTrue: [
		^ self
			  lowerIdentical: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  isEqual: true
			  rcvrType: rType
			  argType: aType ].
	op = 120 ifTrue: [
		^ self
			  lowerIdentical: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  isEqual: false
			  rcvrType: rType
			  argType: aType ].
	op = 119 ifTrue: [
		^ self builder br: (self bailBlockForPc: ins pc depth: inDepth) ].

	((op between: 96 and: 104) or: [ op = 110 or: [ op = 111 ] ]) ifTrue: [
		^ self
			  lowerBinaryArithOrCmp: ins
			  opcode: op
			  inDepth: inDepth
			  nextBlock: nextBlk
			  rcvrType: rType
			  argType: aType ].
	op = 105 ifTrue: [
		^ self
			  lowerDivide: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  rcvrType: rType
			  argType: aType ].
	(op = 106 or: [ op = 109 ]) ifTrue: [
		^ self
			  lowerModOrIntDiv: ins
			  isMod: op = 106
			  inDepth: inDepth
			  nextBlock: nextBlk
			  rcvrType: rType
			  argType: aType ].
	op = 108 ifTrue: [
		^ self
			  lowerBitShift: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  rcvrType: rType
			  argType: aType ].

	((op between: 115 and: 117) or: [
		 (op between: 121 and: 125) or: [
			 op = 107 or: [ (op between: 112 and: 114) or: [ op = 126 or: [ op = 127 ] ] ] ] ])
		ifTrue: [
			^ self emitSendSpecialSelector: ins inDepth: inDepth nextBlock: nextBlk ].

	LLVMOrcUnsupportedMethod
		signalFor: self method
		reason: 'Unsupported special send opcode ' , op asString , ' at pc ' , ins pc asString
]

{ #category : 'public' }
LLVMAOTArithmeticAndSendEmitter >> lowerSuperSend: ins inDepth: inDepth nextBlock: nextBlk [
	"Lower SistaV1 extended super send (`235`, rejecting `extB < 0` or `extB >= 64`)."

	| nargs surviving bailBlk curMethod methodPtr supTag rcvr selPtr sel |
	(ins hasExtB and: [ ins extB < 0 or: [ ins extB >= 64 ] ]) ifTrue: [
		LLVMOrcUnsupportedMethod
			signalFor: self method
			reason: 'Unsupported extB ' , ins extB asString , ' on super send at pc ' , ins pc asString ].

	nargs := ins sendNumArgs.
	surviving := inDepth - nargs - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	sel := self method literalAt: ins sendLiteralIndex + 1.
	(sel == #at: or: [ sel == #at:put: ]) ifTrue: [
		"Do not route super #at:/#at:put: through AOT send probe, which calls llvmir_aot_populate_at_cache without verifying subclass lookup tag."
		self builder br: bailBlk.
		^ self ].
	curMethod := self loadMethod.
	methodPtr := self builder intToPtr: curMethod type: LLVMType ptr.

	supTag := self emitSuperclassTagFromMethodPtr: methodPtr bailBlock: bailBlk.
	rcvr := self loadStackAt: surviving + 1.
	self emitCheckNotForwarded: rcvr knownType: nil failBlock: bailBlk.

	selPtr := self builder
		          gepI8: methodPtr
		          offset: (LLVMAOTFrameModel literalByteOffset: ins sendLiteralIndex).
	sel := self builder load: LLVMType i64 from: selPtr align: 8.
	self
		emitSendWithSelector: sel
		classTag: supTag
		nargs: nargs
		ins: ins
		inDepth: inDepth
		nextBlock: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> isFloatCompatibleType: aTypeStringOrNil [

	^ aTypeStringOrNil = 'SmallFloat64' or: [ aTypeStringOrNil = 'SmallInteger' ]
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> isKnownFloatPairRcvr: rType arg: aType [

	^ (rType = 'SmallFloat64' and: [ self isFloatCompatibleType: aType ])
		  or: [ rType = 'SmallInteger' and: [ aType = 'SmallFloat64' ] ]
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerBinaryArithOrCmp: ins opcode: op inDepth: inDepth nextBlock: nextBlk rcvrType: rType argType: aType [

	| av rv bailBlk |
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.

	(rType = 'SmallInteger' and: [ aType = 'SmallInteger' ]) ifTrue: [
		^ self
			  emitSmiBinaryOp: op
			  lhs: rv
			  rhs: av
			  inDepth: inDepth
			  nextBlock: nextBlk
			  bailBlock: bailBlk ].

	((op between: 96 and: 104) and: [ self isKnownFloatPairRcvr: rType arg: aType ]) ifTrue: [
		^ self
			  emitFloatBinaryOp: op
			  lhs: rv
			  rhs: av
			  lhsType: rType
			  rhsType: aType
			  inDepth: inDepth
			  nextBlock: nextBlk
			  bailBlock: bailBlk ].

	(op = 110 or: [ op = 111 ]) ifTrue: [
		^ self
			  lowerDynamicBitwiseOp: op
			  lhs: rv
			  rhs: av
			  rcvrType: rType
			  argType: aType
			  inDepth: inDepth
			  nextBlock: nextBlk
			  bailBlock: bailBlk ].

	(rType = 'SmallFloat64' or: [ aType = 'SmallFloat64' ]) ifTrue: [
		^ self
			  emitDynamicFloatOrMixed: ins
			  opcode: op
			  lhs: rv
			  rhs: av
			  rcvrType: rType
			  argType: aType
			  inDepth: inDepth
			  nextBlock: nextBlk
			  bailBlock: bailBlk ].

	self
		emitDynamicSmiFloatOrMixed: ins
		opcode: op
		lhs: rv
		rhs: av
		rcvrType: rType
		argType: aType
		inDepth: inDepth
		nextBlock: nextBlk
		bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerDynamicBitwiseOp: op lhs: rv rhs: av rcvrType: rType argType: aType inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	((rType notNil and: [ rType ~= 'SmallInteger' ]) or: [
		 aType notNil and: [ aType ~= 'SmallInteger' ] ]) ifTrue: [
		^ self builder br: bailBlk ].
	self
		emitCheckBothSmiRcvr: rv
		rcvrType: rType
		arg: av
		argType: aType
		then: [
			self
				emitSmiBinaryOp: op
				lhs: rv
				rhs: av
				inDepth: inDepth
				nextBlock: nextBlk
				bailBlock: bailBlk ]
		elseBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitDynamicFloatOrMixed: ins opcode: op lhs: rv rhs: av rcvrType: rType argType: aType inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b sfBlk mixedBlk |
	b := self builder.
	sfBlk := self function appendBlock: 'sf_dy'.
	mixedBlk := self function appendBlock: 'ar_mix'.
	self
		emitBranchIfFloatPairRcvr: rv
		rcvrType: rType
		arg: av
		argType: aType
		thenBlock: sfBlk
		elseBlock: mixedBlk.

	b positionAtEnd: sfBlk.
	self
		emitFloatBinaryOp: op
		lhs: rv
		rhs: av
		lhsType: 'SmallFloat64'
		rhsType: 'SmallFloat64'
		inDepth: inDepth
		nextBlock: nextBlk
		bailBlock: bailBlk.

	b positionAtEnd: mixedBlk.
	self emitArithMixedFallback: ins inDepth: inDepth nextBlock: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitDynamicSmiFloatOrMixed: ins opcode: op lhs: rv rhs: av rcvrType: rType argType: aType inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b smiBlk nonSmiBlk |
	b := self builder.
	smiBlk := self function appendBlock: 'smi_fast'.
	nonSmiBlk := self function appendBlock: 'ar_nsmi'.
	self
		emitCheckBothSmiRcvr: rv
		rcvrType: rType
		arg: av
		argType: aType
		thenBlock: smiBlk
		elseBlock: nonSmiBlk.

	b positionAtEnd: smiBlk.
	op = 105
		ifTrue: [
			self
				emitSmiDivide: rv
				by: av
				inDepth: inDepth
				nextBlock: nextBlk
				bailBlock: bailBlk ]
		ifFalse: [
			self
				emitSmiBinaryOp: op
				lhs: rv
				rhs: av
				inDepth: inDepth
				nextBlock: nextBlk
				bailBlock: bailBlk ].

	b positionAtEnd: nonSmiBlk.
	self
		emitDynamicFloatOrMixed: ins
		opcode: op
		lhs: rv
		rhs: av
		rcvrType: rType
		argType: aType
		inDepth: inDepth
		nextBlock: nextBlk
		bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerDivide: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rType argType: aType [

	| av rv bailBlk |
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.

	(rType = 'SmallInteger' and: [ aType = 'SmallInteger' ]) ifTrue: [
		^ self
			  emitSmiDivide: rv
			  by: av
			  inDepth: inDepth
			  nextBlock: nextBlk
			  bailBlock: bailBlk ].

	(self isKnownFloatPairRcvr: rType arg: aType) ifTrue: [
		^ self
			  emitFloatBinaryOp: 105
			  lhs: rv
			  rhs: av
			  lhsType: rType
			  rhsType: aType
			  inDepth: inDepth
			  nextBlock: nextBlk
			  bailBlock: bailBlk ].

	(rType = 'SmallFloat64' or: [ aType = 'SmallFloat64' ]) ifTrue: [
		^ self
			  emitDynamicFloatOrMixed: ins
			  opcode: 105
			  lhs: rv
			  rhs: av
			  rcvrType: rType
			  argType: aType
			  inDepth: inDepth
			  nextBlock: nextBlk
			  bailBlock: bailBlk ].

	self
		emitDynamicSmiFloatOrMixed: ins
		opcode: 105
		lhs: rv
		rhs: av
		rcvrType: rType
		argType: aType
		inDepth: inDepth
		nextBlock: nextBlk
		bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerModOrIntDiv: ins isMod: isMod inDepth: inDepth nextBlock: nextBlk rcvrType: rType argType: aType [

	| b av rv bailBlk smiBlk okPos okBlk n d qOrM res |
	b := self builder.
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.

	((rType notNil and: [ rType ~= 'SmallInteger' ]) or: [
		 aType notNil and: [ aType ~= 'SmallInteger' ] ]) ifTrue: [
		^ b br: bailBlk ].

	smiBlk := self function appendBlock: 'md_smi'.
	self
		emitCheckBothSmiRcvr: rv
		rcvrType: rType
		arg: av
		argType: aType
		thenBlock: smiBlk
		elseBlock: bailBlk.

	b positionAtEnd: smiBlk.
	okPos := b
		         and: (b icmp: #sgt lhs: rv rhs: (LLVMValue i64: 0))
		         and: (b icmp: #sgt lhs: av rhs: (LLVMValue i64: 1)).
	okBlk := self function appendBlock: 'md_ok'.
	b condBr: okPos then: okBlk else: bailBlk.

	b positionAtEnd: okBlk.
	n := b ashr: rv by: (LLVMValue i64: 3).
	d := b ashr: av by: (LLVMValue i64: 3).
	qOrM := isMod
		        ifTrue: [ b srem: n and: d ]
		        ifFalse: [ b sdiv: n and: d ].
	res := b or: (b shl: qOrM by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	self store: res toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerBitShift: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rType argType: aType [

	| b av rv bailBlk smiBlk rraw nraw negBlk posBlk |
	b := self builder.
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.

	((rType notNil and: [ rType ~= 'SmallInteger' ]) or: [
		 aType notNil and: [ aType ~= 'SmallInteger' ] ]) ifTrue: [
		^ b br: bailBlk ].

	smiBlk := self function appendBlock: 'bs_smi'.
	self
		emitCheckBothSmiRcvr: rv
		rcvrType: rType
		arg: av
		argType: aType
		thenBlock: smiBlk
		elseBlock: bailBlk.

	b positionAtEnd: smiBlk.
	rraw := b ashr: rv by: (LLVMValue i64: 3).
	nraw := b ashr: av by: (LLVMValue i64: 3).
	negBlk := self function appendBlock: 'bs_neg'.
	posBlk := self function appendBlock: 'bs_pos'.
	b
		condBr: (b icmp: #slt lhs: nraw rhs: (LLVMValue i64: 0))
		then: negBlk
		else: posBlk.

	b positionAtEnd: negBlk.
	self
		emitBitShiftNeg: rraw
		amount: nraw
		inDepth: inDepth
		nextBlock: nextBlk
		bailBlock: bailBlk.

	b positionAtEnd: posBlk.
	self
		emitBitShiftPos: rraw
		amount: nraw
		inDepth: inDepth
		nextBlock: nextBlk
		bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitBitShiftNeg: rraw amount: nraw inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b negOkBlk rs rRes |
	b := self builder.
	negOkBlk := self function appendBlock: 'bs_nok'.
	b
		condBr: (b icmp: #sge lhs: nraw rhs: (LLVMValue i64: -61))
		then: negOkBlk
		else: bailBlk.

	b positionAtEnd: negOkBlk.
	rs := b ashr: rraw by: (b sub: (LLVMValue i64: 0) and: nraw).
	rRes := b or: (b shl: rs by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	self store: rRes toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitBitShiftPos: rraw amount: nraw inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b posOkBlk ls same top in61 posOk2Blk lRes |
	b := self builder.
	posOkBlk := self function appendBlock: 'bs_pok'.
	posOk2Blk := self function appendBlock: 'bs_pok2'.
	b
		condBr: (b icmp: #ule lhs: nraw rhs: (LLVMValue i64: 60))
		then: posOkBlk
		else: bailBlk.

	b positionAtEnd: posOkBlk.
	ls := b shl: rraw by: nraw.
	same := b icmp: #eq lhs: (b ashr: ls by: nraw) rhs: rraw.
	top := b lshr: ls by: (LLVMValue i64: 60).
	in61 := b
		        icmp: #ule
		        lhs: (b and: (b add: top and: (LLVMValue i64: 1)) and: (LLVMValue i64: 15))
		        rhs: (LLVMValue i64: 1).
	b condBr: (b and: same and: in61) then: posOk2Blk else: bailBlk.

	b positionAtEnd: posOk2Blk.
	lRes := b or: (b shl: ls by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	self store: lRes toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitSmiBinaryOp: op lhs: rv rhs: av inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b |
	b := self builder.
	(op = 96 or: [ op = 97 ]) ifTrue: [
		| aUntagged ovPair val ovBit okBlk |
		aUntagged := b sub: av and: (LLVMValue i64: 1).
		ovPair := op = 96
			          ifTrue: [ b saddWithOverflow: rv and: aUntagged ]
			          ifFalse: [ b ssubWithOverflow: rv and: aUntagged ].
		val := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'smi_ok'.
		b condBr: ovBit then: bailBlk else: okBlk.
		b positionAtEnd: okBlk.
		self store: val toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	op = 104 ifTrue: [
		| rUnboxed aShifted ovPair prod ovBit okBlk res |
		rUnboxed := b ashr: rv by: (LLVMValue i64: 3).
		aShifted := b sub: av and: (LLVMValue i64: 1).
		ovPair := b smulWithOverflow: rUnboxed and: aShifted.
		prod := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'mul_ok'.
		b condBr: ovBit then: bailBlk else: okBlk.
		b positionAtEnd: okBlk.
		res := b or: prod and: (LLVMValue i64: 1).
		self store: res toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	(op between: 98 and: 103) ifTrue: [
		| pred cmp res |
		pred := #( slt sgt sle sge eq ne ) at: op - 97.
		cmp := b icmp: pred lhs: rv rhs: av.
		res := b select: cmp then: self vmTrue else: self vmFalse.
		self store: res toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	op = 110 ifTrue: [
		self store: (b and: rv and: av) toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	op = 111 ifTrue: [
		self store: (b or: rv and: av) toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	b br: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitSmiDivide: rv by: av inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b rPos aGt1 hiZero ok0 divBlk n d rem exact okBlk q res |
	b := self builder.
	rPos := b icmp: #sgt lhs: rv rhs: (LLVMValue i64: 0).
	aGt1 := b icmp: #sgt lhs: av rhs: (LLVMValue i64: 1).
	hiZero := b
		          icmp: #eq
		          lhs: (b lshr: (b or: rv and: av) by: (LLVMValue i64: 35))
		          rhs: (LLVMValue i64: 0).
	ok0 := b and: (b and: rPos and: aGt1) and: hiZero.
	divBlk := self function appendBlock: 'sdiv_c'.
	b condBr: ok0 then: divBlk else: bailBlk.

	b positionAtEnd: divBlk.
	n := b ashr: rv by: (LLVMValue i64: 3).
	d := b ashr: av by: (LLVMValue i64: 3).
	rem := b srem: n and: d.
	exact := b icmp: #eq lhs: rem rhs: (LLVMValue i64: 0).
	okBlk := self function appendBlock: 'sdiv_ok'.
	b condBr: exact then: okBlk else: bailBlk.

	b positionAtEnd: okBlk.
	q := b sdiv: n and: d.
	res := b or: (b shl: q by: (LLVMValue i64: 3)) and: (LLVMValue i64: 1).
	self store: res toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitFloatBinaryOp: op lhs: rv rhs: av lhsType: lType rhsType: rType inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b dx dy fres enc |
	b := self builder.
	dx := self emitUnboxOperandToDouble: rv typeName: lType bailBlock: bailBlk.
	dy := self emitUnboxOperandToDouble: av typeName: rType bailBlock: bailBlk.

	op = 105 ifTrue: [
		| nz nzBlk |
		nz := b fcmp: #une lhs: dy rhs: (LLVMValue f64: 0.0).
		nzBlk := self function appendBlock: 'fdiv_nz'.
		b condBr: nz then: nzBlk else: bailBlk.
		b positionAtEnd: nzBlk ].

	(op between: 98 and: 103) ifTrue: [
		| fpred fcmp res |
		fpred := #( olt ogt ole oge oeq une ) at: op - 97.
		fcmp := b fcmp: fpred lhs: dx rhs: dy.
		res := b select: fcmp then: self vmTrue else: self vmFalse.
		self store: res toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	fres := op = 96
		        ifTrue: [ b fadd: dx and: dy ]
		        ifFalse: [
			        op = 97
				        ifTrue: [ b fsub: dx and: dy ]
				        ifFalse: [
					        op = 104
						        ifTrue: [ b fmul: dx and: dy ]
						        ifFalse: [ b fdiv: dx and: dy ] ] ].
	enc := LLVMAOTRuntimeABI
		       emitEncodeSmallFloat64On: b
		       function: self function
		       value: fres
		       zeroOkBranchHint: true
		       failBlock: bailBlk.
	self store: enc toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitUnboxOperandToDouble: oopVal typeName: typeStr bailBlock: bailBlk [

	| b kv koff kok okBlk |
	b := self builder.
	typeStr = 'SmallFloat64' ifTrue: [
		^ LLVMAOTRuntimeABI emitDecodeSmallFloat64On: b value: oopVal ].
	kv := b ashr: oopVal by: (LLVMValue i64: 3).
	koff := b add: kv and: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntBias).
	kok := b icmp: #ult lhs: koff rhs: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntLimit).
	okBlk := self function appendBlock: 'f_smiok'.
	b condBr: kok then: okBlk else: bailBlk.
	b positionAtEnd: okBlk.
	^ b sitofp: kv to: LLVMType double
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitBranchIfFloatPairRcvr: rv rcvrType: rType arg: av argType: aType thenBlock: thenBlk elseBlock: elseBlk [

	| b cond |
	b := self builder.
	rType = 'SmallFloat64'
		ifTrue: [
			cond := b
				        icmp: #eq
				        lhs: (b and: av and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				        rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag) ]
		ifFalse: [
			aType = 'SmallFloat64'
				ifTrue: [
					cond := b
						        icmp: #eq
						        lhs: (b and: rv and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
						        rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag) ]
				ifFalse: [
					| rSf aSf |
					rSf := b
						       icmp: #eq
						       lhs: (b and: rv and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
						       rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag).
					aSf := b
						       icmp: #eq
						       lhs: (b and: av and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
						       rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag).
					cond := b and: rSf and: aSf ] ].
	b condBr: cond then: thenBlk else: elseBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitCheckBothSmiRcvr: rv rcvrType: rType arg: av argType: aType then: aBlock elseBlock: elseBlk [

	| thenBlk |
	thenBlk := self function appendBlock: 'smi_fast'.
	self
		emitCheckBothSmiRcvr: rv
		rcvrType: rType
		arg: av
		argType: aType
		thenBlock: thenBlk
		elseBlock: elseBlk.
	self builder positionAtEnd: thenBlk.
	aBlock value
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitCheckBothSmiRcvr: rv rcvrType: rType arg: av argType: aType thenBlock: thenBlk elseBlock: elseBlk [

	| b maskTarget cond |
	(rType = 'SmallInteger' and: [ aType = 'SmallInteger' ]) ifTrue: [
		^ self builder br: thenBlk ].
	b := self builder.
	maskTarget := rType = 'SmallInteger'
		              ifTrue: [ av ]
		              ifFalse: [
			              aType = 'SmallInteger'
				              ifTrue: [ rv ]
				              ifFalse: [ b and: rv and: av ] ].
	cond := b
		        icmp: #ne
		        lhs: (b and: maskTarget and: (LLVMValue i64: LLVMAOTFrameModel spurSmiTag))
		        rhs: (LLVMValue i64: 0).
	b condBr: cond then: thenBlk else: elseBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitArithMixedFallback: ins inDepth: inDepth nextBlock: nextBlk [

	| b spCur curMethod curIp epPtr ep0 rc chkStayBlk bailBlk |
	LLVMAOTRuntimeABI declareArithMixedOn: self module.
	b := self builder.
	self emitSpillTemps.
	spCur := self emitSpillStackDepth: inDepth.
	curMethod := self loadMethod.
	curIp := self emitCurIpAtPcOffset: ins pc.

	epPtr := b
		         load: LLVMType ptr
		         from: (b gepI8: self vmArg offset: self targetLayout offAotEpochPtr)
		         align: 8.
	ep0 := b loadVolatile: LLVMType i64 from: epPtr align: 8.
	rc := b
		      call: 'llvmir_rt_arith_mixed'
		      returnType: LLVMType i32
		      args: {
				      self vmArg.
				      curIp.
				      spCur.
				      self fpArg.
				      curMethod }
		      name: 'amrc'.

	chkStayBlk := self function appendBlock: 'am_chk'.
	bailBlk := self function appendBlock: 'am_bail'.
	b condBr: (b icmp: #eq lhs: rc rhs: (LLVMValue i32: 1)) then: chkStayBlk else: bailBlk.

	b positionAtEnd: chkStayBlk.
	self emitArithMixedStayCheckEpochPtr: epPtr epoch0: ep0 inDepth: inDepth nextBlock: nextBlk.

	b positionAtEnd: bailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitArithMixedStayCheckEpochPtr: epPtr epoch0: ep0 inDepth: inDepth nextBlock: nextBlk [

	| b ofp sameFp ep1 sameEp stayBlk bailPushBlk res surviving |
	b := self builder.
	ofp := b
		       load: LLVMType ptr
		       from: (b gepI8: self vmArg offset: self targetLayout offOutFp)
		       align: 8.
	sameFp := b icmp: #eq lhs: ofp rhs: self fpArg.
	ep1 := b loadVolatile: LLVMType i64 from: epPtr align: 8.
	sameEp := b icmp: #eq lhs: ep0 rhs: ep1.

	stayBlk := self function appendBlock: 'am_stay'.
	bailPushBlk := self function appendBlock: 'am_bpush'.
	b condBr: (b and: sameFp and: sameEp) then: stayBlk else: bailPushBlk.

	b positionAtEnd: stayBlk.
	res := b
		       load: LLVMType i64
		       from: (b gepI8: self vmArg offset: self targetLayout offOutTos)
		       align: 8.
	surviving := inDepth - 2.
	self emitReloadDepth: surviving.
	self store: res toStackAt: surviving + 1.
	b br: nextBlk.

	b positionAtEnd: bailPushBlk.
	self emitPushOutTosAndBail
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitPushOutTosAndBail [

	| b outSpPtr osp otos nsp |
	b := self builder.
	outSpPtr := b gepI8: self vmArg offset: self targetLayout offOutSp.
	osp := b load: LLVMType ptr from: outSpPtr align: 8.
	otos := b
		        load: LLVMType i64
		        from: (b gepI8: self vmArg offset: self targetLayout offOutTos)
		        align: 8.
	nsp := b gepI8: osp offset: -8.
	b store: otos to: nsp align: 8.
	b store: nsp to: outSpPtr align: 8.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - identity' }
LLVMAOTArithmeticAndSendEmitter >> lowerIdentical: ins inDepth: inDepth nextBlock: nextBlk isEqual: isEqual rcvrType: rType argType: aType [

	| b argVal rcvrVal bailBlk cmp res |
	b := self builder.
	argVal := self loadStackAt: inDepth.
	rcvrVal := self loadStackAt: inDepth - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.

	self emitCheckNotForwarded: rcvrVal knownType: rType failBlock: bailBlk.
	self emitCheckNotForwarded: argVal knownType: aType failBlock: bailBlk.

	cmp := b
		       icmp: (isEqual ifTrue: [ #eq ] ifFalse: [ #ne ])
		       lhs: rcvrVal
		       rhs: argVal.
	res := b select: cmp then: self vmTrue else: self vmFalse.
	self store: res toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - identity' }
LLVMAOTArithmeticAndSendEmitter >> emitCheckNotForwarded: oopVal knownType: typeStrOrNil failBlock: bailBlk [

	| b tag isPtr chkBlk doneBlk ptr hdr32 ci notFwd |
	(typeStrOrNil = 'SmallInteger' or: [ typeStrOrNil = 'SmallFloat64' ]) ifTrue: [ ^ self ].
	b := self builder.
	tag := b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	chkBlk := self function appendBlock: 'id_fwd'.
	doneBlk := self function appendBlock: 'id_ok'.
	b condBr: isPtr then: chkBlk else: doneBlk.

	b positionAtEnd: chkBlk.
	ptr := b intToPtr: oopVal type: LLVMType ptr.
	hdr32 := b load: LLVMType i32 from: ptr align: 4.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask).
	notFwd := b icmp: #ne lhs: ci rhs: (LLVMValue i32: 0).
	b condBr: notFwd then: doneBlk else: bailBlk.

	b positionAtEnd: doneBlk
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitSendSpecialSelector: ins inDepth: inDepth nextBlock: nextBlk [

	| b spIdx nargs surviving splsOop splsPtr selPtr sel rcvr bailBlk ctag |
	b := self builder.
	spIdx := ins opcode - 96.
	nargs := LLVMSistaDecoder specialSelectorArgCounts at: spIdx + 1.
	surviving := inDepth - nargs - 1.

	splsOop := b
		           load: LLVMType i64
		           from: (b gepI8: self vmArg offset: self targetLayout offSpecialSelectorsOop)
		           align: 8.
	splsPtr := b intToPtr: splsOop type: LLVMType ptr.
	selPtr := b gepI8: splsPtr offset: 8 + (spIdx * 16).
	sel := b load: LLVMType i64 from: selPtr align: 8.

	rcvr := self loadStackAt: surviving + 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	ctag := self emitSendReceiverClassTag: rcvr bailBlock: bailBlk.
	self
		emitSendWithSelector: sel
		classTag: ctag
		nargs: nargs
		ins: ins
		inDepth: inDepth
		nextBlock: nextBlk
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitSendReceiverClassTag: rcvrOop bailBlock: bailBlk [

	| b tag64 isImm immBlk ptrBlk doneBlk ctagImm rcvrPtr hdr32 ctagPtr notFwd |
	b := self builder.
	tag64 := b and: rcvrOop and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isImm := b icmp: #ne lhs: tag64 rhs: (LLVMValue i64: 0).

	immBlk := self function appendBlock: 'snd_imm'.
	ptrBlk := self function appendBlock: 'snd_ptr'.
	doneBlk := self function appendBlock: 'snd_tag'.
	b condBr: isImm then: immBlk else: ptrBlk.

	b positionAtEnd: immBlk.
	ctagImm := b trunc: tag64 to: LLVMType i32.
	b br: doneBlk.

	b positionAtEnd: ptrBlk.
	rcvrPtr := b intToPtr: rcvrOop type: LLVMType ptr.
	hdr32 := b load: LLVMType i32 from: rcvrPtr align: 4.
	ctagPtr := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	notFwd := b
		          icmp: #ne
		          lhs: (b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	b condBr: notFwd then: doneBlk else: bailBlk.

	b positionAtEnd: doneBlk.
	^ b
		  phi: LLVMType i32
		  incoming: {
				  ctagImm -> immBlk.
				  ctagPtr -> ptrBlk }
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitSendWithSelector: selOop classTag: ctagVal nargs: nargs ins: ins inDepth: inDepth nextBlock: nextBlk [

	| b probeFn surviving curMethod methodPtr sdSp sdIp res isBail bailRetBlk stayBlk |
	b := self builder.
	probeFn := self ensureSendProbeFunction.
	surviving := inDepth - nargs - 1.

	self emitSpillTemps.
	sdSp := self emitSpillStackDepth: inDepth.
	curMethod := self loadMethod.
	methodPtr := b intToPtr: curMethod type: LLVMType ptr.
	sdIp := b gepI8: methodPtr offset: self bcStart + ins pc + ins byteLength - 1.

	res := b
		       call: probeFn name
		       returnType: LLVMType i64
		       args: {
				       self vmArg.
				       sdIp.
				       sdSp.
				       self fpArg.
				       curMethod.
				       selOop.
				       ctagVal.
				       (LLVMValue i32: nargs).
				       self depthVal }
		       name: 'sres'.

	bailRetBlk := self function appendBlock: 'snd_bail'.
	stayBlk := self function appendBlock: 'snd_stay'.
	isBail := b
		          icmp: #eq
		          lhs: res
		          rhs: (LLVMValue i64: self targetLayout aotBailoutSentinel).
	b condBr: isBail then: bailRetBlk else: stayBlk.

	b positionAtEnd: bailRetBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: stayBlk.
	self emitReloadDepth: surviving.
	self store: res toStackAt: surviving + 1.
	b br: nextBlk
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitSuperclassTagFromMethodPtr: methodPtr bailBlock: bailBlk [

	| litPtr clPtr |
	litPtr := self emitLoadMethodClassAssocFrom: methodPtr bailBlock: bailBlk.
	clPtr := self emitLoadDefiningClassFromAssoc: litPtr bailBlock: bailBlk.
	^ self emitLoadSuperclassTagFromClass: clPtr bailBlock: bailBlk
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadMethodClassAssocFrom: methodPtr bailBlock: bailBlk [

	| b hd litOff lit litPtr litH litNotFwd litFmt litNs litOk okBlk |
	b := self builder.
	hd := b load: LLVMType i64 from: (b gepI8: methodPtr offset: 8) align: 8.
	litOff := b
		          add: (b and: hd and: (LLVMValue i64: LLVMAOTFrameModel foxMethodHeaderMask))
		          and: (LLVMValue i64: 8).
	lit := b load: LLVMType i64 from: (b gepI8: methodPtr offset: litOff) align: 8.
	litPtr := self emitGuardPointer: lit bailBlock: bailBlk blockName: 'sup_lit'.
	litH := b load: LLVMType i32 from: litPtr align: 4.
	litNotFwd := b
		             icmp: #ne
		             lhs: (b and: litH and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		             rhs: (LLVMValue i32: 0).
	litFmt := b
		          and: (b lshr: litH by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		          and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	litNs := b load: LLVMType i8 from: (b gepI8: litPtr offset: 7) align: 1.
	litOk := b
		         and: (b and: litNotFwd and: (b icmp: #ule lhs: litFmt rhs: (LLVMValue i32: 5)))
		         and: (b icmp: #uge lhs: litNs rhs: (LLVMValue i8: 2)).
	okBlk := self function appendBlock: 'sup_cl'.
	b condBr: litOk then: okBlk else: bailBlk.
	b positionAtEnd: okBlk.
	^ litPtr
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadDefiningClassFromAssoc: litPtr bailBlock: bailBlk [

	| b cl clpBlk clPtr clH clNs clOk supBlk |
	b := self builder.
	cl := b load: LLVMType i64 from: (b gepI8: litPtr offset: 16) align: 8.
	clpBlk := self function appendBlock: 'sup_clp'.
	b condBr: (b icmp: #ne lhs: cl rhs: self vmNil) then: clpBlk else: bailBlk.

	b positionAtEnd: clpBlk.
	clPtr := self emitGuardPointer: cl bailBlock: bailBlk blockName: 'sup_cl_p'.
	clH := b load: LLVMType i32 from: clPtr align: 4.
	clNs := b load: LLVMType i8 from: (b gepI8: clPtr offset: 7) align: 1.
	clOk := b
		        and: (b
				         icmp: #ne
				         lhs: (b and: clH and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
				         rhs: (LLVMValue i32: 0))
		        and: (b icmp: #uge lhs: clNs rhs: (LLVMValue i8: 1)).
	supBlk := self function appendBlock: 'sup_cls'.
	b condBr: clOk then: supBlk else: bailBlk.
	b positionAtEnd: supBlk.
	^ clPtr
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadSuperclassTagFromClass: clPtr bailBlock: bailBlk [

	| b sup supPtrBlk supPtr supH supTag supOk tagBlk |
	b := self builder.
	sup := b load: LLVMType i64 from: (b gepI8: clPtr offset: 8) align: 8.
	supPtrBlk := self function appendBlock: 'sup_p'.
	b condBr: (b icmp: #ne lhs: sup rhs: self vmNil) then: supPtrBlk else: bailBlk.

	b positionAtEnd: supPtrBlk.
	supPtr := self emitGuardPointer: sup bailBlock: bailBlk blockName: 'sup_ptr'.
	supH := b load: LLVMType i32 from: supPtr align: 4.
	supTag := b
		          and: (b load: LLVMType i32 from: (b gepI8: supPtr offset: 4) align: 4)
		          and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	supOk := b
		         and: (b
				          icmp: #ne
				          lhs: (b and: supH and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
				          rhs: (LLVMValue i32: 0))
		         and: (b icmp: #ne lhs: supTag rhs: (LLVMValue i32: 0)).
	tagBlk := self function appendBlock: 'sup_ok'.
	b condBr: supOk then: tagBlk else: bailBlk.
	b positionAtEnd: tagBlk.
	^ supTag
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitGuardPointer: oopVal bailBlock: bailBlk blockName: blkName [

	| b isPtr nextBlk |
	b := self builder.
	isPtr := b
		         icmp: #eq
		         lhs: (b and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
		         rhs: (LLVMValue i64: 0).
	nextBlk := self function appendBlock: blkName.
	b condBr: isPtr then: nextBlk else: bailBlk.
	b positionAtEnd: nextBlk.
	^ b intToPtr: oopVal type: LLVMType ptr
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> ensureSendProbeFunction [
	"Create the shared module-internal `@orc_send_probe` helper once per LLVMModule."

	| existing savedBlk probeFn entryBlk hitBlk missBlk nniSlot nnspSlot args ent |
	existing := self module functions
		            detect: [ :f | f name = 'orc_send_probe' ]
		            ifNone: [ nil ].
	existing ifNotNil: [ ^ existing ].

	LLVMAOTRuntimeABI declareAotSendMissOn: self module.
	LLVMAOTRuntimeABI declareAotPrimOn: self module.
	LLVMAOTRuntimeABI declareExecMethodOn: self module.
	LLVMAOTRuntimeABI declareOverflowOn: self module.
	self targetLayout hasJit ifTrue: [
		LLVMAOTRuntimeABI declareChunksGlobalOn: self module.
		LLVMAOTRuntimeABI declareAotTierupJitOn: self module ].

	savedBlk := self builder currentBlock.
	probeFn := self module
		           defineFunction: 'orc_send_probe'
		           returnType: LLVMType i64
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
		           paramNames: #( 'vm' 'ip' 'sp' 'fp' 'method' 'sel' 'ctag' 'nargs' 'depth' )
		           attributes: 'noinline nounwind'.
	probeFn linkage: 'internal'.

	args := (1 to: 9) collect: [ :i | probeFn argumentAt: i ].
	entryBlk := probeFn appendBlock: 'entry'.
	hitBlk := probeFn appendBlock: 'hit'.
	missBlk := probeFn appendBlock: 'miss'.

	self builder positionAtEnd: entryBlk.
	nniSlot := self builder alloca: LLVMType i32 name: 'nni.slot' align: 4.
	nnspSlot := self builder alloca: LLVMType ptr name: 'nnsp.slot' align: 8.

	ent := self
		       emitSendProbeLookupIn: probeFn
		       args: args
		       hitBlock: hitBlk
		       missBlock: missBlk.
	self emitSendProbeMissIn: probeFn args: args missBlock: missBlk.
	self
		emitSendProbeHitIn: probeFn
		args: args
		ent: ent
		nniSlot: nniSlot
		nnspSlot: nnspSlot
		hitBlock: hitBlk.

	self builder positionAtEnd: savedBlk.
	^ probeFn
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitSendProbeLookupIn: probeFn args: args hitBlock: hitBlk missBlock: missBlk [

	| b vm sel ctag mcPtr h tag64 probePairs |
	b := self builder.
	vm := args at: 1.
	sel := args at: 6.
	ctag := args at: 7.

	mcPtr := b
		         load: LLVMType ptr
		         from: (b gepI8: vm offset: self targetLayout offMethodCache)
		         align: 8.
	h := b xor: (b trunc: sel to: LLVMType i32) and: (b shl: ctag by: (LLVMValue i32: 3)).
	tag64 := b zext: ctag to: LLVMType i64.
	probePairs := OrderedCollection new.

	0 to: 2 do: [ :pIdx |
		| curBlk hp mp off64 ePtr eSel eCls isHit nextBlk |
		curBlk := b currentBlock.
		hp := pIdx = 0
			      ifTrue: [ h ]
			      ifFalse: [ b lshr: h by: (LLVMValue i32: pIdx) ].
		mp := b and: hp and: (LLVMValue i32: 32760).
		off64 := b zext: (b shl: mp by: (LLVMValue i32: 3)) to: LLVMType i64.
		ePtr := b gepI8: mcPtr offset: off64.
		probePairs add: ePtr -> curBlk.
		eSel := b load: LLVMType i64 from: (b gepI8: ePtr offset: 8) align: 8.
		eCls := b load: LLVMType i64 from: (b gepI8: ePtr offset: 16) align: 8.
		isHit := b
			         and: (b icmp: #eq lhs: eSel rhs: sel)
			         and: (b icmp: #eq lhs: eCls rhs: tag64).
		nextBlk := pIdx < 2
			           ifTrue: [ probeFn appendBlock: 'probe_' , (pIdx + 1) asString ]
			           ifFalse: [ missBlk ].
		b condBr: isHit then: hitBlk else: nextBlk.
		pIdx < 2 ifTrue: [ b positionAtEnd: nextBlk ] ].

	b positionAtEnd: hitBlk.
	^ b phi: LLVMType ptr incoming: probePairs asArray
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitSendProbeMissIn: probeFn args: args missBlock: missBlk [

	| b vm smRc isStay stayBlk bailBlk tos |
	b := self builder.
	vm := args at: 1.
	stayBlk := probeFn appendBlock: 'sm_stay'.
	bailBlk := probeFn appendBlock: 'sm_bail'.

	b positionAtEnd: missBlk.
	smRc := b
		        call: 'llvmir_rt_aot_send_miss'
		        returnType: LLVMType i32
		        args: args
		        name: 'smrc'.
	isStay := b icmp: #eq lhs: smRc rhs: (LLVMValue i32: 1).
	b condBr: isStay then: stayBlk else: bailBlk.

	b positionAtEnd: stayBlk.
	tos := b
		       load: LLVMType i64
		       from: (b gepI8: vm offset: self targetLayout offOutTos)
		       align: 8.
	b ret: tos.

	b positionAtEnd: bailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitSendProbeHitIn: probeFn args: args ent: ent nniSlot: nniSlot nnspSlot: nnspSlot hitBlock: hitBlk [

	| b sp nargs pf rcvr pureBlk primBlk |
	b := self builder.
	sp := args at: 3.
	nargs := args at: 8.

	b positionAtEnd: hitBlk.
	pf := b load: LLVMType i64 from: (b gepI8: ent offset: 32) align: 8.
	rcvr := b
		        load: LLVMType i64
		        from: (b gepTyped: LLVMType i64 ptr: sp index: (b zext: nargs to: LLVMType i64))
		        align: 8.

	pureBlk := probeFn appendBlock: 'pure_method'.
	primBlk := probeFn appendBlock: 'prim_chk'.
	b condBr: (b icmp: #eq lhs: pf rhs: (LLVMValue i64: 0)) then: pureBlk else: primBlk.

	self
		emitSendProbePureIn: probeFn
		args: args
		ent: ent
		rcvr: rcvr
		nniSlot: nniSlot
		nnspSlot: nnspSlot
		pureBlock: pureBlk.
	self
		emitSendProbePrimIn: probeFn
		args: args
		ent: ent
		rcvr: rcvr
		pf: pf
		primBlock: primBlk
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitSendProbePureIn: probeFn args: args ent: ent rcvr: rcvr nniSlot: nniSlot nnspSlot: nnspSlot pureBlock: pureBlk [

	| b nn cantAot execBlk chkAotBlk pushBlk aotFn |
	b := self builder.
	b positionAtEnd: pureBlk.
	nn := b load: LLVMType i32 from: (b gepI8: ent offset: 44) align: 4.
	cantAot := b
		           or: (b icmp: #eq lhs: nn rhs: (LLVMValue i32: 255))
		           and: (b
				            icmp: #uge
				            lhs: (args at: 9)
				            rhs: (LLVMValue i32: self targetLayout aotMaxDepth)).
	execBlk := probeFn appendBlock: 'exec_bail'.
	chkAotBlk := probeFn appendBlock: 'chk_aot'.
	pushBlk := probeFn appendBlock: 'push_frame'.
	b condBr: cantAot then: execBlk else: chkAotBlk.

	b positionAtEnd: execBlk.
	b
		call: 'llvmir_rt_exec_method'
		returnType: LLVMType void
		args: {
				(args at: 1).
				(args at: 2).
				(args at: 3).
				(args at: 4).
				(args at: 5).
				ent.
				(args at: 8) }.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: chkAotBlk.
	aotFn := self targetLayout hasJit
		         ifTrue: [
			         self
				         emitLoadJitAotFnIn: probeFn
				         args: args
				         ent: ent
				         execBlock: execBlk
				         pushBlock: pushBlk ]
		         ifFalse: [
			         | fnPtr |
			         fnPtr := b load: LLVMType ptr from: (b gepI8: ent offset: 56) align: 8.
			         b
				         condBr: (b icmp: #ne lhs: fnPtr rhs: LLVMValue nullPtr)
				         then: pushBlk
				         else: execBlk.
			         fnPtr ].

	b positionAtEnd: pushBlk.
	self
		emitPushAndCallAotFrameIn: probeFn
		args: args
		ent: ent
		rcvr: rcvr
		numNils: nn
		nniSlot: nniSlot
		nnspSlot: nnspSlot
		aotFn: aotFn
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadJitAotFnIn: probeFn args: args ent: ent execBlock: execBlk pushBlock: pushBlk [

	| b hcPtr hc chkTuBlk loadBlk |
	b := self builder.
	hcPtr := b gepI8: ent offset: 52.
	hc := b load: LLVMType i32 from: hcPtr align: 4.
	chkTuBlk := probeFn appendBlock: 'chk_tu'.
	loadBlk := probeFn appendBlock: 'ld_aot_tbl'.
	b
		condBr: (b icmp: #slt lhs: hc rhs: (LLVMValue i32: -1))
		then: chkTuBlk
		else: execBlk.

	self
		emitDecrementJitTierupIn: probeFn
		args: args
		ent: ent
		hc: hc
		hcPtr: hcPtr
		chkBlock: chkTuBlk
		loadBlock: loadBlk.

	b positionAtEnd: loadBlk.
	^ self
		  emitLoadChunkedAotFnIn: probeFn
		  aidxSource: hc
		  execBlock: execBlk
		  pushBlock: pushBlk
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitDecrementJitTierupIn: probeFn args: args ent: ent hc: hc hcPtr: hcPtr chkBlock: chkTuBlk loadBlock: loadBlk [

	| b tuCnt decTuBlk callTuBlk tuBailBlk hcNew tuRem tuRc |
	b := self builder.
	b positionAtEnd: chkTuBlk.
	tuCnt := b and: hc and: (LLVMValue i32: 16r7F000000).
	decTuBlk := probeFn appendBlock: 'dec_tu'.
	callTuBlk := probeFn appendBlock: 'call_tu'.
	tuBailBlk := probeFn appendBlock: 'tu_bail'.
	b
		condBr: (b icmp: #ne lhs: tuCnt rhs: (LLVMValue i32: 0))
		then: decTuBlk
		else: loadBlk.

	b positionAtEnd: decTuBlk.
	hcNew := b sub: hc and: (LLVMValue i32: 16r01000000).
	b store: hcNew to: hcPtr align: 4.
	tuRem := b and: hcNew and: (LLVMValue i32: 16r7F000000).
	b
		condBr: (b icmp: #eq lhs: tuRem rhs: (LLVMValue i32: 0))
		then: callTuBlk
		else: loadBlk.

	b positionAtEnd: callTuBlk.
	tuRc := b
		        call: 'llvmir_rt_aot_tierup_jit'
		        returnType: LLVMType i32
		        args: {
				        (args at: 1).
				        (args at: 2).
				        (args at: 3).
				        (args at: 4).
				        (args at: 5).
				        ent.
				        (args at: 8) }
		        name: 'turc'.
	b
		condBr: (b icmp: #ne lhs: tuRc rhs: (LLVMValue i32: 0))
		then: loadBlk
		else: tuBailBlk.

	b positionAtEnd: tuBailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadChunkedAotFnIn: probeFn aidxSource: hc execBlock: execBlk pushBlock: pushBlk [

	| b chunksGlobal aidx achunkIdx achunkPP achunk loadSlotBlk aslotIdx aslotOff aotFn |
	b := self builder.
	chunksGlobal := LLVMAOTRuntimeABI declareChunksGlobalOn: self module.
	aidx := b and: hc and: (LLVMValue i32: 16r00FFFFFF).
	achunkIdx := b zext: (b lshr: aidx by: (LLVMValue i32: 8)) to: LLVMType i64.
	achunkPP := b
		            gepStruct: (LLVMType array: 256 of: LLVMType ptr)
		            ptr: chunksGlobal
		            indices: {
				            (LLVMValue i64: 0).
				            achunkIdx }.
	achunk := b load: LLVMType ptr from: achunkPP align: 8.
	loadSlotBlk := probeFn appendBlock: 'ld_aot_slot'.
	b
		condBr: (b icmp: #ne lhs: achunk rhs: LLVMValue nullPtr)
		then: loadSlotBlk
		else: execBlk.

	b positionAtEnd: loadSlotBlk.
	aslotIdx := b zext: (b and: aidx and: (LLVMValue i32: 255)) to: LLVMType i64.
	aslotOff := b add: (b shl: aslotIdx by: (LLVMValue i64: 6)) and: (LLVMValue i64: 32).
	aotFn := b load: LLVMType ptr from: (b gepI8: achunk offset: aslotOff) align: 8.
	b
		condBr: (b icmp: #ne lhs: aotFn rhs: LLVMValue nullPtr)
		then: pushBlk
		else: execBlk.
	^ aotFn
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitPushAndCallAotFrameIn: probeFn args: args ent: ent rcvr: rcvr numNils: nn nniSlot: nniSlot nnspSlot: nnspSlot aotFn: aotFn [

	| frameInfo sp2 |
	frameInfo := self
		             emitStoreAotCalleeFrameIn: probeFn
		             args: args
		             ent: ent
		             rcvr: rcvr.
	sp2 := self
		       emitInitAotCalleeNilsIn: probeFn
		       numNils: nn
		       sp1: frameInfo first
		       nniSlot: nniSlot
		       nnspSlot: nnspSlot.
	self
		emitInvokeAotCalleeIn: probeFn
		args: args
		newFp: frameInfo second
		sp2: sp2
		nm: frameInfo third
		ipo: frameInfo fourth
		aotFn: aotFn
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitStoreAotCalleeFrameIn: probeFn args: args ent: ent rcvr: rcvr [

	| b vm sp1 newFp nm ipo fl vmNilLoc |
	b := self builder.
	vm := args at: 1.
	nm := b load: LLVMType i64 from: (b gepI8: ent offset: 24) align: 8.
	ipo := b load: LLVMType i32 from: (b gepI8: ent offset: 40) align: 4.
	fl := b load: LLVMType i32 from: (b gepI8: ent offset: 48) align: 4.
	vmNilLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offNilObj) align: 8.

	sp1 := b gepI8: (args at: 3) offset: -48.
	b store: (args at: 2) to: (b gepI8: sp1 offset: 40) align: 8.
	newFp := b gepI8: sp1 offset: 32.
	b store: (args at: 4) to: newFp align: 8.
	b store: nm to: (b gepI8: sp1 offset: 24) align: 8.
	b store: vmNilLoc to: (b gepI8: sp1 offset: 16) align: 8.
	b store: (b zext: fl to: LLVMType i64) to: (b gepI8: sp1 offset: 8) align: 8.
	b store: rcvr to: sp1 align: 8.
	^ { sp1. newFp. nm. ipo }
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitInitAotCalleeNilsIn: probeFn numNils: nn sp1: sp1 nniSlot: nniSlot nnspSlot: nnspSlot [

	| b vmNilLoc nnLoopBlk nnDoneBlk nni nnsp nnsp1 nniDec |
	b := self builder.
	vmNilLoc := b load: LLVMType i64 from: (b gepI8: (probeFn argumentAt: 1) offset: self targetLayout offNilObj) align: 8.
	b store: nn to: nniSlot align: 4.
	b store: sp1 to: nnspSlot align: 8.
	nnLoopBlk := probeFn appendBlock: 'nn_loop'.
	nnDoneBlk := probeFn appendBlock: 'nn_done'.
	b condBr: (b icmp: #ne lhs: nn rhs: (LLVMValue i32: 0)) then: nnLoopBlk else: nnDoneBlk.

	b positionAtEnd: nnLoopBlk.
	nni := b load: LLVMType i32 from: nniSlot align: 4.
	nnsp := b load: LLVMType ptr from: nnspSlot align: 8.
	nnsp1 := b gepI8: nnsp offset: -8.
	b store: vmNilLoc to: nnsp1 align: 8.
	nniDec := b sub: nni and: (LLVMValue i32: 1).
	b store: nniDec to: nniSlot align: 4.
	b store: nnsp1 to: nnspSlot align: 8.
	b
		condBr: (b icmp: #ne lhs: nniDec rhs: (LLVMValue i32: 0))
		then: nnLoopBlk
		else: nnDoneBlk.

	b positionAtEnd: nnDoneBlk.
	^ b load: LLVMType ptr from: nnspSlot align: 8
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitInvokeAotCalleeIn: probeFn args: args newFp: newFp sp2: sp2 nm: nm ipo: ipo aotFn: aotFn [

	| b vm limPtr lim ovfBlk callBlk nmPtr nip epPtr ep0 ares bailBlk chkEpBlk retBlk epBailBlk ep1 |
	b := self builder.
	vm := args at: 1.
	limPtr := b
		          load: LLVMType ptr
		          from: (b gepI8: vm offset: self targetLayout offStackLimitPtr)
		          align: 8.
	lim := b loadVolatile: LLVMType ptr from: limPtr align: 8.
	ovfBlk := probeFn appendBlock: 'do_ovf'.
	callBlk := probeFn appendBlock: 'call_aot'.
	b condBr: (b icmp: #ult lhs: sp2 rhs: lim) then: ovfBlk else: callBlk.

	b positionAtEnd: ovfBlk.
	nmPtr := b intToPtr: nm type: LLVMType ptr.
	nip := b gepI8: nmPtr offset: (b zext: ipo to: LLVMType i64).
	b
		call: 'llvmir_rt_overflow'
		returnType: LLVMType void
		args: {
				vm.
				nip.
				sp2.
				newFp.
				nm }.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: callBlk.
	epPtr := b
		         load: LLVMType ptr
		         from: (b gepI8: vm offset: self targetLayout offAotEpochPtr)
		         align: 8.
	ep0 := b loadVolatile: LLVMType i64 from: epPtr align: 8.
	ares := b
		        callIndirect: aotFn
		        returnType: LLVMType i64
		        paramTypes: {
				        LLVMType ptr.
				        LLVMType ptr.
				        LLVMType ptr.
				        LLVMType i64.
				        LLVMType i32 }
		        args: {
				        vm.
				        sp2.
				        newFp.
				        nm.
				        (b add: (args at: 9) and: (LLVMValue i32: 1)) }
		        name: 'ares'.
	bailBlk := probeFn appendBlock: 'aot_bail'.
	chkEpBlk := probeFn appendBlock: 'aot_chkep'.
	retBlk := probeFn appendBlock: 'aot_ret'.
	epBailBlk := probeFn appendBlock: 'aot_epbail'.
	b
		condBr: (b icmp: #eq lhs: ares rhs: (LLVMValue i64: self targetLayout aotBailoutSentinel))
		then: bailBlk
		else: chkEpBlk.

	b positionAtEnd: bailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: chkEpBlk.
	ep1 := b loadVolatile: LLVMType i64 from: epPtr align: 8.
	b condBr: (b icmp: #eq lhs: ep0 rhs: ep1) then: retBlk else: epBailBlk.

	b positionAtEnd: retBlk.
	b ret: ares.

	b positionAtEnd: epBailBlk.
	self emitAotEpochChangedBailIn: probeFn args: args newFp: newFp ares: ares
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitAotEpochChangedBailIn: probeFn args: args newFp: newFp ares: ares [

	| b vm fp savedSp cip nextIp cm |
	b := self builder.
	vm := args at: 1.
	fp := args at: 4.
	savedSp := b
		           gepTyped: LLVMType i64
		           ptr: (args at: 3)
		           index: (b zext: (args at: 8) to: LLVMType i64).
	b store: ares to: savedSp align: 8.
	cip := b load: LLVMType ptr from: (b gepI8: newFp offset: 8) align: 8.
	nextIp := b gepI8: cip offset: 1.
	cm := b load: LLVMType i64 from: (b gepI8: fp offset: LLVMAOTFrameModel foxMethod) align: 8.
	b store: nextIp to: (b gepI8: vm offset: self targetLayout offOutIp) align: 8.
	b store: savedSp to: (b gepI8: vm offset: self targetLayout offOutSp) align: 8.
	b store: fp to: (b gepI8: vm offset: self targetLayout offOutFp) align: 8.
	b store: cm to: (b gepI8: vm offset: self targetLayout offOutMethod) align: 8.
	b store: (LLVMValue i64: 0) to: (b gepI8: vm offset: self targetLayout offOutTos) align: 8.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitSendProbePrimIn: probeFn args: args ent: ent rcvr: rcvr pf: pf primBlock: primBlk [

	| b quickBlk cPrimBlk |
	b := self builder.
	b positionAtEnd: primBlk.
	quickBlk := probeFn appendBlock: 'do_quick'.
	cPrimBlk := probeFn appendBlock: 'c_prim'.
	b condBr: (b icmp: #ule lhs: pf rhs: (LLVMValue i64: 519)) then: quickBlk else: cPrimBlk.

	self
		emitQuickPrimIn: probeFn
		vm: (args at: 1)
		rcvr: rcvr
		pf: pf
		quickBlock: quickBlk
		cPrimBlock: cPrimBlk.
	self emitCPrimCallIn: probeFn args: args ent: ent cPrimBlock: cPrimBlk
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitQuickPrimIn: probeFn vm: vm rcvr: rcvr pf: pf quickBlock: quickBlk cPrimBlock: cPrimBlk [

	| b qIvarBlk qConstBlk |
	b := self builder.
	b positionAtEnd: quickBlk.
	qIvarBlk := probeFn appendBlock: 'q_ivar'.
	qConstBlk := probeFn appendBlock: 'q_const'.
	b condBr: (b icmp: #uge lhs: pf rhs: (LLVMValue i64: 264)) then: qIvarBlk else: qConstBlk.

	self
		emitQuickPrimIvarIn: probeFn
		rcvr: rcvr
		pf: pf
		qIvarBlock: qIvarBlk
		cPrimBlock: cPrimBlk.
	self emitQuickPrimConstIn: probeFn vm: vm rcvr: rcvr pf: pf qConstBlock: qConstBlk
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitQuickPrimIvarIn: probeFn rcvr: rcvr pf: pf qIvarBlock: qIvarBlk cPrimBlock: cPrimBlk [

	| b qIvarPtrBlk rPtr rHdr rCi ctxBad qIvarLdBlk qOff qPtr |
	b := self builder.
	b positionAtEnd: qIvarBlk.
	qIvarPtrBlk := probeFn appendBlock: 'q_ivar_ptr'.
	b
		condBr: (b
				 icmp: #eq
				 lhs: (b and: rcvr and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				 rhs: (LLVMValue i64: 0))
		then: qIvarPtrBlk
		else: cPrimBlk.

	b positionAtEnd: qIvarPtrBlk.
	rPtr := b intToPtr: rcvr type: LLVMType ptr.
	rHdr := b load: LLVMType i32 from: rPtr align: 4.
	rCi := b and: rHdr and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ctxBad := b
		          and: (b icmp: #eq lhs: rCi rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassContextIndex))
		          and: (b icmp: #ule lhs: pf rhs: (LLVMValue i64: 266)).
	qIvarLdBlk := probeFn appendBlock: 'q_ivar_ld'.
	b condBr: ctxBad then: cPrimBlk else: qIvarLdBlk.

	b positionAtEnd: qIvarLdBlk.
	qOff := b shl: (b sub: pf and: (LLVMValue i64: 264)) by: (LLVMValue i64: 3).
	qPtr := b gepI8: (b gepI8: rPtr offset: qOff) offset: 8.
	b ret: (b load: LLVMType i64 from: qPtr align: 8)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitQuickPrimConstIn: probeFn vm: vm rcvr: rcvr pf: pf qConstBlock: qConstBlk [

	| b vmTrueLoc vmFalseLoc vmNilLoc qs qv3 qv2 qv1 qv0 |
	b := self builder.
	b positionAtEnd: qConstBlk.
	vmTrueLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offTrueObj) align: 8.
	vmFalseLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offFalseObj) align: 8.
	vmNilLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offNilObj) align: 8.
	qs := b
		      or: (b shl: (b sub: pf and: (LLVMValue i64: 261)) by: (LLVMValue i64: 3))
		      and: (LLVMValue i64: 1).
	qv3 := b select: (b icmp: #eq lhs: pf rhs: (LLVMValue i64: 259)) then: vmNilLoc else: qs.
	qv2 := b select: (b icmp: #eq lhs: pf rhs: (LLVMValue i64: 258)) then: vmFalseLoc else: qv3.
	qv1 := b select: (b icmp: #eq lhs: pf rhs: (LLVMValue i64: 257)) then: vmTrueLoc else: qv2.
	qv0 := b select: (b icmp: #eq lhs: pf rhs: (LLVMValue i64: 256)) then: rcvr else: qv1.
	b ret: qv0
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitCPrimCallIn: probeFn args: args ent: ent cPrimBlock: cPrimBlk [

	| b vm apRc cpStayBlk cpBailBlk |
	b := self builder.
	vm := args at: 1.
	b positionAtEnd: cPrimBlk.
	apRc := b
		        call: 'llvmir_rt_aot_prim'
		        returnType: LLVMType i32
		        args: {
				        vm.
				        (args at: 2).
				        (args at: 3).
				        (args at: 4).
				        (args at: 5).
				        ent.
				        (args at: 8) }
		        name: 'aprc'.
	cpStayBlk := probeFn appendBlock: 'cp_stay'.
	cpBailBlk := probeFn appendBlock: 'cp_bail'.
	b condBr: (b icmp: #eq lhs: apRc rhs: (LLVMValue i32: 1)) then: cpStayBlk else: cpBailBlk.

	b positionAtEnd: cpStayBlk.
	b ret: (b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offOutTos) align: 8).

	b positionAtEnd: cpBailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

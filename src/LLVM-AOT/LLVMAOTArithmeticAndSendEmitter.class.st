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
	#instVars : [
		'standaloneModule',
		'standaloneLayout',
		'standaloneBuilder'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'shared pass3 helpers' }
LLVMAOTArithmeticAndSendEmitter class >> ensureArithMixedHelperOn: anLLVMModule layout: aTargetLayout [

	^ (self onModule: anLLVMModule layout: aTargetLayout) ensureArithMixedFunction
]

{ #category : 'shared pass3 helpers' }
LLVMAOTArithmeticAndSendEmitter class >> ensureFloatBoxHelperOn: anLLVMModule layout: aTargetLayout [

	^ (self onModule: anLLVMModule layout: aTargetLayout) ensureFloatBoxFunction
]

{ #category : 'shared pass3 helpers' }
LLVMAOTArithmeticAndSendEmitter class >> ensureSendProbeOn: anLLVMModule layout: aTargetLayout [

	^ (self onModule: anLLVMModule layout: aTargetLayout) ensureSendProbeFunction
]

{ #category : 'shared pass3 helpers' }
LLVMAOTArithmeticAndSendEmitter class >> ensureSharedPass3HelpersOn: anLLVMModule layout: aTargetLayout [
	"Seed `@orc_send_probe`, `@llvmir_aot_arith_mixed`, and `@llvmir_aot_float_box` onto `anLLVMModule`."

	| emitter |
	emitter := self onModule: anLLVMModule layout: aTargetLayout.
	emitter ensureSendProbeFunction.
	emitter ensureArithMixedFunction.
	emitter ensureFloatBoxFunction.
	^ anLLVMModule
]

{ #category : 'instance creation' }
LLVMAOTArithmeticAndSendEmitter class >> onModule: anLLVMModule layout: aTargetLayout [

	^ self new
		  initializeStandaloneModule: anLLVMModule
		  layout: (aTargetLayout ifNil: [ LLVMTargetLayout defaultOffline ]);
		  yourself
]

{ #category : 'accessing' }
LLVMAOTArithmeticAndSendEmitter >> builder [

	^ lowering
		  ifNil: [ standaloneBuilder ]
		  ifNotNil: [ lowering builder ]
]

{ #category : 'initialization' }
LLVMAOTArithmeticAndSendEmitter >> initializeStandaloneModule: anLLVMModule layout: aTargetLayout [

	standaloneModule := anLLVMModule.
	standaloneLayout := aTargetLayout.
	standaloneBuilder := LLVMIRBuilder new
		                     address32: aTargetLayout address32;
		                     yourself
]

{ #category : 'accessing' }
LLVMAOTArithmeticAndSendEmitter >> module [

	^ lowering
		  ifNil: [ standaloneModule ]
		  ifNotNil: [ lowering module ]
]

{ #category : 'accessing' }
LLVMAOTArithmeticAndSendEmitter >> targetLayout [

	^ lowering
		  ifNil: [ standaloneLayout ]
		  ifNotNil: [ lowering targetLayout ]
]

{ #category : 'testing - hints' }
LLVMAOTArithmeticAndSendEmitter >> fastMathFlagsOrNil [

	^ (lowering notNil and: [ lowering specializationPass notNil ])
		  ifTrue: [ lowering specializationPass fastMathFlagsOrNil ]
		  ifFalse: [ nil ]
]

{ #category : 'testing - hints' }
LLVMAOTArithmeticAndSendEmitter >> isBranchlessEnabled [
	"Delegate to `lowering specializationPass` as the single cached source of truth for the active variant."

	^ lowering notNil and: [
		  lowering specializationPass notNil and: [
			  lowering specializationPass isBranchlessEnabled ] ]
]

{ #category : 'testing - hints' }
LLVMAOTArithmeticAndSendEmitter >> isFastMathEnabled [
	"Delegate to `lowering specializationPass` as the single cached source of truth for the active variant."

	^ lowering notNil and: [
		  lowering specializationPass notNil and: [
			  lowering specializationPass isFastMathEnabled ] ]
]

{ #category : 'private - branchless' }
LLVMAOTArithmeticAndSendEmitter >> isLoopExitJumpInstruction: jmpIns [

	^ lowering isLoopExitJumpInstruction: jmpIns
]

{ #category : 'private - branchless' }
LLVMAOTArithmeticAndSendEmitter >> tryEmitBranchlessFusedJumpForIns: insOrNil cond: condI1 [
	"When `<llvmBranchless>` is active and comparison `insOrNil` is immediately followed by a non-loop-exit forward conditional jump, fuse the comparison directly into a `condBr:trueBlock:falseBlock:unpredictable: true` terminator."

	| dec nextIns nextOp isJumpTrue isJumpFalse takenBlk fallBlk |
	(insOrNil notNil and: [ self isBranchlessEnabled ]) ifFalse: [ ^ false ].
	(lowering forceBailSupport == true or: [ lowering forceBailAtPC notNil ]) ifTrue: [ ^ false ].
	dec := self decoder.
	dec ifNil: [ ^ false ].
	nextIns := dec byPc at: insOrNil nextPc ifAbsent: [ ^ false ].
	nextOp := nextIns opcode.
	isJumpTrue := (nextOp between: 184 and: 191) or: [ nextOp = 238 ].
	isJumpFalse := (nextOp between: 192 and: 199) or: [ nextOp = 239 ].
	(isJumpTrue or: [ isJumpFalse ]) ifFalse: [ ^ false ].
	nextIns isBackwardJump ifTrue: [ ^ false ].
	(dec osrPCs includes: nextIns pc) ifTrue: [ ^ false ].
	(dec osrPCs includes: nextIns jumpTarget) ifTrue: [ ^ false ].
	(self isLoopExitJumpInstruction: nextIns) ifTrue: [ ^ false ].
	takenBlk := self pcEntryBlocks at: nextIns jumpTarget ifAbsent: [ ^ false ].
	fallBlk := self pcEntryBlocks at: nextIns nextPc ifAbsent: [ ^ false ].
	isJumpTrue
		ifTrue: [
			self builder
				condBr: condI1
				trueBlock: takenBlk
				falseBlock: fallBlk
				unpredictable: true ]
		ifFalse: [
			self builder
				condBr: condI1
				trueBlock: fallBlk
				falseBlock: takenBlk
				unpredictable: true ].
	^ true
]

{ #category : 'public' }
LLVMAOTArithmeticAndSendEmitter >> lowerLiteralSend: ins inDepth: inDepth nextBlock: nextBlk [

	^ self
		  lowerLiteralSend: ins
		  inDepth: inDepth
		  fastNextBlock: nextBlk
		  nextBlock: nextBlk
]

{ #category : 'public' }
LLVMAOTArithmeticAndSendEmitter >> lowerLiteralSend: ins inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk [
	"Lower normal literal sends (`128..175`, `234`) via optional multi-method PIC cluster call or speculative MONO_QUICK/MONO_PURE fast path, falling back to receiver classTag + methodCache probe / `llvmir_rt_aot_send_miss`."

	| nargs surviving curMethod methodPtr selPtr sel cc rcvr bailBlk ctag inliner fallbackBlk |
	nargs := ins sendNumArgs.
	surviving := inDepth - nargs - 1.
	curMethod := self loadMethod.
	methodPtr := self builder intToPtr: curMethod type: LLVMType ptr.
	selPtr := self builder
		          gepI8: methodPtr
		          offset: (LLVMAOTFrameModel literalByteOffset: ins sendLiteralIndex).
	sel := self builder load: LLVMType i64 from: selPtr align: 8 tbaa: self module tbaaSpurMethodLiteralId.

	cc := self lowering ifNotNil: [ :l | l clusterCompiler ].
	rcvr := (cc notNil and: [ cc isActive ])
		        ifTrue: [ cc callerOperandAtStackIndex: surviving + 1 atPc: ins pc ]
		        ifFalse: [ self loadStackAt: surviving + 1 ].
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	ctag := self emitSendReceiverClassTag: rcvr bailBlock: bailBlk.

	(cc notNil and: [ cc isActive and: [ (self lowering picSiteAtPc: ins pc) notNil ] ]) ifTrue: [
		fallbackBlk := self function appendBlock: 'cluster_fb'.
		(cc
			 tryLowerClusterSend: ins
			 rcvr: rcvr
			 ctag: ctag
			 sel: sel
			 nargs: nargs
			 inDepth: inDepth
			 fastNextBlock: fastNextBlk
			 safepointNextBlock: nextBlk
			 fallbackBlock: fallbackBlk)
			ifTrue: [
				self builder positionAtEnd: fallbackBlk.
				^ self
					  emitSendWithSelector: sel
					  classTag: ctag
					  nargs: nargs
					  ins: ins
					  inDepth: inDepth
					  nextBlock: nextBlk ]
			ifFalse: [ self function blocks remove: fallbackBlk ] ].

	inliner := self lowering ifNotNil: [ :l | l speculativeInliner ].
	(inliner notNil and: [ (self lowering picSiteAtPc: ins pc) notNil ]) ifTrue: [
		fallbackBlk := self function appendBlock: 'spec_fb'.
		(inliner
			 tryLowerSpeculativeSend: ins
			 rcvr: rcvr
			 ctag: ctag
			 nargs: nargs
			 inDepth: inDepth
			 fastNextBlock: fastNextBlk
			 fallbackBlock: fallbackBlk)
			ifTrue: [
				self builder positionAtEnd: fallbackBlk.
				^ self
					  emitSendWithSelector: sel
					  classTag: ctag
					  nargs: nargs
					  ins: ins
					  inDepth: inDepth
					  nextBlock: nextBlk ]
			ifFalse: [ self function blocks remove: fallbackBlk ] ].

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

	^ self
		  lowerSpecialSend: ins
		  inDepth: inDepth
		  fastNextBlock: nextBlk
		  nextBlock: nextBlk
		  rcvrType: rcvrTypeOrNil
		  argTypes: argTypesArrayOrNil
]

{ #category : 'public' }
LLVMAOTArithmeticAndSendEmitter >> lowerSpecialSend: ins inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk rcvrType: rcvrTypeOrNil argTypes: argTypesArrayOrNil [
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
		"class. Opal compiles `x class` to a literal send, so this bytecode only comes from other compilers."
		^ self builder br: (self bailBlockForPc: ins pc depth: inDepth) ].

	((op between: 96 and: 104) or: [ op = 110 or: [ op = 111 ] ]) ifTrue: [
		(rType isNil and: [ aType isNil ]) ifTrue: [
			(self
				 tryLowerSpeculativeHeapSpecialSend: ins
				 nargs: 1
				 inDepth: inDepth
				 fastNextBlock: (self
						  postNonSafepointResultNextBlockFor: ins
						  outDepth: inDepth - 1
						  fastNextBlock: fastNextBlk
						  nextBlock: nextBlk)
				 fallbackEmitBlock: [
					 self
						 lowerBinaryArithOrCmp: ins
						 opcode: op
						 inDepth: inDepth
						 fastNextBlock: fastNextBlk
						 nextBlock: nextBlk
						 rcvrType: rType
						 argType: aType ]) ifTrue: [ ^ self ] ].
		^ self
			  lowerBinaryArithOrCmp: ins
			  opcode: op
			  inDepth: inDepth
			  fastNextBlock: fastNextBlk
			  nextBlock: nextBlk
			  rcvrType: rType
			  argType: aType ].
	op = 105 ifTrue: [
		^ self
			  lowerDivide: ins
			  inDepth: inDepth
			  fastNextBlock: fastNextBlk
			  nextBlock: nextBlk
			  rcvrType: rType
			  argType: aType ].
	(op = 106 or: [ op = 109 ]) ifTrue: [
		^ self
			  lowerModOrIntDiv: ins
			  isMod: op = 106
			  inDepth: inDepth
			  nextBlock: fastNextBlk
			  rcvrType: rType
			  argType: aType ].
	op = 108 ifTrue: [
		^ self
			  lowerBitShift: ins
			  inDepth: inDepth
			  nextBlock: fastNextBlk
			  rcvrType: rType
			  argType: aType ].

	((op between: 115 and: 117) or: [
		 (op between: 121 and: 125) or: [
			 op = 107 or: [ (op between: 112 and: 114) or: [ op = 126 or: [ op = 127 ] ] ] ] ])
		ifTrue: [
			^ self
				  emitSendSpecialSelector: ins
				  inDepth: inDepth
				  fastNextBlock: (self
						   postNonSafepointResultNextBlockFor: ins
						   outDepth: inDepth - (LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1)
						   fastNextBlock: fastNextBlk
						   nextBlock: nextBlk)
				  nextBlock: nextBlk ].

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
	curMethod := self loadMethod.
	methodPtr := self builder intToPtr: curMethod type: LLVMType ptr.

	supTag := self emitSuperclassTagFromMethodPtr: methodPtr bailBlock: bailBlk.
	rcvr := self loadStackAt: surviving + 1.
	self emitCheckNotForwarded: rcvr knownType: nil failBlock: bailBlk.

	selPtr := self builder
		          gepI8: methodPtr
		          offset: (LLVMAOTFrameModel literalByteOffset: ins sendLiteralIndex).
	sel := self builder load: LLVMType i64 from: selPtr align: 8 tbaa: self module tbaaSpurMethodLiteralId.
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

	^ self
		  lowerBinaryArithOrCmp: ins
		  opcode: op
		  inDepth: inDepth
		  fastNextBlock: nextBlk
		  nextBlock: nextBlk
		  rcvrType: rType
		  argType: aType
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerBinaryArithOrCmp: ins opcode: op inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk rcvrType: rType argType: aType [

	| av rv bailBlk |
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.

	(rType = 'SmallInteger' and: [ aType = 'SmallInteger' ]) ifTrue: [
		^ self
			  emitSmiBinaryOp: op
			  ins: ins
			  lhs: rv
			  rhs: av
			  inDepth: inDepth
			  nextBlock: fastNextBlk
			  bailBlock: bailBlk ].

	((op between: 96 and: 104) and: [ self isKnownFloatPairRcvr: rType arg: aType ]) ifTrue: [
		^ self
			  emitFloatBinaryOp: op
			  ins: ins
			  lhs: rv
			  rhs: av
			  lhsType: rType
			  rhsType: aType
			  inDepth: inDepth
			  fastNextBlock: fastNextBlk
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
			  nextBlock: fastNextBlk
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
			  fastNextBlock: fastNextBlk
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
		fastNextBlock: fastNextBlk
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
LLVMAOTArithmeticAndSendEmitter >> emitDynamicFloatOrMixed: ins opcode: op lhs: rv rhs: av rcvrType: rType argType: aType inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk bailBlock: bailBlk [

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
		ins: ins
		lhs: rv
		rhs: av
		lhsType: 'SmallFloat64'
		rhsType: 'SmallFloat64'
		inDepth: inDepth
		fastNextBlock: fastNextBlk
		nextBlock: nextBlk
		bailBlock: bailBlk.

	b positionAtEnd: mixedBlk.
	self emitArithMixedFallback: ins inDepth: inDepth nextBlock: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitDynamicSmiFloatOrMixed: ins opcode: op lhs: rv rhs: av rcvrType: rType argType: aType inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk bailBlock: bailBlk [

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
				nextBlock: fastNextBlk
				bailBlock: bailBlk ]
		ifFalse: [
			self
				emitSmiBinaryOp: op
				ins: ins
				lhs: rv
				rhs: av
				inDepth: inDepth
				nextBlock: fastNextBlk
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
		fastNextBlock: fastNextBlk
		nextBlock: nextBlk
		bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerDivide: ins inDepth: inDepth nextBlock: nextBlk rcvrType: rType argType: aType [

	^ self
		  lowerDivide: ins
		  inDepth: inDepth
		  fastNextBlock: nextBlk
		  nextBlock: nextBlk
		  rcvrType: rType
		  argType: aType
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> lowerDivide: ins inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk rcvrType: rType argType: aType [

	| av rv bailBlk |
	av := self loadStackAt: inDepth.
	rv := self loadStackAt: inDepth - 1.
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.

	(rType = 'SmallInteger' and: [ aType = 'SmallInteger' ]) ifTrue: [
		^ self
			  emitSmiDivide: rv
			  by: av
			  inDepth: inDepth
			  nextBlock: fastNextBlk
			  bailBlock: bailBlk ].

	(self isKnownFloatPairRcvr: rType arg: aType) ifTrue: [
		^ self
			  emitFloatBinaryOp: 105
			  ins: ins
			  lhs: rv
			  rhs: av
			  lhsType: rType
			  rhsType: aType
			  inDepth: inDepth
			  fastNextBlock: fastNextBlk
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
			  fastNextBlock: fastNextBlk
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
		fastNextBlock: fastNextBlk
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
	b condBrLikely: okPos trueBlock: okBlk falseBlock: bailBlk.

	b positionAtEnd: okBlk.
	n := b ashr: rv by: (LLVMValue i64: 3).
	d := b ashr: av by: (LLVMValue i64: 3).
	qOrM := isMod
		        ifTrue: [ b srem: n and: d ]
		        ifFalse: [ b sdiv: n and: d ].
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: qOrM on: b.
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
		condBrLikely: (b icmp: #sge lhs: nraw rhs: (LLVMValue i64: -61))
		trueBlock: negOkBlk
		falseBlock: bailBlk.

	b positionAtEnd: negOkBlk.
	rs := b ashr: rraw by: (b sub: (LLVMValue i64: 0) and: nraw).
	rRes := LLVMAOTRuntimeABI emitTaggedSmiFromSignedRawI64: rs on: b.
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
		condBrLikely: (b icmp: #ule lhs: nraw rhs: (LLVMValue i64: 60))
		trueBlock: posOkBlk
		falseBlock: bailBlk.

	b positionAtEnd: posOkBlk.
	ls := b shl: rraw by: nraw.
	same := b icmp: #eq lhs: (b ashr: ls by: nraw) rhs: rraw.
	top := b lshr: ls by: (LLVMValue i64: 60).
	in61 := b
		        icmp: #ule
		        lhs: (b and: (b add: top and: (LLVMValue i64: 1)) and: (LLVMValue i64: 15))
		        rhs: (LLVMValue i64: 1).
	b condBrLikely: (b and: same and: in61) trueBlock: posOk2Blk falseBlock: bailBlk.

	b positionAtEnd: posOk2Blk.
	lRes := LLVMAOTRuntimeABI emitTaggedSmiFromSignedRawI64: ls on: b.
	self store: lRes toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitSmiBinaryOp: op lhs: rv rhs: av inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	^ self
		  emitSmiBinaryOp: op
		  ins: nil
		  lhs: rv
		  rhs: av
		  inDepth: inDepth
		  nextBlock: nextBlk
		  bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitSmiBinaryOp: op ins: insOrNil lhs: rv rhs: av inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	| b |
	b := self builder.
	(op = 96 or: [ op = 97 ]) ifTrue: [
		| aUntagged ovPair val ovBit okBlk |
		aUntagged := b sub: av and: (LLVMValue i64: 1).
		ovPair := op = 96
			          ifTrue: [ b saddWithOverflow64: rv and: aUntagged ]
			          ifFalse: [ b ssubWithOverflow64: rv and: aUntagged ].
		val := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'smi_ok'.
		b condBrUnlikely: ovBit trueBlock: bailBlk falseBlock: okBlk.
		b positionAtEnd: okBlk.
		self store: val toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	op = 104 ifTrue: [
		| rUnboxed aShifted ovPair prod ovBit okBlk res |
		rUnboxed := b ashr: rv by: (LLVMValue i64: 3).
		aShifted := b sub: av and: (LLVMValue i64: 1).
		ovPair := b smulWithOverflow64: rUnboxed and: aShifted.
		prod := b extractValue: ovPair index: 0.
		ovBit := b extractValue: ovPair index: 1.
		okBlk := self function appendBlock: 'mul_ok'.
		b condBrUnlikely: ovBit trueBlock: bailBlk falseBlock: okBlk.
		b positionAtEnd: okBlk.
		res := b orDisjoint: prod and: (LLVMValue i64: 1).
		self store: res toStackAt: inDepth - 1.
		^ b br: nextBlk ].

	(op between: 98 and: 103) ifTrue: [
		| pred cmp res |
		pred := #( slt sgt sle sge eq ne ) at: op - 97.
		cmp := b icmp: pred lhs: rv rhs: av.
		(self tryEmitBranchlessFusedJumpForIns: insOrNil cond: cmp) ifTrue: [ ^ self ].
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
	b condBrLikely: ok0 trueBlock: divBlk falseBlock: bailBlk.

	b positionAtEnd: divBlk.
	n := b ashr: rv by: (LLVMValue i64: 3).
	d := b ashr: av by: (LLVMValue i64: 3).
	rem := b srem: n and: d.
	exact := b icmp: #eq lhs: rem rhs: (LLVMValue i64: 0).
	okBlk := self function appendBlock: 'sdiv_ok'.
	b condBrLikely: exact trueBlock: okBlk falseBlock: bailBlk.

	b positionAtEnd: okBlk.
	q := b sdiv: n and: d.
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: q on: b.
	self store: res toStackAt: inDepth - 1.
	b br: nextBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitFloatBinaryOp: op lhs: rv rhs: av lhsType: lType rhsType: rType inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	^ self
		  emitFloatBinaryOp: op
		  ins: nil
		  lhs: rv
		  rhs: av
		  lhsType: lType
		  rhsType: rType
		  inDepth: inDepth
		  nextBlock: nextBlk
		  bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitFloatBinaryOp: op ins: insOrNil lhs: rv rhs: av lhsType: lType rhsType: rType inDepth: inDepth nextBlock: nextBlk bailBlock: bailBlk [

	^ self
		  emitFloatBinaryOp: op
		  ins: insOrNil
		  lhs: rv
		  rhs: av
		  lhsType: lType
		  rhsType: rType
		  inDepth: inDepth
		  fastNextBlock: nextBlk
		  nextBlock: nextBlk
		  bailBlock: bailBlk
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitFloatBinaryOp: op ins: insOrNil lhs: rv rhs: av lhsType: lType rhsType: rType inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk bailBlock: bailBlk [

	| b dx dy fmFlags fres boxBlk enc |
	b := self builder.
	dx := self emitUnboxOperandToDouble: rv typeName: lType bailBlock: bailBlk.
	dy := self emitUnboxOperandToDouble: av typeName: rType bailBlock: bailBlk.

	op = 105 ifTrue: [
		| nz nzBlk |
		nz := b fcmp: #une lhs: dy rhs: (LLVMValue f64: 0.0).
		nzBlk := self function appendBlock: 'fdiv_nz'.
		b condBrLikely: nz trueBlock: nzBlk falseBlock: bailBlk.
		b positionAtEnd: nzBlk ].

	(op between: 98 and: 103) ifTrue: [
		| fpred fcmp res |
		fpred := #( olt ogt ole oge oeq une ) at: op - 97.
		fcmp := b fcmp: fpred lhs: dx rhs: dy.
		(self tryEmitBranchlessFusedJumpForIns: insOrNil cond: fcmp) ifTrue: [ ^ self ].
		res := b select: fcmp then: self vmTrue else: self vmFalse.
		self store: res toStackAt: inDepth - 1.
		^ b br: fastNextBlk ].

	fmFlags := self fastMathFlagsOrNil.
	fres := op = 96
		        ifTrue: [ b fadd: dx and: dy fastMath: fmFlags ]
		        ifFalse: [
			        op = 97
				        ifTrue: [ b fsub: dx and: dy fastMath: fmFlags ]
				        ifFalse: [
					        op = 104
						        ifTrue: [ b fmul: dx and: dy fastMath: fmFlags ]
						        ifFalse: [ b fdiv: dx and: dy fastMath: fmFlags ] ] ].
	boxBlk := insOrNil
		          ifNil: [ bailBlk ]
		          ifNotNil: [ self function appendBlock: 'sf_box' ].
	enc := LLVMAOTRuntimeABI
		       emitEncodeSmallFloat64On: b
		       function: self function
		       value: fres
		       zeroOkBranchHint: true
		       failBlock: boxBlk.
	self store: enc toStackAt: inDepth - 1.
	b br: fastNextBlk.

	insOrNil ifNotNil: [ :ins |
		b positionAtEnd: boxBlk.
		self
			emitFloatBoxFallback: ins
			value: fres
			inDepth: inDepth
			nextBlock: nextBlk ]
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
	b condBrLikely: kok trueBlock: okBlk falseBlock: bailBlk.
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
	b condBrLikely: cond trueBlock: thenBlk falseBlock: elseBlk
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

	| b maskTarget cond site weightsId |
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
	site := self lowering ifNotNil: [ :l | l currentPicSite ].
	weightsId := self module ensureLikelyBranchWeightsId.
	site ifNotNil: [
		site isPolymorphic
			ifTrue: [ weightsId := self module addBranchWeightsLikely: 64 unlikely: 64 ]
			ifFalse: [
				site isMonomorphic ifTrue: [
					| nonSmi |
					nonSmi := site rcvrClassIdx ~= 1 or: [
						          site isArg0Monomorphic and: [ site arg0ClassIdx ~= 1 ] ].
					weightsId := nonSmi
						             ifTrue: [ self module addBranchWeightsLikely: 1 unlikely: 4096 ]
						             ifFalse: [ self module addBranchWeightsLikely: 4096 unlikely: 1 ] ] ] ].
	b condBr: cond then: thenBlk else: elseBlk branchWeights: weightsId
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitArithMixedFallback: ins inDepth: inDepth nextBlock: nextBlk [

	| b helperFn cc hadLiveVirtuals spCur curMethod curIp res bailRetBlk stayBlk surviving |
	helperFn := self ensureArithMixedFunction.
	b := self builder.
	cc := self lowering ifNotNil: [ :l | l clusterCompiler ].
	hadLiveVirtuals := cc notNil and: [ cc hasLiveVirtualPointsAtPc: ins pc ].
	hadLiveVirtuals ifTrue: [
		cc emitMaterializeVirtualPointsAtPc: ins pc depth: inDepth ].
	self emitSpillTemps.
	spCur := self emitSpillStackDepth: inDepth.
	curMethod := self loadMethod.
	curIp := self emitCurIpAtPcOffset: ins pc + ins byteLength - 1.

	res := b
		       call: helperFn name
		       returnType: LLVMType i64
		       args: {
				       self vmArg.
				       curIp.
				       spCur.
				       self fpArg.
				       curMethod.
				       self depthVal }
		       name: 'amres'.

	bailRetBlk := self function appendBlock: 'am_bail'.
	stayBlk := self function appendBlock: 'am_stay'.
	b
		condBrUnlikely: (b
				 icmp: #eq
				 lhs: res
				 rhs: (LLVMValue i64: self targetLayout aotBailoutSentinel))
		trueBlock: bailRetBlk
		falseBlock: stayBlk.

	b positionAtEnd: bailRetBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: stayBlk.
	surviving := inDepth - 2.
	self emitReloadDepth: surviving.
	self store: (b launderInvariantGroupOop: res) toStackAt: surviving + 1.
	(cc notNil and: [ cc hasLiveVirtualPointsAtPc: ins nextPc ])
		ifTrue: [ b br: (self lowering rawBailBlockForPc: ins nextPc depth: surviving + 1) ]
		ifFalse: [ b br: nextBlk ]
]

{ #category : 'private - arithmetic' }
LLVMAOTArithmeticAndSendEmitter >> emitFloatBoxFallback: ins value: dblVal inDepth: inDepth nextBlock: nextBlk [

	| b helperFn cc hadLiveVirtuals surviving spSurv curMethod curIp res bailRetBlk stayBlk |
	helperFn := self ensureFloatBoxFunction.
	b := self builder.
	surviving := inDepth - 2.
	cc := self lowering ifNotNil: [ :l | l clusterCompiler ].
	hadLiveVirtuals := cc notNil and: [ cc hasLiveVirtualPointsAtPc: ins pc ].
	hadLiveVirtuals ifTrue: [
		cc
			emitMaterializeVirtualPointsAtPc: ins pc
			depth: inDepth
			includeInputStackUpTo: surviving ].
	self emitSpillTemps.
	spSurv := self emitSpillStackDepth: surviving.
	curMethod := self loadMethod.
	curIp := self emitCurIpAtPcOffset: ins pc + ins byteLength - 1.

	res := b
		       call: helperFn name
		       returnType: LLVMType i64
		       args: {
				       self vmArg.
				       curIp.
				       spSurv.
				       self fpArg.
				       curMethod.
				       dblVal }
		       name: 'fbres'.

	bailRetBlk := self function appendBlock: 'fb_bail'.
	stayBlk := self function appendBlock: 'fb_stay'.
	b
		condBrUnlikely: (b
				 icmp: #eq
				 lhs: res
				 rhs: (LLVMValue i64: self targetLayout aotBailoutSentinel))
		trueBlock: bailRetBlk
		falseBlock: stayBlk.

	b positionAtEnd: bailRetBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: stayBlk.
	self emitReloadDepth: surviving.
	self store: (b launderInvariantGroupOop: res) toStackAt: surviving + 1.
	(cc notNil and: [ cc hasLiveVirtualPointsAtPc: ins nextPc ])
		ifTrue: [ b br: (self lowering rawBailBlockForPc: ins nextPc depth: surviving + 1) ]
		ifFalse: [ b br: nextBlk ]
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
		       lhs: (b stripInvariantGroupOop: rcvrVal)
		       rhs: (b stripInvariantGroupOop: argVal).
	(self tryEmitBranchlessFusedJumpForIns: ins cond: cmp) ifTrue: [ ^ self ].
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
	b assumeSpurObjectPtr: ptr.
	hdr32 := b load: LLVMType i32 from: ptr align: 8 tbaa: self module tbaaSpurHeaderId.
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask).
	notFwd := b icmp: #ne lhs: ci rhs: (LLVMValue i32: 0).
	b condBrLikely: notFwd trueBlock: doneBlk falseBlock: bailBlk.

	b positionAtEnd: doneBlk
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> tryLowerSpeculativeHeapSpecialSend: ins nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackEmitBlock: fallbackEmitBlock [
	"When a binary special selector (`+`, `-`, `*`, `<`, `=`, etc.) was observed monomorphically on a non-immediate heap receiver (`rcvrClassIdx > 7`, e.g. a generic or overloaded operator on a custom class), attempt speculative multi-arg/monomorphic inlining before falling back to the standard dynamic arithmetic/mixed path."

	| picSite inliner surviving rcvr ctag fallbackBlk |
	self lowering ifNil: [ ^ false ].
	inliner := self lowering speculativeInliner.
	inliner ifNil: [ ^ false ].
	picSite := self lowering picSiteAtPc: ins pc.
	(picSite notNil and: [
		 picSite isMonomorphic and: [
			 picSite rcvrClassIdx isInteger and: [ picSite rcvrClassIdx > 7 ] ] ])
		ifFalse: [ ^ false ].
	(inliner canLowerSpeculativeSendForIns: ins nargs: nargs) ifFalse: [ ^ false ].

	surviving := inDepth - nargs - 1.
	rcvr := self loadStackAt: surviving + 1.
	fallbackBlk := self function appendBlock: 'spec_op_fb'.
	ctag := self emitSendReceiverClassTag: rcvr bailBlock: fallbackBlk.
	inliner
		tryLowerSpeculativeSend: ins
		rcvr: rcvr
		ctag: ctag
		nargs: nargs
		inDepth: inDepth
		fastNextBlock: fastNextBlk
		fallbackBlock: fallbackBlk.
	self builder positionAtEnd: fallbackBlk.
	fallbackEmitBlock value.
	^ true
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitSendSpecialSelector: ins inDepth: inDepth nextBlock: nextBlk [

	^ self
		  emitSendSpecialSelector: ins
		  inDepth: inDepth
		  fastNextBlock: nextBlk
		  nextBlock: nextBlk
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> postNonSafepointResultNextBlockFor: ins outDepth: outDepth fastNextBlock: fastNextBlk nextBlock: nextBlk [

	| sp |
	sp := self lowering ifNotNil: [ :l | l specializationPass ].
	^ (sp isNil or: [
		   sp activeSpecIndex = 0 or: [
			   (sp stackTypeAtPc: ins nextPc slot: outDepth) isNil ] ])
		  ifTrue: [ fastNextBlk ]
		  ifFalse: [ nextBlk ]
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitSendSpecialSelector: ins inDepth: inDepth fastNextBlock: fastNextBlk nextBlock: nextBlk [

	| b spIdx nargs surviving splsOop splsPtr selPtr sel cc rcvr bailBlk ctag inliner fallbackBlk |
	b := self builder.
	spIdx := ins opcode - 96.
	nargs := LLVMSistaDecoder specialSelectorArgCounts at: spIdx + 1.
	surviving := inDepth - nargs - 1.

	splsOop := b
		           load: LLVMType i64
		           from: (b gepI8: self vmArg offset: self targetLayout offSpecialSelectorsOop)
		           align: 8
		           tbaa: self module tbaaVmHotStateId.
	splsPtr := b intToPtr: splsOop type: LLVMType ptr.
	selPtr := b gepI8: splsPtr offset: 8 + (spIdx * 16).
	sel := b load: LLVMType i64 from: selPtr align: 8 tbaa: self module tbaaSpurPayloadId.

	cc := self lowering ifNotNil: [ :l | l clusterCompiler ].
	rcvr := (cc notNil and: [ cc isActive ])
		        ifTrue: [ cc callerOperandAtStackIndex: surviving + 1 atPc: ins pc ]
		        ifFalse: [ self loadStackAt: surviving + 1 ].
	bailBlk := self bailBlockForPc: ins pc depth: inDepth.
	ctag := self emitSendReceiverClassTag: rcvr bailBlock: bailBlk.

	(cc notNil and: [ cc isActive and: [ (self lowering picSiteAtPc: ins pc) notNil ] ]) ifTrue: [
		fallbackBlk := self function appendBlock: 'cluster_fb'.
		(cc
			 tryLowerClusterSend: ins
			 rcvr: rcvr
			 ctag: ctag
			 sel: sel
			 nargs: nargs
			 inDepth: inDepth
			 fastNextBlock: fastNextBlk
			 safepointNextBlock: nextBlk
			 fallbackBlock: fallbackBlk)
			ifTrue: [
				b positionAtEnd: fallbackBlk.
				^ self
					  emitSendWithSelector: sel
					  classTag: ctag
					  nargs: nargs
					  ins: ins
					  inDepth: inDepth
					  nextBlock: nextBlk ]
			ifFalse: [ self function blocks remove: fallbackBlk ] ].

	inliner := self lowering ifNotNil: [ :l | l speculativeInliner ].
	(inliner notNil and: [ (self lowering picSiteAtPc: ins pc) notNil ]) ifTrue: [
		fallbackBlk := self function appendBlock: 'spec_fb'.
		(inliner
			 tryLowerSpeculativeSend: ins
			 rcvr: rcvr
			 ctag: ctag
			 nargs: nargs
			 inDepth: inDepth
			 fastNextBlock: fastNextBlk
			 fallbackBlock: fallbackBlk)
			ifTrue: [
				b positionAtEnd: fallbackBlk.
				^ self
					  emitSendWithSelector: sel
					  classTag: ctag
					  nargs: nargs
					  ins: ins
					  inDepth: inDepth
					  nextBlock: nextBlk ]
			ifFalse: [ self function blocks remove: fallbackBlk ] ].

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

	| b tag64 isImm immBlk ptrBlk doneBlk site weightsId ctagImm rcvrPtr hdr32 ctagPtr notFwd |
	b := self builder.
	tag64 := b and: rcvrOop and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isImm := b icmp: #ne lhs: tag64 rhs: (LLVMValue i64: 0).

	immBlk := self function appendBlock: 'snd_imm'.
	ptrBlk := self function appendBlock: 'snd_ptr'.
	doneBlk := self function appendBlock: 'snd_tag'.
	site := self lowering ifNotNil: [ :l | l currentPicSite ].
	weightsId := nil.
	site ifNotNil: [
		site isPolymorphic
			ifTrue: [ weightsId := self module addBranchWeightsLikely: 64 unlikely: 64 ]
			ifFalse: [
				site isMonomorphic ifTrue: [
					weightsId := site rcvrClassIdx <= 7
						             ifTrue: [ self module addBranchWeightsLikely: 4096 unlikely: 1 ]
						             ifFalse: [ self module addBranchWeightsLikely: 1 unlikely: 4096 ] ] ] ].
	weightsId
		ifNil: [ b condBr: isImm then: immBlk else: ptrBlk ]
		ifNotNil: [ :wid | b condBr: isImm then: immBlk else: ptrBlk branchWeights: wid ].

	b positionAtEnd: immBlk.
	ctagImm := b trunc: tag64 to: LLVMType i32.
	b br: doneBlk.

	b positionAtEnd: ptrBlk.
	rcvrPtr := b intToPtr: rcvrOop type: LLVMType ptr.
	b assumeSpurObjectPtr: rcvrPtr.
	hdr32 := b load: LLVMType i32 from: rcvrPtr align: 8 tbaa: self module tbaaSpurHeaderId.
	ctagPtr := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	notFwd := b
		          icmp: #ne
		          lhs: (b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	b condBrLikely: notFwd trueBlock: doneBlk falseBlock: bailBlk.

	b positionAtEnd: doneBlk.
	^ b
		  phi: LLVMType i32
		  incoming: {
				  ctagImm -> immBlk.
				  ctagPtr -> ptrBlk }
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitSendWithSelector: selOop classTag: ctagVal nargs: nargs ins: ins inDepth: inDepth nextBlock: nextBlk [

	| b probeFn surviving cc hadLiveVirtuals curMethod methodPtr sdSp sdIp res isBail bailRetBlk stayBlk |
	b := self builder.
	probeFn := self ensureSendProbeFunction.
	surviving := inDepth - nargs - 1.

	cc := self lowering ifNotNil: [ :l | l clusterCompiler ].
	hadLiveVirtuals := cc notNil and: [ cc hasLiveVirtualPointsAtPc: ins pc ].
	hadLiveVirtuals ifTrue: [
		cc emitMaterializeVirtualPointsAtPc: ins pc depth: inDepth ].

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
	b condBrUnlikely: isBail trueBlock: bailRetBlk falseBlock: stayBlk.

	b positionAtEnd: bailRetBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: stayBlk.
	self emitReloadDepth: surviving.
	self store: (b launderInvariantGroupOop: res) toStackAt: surviving + 1.
	(cc notNil and: [ cc hasLiveVirtualPointsAtPc: ins nextPc ])
		ifTrue: [ b br: (self lowering rawBailBlockForPc: ins nextPc depth: surviving + 1) ]
		ifFalse: [ b br: nextBlk ]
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

	| b tbaaHdr tbaaLit hd litOff lit litPtr litH litNotFwd litFmt litNs litOk okBlk |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaLit := self module tbaaSpurMethodLiteralId.
	hd := b load: LLVMType i64 from: (b gepI8: methodPtr offset: 8) align: 8 tbaa: tbaaLit.
	litOff := b
		          add: (b and: hd and: (LLVMValue i64: LLVMAOTFrameModel foxMethodHeaderMask))
		          and: (LLVMValue i64: 8).
	lit := b load: LLVMType i64 from: (b gepI8: methodPtr offset: litOff) align: 8 tbaa: tbaaLit.
	litPtr := self emitGuardPointer: lit bailBlock: bailBlk blockName: 'sup_lit'.
	litH := b load: LLVMType i32 from: litPtr align: 4 tbaa: tbaaHdr.
	litNotFwd := b
		             icmp: #ne
		             lhs: (b and: litH and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		             rhs: (LLVMValue i32: 0).
	litFmt := b
		          and: (b lshr: litH by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		          and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	litNs := b load: LLVMType i8 from: (b gepI8: litPtr offset: 7) align: 1 tbaa: tbaaHdr.
	litOk := b
		         and: (b and: litNotFwd and: (b icmp: #ule lhs: litFmt rhs: (LLVMValue i32: 5)))
		         and: (b icmp: #uge lhs: litNs rhs: (LLVMValue i8: 2)).
	okBlk := self function appendBlock: 'sup_cl'.
	b condBrLikely: litOk trueBlock: okBlk falseBlock: bailBlk.
	b positionAtEnd: okBlk.
	^ litPtr
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadDefiningClassFromAssoc: litPtr bailBlock: bailBlk [

	| b tbaaHdr cl clpBlk clPtr clH clNs clOk supBlk |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	cl := b load: LLVMType i64 from: (b gepI8: litPtr offset: 16) align: 8 tbaa: self module tbaaSpurPayloadId.
	clpBlk := self function appendBlock: 'sup_clp'.
	b condBrLikely: (b icmp: #ne lhs: cl rhs: self vmNil) trueBlock: clpBlk falseBlock: bailBlk.

	b positionAtEnd: clpBlk.
	clPtr := self emitGuardPointer: cl bailBlock: bailBlk blockName: 'sup_cl_p'.
	clH := b load: LLVMType i32 from: clPtr align: 4 tbaa: tbaaHdr.
	clNs := b load: LLVMType i8 from: (b gepI8: clPtr offset: 7) align: 1 tbaa: tbaaHdr.
	clOk := b
		        and: (b
				         icmp: #ne
				         lhs: (b and: clH and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
				         rhs: (LLVMValue i32: 0))
		        and: (b icmp: #uge lhs: clNs rhs: (LLVMValue i8: 1)).
	supBlk := self function appendBlock: 'sup_cls'.
	b condBrLikely: clOk trueBlock: supBlk falseBlock: bailBlk.
	b positionAtEnd: supBlk.
	^ clPtr
]

{ #category : 'private - sends' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadSuperclassTagFromClass: clPtr bailBlock: bailBlk [

	| b tbaaHdr sup supPtrBlk supPtr supH supTag supOk tagBlk |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	sup := b load: LLVMType i64 from: (b gepI8: clPtr offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
	supPtrBlk := self function appendBlock: 'sup_p'.
	b condBrLikely: (b icmp: #ne lhs: sup rhs: self vmNil) trueBlock: supPtrBlk falseBlock: bailBlk.

	b positionAtEnd: supPtrBlk.
	supPtr := self emitGuardPointer: sup bailBlock: bailBlk blockName: 'sup_ptr'.
	supH := b load: LLVMType i32 from: supPtr align: 4 tbaa: tbaaHdr.
	supTag := b
		          and: (b load: LLVMType i32 from: (b gepI8: supPtr offset: 4) align: 4 tbaa: tbaaHdr)
		          and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	supOk := b
		         and: (b
				          icmp: #ne
				          lhs: (b and: supH and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
				          rhs: (LLVMValue i32: 0))
		         and: (b icmp: #ne lhs: supTag rhs: (LLVMValue i32: 0)).
	tagBlk := self function appendBlock: 'sup_ok'.
	b condBrLikely: supOk trueBlock: tagBlk falseBlock: bailBlk.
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
	b condBrLikely: isPtr trueBlock: nextBlk falseBlock: bailBlk.
	b positionAtEnd: nextBlk.
	^ b intToPtr: oopVal type: LLVMType ptr
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> coldHelperAttributes [

	^ self isWasmTarget
		  ifTrue: [ 'cold noinline' ]
		  ifFalse: [ 'cold noinline nounwind' ]
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> declareColdRuntimeHelperNamed: aNameString returnType: aReturnType paramTypes: aParamTypesArray [

	(LLVMAOTRuntimeABI aotColdHelperNames includes: aNameString) ifTrue: [
		^ LLVMAOTRuntimeABI
			  declareAotOnlyColdHelperNamed: aNameString
			  returnType: aReturnType
			  paramTypes: aParamTypesArray
			  on: self module ].
	^ LLVMAOTRuntimeABI
		  declareColdHelperNamed: aNameString
		  returnType: aReturnType
		  paramTypes: aParamTypesArray
		  on: self module
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitOopToPtrLinesInto: blk fromOop: oopVarStr intoPtr: ptrVarStr prefix: pfx [

	self targetLayout address32 ifTrue: [
		blk addInstruction: '%' , pfx , '_a32 = trunc i64 ' , oopVarStr , ' to i32'.
		blk addInstruction: '%' , pfx , '_z64 = zext i32 %' , pfx , '_a32 to i64'.
		blk addInstruction: ptrVarStr , ' = inttoptr i64 %' , pfx , '_z64 to ptr'.
		^ self ].
	blk addInstruction: ptrVarStr , ' = inttoptr i64 ' , oopVarStr , ' to ptr'
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> likelyBranchWeightsId [

	^ self module ensureLikelyBranchWeightsId
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> ensureArithMixedFunction [
	"Create the shared module-internal `@llvmir_aot_arith_mixed` helper once per LLVMModule."

	| existing fn layout likelyProf tbaaVm tbaaSf tbaaHdr tbaaPay entryBlk chkLhsBlk lhsPtrBlk lhsPtrNumBlk lhsImmBlk chkRhsBlk rhsPtrBlk rhsImmBlk doSendBlk goSendBlk doRtBlk chkStayBlk stayBlk bailPushBlk bailBlk |
	existing := self module functions
		            detect: [ :f | f name = 'llvmir_aot_arith_mixed' ]
		            ifNone: [ nil ].
	existing ifNotNil: [ ^ existing ].

	self ensureSendProbeFunction.
	self
		declareColdRuntimeHelperNamed: 'llvmir_rt_arith_mixed'
		returnType: LLVMType i32
		paramTypes: {
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType i64 }.

	layout := self targetLayout.
	likelyProf := ', !prof !' , self likelyBranchWeightsId asString.
	tbaaVm := ', !tbaa !' , self module tbaaVmHotStateId asString.
	tbaaSf := ', !tbaa !' , self module tbaaStackFrameId asString.
	tbaaHdr := ', !tbaa !' , self module tbaaSpurHeaderId asString.
	tbaaPay := ', !tbaa !' , self module tbaaSpurPayloadId asString.
	fn := self module
		      defineFunction: 'llvmir_aot_arith_mixed'
		      returnType: LLVMType i64
		      paramTypes: {
				      LLVMType ptr.
				      LLVMType ptr.
				      LLVMType ptr.
				      LLVMType ptr.
				      LLVMType i64.
				      LLVMType i32 }
		      paramNames: #( 'vm' 'ip' 'sp' 'fp' 'method' 'depth' )
		      attributes: self coldHelperAttributes.
	fn linkage: 'internal'.

	entryBlk := fn appendBlock: 'entry'.
	chkLhsBlk := fn appendBlock: 'chk_lhs'.
	lhsPtrBlk := fn appendBlock: 'lhs_ptr'.
	lhsPtrNumBlk := fn appendBlock: 'lhs_ptr_num'.
	lhsImmBlk := fn appendBlock: 'lhs_imm'.
	chkRhsBlk := fn appendBlock: 'chk_rhs'.
	rhsPtrBlk := fn appendBlock: 'rhs_ptr'.
	rhsImmBlk := fn appendBlock: 'rhs_imm'.
	doSendBlk := fn appendBlock: 'do_send'.
	goSendBlk := fn appendBlock: 'go_send'.
	doRtBlk := fn appendBlock: 'do_rt'.
	chkStayBlk := fn appendBlock: 'chk_stay'.
	stayBlk := fn appendBlock: 'stay'.
	bailPushBlk := fn appendBlock: 'bail_push'.
	bailBlk := fn appendBlock: 'bail'.

	entryBlk addInstruction: '%dok = icmp ult i32 %depth, ' , layout aotMaxDepth asString.
	entryBlk addTerminator: 'br i1 %dok, label %chk_lhs, label %do_rt' , likelyProf.

	chkLhsBlk addInstruction: '%lhs_p = getelementptr inbounds i64, ptr %sp, i64 1'.
	chkLhsBlk addInstruction: '%lhs = load i64, ptr %lhs_p, align 8' , tbaaSf.
	chkLhsBlk addInstruction: '%lt = and i64 %lhs, 7'.
	chkLhsBlk addInstruction: '%l_isp = icmp eq i64 %lt, 0'.
	chkLhsBlk addTerminator: 'br i1 %l_isp, label %lhs_ptr, label %lhs_imm'.

	self emitOopToPtrLinesInto: lhsPtrBlk fromOop: '%lhs' intoPtr: '%lp' prefix: 'lp'.
	lhsPtrBlk addInstruction: '%lh = load i32, ptr %lp, align 4' , tbaaHdr.
	lhsPtrBlk addInstruction: '%lci = and i32 %lh, 4194303'.
	lhsPtrBlk addInstruction: '%lnf0 = icmp ne i32 %lci, 0'.
	lhsPtrBlk addInstruction: '%lnf8 = icmp ne i32 %lci, 8'.
	lhsPtrBlk addInstruction: '%lnbf = icmp ne i32 %lci, 34'.
	lhsPtrBlk addInstruction: '%lnf = and i1 %lnf0, %lnf8'.
	lhsPtrBlk addInstruction: '%l_send = and i1 %lnf, %lnbf'.
	lhsPtrBlk addTerminator: 'br i1 %l_send, label %do_send, label %lhs_ptr_num' , likelyProf.

	lhsPtrNumBlk addInstruction: '%l_isbf = icmp eq i32 %lci, 34'.
	lhsPtrNumBlk addTerminator: 'br i1 %l_isbf, label %chk_rhs, label %do_rt' , likelyProf.

	lhsImmBlk addInstruction: '%l_ctag_imm = trunc i64 %lt to i32'.
	lhsImmBlk addInstruction: '%l_num0 = icmp eq i64 %lt, 1'.
	lhsImmBlk addInstruction: '%l_num1 = icmp eq i64 %lt, 4'.
	lhsImmBlk addInstruction: '%l_num = or i1 %l_num0, %l_num1'.
	lhsImmBlk addTerminator: 'br i1 %l_num, label %chk_rhs, label %do_send' , likelyProf.

	chkRhsBlk addInstruction: '%l_ctag_num = phi i32 [ %lci, %lhs_ptr_num ], [ %l_ctag_imm, %lhs_imm ]'.
	chkRhsBlk addInstruction: '%rhs = load i64, ptr %sp, align 8' , tbaaSf.
	chkRhsBlk addInstruction: '%rt = and i64 %rhs, 7'.
	chkRhsBlk addInstruction: '%r_isp = icmp eq i64 %rt, 0'.
	chkRhsBlk addTerminator: 'br i1 %r_isp, label %rhs_ptr, label %rhs_imm'.

	self emitOopToPtrLinesInto: rhsPtrBlk fromOop: '%rhs' intoPtr: '%rp' prefix: 'rp'.
	rhsPtrBlk addInstruction: '%rh = load i32, ptr %rp, align 4' , tbaaHdr.
	rhsPtrBlk addInstruction: '%rci = and i32 %rh, 4194303'.
	rhsPtrBlk addInstruction: '%rnf0 = icmp ne i32 %rci, 0'.
	rhsPtrBlk addInstruction: '%rnf8 = icmp ne i32 %rci, 8'.
	rhsPtrBlk addInstruction: '%rnbf = icmp ne i32 %rci, 34'.
	rhsPtrBlk addInstruction: '%rnf = and i1 %rnf0, %rnf8'.
	rhsPtrBlk addInstruction: '%r_send = and i1 %rnf, %rnbf'.
	rhsPtrBlk addTerminator: 'br i1 %r_send, label %do_send, label %do_rt' , likelyProf.

	rhsImmBlk addInstruction: '%r_num0 = icmp eq i64 %rt, 1'.
	rhsImmBlk addInstruction: '%r_num1 = icmp eq i64 %rt, 4'.
	rhsImmBlk addInstruction: '%r_num = or i1 %r_num0, %r_num1'.
	rhsImmBlk addTerminator: 'br i1 %r_num, label %do_rt, label %do_send' , likelyProf.

	doSendBlk addInstruction:
		'%s_ctag = phi i32 [ %lci, %lhs_ptr ], [ %l_ctag_imm, %lhs_imm ], [ %l_ctag_num, %rhs_ptr ], [ %l_ctag_num, %rhs_imm ]'.
	doSendBlk addInstruction: '%op8 = load i8, ptr %ip, align 1' , tbaaPay.
	doSendBlk addInstruction: '%op32 = zext i8 %op8 to i32'.
	doSendBlk addInstruction: '%sp_idx = sub nsw i32 %op32, 96'.
	doSendBlk addInstruction: '%sp_ok = icmp ult i32 %sp_idx, 16'.
	doSendBlk addTerminator: 'br i1 %sp_ok, label %go_send, label %do_rt' , likelyProf.

	goSendBlk addInstruction:
		'%spl_p = getelementptr inbounds i8, ptr %vm, i64 ' , layout offSpecialSelectorsOop asString.
	goSendBlk addInstruction: '%spl = load i64, ptr %spl_p, align 8' , tbaaVm.
	self emitOopToPtrLinesInto: goSendBlk fromOop: '%spl' intoPtr: '%spl_ptr' prefix: 'spl'.
	goSendBlk addInstruction: '%sp_i64 = zext i32 %sp_idx to i64'.
	goSendBlk addInstruction: '%sp_o0 = shl nuw nsw i64 %sp_i64, 4'.
	goSendBlk addInstruction: '%sp_o = add nuw nsw i64 %sp_o0, 8'.
	goSendBlk addInstruction: '%sel_p = getelementptr inbounds i8, ptr %spl_ptr, i64 %sp_o'.
	goSendBlk addInstruction: '%sel = load i64, ptr %sel_p, align 8' , tbaaPay.
	goSendBlk addInstruction:
		'%sres = call i64 @orc_send_probe(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, i64 %sel, i32 %s_ctag, i32 1, i32 %depth)'.
	goSendBlk addTerminator: 'ret i64 %sres'.

	doRtBlk addInstruction:
		'%p_ep = getelementptr inbounds i8, ptr %vm, i64 ' , layout offAotEpochPtr asString.
	doRtBlk addInstruction: '%ep = load ptr, ptr %p_ep, align 8' , tbaaVm.
	doRtBlk addInstruction: '%ep0 = load i64, ptr %ep, align 8' , tbaaVm.
	doRtBlk addInstruction:
		'%rc = call i32 @llvmir_rt_arith_mixed(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'.
	doRtBlk addInstruction: '%is1 = icmp eq i32 %rc, 1'.
	doRtBlk addTerminator: 'br i1 %is1, label %chk_stay, label %bail' , likelyProf.

	chkStayBlk addInstruction:
		'%p_ofp = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutFp asString.
	chkStayBlk addInstruction: '%ofp = load ptr, ptr %p_ofp, align 8' , tbaaVm.
	chkStayBlk addInstruction: '%same_fp = icmp eq ptr %ofp, %fp'.
	chkStayBlk addInstruction: '%ep1 = load i64, ptr %ep, align 8' , tbaaVm.
	chkStayBlk addInstruction: '%same_ep = icmp eq i64 %ep0, %ep1'.
	chkStayBlk addInstruction: '%ok = and i1 %same_fp, %same_ep'.
	chkStayBlk addTerminator: 'br i1 %ok, label %stay, label %bail_push' , likelyProf.

	stayBlk addInstruction:
		'%p_tos = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutTos asString.
	stayBlk addInstruction: '%res = load i64, ptr %p_tos, align 8' , tbaaVm.
	stayBlk addTerminator: 'ret i64 %res'.

	bailPushBlk addInstruction:
		'%p_sp = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutSp asString.
	bailPushBlk addInstruction: '%osp = load ptr, ptr %p_sp, align 8' , tbaaVm.
	bailPushBlk addInstruction:
		'%p_tos2 = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutTos asString.
	bailPushBlk addInstruction: '%otos = load i64, ptr %p_tos2, align 8' , tbaaVm.
	bailPushBlk addInstruction: '%nsp = getelementptr inbounds i8, ptr %osp, i64 -8'.
	bailPushBlk addInstruction: 'store i64 %otos, ptr %nsp, align 8' , tbaaSf.
	bailPushBlk addInstruction: 'store ptr %nsp, ptr %p_sp, align 8' , tbaaVm.
	bailPushBlk addTerminator: 'ret i64 ' , layout aotBailoutSentinel asString.

	bailBlk addTerminator: 'ret i64 ' , layout aotBailoutSentinel asString.
	^ fn
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> ensureFloatBoxFunction [
	"Create the shared module-internal `@llvmir_aot_float_box` helper once per LLVMModule."

	| existing fn layout likelyProf tbaaVm tbaaSf entryBlk stayBlk bailPushBlk |
	existing := self module functions
		            detect: [ :f | f name = 'llvmir_aot_float_box' ]
		            ifNone: [ nil ].
	existing ifNotNil: [ ^ existing ].

	self
		declareColdRuntimeHelperNamed: 'llvmir_rt_float_box'
		returnType: LLVMType void
		paramTypes: {
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType i64.
				LLVMType double }.

	layout := self targetLayout.
	likelyProf := ', !prof !' , self likelyBranchWeightsId asString.
	tbaaVm := ', !tbaa !' , self module tbaaVmHotStateId asString.
	tbaaSf := ', !tbaa !' , self module tbaaStackFrameId asString.
	fn := self module
		      defineFunction: 'llvmir_aot_float_box'
		      returnType: LLVMType i64
		      paramTypes: {
				      LLVMType ptr.
				      LLVMType ptr.
				      LLVMType ptr.
				      LLVMType ptr.
				      LLVMType i64.
				      LLVMType double }
		      paramNames: #( 'vm' 'ip' 'sp' 'fp' 'method' 'val' )
		      attributes: self coldHelperAttributes.
	fn linkage: 'internal'.

	entryBlk := fn appendBlock: 'entry'.
	stayBlk := fn appendBlock: 'stay'.
	bailPushBlk := fn appendBlock: 'bail_push'.

	entryBlk addInstruction:
		'%p_ep = getelementptr inbounds i8, ptr %vm, i64 ' , layout offAotEpochPtr asString.
	entryBlk addInstruction: '%ep = load ptr, ptr %p_ep, align 8' , tbaaVm.
	entryBlk addInstruction: '%ep0 = load i64, ptr %ep, align 8' , tbaaVm.
	entryBlk addInstruction:
		'call void @llvmir_rt_float_box(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, double %val)'.
	entryBlk addInstruction:
		'%p_ofp = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutFp asString.
	entryBlk addInstruction: '%ofp = load ptr, ptr %p_ofp, align 8' , tbaaVm.
	entryBlk addInstruction: '%same_fp = icmp eq ptr %ofp, %fp'.
	entryBlk addInstruction: '%ep1 = load i64, ptr %ep, align 8' , tbaaVm.
	entryBlk addInstruction: '%same_ep = icmp eq i64 %ep0, %ep1'.
	entryBlk addInstruction: '%ok = and i1 %same_fp, %same_ep'.
	entryBlk addTerminator: 'br i1 %ok, label %stay, label %bail_push' , likelyProf.

	stayBlk addInstruction:
		'%p_tos = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutTos asString.
	stayBlk addInstruction: '%res = load i64, ptr %p_tos, align 8' , tbaaVm.
	stayBlk addTerminator: 'ret i64 %res'.

	bailPushBlk addInstruction:
		'%p_sp = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutSp asString.
	bailPushBlk addInstruction: '%osp = load ptr, ptr %p_sp, align 8' , tbaaVm.
	bailPushBlk addInstruction:
		'%p_tos2 = getelementptr inbounds i8, ptr %vm, i64 ' , layout offOutTos asString.
	bailPushBlk addInstruction: '%otos = load i64, ptr %p_tos2, align 8' , tbaaVm.
	bailPushBlk addInstruction: '%nsp = getelementptr inbounds i8, ptr %osp, i64 -8'.
	bailPushBlk addInstruction: 'store i64 %otos, ptr %nsp, align 8' , tbaaSf.
	bailPushBlk addInstruction: 'store ptr %nsp, ptr %p_sp, align 8' , tbaaVm.
	bailPushBlk addTerminator: 'ret i64 ' , layout aotBailoutSentinel asString.
	^ fn
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> ensureSendProbeFunction [
	"Create the shared module-internal `@orc_send_probe` helper once per LLVMModule."

	| existing savedBlk probeFn entryBlk hitBlk missBlk nniSlot nnspSlot args ent probeAttrs |
	existing := self module functions
		            detect: [ :f | f name = 'orc_send_probe' ]
		            ifNone: [ nil ].
	existing ifNotNil: [ ^ existing ].

	self
		declareColdRuntimeHelperNamed: 'llvmir_rt_aot_send_miss'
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
				LLVMType i32 }.
	self
		declareColdRuntimeHelperNamed: 'llvmir_rt_aot_prim'
		returnType: LLVMType i32
		paramTypes: {
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType i64.
				LLVMType ptr.
				LLVMType i32 }.
	self
		declareColdRuntimeHelperNamed: 'llvmir_rt_exec_method'
		returnType: LLVMType void
		paramTypes: {
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType i64.
				LLVMType ptr.
				LLVMType i32 }.
	self
		declareColdRuntimeHelperNamed: 'llvmir_rt_overflow'
		returnType: LLVMType void
		paramTypes: {
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType i64 }.
	(self targetLayout hasJit and: [ self isWasmTarget not ]) ifTrue: [
		LLVMAOTRuntimeABI declareChunksGlobalOn: self module.
		self
			declareColdRuntimeHelperNamed: 'llvmir_rt_aot_tierup_jit'
			returnType: LLVMType i32
			paramTypes: {
					LLVMType ptr.
					LLVMType ptr.
					LLVMType ptr.
					LLVMType ptr.
					LLVMType i64.
					LLVMType ptr.
					LLVMType i32 } ].

	probeAttrs := self isWasmTarget
		              ifTrue: [ 'noinline' ]
		              ifFalse: [ 'noinline nounwind' ].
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
		           attributes: probeAttrs.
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
	LLVMAOTSharedClosureHelpers emitExecClosureOn: self module layout: self targetLayout.
	^ probeFn
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> isWasmTarget [

	^ self targetLayout isWasm or: [ LLVMAOTRuntimeABI isWasmModule: self module ]
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitSendProbeLookupIn: probeFn args: args hitBlock: hitBlk missBlock: missBlk [

	| b tbaaVm vm sel ctag mcPtr h tag64 probePairs |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	vm := args at: 1.
	sel := args at: 6.
	ctag := args at: 7.

	mcPtr := b
		         load: LLVMType ptr
		         from: (b gepI8: vm offset: self targetLayout offMethodCache)
		         align: 8
		         tbaa: tbaaVm.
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
		eSel := b load: LLVMType i64 from: (b gepI8: ePtr offset: 8) align: 8 tbaa: tbaaVm.
		eCls := b load: LLVMType i64 from: (b gepI8: ePtr offset: 16) align: 8 tbaa: tbaaVm.
		isHit := b
			         and: (b icmp: #eq lhs: eSel rhs: sel)
			         and: (b icmp: #eq lhs: eCls rhs: tag64).
		nextBlk := pIdx < 2
			           ifTrue: [ probeFn appendBlock: 'probe_' , (pIdx + 1) asString ]
			           ifFalse: [ missBlk ].
		b condBrLikely: isHit trueBlock: hitBlk falseBlock: nextBlk.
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
	b condBrLikely: isStay trueBlock: stayBlk falseBlock: bailBlk.

	b positionAtEnd: stayBlk.
	tos := b
		       load: LLVMType i64
		       from: (b gepI8: vm offset: self targetLayout offOutTos)
		       align: 8
		       tbaa: self module tbaaVmHotStateId.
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
	pf := b load: LLVMType i64 from: (b gepI8: ent offset: 32) align: 8 tbaa: self module tbaaVmHotStateId.
	rcvr := b
		        load: LLVMType i64
		        from: (b gepTyped: LLVMType i64 ptr: sp index: (b zext: nargs to: LLVMType i64))
		        align: 8
		        tbaa: self module tbaaStackFrameId.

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

	| b tbaaVm nn cantAot execBlk chkAotBlk pushBlk aotFn |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	b positionAtEnd: pureBlk.
	nn := b load: LLVMType i32 from: (b gepI8: ent offset: 44) align: 4 tbaa: tbaaVm.
	cantAot := b
		           or: (b icmp: #eq lhs: nn rhs: (LLVMValue i32: 255))
		           and: (b
				            icmp: #uge
				            lhs: (args at: 9)
				            rhs: (LLVMValue i32: self targetLayout aotMaxDepth)).
	execBlk := probeFn appendBlock: 'exec_bail'.
	chkAotBlk := probeFn appendBlock: 'chk_aot'.
	pushBlk := probeFn appendBlock: 'push_frame'.
	b condBrUnlikely: cantAot trueBlock: execBlk falseBlock: chkAotBlk.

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
	aotFn := (self targetLayout hasJit and: [ self isWasmTarget not ])
		         ifTrue: [
			         self
				         emitLoadJitAotFnIn: probeFn
				         args: args
				         ent: ent
				         execBlock: execBlk
				         pushBlock: pushBlk ]
		         ifFalse: [
			         | fnPtr |
			         fnPtr := b load: LLVMType ptr from: (b gepI8: ent offset: 56) align: 8 tbaa: tbaaVm.
			         b
				         condBrLikely: (b icmp: #ne lhs: fnPtr rhs: LLVMValue nullPtr)
				         trueBlock: pushBlk
				         falseBlock: execBlk.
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
	hc := b load: LLVMType i32 from: hcPtr align: 4 tbaa: self module tbaaVmHotStateId.
	chkTuBlk := probeFn appendBlock: 'chk_tu'.
	loadBlk := probeFn appendBlock: 'ld_aot_tbl'.
	b
		condBrLikely: (b icmp: #slt lhs: hc rhs: (LLVMValue i32: -1))
		trueBlock: chkTuBlk
		falseBlock: execBlk.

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
		condBrUnlikely: (b icmp: #ne lhs: tuCnt rhs: (LLVMValue i32: 0))
		trueBlock: decTuBlk
		falseBlock: loadBlk.

	b positionAtEnd: decTuBlk.
	hcNew := b sub: hc and: (LLVMValue i32: 16r01000000).
	b store: hcNew to: hcPtr align: 4 tbaa: self module tbaaVmHotStateId.
	tuRem := b and: hcNew and: (LLVMValue i32: 16r7F000000).
	b
		condBrUnlikely: (b icmp: #eq lhs: tuRem rhs: (LLVMValue i32: 0))
		trueBlock: callTuBlk
		falseBlock: loadBlk.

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
		condBrLikely: (b icmp: #ne lhs: tuRc rhs: (LLVMValue i32: 0))
		trueBlock: loadBlk
		falseBlock: tuBailBlk.

	b positionAtEnd: tuBailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitLoadChunkedAotFnIn: probeFn aidxSource: hc execBlock: execBlk pushBlock: pushBlk [

	| b tbaaVm chunksGlobal aidx achunkIdx achunkPP achunk loadSlotBlk aslotIdx aslotOff aotFn |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	chunksGlobal := LLVMAOTRuntimeABI declareChunksGlobalOn: self module.
	aidx := b and: hc and: (LLVMValue i32: 16r00FFFFFF).
	achunkIdx := b zext: (b lshr: aidx by: (LLVMValue i32: 8)) to: LLVMType i64.
	achunkPP := b
		            gepStruct: (LLVMType array: 256 of: LLVMType ptr)
		            ptr: chunksGlobal
		            indices: {
				            (LLVMValue i64: 0).
				            achunkIdx }.
	achunk := b load: LLVMType ptr from: achunkPP align: 8 tbaa: tbaaVm.
	loadSlotBlk := probeFn appendBlock: 'ld_aot_slot'.
	b
		condBrLikely: (b icmp: #ne lhs: achunk rhs: LLVMValue nullPtr)
		trueBlock: loadSlotBlk
		falseBlock: execBlk.

	b positionAtEnd: loadSlotBlk.
	aslotIdx := b zext: (b and: aidx and: (LLVMValue i32: 255)) to: LLVMType i64.
	aslotOff := b add: (b shl: aslotIdx by: (LLVMValue i64: 6)) and: (LLVMValue i64: 32).
	aotFn := b load: LLVMType ptr from: (b gepI8: achunk offset: aslotOff) align: 8 tbaa: tbaaVm.
	b
		condBrLikely: (b icmp: #ne lhs: aotFn rhs: LLVMValue nullPtr)
		trueBlock: pushBlk
		falseBlock: execBlk.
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

	| b tbaaVm tbaaSf vm sp1 newFp nm ipo fl vmNilLoc |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	tbaaSf := self module tbaaStackFrameId.
	vm := args at: 1.
	nm := b load: LLVMType i64 from: (b gepI8: ent offset: 24) align: 8 tbaa: tbaaVm.
	ipo := b load: LLVMType i32 from: (b gepI8: ent offset: 40) align: 4 tbaa: tbaaVm.
	fl := b load: LLVMType i32 from: (b gepI8: ent offset: 48) align: 4 tbaa: tbaaVm.
	vmNilLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offNilObj) align: 8 tbaa: tbaaVm.

	sp1 := b gepI8: (args at: 3) offset: -48.
	b store: (args at: 2) to: (b gepI8: sp1 offset: 40) align: 8 tbaa: tbaaSf.
	newFp := b gepI8: sp1 offset: 32.
	b store: (args at: 4) to: newFp align: 8 tbaa: tbaaSf.
	b store: nm to: (b gepI8: sp1 offset: 24) align: 8 tbaa: tbaaSf.
	b store: vmNilLoc to: (b gepI8: sp1 offset: 16) align: 8 tbaa: tbaaSf.
	b store: (b zext: fl to: LLVMType i64) to: (b gepI8: sp1 offset: 8) align: 8 tbaa: tbaaSf.
	b store: rcvr to: sp1 align: 8 tbaa: tbaaSf.
	^ { sp1. newFp. nm. ipo }
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitInitAotCalleeNilsIn: probeFn numNils: nn sp1: sp1 nniSlot: nniSlot nnspSlot: nnspSlot [

	| b tbaaSf vmNilLoc nnLoopBlk nnDoneBlk nni nnsp nnsp1 nniDec |
	b := self builder.
	tbaaSf := self module tbaaStackFrameId.
	vmNilLoc := b load: LLVMType i64 from: (b gepI8: (probeFn argumentAt: 1) offset: self targetLayout offNilObj) align: 8 tbaa: self module tbaaVmHotStateId.
	b store: nn to: nniSlot align: 4.
	b store: sp1 to: nnspSlot align: 8.
	nnLoopBlk := probeFn appendBlock: 'nn_loop'.
	nnDoneBlk := probeFn appendBlock: 'nn_done'.
	b condBr: (b icmp: #ne lhs: nn rhs: (LLVMValue i32: 0)) then: nnLoopBlk else: nnDoneBlk.

	b positionAtEnd: nnLoopBlk.
	nni := b load: LLVMType i32 from: nniSlot align: 4.
	nnsp := b load: LLVMType ptr from: nnspSlot align: 8.
	nnsp1 := b gepI8: nnsp offset: -8.
	b store: vmNilLoc to: nnsp1 align: 8 tbaa: tbaaSf.
	nniDec := b add: nni and: (LLVMValue i32: -1).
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

	| b tbaaVm vm limPtr ovfBlk callBlk nmPtr nip epPtr ep0 ares bailBlk chkEpBlk retBlk epBailBlk ep1 |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	vm := args at: 1.
	limPtr := b
		          load: LLVMType ptr
		          from: (b gepI8: vm offset: self targetLayout offStackLimitPtr)
		          align: 8
		          tbaa: tbaaVm.
	ovfBlk := probeFn appendBlock: 'do_ovf'.
	callBlk := probeFn appendBlock: 'call_aot'.
	b
		condBrUnlikely: (LLVMAOTRuntimeABI
				 emitStackLimitOrWasmHeartbeatCheckOn: b
				 module: self module
				 layout: self targetLayout
				 spCur: sp2
				 limPtr: limPtr
				 decrement: 1)
		trueBlock: ovfBlk
		falseBlock: callBlk.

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
		         align: 8
		         tbaa: tbaaVm.
	ep0 := b load: LLVMType i64 from: epPtr align: 8 tbaa: tbaaVm.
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
		condBrUnlikely: (b icmp: #eq lhs: ares rhs: (LLVMValue i64: self targetLayout aotBailoutSentinel))
		trueBlock: bailBlk
		falseBlock: chkEpBlk.

	b positionAtEnd: bailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: chkEpBlk.
	ep1 := b load: LLVMType i64 from: epPtr align: 8 tbaa: tbaaVm.
	b condBrLikely: (b icmp: #eq lhs: ep0 rhs: ep1) trueBlock: retBlk falseBlock: epBailBlk.

	b positionAtEnd: retBlk.
	b ret: ares.

	b positionAtEnd: epBailBlk.
	self emitAotEpochChangedBailIn: probeFn args: args newFp: newFp ares: ares
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitAotEpochChangedBailIn: probeFn args: args newFp: newFp ares: ares [

	| b tbaaVm tbaaSf vm fp savedSp cip nextIp cm |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	tbaaSf := self module tbaaStackFrameId.
	vm := args at: 1.
	fp := args at: 4.
	savedSp := b
		           gepTyped: LLVMType i64
		           ptr: (args at: 3)
		           index: (b zext: (args at: 8) to: LLVMType i64).
	b store: ares to: savedSp align: 8 tbaa: tbaaSf.
	cip := b load: LLVMType ptr from: (b gepI8: newFp offset: 8) align: 8 tbaa: tbaaSf.
	nextIp := b gepI8: cip offset: 1.
	cm := b load: LLVMType i64 from: (b gepI8: fp offset: LLVMAOTFrameModel foxMethod) align: 8 tbaa: tbaaSf.
	b store: nextIp to: (b gepI8: vm offset: self targetLayout offOutIp) align: 8 tbaa: tbaaVm.
	b store: savedSp to: (b gepI8: vm offset: self targetLayout offOutSp) align: 8 tbaa: tbaaVm.
	b store: fp to: (b gepI8: vm offset: self targetLayout offOutFp) align: 8 tbaa: tbaaVm.
	b store: cm to: (b gepI8: vm offset: self targetLayout offOutMethod) align: 8 tbaa: tbaaVm.
	b store: (LLVMValue i64: 0) to: (b gepI8: vm offset: self targetLayout offOutTos) align: 8 tbaa: tbaaVm.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitSendProbePrimIn: probeFn args: args ent: ent rcvr: rcvr pf: pf primBlock: primBlk [

	| b quickBlk chkClassBlk classBlk chkPfclBlk cPrimBlk |
	b := self builder.
	b positionAtEnd: primBlk.
	quickBlk := probeFn appendBlock: 'do_quick'.
	chkClassBlk := probeFn appendBlock: 'chk_class'.
	classBlk := probeFn appendBlock: 'do_class'.
	chkPfclBlk := probeFn appendBlock: 'chk_pfcl'.
	cPrimBlk := probeFn appendBlock: 'c_prim'.
	b condBr: (b icmp: #ule lhs: pf rhs: (LLVMValue i64: 519)) then: quickBlk else: chkClassBlk.

	b positionAtEnd: chkClassBlk.
	b
		condBr: (b
				 and: (b
						  icmp: #eq
						  lhs: pf
						  rhs: (b
								   load: LLVMType i64
								   from: (b gepI8: (args at: 1) offset: self targetLayout offPrimClass)
								   align: 8
								   tbaa: self module tbaaVmHotStateId))
				 and: (b icmp: #eq lhs: (args at: 8) rhs: (LLVMValue i32: 0)))
		then: classBlk
		else: chkPfclBlk.
	b positionAtEnd: classBlk.
	self emitClassPrimResultIn: args.

	self
		emitQuickPrimIn: probeFn
		vm: (args at: 1)
		rcvr: rcvr
		pf: pf
		quickBlock: quickBlk
		cPrimBlock: cPrimBlk.
	self
		emitFullClosurePrimIn: probeFn
		args: args
		rcvr: rcvr
		pf: pf
		chkPfclBlock: chkPfclBlk
		cPrimBlock: cPrimBlk.
	self emitCPrimCallIn: probeFn args: args ent: ent cPrimBlock: cPrimBlk
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitClassPrimResultIn: args [
	"The class tag of a send is the index in the class table, for immediates too."

	| b ctag roots page |
	b := self builder.
	ctag := b zext: (args at: 7) to: LLVMType i64.
	roots := b
		         load: LLVMType ptr
		         from: (b gepI8: (args at: 1) offset: self targetLayout offHiddenRoots)
		         align: 8
		         tbaa: self module tbaaVmHotStateId.
	page := b
		        load: LLVMType ptr
		        from: (b gepTyped: LLVMType i64 ptr: (b gepI8: roots offset: 8) index: (b lshr: ctag by: (LLVMValue i64: 10)))
		        align: 8.
	b ret: (b
			 load: LLVMType i64
			 from: (b gepTyped: LLVMType i64 ptr: (b gepI8: page offset: 8) index: (b and: ctag and: (LLVMValue i64: 1023)))
			 align: 8)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitFullClosurePrimIn: probeFn args: args rcvr: rcvr pf: pf chkPfclBlock: chkPfclBlk cPrimBlock: cPrimBlk [

	| b tbaaVm vm ctag nargs depth pfcl pfclNoCs isFclP isFclC0 cclCi isFclC1 isFclC naOk dOk isFcl tryPfclBlk fclRetBlk fclRes isDec |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	vm := args at: 1.
	ctag := args at: 7.
	nargs := args at: 8.
	depth := args at: 9.

	b positionAtEnd: chkPfclBlk.
	pfcl := b
		        load: LLVMType i64
		        from: (b gepI8: vm offset: self targetLayout offPrimFullClosureValue)
		        align: 8
		        tbaa: tbaaVm.
	pfclNoCs := b
		            load: LLVMType i64
		            from: (b gepI8: vm offset: self targetLayout offPrimFullClosureValueNoCS)
		            align: 8
		            tbaa: tbaaVm.
	isFclP := b
		          or: (b icmp: #eq lhs: pf rhs: pfcl)
		          and: (b icmp: #eq lhs: pf rhs: pfclNoCs).
	isFclC0 := b
		           icmp: #eq
		           lhs: ctag
		           rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassFullBlockClosureIndex).
	cclCi := b
		         load: LLVMType i32
		         from: (b gepI8: vm offset: self targetLayout offCleanClosureClassIdx)
		         align: 4
		         tbaa: tbaaVm.
	isFclC1 := b
		           and: (b icmp: #ne lhs: cclCi rhs: (LLVMValue i32: 0))
		           and: (b icmp: #eq lhs: ctag rhs: cclCi).
	isFclC := b or: isFclC0 and: isFclC1.
	naOk := b icmp: #ule lhs: nargs rhs: (LLVMValue i32: 2).
	dOk := b icmp: #ult lhs: depth rhs: (LLVMValue i32: self targetLayout aotMaxDepth).
	isFcl := b
		         and: (b and: isFclP and: isFclC)
		         and: (b and: naOk and: dOk).

	tryPfclBlk := probeFn appendBlock: 'try_pfcl'.
	fclRetBlk := probeFn appendBlock: 'fcl_ret'.
	b condBr: isFcl then: tryPfclBlk else: cPrimBlk.

	b positionAtEnd: tryPfclBlk.
	fclRes := b
		          call: 'llvmir_aot_exec_closure'
		          returnType: LLVMType i64
		          args: {
				          vm.
				          (args at: 2).
				          (args at: 3).
				          (args at: 4).
				          rcvr.
				          nargs.
				          depth }
		          name: 'fcl_res'.
	isDec := b
		         icmp: #eq
		         lhs: fclRes
		         rhs: (LLVMValue i64: LLVMAOTSharedClosureHelpers aotDeclineSentinel).
	b condBrUnlikely: isDec trueBlock: cPrimBlk falseBlock: fclRetBlk.

	b positionAtEnd: fclRetBlk.
	b ret: fclRes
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
		condBrLikely: (b
				 icmp: #eq
				 lhs: (b and: rcvr and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
				 rhs: (LLVMValue i64: 0))
		trueBlock: qIvarPtrBlk
		falseBlock: cPrimBlk.

	b positionAtEnd: qIvarPtrBlk.
	rPtr := b intToPtr: rcvr type: LLVMType ptr.
	rHdr := b load: LLVMType i32 from: rPtr align: 4 tbaa: self module tbaaSpurHeaderId.
	rCi := b and: rHdr and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ctxBad := b
		          and: (b icmp: #eq lhs: rCi rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassContextIndex))
		          and: (b icmp: #ule lhs: pf rhs: (LLVMValue i64: 266)).
	qIvarLdBlk := probeFn appendBlock: 'q_ivar_ld'.
	b condBrUnlikely: ctxBad trueBlock: cPrimBlk falseBlock: qIvarLdBlk.

	b positionAtEnd: qIvarLdBlk.
	qOff := b shl: (b sub: pf and: (LLVMValue i64: 264)) by: (LLVMValue i64: 3).
	qPtr := b gepI8: (b gepI8: rPtr offset: qOff) offset: 8.
	b ret: (b load: LLVMType i64 from: qPtr align: 8 tbaa: self module tbaaSpurPayloadId)
]

{ #category : 'private - send probe helper' }
LLVMAOTArithmeticAndSendEmitter >> emitQuickPrimConstIn: probeFn vm: vm rcvr: rcvr pf: pf qConstBlock: qConstBlk [

	| b tbaaVm vmTrueLoc vmFalseLoc vmNilLoc qs qv3 qv2 qv1 qv0 |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	b positionAtEnd: qConstBlk.
	vmTrueLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offTrueObj) align: 8 tbaa: tbaaVm.
	vmFalseLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offFalseObj) align: 8 tbaa: tbaaVm.
	vmNilLoc := b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offNilObj) align: 8 tbaa: tbaaVm.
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
	b condBrLikely: (b icmp: #eq lhs: apRc rhs: (LLVMValue i32: 1)) trueBlock: cpStayBlk falseBlock: cpBailBlk.

	b positionAtEnd: cpStayBlk.
	b ret: (b load: LLVMType i64 from: (b gepI8: vm offset: self targetLayout offOutTos) align: 8 tbaa: self module tbaaVmHotStateId).

	b positionAtEnd: cpBailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

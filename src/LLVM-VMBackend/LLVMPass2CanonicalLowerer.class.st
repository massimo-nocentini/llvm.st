"
CFG-aware lowerer of a single canonical LLVM IR bytecode function (`LLVMCanonicalFunction`)
into a position-independent Pass 2 Copy-and-Patch JIT stencil (`@stencil_<name>`) for
either `x86_64` (`ghccc`, inline `@__vm_imm_*` holes) or `aarch64` (`preserve_nonecc`,
`@__vm_hole_*` RW pool loads).

Ports `lower_stencil` from the former Python tool `lower_pass2.py` with 100% SSA, CFG, TOS
register state (`s0`/`s1`), `phi` insertion, and hole-symbol fidelity.
"
Class {
	#name : 'LLVMPass2CanonicalLowerer',
	#superclass : 'Object',
	#instVars : [
		'stencilName',
		'canonicalFunction',
		'profMap',
		'inTos',
		'ccStr',
		'target',
		'fixedSlot',
		'fixedFpOff',
		'fixedNargs',
		'flushOnBranch',
		'splitColdGeneric',
		'prefix',
		'tg',
		'terminatingSet',
		'reachable',
		'blockInTos',
		'predsMap',
		'blockExitState',
		'blockSpPhi',
		'blockTosPhi',
		'emittedBlocks',
		'curSp',
		'curTos',
		'hasTos',
		'curExitLbl',
		'bLines',
		'terminated'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private -cfg' }
LLVMPass2CanonicalLowerer >> assertConsistent: aBoolean description: aString [

	aBoolean ifFalse: [ self error: stencilName , ': ' , aString ]
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> canonicalFunction: aCanonicalFunction [

	canonicalFunction := aCanonicalFunction
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> ccStr: aString [

	ccStr := aString
]

{ #category : 'private - cfg' }
LLVMPass2CanonicalLowerer >> computeReachabilityAndTos [

	| blockMap entryLbl worklist |
	blockMap := canonicalFunction blockMap.
	entryLbl := canonicalFunction blocks first label.
	reachable := Set new.
	blockInTos := Dictionary new.
	blockInTos at: entryLbl put: inTos = 1.
	predsMap := Dictionary new.
	canonicalFunction blocks do: [ :b |
		predsMap at: b label put: OrderedCollection new ].

	worklist := OrderedCollection with: entryLbl.
	[ worklist isNotEmpty ] whileTrue: [
		| lbl |
		lbl := worklist removeFirst.
		(reachable includes: lbl) ifFalse: [
			| b succInfo succs outTos |
			reachable add: lbl.
			b := blockMap at: lbl.
			succInfo := LLVMCanonicalModule
				            blockSuccessorsForLines: b lines
				            terminatingSet: terminatingSet.
			succs := succInfo at: 2.
			outTos := LLVMCanonicalModule
				          simulateBlockTosForLines: b lines
				          inHasTos: (blockInTos at: lbl)
				          terminatingSet: terminatingSet.
			succs do: [ :s |
				| preds |
				preds := predsMap at: s.
				(preds includes: lbl) ifFalse: [ preds add: lbl ].
				(blockInTos includesKey: s)
					ifFalse: [ blockInTos at: s put: outTos ]
					ifTrue: [
						self
							assertConsistent: (blockInTos at: s) == outTos
							description: 'inconsistent TOS at block ' , s , ': '
								, (blockInTos at: s) printString , ' vs ' , outTos printString ].
				(reachable includes: s) ifFalse: [ worklist add: s ] ] ] ]
]

{ #category : 'private - stack' }
LLVMPass2CanonicalLowerer >> emitDrop: countInteger [

	| rem spNew |
	rem := countInteger.
	(hasTos and: [ rem > 0 ]) ifTrue: [
		hasTos := false.
		curTos := '0'.
		rem := rem - 1 ].
	rem > 0 ifTrue: [
		spNew := tg next: 'sp'.
		bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , rem printString.
		curSp := spNew ]
]

{ #category : 'private - stack' }
LLVMPass2CanonicalLowerer >> emitDynTempAddr: idxExpr [

	| pNa na8 na32 isArg na64 idx64 diff diff8 offArg offTmp offSel addr |
	pNa := tg next: 'pna'.
	na8 := tg next: 'na8'.
	na32 := tg next: 'na32'.
	bLines add: '  ' , pNa , ' = getelementptr inbounds i8, ptr %fp, i64 -23'.
	bLines add: '  ' , na8 , ' = load i8, ptr ' , pNa , ', align 1'.
	bLines add: '  ' , na32 , ' = zext i8 ' , na8 , ' to i32'.
	isArg := tg next: 'isarg'.
	na64 := tg next: 'na64'.
	idx64 := tg next: 'i64'.
	diff := tg next: 'diff'.
	diff8 := tg next: 'diff8'.
	offArg := tg next: 'offa'.
	offTmp := tg next: 'offt'.
	offSel := tg next: 'offs'.
	addr := tg next: 'taddr'.
	bLines add: '  ' , isArg , ' = icmp ult i32 ' , idxExpr , ', ' , na32.
	bLines add: '  ' , na64 , ' = zext i32 ' , na32 , ' to i64'.
	bLines add: '  ' , idx64 , ' = zext i32 ' , idxExpr , ' to i64'.
	bLines add: '  ' , diff , ' = sub i64 ' , na64 , ', ' , idx64.
	bLines add: '  ' , diff8 , ' = shl i64 ' , diff , ', 3'.
	bLines add: '  ' , offArg , ' = add i64 ' , diff8 , ', 8'.
	bLines add: '  ' , offTmp , ' = add i64 ' , diff8 , ', -40'.
	bLines add: '  ' , offSel , ' = select i1 ' , isArg , ', i64 ' , offArg , ', i64 ' , offTmp.
	bLines add: '  ' , addr , ' = getelementptr inbounds i8, ptr %fp, i64 ' , offSel.
	^ addr
]

{ #category : 'private - stack' }
LLVMPass2CanonicalLowerer >> emitFlush [

	| spNew |
	hasTos ifFalse: [ ^ self ].
	spNew := tg next: 'sp'.
	bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
	bLines add: '  store i64 ' , curTos , ', ptr ' , spNew , ', align 8'.
	curSp := spNew.
	hasTos := false.
	curTos := '0'
]

{ #category : 'private - stack' }
LLVMPass2CanonicalLowerer >> emitPop: dst [

	| spNew |
	hasTos
		ifTrue: [
			bLines add: '  ' , dst , ' = add i64 ' , curTos , ', 0'.
			hasTos := false.
			curTos := '0' ]
		ifFalse: [
			bLines add: '  ' , dst , ' = load i64, ptr ' , curSp , ', align 8'.
			spNew := tg next: 'sp'.
			bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1'.
			curSp := spNew ]
]

{ #category : 'private - stack' }
LLVMPass2CanonicalLowerer >> emitPush: valString [

	| spNew |
	hasTos ifTrue: [
		spNew := tg next: 'sp'.
		bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
		bLines add: '  store i64 ' , curTos , ', ptr ' , spNew , ', align 8'.
		curSp := spNew ].
	curTos := valString.
	hasTos := true
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> fixedFpOff: anIntegerOrNil [

	fixedFpOff := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> fixedNargs: anIntegerOrNil [

	fixedNargs := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> fixedSlot: anIntegerOrNil [

	fixedSlot := anIntegerOrNil
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> flushOnBranch: aBoolean [

	flushOnBranch := aBoolean
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> inTos: anInteger [

	inTos := anInteger
]

{ #category : 'initialization' }
LLVMPass2CanonicalLowerer >> initialize [

	super initialize.
	inTos := 0.
	flushOnBranch := false.
	splitColdGeneric := false.
	terminatingSet := LLVMHotStateOffsets pass2TerminatingIntrinsics
]

{ #category : 'lowering' }
LLVMPass2CanonicalLowerer >> lower [

	| entryLbl orderedBlocks labelRemap extraAttrs out |
	prefix := 'st_' , stencilName , '_'.
	tg := LLVMTempNameGenerator prefix: prefix.
	self computeReachabilityAndTos.

	entryLbl := canonicalFunction blocks first label.
	orderedBlocks := canonicalFunction blocks select: [ :b | reachable includes: b label ].
	blockExitState := Dictionary new.
	blockSpPhi := Dictionary new.
	blockTosPhi := Dictionary new.
	emittedBlocks := OrderedCollection new.

	orderedBlocks do: [ :b | self lowerBlock: b entryLabel: entryLbl ].

	labelRemap := Dictionary new: blockExitState size.
	blockExitState keysAndValuesDo: [ :lbl :st |
		labelRemap at: prefix , lbl put: (st at: 4) ].

	extraAttrs := ((stencilName beginsWith: 'push_full_closure_') or: [
		               stencilName beginsWith: 'push_new_array_' ])
		              ifTrue: [ ' optsize' ]
		              ifFalse: [ '' ].
	out := OrderedCollection new.
	out add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind'
		, extraAttrs , ' {'.

	emittedBlocks do: [ :pair |
		| lbl lines livePreds spPlaceholder tosPlaceholder |
		lbl := pair at: 1.
		lines := pair at: 2.
		livePreds := (predsMap at: lbl) select: [ :p | reachable includes: p ].
		spPlaceholder := '__SP_PHI__' , lbl , '__'.
		tosPlaceholder := '__TOS_PHI__' , lbl , '__'.
		lines do: [ :line |
			| trimmed |
			trimmed := line trimBoth.
			trimmed = spPlaceholder
				ifTrue: [
					| pairs |
					pairs := ', ' join: (livePreds collect: [ :p |
							          | st |
							          st := blockExitState at: p.
							          '[ ' , (st at: 1) , ', %' , (st at: 4) , ' ]' ]).
					out add: '  ' , (blockSpPhi at: lbl) , ' = phi ptr ' , pairs ]
				ifFalse: [
					trimmed = tosPlaceholder
						ifTrue: [
							| pairs |
							pairs := ', ' join: (livePreds collect: [ :p |
									          | st |
									          st := blockExitState at: p.
									          '[ ' , (st at: 2) , ', %' , (st at: 4) , ' ]' ]).
							out add: '  ' , (blockTosPhi at: lbl) , ' = phi i64 ' , pairs ]
						ifFalse: [
							((line includesSubstring: ' = phi ') and: [
								 ((line includesSubstring: 'wbchk') or: [
									  line includesSubstring: 'allocok' ]) not ])
								ifTrue: [ out add: (self rewritePhiPairsIn: line labelRemap: labelRemap) ]
								ifFalse: [ out add: line ] ] ] ] ].
	out add: '}'.
	^ String lf join: out
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerAllocEdenTryDst: dst args: args [

	| bytesV headV fsp stp fs st nfs chk ok lOk lDone prevLbl |
	bytesV := args first.
	headV := args second.
	fsp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offFreeStartP into: bLines.
	stp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offScavThrP into: bLines.
	fs := tg next: 'fs'.
	st := tg next: 'st'.
	nfs := tg next: 'nfs'.
	chk := tg next: 'chk'.
	ok := tg next: 'ok'.
	lOk := tg label: 'allocok'.
	lDone := tg label: 'allocdone'.
	prevLbl := curExitLbl.
	bLines add: '  ' , fs , ' = load i64, ptr ' , fsp , ', align 8'.
	bLines add: '  ' , st , ' = load i64, ptr ' , stp , ', align 8'.
	bLines add: '  ' , nfs , ' = add i64 ' , fs , ', ' , bytesV.
	headV ~= '0'
		ifTrue: [ bLines add: '  ' , chk , ' = add i64 ' , nfs , ', ' , headV ]
		ifFalse: [ chk := nfs ].
	bLines add: '  ' , ok , ' = icmp ule i64 ' , chk , ', ' , st.
	bLines add: '  br i1 ' , ok , ', label %' , lOk , ', label %' , lDone , ', !prof !0'.
	bLines add: lOk , ':'.
	bLines add: '  store i64 ' , nfs , ', ptr ' , fsp , ', align 8'.
	bLines add: '  br label %' , lDone.
	bLines add: lDone , ':'.
	bLines add: '  ' , dst , ' = phi i64 [ ' , fs , ', %' , lOk , ' ], [ 0, %' , prevLbl , ' ]'.
	curExitLbl := lDone
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerAtCacheEntryDst: dst args: args [

	| rcvrV isPutS acBase rsh ix boff boff2 |
	rcvrV := args first.
	isPutS := args second.
	acBase := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offAc into: bLines.
	rsh := tg next: 'acsh'.
	ix := tg next: 'acix'.
	boff := tg next: 'acbo'.
	bLines add: '  ' , rsh , ' = lshr i64 ' , rcvrV , ', 1'.
	bLines add: '  ' , ix , ' = and i64 ' , rsh , ', 252'.
	bLines add: '  ' , boff , ' = shl i64 ' , ix , ', 3'.
	isPutS = '1'
		ifTrue: [
			boff2 := tg next: 'acbo2'.
			bLines add: '  ' , boff2 , ' = add i64 ' , boff , ', 2048'.
			bLines add: '  ' , dst , ' = getelementptr inbounds i8, ptr ' , acBase , ', i64 ' , boff2 ]
		ifFalse: [
			bLines add: '  ' , dst , ' = getelementptr inbounds i8, ptr ' , acBase , ', i64 ' , boff ]
]

{ #category : 'private - blocks' }
LLVMPass2CanonicalLowerer >> lowerBlock: aBlock entryLabel: entryLbl [

	| lbl irLbl livePreds |
	lbl := aBlock label.
	irLbl := prefix , lbl.
	livePreds := (predsMap at: lbl) select: [ :p | reachable includes: p ].
	hasTos := blockInTos at: lbl.
	bLines := OrderedCollection with: irLbl , ':'.
	curExitLbl := irLbl.

	lbl = entryLbl
		ifTrue: [
			curSp := '%sp'.
			curTos := hasTos
				          ifTrue: [ '%tos' ]
				          ifFalse: [ '0' ] ]
		ifFalse: [
			(livePreds size = 1 and: [ blockExitState includesKey: livePreds first ])
				ifTrue: [
					| prev |
					prev := blockExitState at: livePreds first.
					curSp := prev at: 1.
					curTos := prev at: 2 ]
				ifFalse: [
					| spPhi tosPhi |
					spPhi := tg next: 'spphi'.
					blockSpPhi at: lbl put: spPhi.
					bLines add: '  __SP_PHI__' , lbl , '__'.
					curSp := spPhi.
					hasTos
						ifTrue: [
							tosPhi := tg next: 'tosphi'.
							blockTosPhi at: lbl put: tosPhi.
							bLines add: '  __TOS_PHI__' , lbl , '__'.
							curTos := tosPhi ]
						ifFalse: [ curTos := '0' ] ] ].

	terminated := false.
	aBlock lines do: [ :raw |
		terminated ifFalse: [ self lowerRawLine: raw ] ].

	blockExitState at: lbl put: { curSp. curTos. hasTos. curExitLbl }.
	emittedBlocks add: { lbl. bLines }
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerBranchBackRel [

	| limP lim hitEv lEv lGo tgtIp spFl |
	flushOnBranch ifTrue: [ self emitFlush ].
	limP := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offStackLimP into: bLines.
	lim := tg next: 'lim'.
	hitEv := tg next: 'hev'.
	lEv := tg label: 'ev'.
	lGo := tg label: 'go'.
	bLines add: '  ' , lim , ' = load volatile ptr, ptr ' , limP , ', align 8'.
	bLines add: '  ' , hitEv , ' = icmp ult ptr ' , curSp , ', ' , lim.
	bLines add: '  br i1 ' , hitEv , ', label %' , lEv , ', label %' , lGo , ', !prof !1'.
	bLines add: lEv , ':'.
	tgtIp := LLVMPass2HoleHelpers
		         emitCurIpInto: bLines
		         tg: tg
		         target: target
		         holeName: 'target_ip_off'.
	hasTos
		ifTrue: [
			spFl := tg next: 'spfl'.
			bLines add: '  ' , spFl , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
			bLines add: '  store i64 ' , curTos , ', ptr ' , spFl , ', align 8'.
			LLVMPass2HoleHelpers
				emitIndirectTailThunkInto: bLines
				tg: tg
				cc: ccStr
				thunkHole: '@__vm_hole_thunk_events'
				ip: tgtIp
				sp: spFl
				fp: '%fp'
				tos: '0'
				method: '%method' ]
		ifFalse: [
			LLVMPass2HoleHelpers
				emitIndirectTailThunkInto: bLines
				tg: tg
				cc: ccStr
				thunkHole: '@__vm_hole_thunk_events'
				ip: tgtIp
				sp: curSp
				fp: '%fp'
				tos: '0'
				method: '%method' ].
	bLines add: lGo , ':'.
	LLVMPass2HoleHelpers
		emitJumpTargetInto: bLines
		tg: tg
		cc: ccStr
		sp: curSp
		tos: curTos
		hasTos: hasTos.
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerBranchIfBoolean: isTrueBranch cond: cond [

	| wantOff otherOff wantV otherV eqWant lTake lChk2 lFall lMbb spAfter eqOther spAfter2 cip th |
	wantOff := isTrueBranch
		           ifTrue: [ LLVMHotStateOffsets offTrue ]
		           ifFalse: [ LLVMHotStateOffsets offFalse ].
	otherOff := isTrueBranch
		            ifTrue: [ LLVMHotStateOffsets offFalse ]
		            ifFalse: [ LLVMHotStateOffsets offTrue ].
	wantV := tg emitLoadVmFieldType: 'i64' offset: wantOff into: bLines.
	otherV := tg emitLoadVmFieldType: 'i64' offset: otherOff into: bLines.
	eqWant := tg next: 'eqw'.
	lTake := tg label: 'take'.
	lChk2 := tg label: 'chk2'.
	lFall := tg label: 'fall'.
	lMbb := tg label: 'mbb'.
	bLines add: '  ' , eqWant , ' = icmp eq i64 ' , cond , ', ' , wantV.
	bLines add: '  br i1 ' , eqWant , ', label %' , lTake , ', label %' , lChk2.

	bLines add: lTake , ':'.
	spAfter := curSp.
	hasTos ifFalse: [
		spAfter := tg next: 'spdrop'.
		bLines add: '  ' , spAfter , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1' ].
	LLVMPass2HoleHelpers
		emitJumpTargetInto: bLines
		tg: tg
		cc: ccStr
		sp: spAfter
		tos: '0'
		hasTos: false.

	bLines add: lChk2 , ':'.
	eqOther := tg next: 'eqo'.
	bLines add: '  ' , eqOther , ' = icmp eq i64 ' , cond , ', ' , otherV.
	bLines add: '  br i1 ' , eqOther , ', label %' , lFall , ', label %' , lMbb , ', !prof !0'.

	bLines add: lFall , ':'.
	spAfter2 := curSp.
	hasTos ifFalse: [
		spAfter2 := tg next: 'spdrop2'.
		bLines add: '  ' , spAfter2 , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1' ].
	LLVMPass2HoleHelpers
		emitFallthroughInto: bLines
		tg: tg
		cc: ccStr
		sp: spAfter2
		tos: '0'
		hasTos: false.

	bLines add: lMbb , ':'.
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	th := hasTos
		      ifTrue: [ '@__vm_hole_thunk_generic_s1' ]
		      ifFalse: [ '@__vm_hole_thunk_generic_s0' ].
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: th
		ip: cip
		sp: curSp
		fp: '%fp'
		tos: (hasTos
				 ifTrue: [ curTos ]
				 ifFalse: [ '0' ])
		method: '%method'.
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerNeedsWriteBarrierDst: dst args: args [

	| rcvrV hdrV valV vtag vptr lPtr lChk lDone prevLbl smask nmask permS rm rIsNew isPerm notPerm rYoung omask nstart vm cNew cOld cNs hrem cUnrem a1 a2 a3 need need32 |
	rcvrV := args first.
	hdrV := args second.
	valV := args third.
	vtag := tg next: 'wbvt'.
	vptr := tg next: 'wbvp'.
	lPtr := tg label: 'wbptr'.
	lChk := tg label: 'wbchk'.
	lDone := tg label: 'wbdone'.
	prevLbl := curExitLbl.
	bLines add: '  ' , vtag , ' = and i64 ' , valV , ', 7'.
	bLines add: '  ' , vptr , ' = icmp eq i64 ' , vtag , ', 0'.
	bLines add: '  br i1 ' , vptr , ', label %' , lPtr , ', label %' , lDone , ', !prof !1'.
	bLines add: lPtr , ':'.
	smask := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offSpaceMask into: bLines.
	nmask := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offNewMask into: bLines.
	permS := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offPermStart into: bLines.
	rm := tg next: 'wbrm'.
	rIsNew := tg next: 'wbrn'.
	isPerm := tg next: 'wbperm'.
	notPerm := tg next: 'wbnp'.
	rYoung := tg next: 'wbry'.
	bLines add: '  ' , rm , ' = and i64 ' , rcvrV , ', ' , smask.
	bLines add: '  ' , rIsNew , ' = icmp eq i64 ' , rm , ', ' , nmask.
	bLines add: '  ' , isPerm , ' = icmp uge i64 ' , rcvrV , ', ' , permS.
	bLines add: '  ' , notPerm , ' = xor i1 ' , isPerm , ', true'.
	bLines add: '  ' , rYoung , ' = and i1 ' , rIsNew , ', ' , notPerm.
	bLines add: '  br i1 ' , rYoung , ', label %' , lDone , ', label %' , lChk , ', !prof !0'.
	bLines add: lChk , ':'.
	omask := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offOldMask into: bLines.
	nstart := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offNewStart into: bLines.
	vm := tg next: 'wbvm'.
	cNew := tg next: 'wbnew'.
	cOld := tg next: 'wbold'.
	cNs := tg next: 'wbns'.
	hrem := tg next: 'wbhr'.
	cUnrem := tg next: 'wbur'.
	a1 := tg next: 'wba1'.
	a2 := tg next: 'wba2'.
	a3 := tg next: 'wba3'.
	need := tg next: 'wbneed'.
	need32 := tg next: 'wbn32'.
	bLines add: '  ' , vm , ' = and i64 ' , valV , ', ' , smask.
	bLines add: '  ' , cNew , ' = icmp eq i64 ' , vm , ', ' , nmask.
	bLines add: '  ' , cOld , ' = icmp eq i64 ' , rm , ', ' , omask.
	bLines add: '  ' , cNs , ' = icmp uge i64 ' , valV , ', ' , nstart.
	bLines add: '  ' , hrem , ' = and i32 ' , hdrV , ', 536870912'.
	bLines add: '  ' , cUnrem , ' = icmp eq i32 ' , hrem , ', 0'.
	bLines add: '  ' , a1 , ' = and i1 ' , cOld , ', ' , cNew.
	bLines add: '  ' , a2 , ' = and i1 ' , a1 , ', ' , cNs.
	bLines add: '  ' , a3 , ' = and i1 ' , a2 , ', ' , cUnrem.
	bLines add: '  ' , need , ' = or i1 ' , isPerm , ', ' , a3.
	bLines add: '  ' , need32 , ' = zext i1 ' , need , ' to i32'.
	bLines add: '  br label %' , lDone.
	bLines add: lDone , ':'.
	bLines add:
		'  ' , dst , ' = phi i32 [ 0, %' , prevLbl , ' ], [ 0, %' , lPtr , ' ], [ ' , need32 , ', %' , lChk , ' ]'.
	curExitLbl := lDone
]

{ #category : 'private - blocks' }
LLVMPass2CanonicalLowerer >> lowerRawLine: rawLine [

	| ln mRet mVoid |
	ln := LLVMCanonicalModule cleanIrLine: rawLine prefix: prefix profMap: profMap.
	mRet := LLVMCanonicalModule parseCallRetLine: ln.
	mRet ifNotNil: [
		| dst name args |
		dst := mRet at: 1.
		name := mRet at: 3.
		args := LLVMCanonicalModule parseArgs: (mRet at: 4).
		self lowerReturningIntrinsic: name dst: dst args: args.
		^ self ].
	mVoid := LLVMCanonicalModule parseCallVoidLine: ln.
	mVoid ifNotNil: [
		| name args |
		name := mVoid at: 1.
		args := LLVMCanonicalModule parseArgs: (mVoid at: 2).
		self lowerVoidIntrinsic: name args: args.
		^ self ].
	bLines add: ln
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerReturnWithValue: retVal [

	| baseRsp curRsp isRsb lRsb lSlowChk cfpR cfpOk lRsbOk nspR cmpR nmR spCold rcRet |
	baseRsp := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offJitBasersp into: bLines.
	curRsp := tg next: 'crsp'.
	isRsb := tg next: 'isrsb'.
	lRsb := tg label: 'rrsb'.
	lSlowChk := tg label: 'rschk'.
	target = 'x86_64'
		ifTrue: [ bLines add: '  ' , curRsp , ' = call i64 asm "movq %rsp, $0", "=r"()' ]
		ifFalse: [ bLines add: '  ' , curRsp , ' = call i64 asm "mov $0, sp", "=r"()' ].
	bLines add: '  ' , isRsb , ' = icmp ne i64 ' , curRsp , ', ' , baseRsp.
	bLines add: '  br i1 ' , isRsb , ', label %' , lRsb , ', label %' , lSlowChk , ', !prof !0'.

	bLines add: lRsb , ':'.
	cfpR := tg next: 'cfpr'.
	cfpOk := tg next: 'cfpok'.
	lRsbOk := tg label: 'rrsb_ok'.
	bLines add: '  ' , cfpR , ' = load ptr, ptr %fp, align 8'.
	bLines add: '  ' , cfpOk , ' = icmp ne ptr ' , cfpR , ', null'.
	bLines add: '  br i1 ' , cfpOk , ', label %' , lRsbOk , ', label %' , lSlowChk , ', !prof !0'.
	bLines add: lRsbOk , ':'.
	fixedNargs
		ifNotNil: [
			nspR := tg next: 'nspr'.
			bLines add:
				'  ' , nspR , ' = getelementptr inbounds i8, ptr %fp, i64 '
				, (fixedNargs * 8 + 24) printString ]
		ifNil: [
			| flpR flR shR naR na64R na8R spoR |
			flpR := tg next: 'flpr'.
			flR := tg next: 'flr'.
			shR := tg next: 'shr'.
			naR := tg next: 'nar'.
			na64R := tg next: 'na64r'.
			na8R := tg next: 'na8r'.
			spoR := tg next: 'spor'.
			nspR := tg next: 'nspr'.
			bLines add: '  ' , flpR , ' = getelementptr inbounds i8, ptr %fp, i64 -24'.
			bLines add: '  ' , flR , ' = load i32, ptr ' , flpR , ', align 4'.
			bLines add: '  ' , shR , ' = lshr i32 ' , flR , ', 8'.
			bLines add: '  ' , naR , ' = and i32 ' , shR , ', 255'.
			bLines add: '  ' , na64R , ' = zext i32 ' , naR , ' to i64'.
			bLines add: '  ' , na8R , ' = shl i64 ' , na64R , ', 3'.
			bLines add: '  ' , spoR , ' = add i64 ' , na8R , ', 24'.
			bLines add: '  ' , nspR , ' = getelementptr inbounds i8, ptr %fp, i64 ' , spoR ].
	cmpR := tg next: 'cmpr'.
	nmR := tg next: 'nmr'.
	bLines add: '  ' , cmpR , ' = getelementptr inbounds i8, ptr ' , cfpR , ', i64 -8'.
	bLines add: '  ' , nmR , ' = load i64, ptr ' , cmpR , ', align 8'.
	target = 'x86_64'
		ifTrue: [
			bLines add:
				'  call void asm sideeffect "retq", "{r13},{r12},{rbx},{r14},{rsi},~{memory}"(ptr %vm, ptr '
				, nspR , ', ptr ' , cfpR , ', i64 ' , retVal , ', i64 ' , nmR , ')' ]
		ifFalse: [
			bLines add:
				'  call void asm sideeffect "ret", "{x20},{x22},{x23},{x24},{x25},~{memory}"(ptr %vm, ptr '
				, nspR , ', ptr ' , cfpR , ', i64 ' , retVal , ', i64 ' , nmR , ')' ].
	bLines add: '  unreachable'.

	bLines add: lSlowChk , ':'.
	spCold := curSp.
	(hasTos and: [ (stencilName beginsWith: 'return_top_') not ]) ifTrue: [
		spCold := tg next: 'spfl'.
		bLines add: '  ' , spCold , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
		bLines add: '  store i64 ' , curTos , ', ptr ' , spCold , ', align 8' ].
	rcRet := tg next: 'rcret'.
	bLines add:
		'  ' , rcRet , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_cold(ptr %vm, ptr poison, ptr ' , spCold
		, ', ptr %fp, i64 ' , retVal , ', i64 %method)'.
	bLines add: '  ret i64 ' , rcRet.
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerReturningIntrinsic: name dst: dst args: args [

	name = 'vm_imm_slot' ifTrue: [
		fixedSlot
			ifNotNil: [ bLines add: '  ' , dst , ' = add i32 ' , fixedSlot printString , ', 0' ]
			ifNil: [
				LLVMPass2HoleHelpers
					emitImm32Into: bLines
					tg: tg
					target: target
					name: 'imm0'
					dst: dst ].
		^ self ].
	name = 'vm_imm_i32' ifTrue: [
		fixedFpOff
			ifNotNil: [ bLines add: '  ' , dst , ' = add i64 ' , fixedFpOff printString , ', 0' ]
			ifNil: [
				fixedSlot
					ifNotNil: [ bLines add: '  ' , dst , ' = add i64 ' , fixedSlot printString , ', 0' ]
					ifNil: [
						target = 'x86_64'
							ifTrue: [ bLines add: '  ' , dst , ' = ptrtoint ptr @__vm_imm_imm0 to i64' ]
							ifFalse: [
								| v32 |
								v32 := tg next: 'i32v'.
								bLines add: '  ' , v32 , ' = load i32, ptr @__vm_hole_imm0, align 4'.
								bLines add: '  ' , dst , ' = sext i32 ' , v32 , ' to i64' ] ] ].
		^ self ].
	name = 'vm_imm_i32_1' ifTrue: [
		target = 'x86_64'
			ifTrue: [ bLines add: '  ' , dst , ' = ptrtoint ptr @__vm_imm_imm1 to i64' ]
			ifFalse: [
				| v32 |
				v32 := tg next: 'i32v'.
				bLines add: '  ' , v32 , ' = load i32, ptr @__vm_hole_imm1, align 4'.
				bLines add: '  ' , dst , ' = sext i32 ' , v32 , ' to i64' ].
		^ self ].
	name = 'vm_imm_u8' ifTrue: [
		| offArg |
		offArg := args first asInteger.
		offArg = 1
			ifTrue: [
				fixedSlot
					ifNotNil: [ bLines add: '  ' , dst , ' = add i32 ' , fixedSlot printString , ', 0' ]
					ifNil: [
						LLVMPass2HoleHelpers
							emitImm32Into: bLines
							tg: tg
							target: target
							name: 'imm0'
							dst: dst ] ]
			ifFalse: [
				offArg = 2
					ifTrue: [
						LLVMPass2HoleHelpers
							emitImm32Into: bLines
							tg: tg
							target: target
							name: 'imm1'
							dst: dst ]
					ifFalse: [ self error: stencilName , ': unexpected vm_imm_u8(' , offArg printString , ')' ] ].
		^ self ].
	name = 'vm_stack_pop' ifTrue: [
		self emitPop: dst.
		^ self ].
	name = 'vm_stack_peek' ifTrue: [
		| depth memDepth p |
		depth := args first asInteger.
		(hasTos and: [ depth = 0 ])
			ifTrue: [ bLines add: '  ' , dst , ' = add i64 ' , curTos , ', 0' ]
			ifFalse: [
				memDepth := hasTos
					            ifTrue: [ depth - 1 ]
					            ifFalse: [ depth ].
				p := tg next: 'pk'.
				bLines add: '  ' , p , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , memDepth printString.
				bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8' ].
		^ self ].
	name = 'vm_stack_peek_dyn' ifTrue: [
		| idx64 p |
		self assertConsistent: hasTos not description: 'vm_stack_peek_dyn requires flushed stack'.
		idx64 := tg next: 'pkd'.
		p := tg next: 'pkp'.
		bLines add: '  ' , idx64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , p , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , idx64.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ self ].
	name = 'vm_get_receiver' ifTrue: [
		| p |
		p := tg next: 'rp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 -32'.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ self ].
	name = 'vm_get_method' ifTrue: [
		bLines add: '  ' , dst , ' = add i64 %method, 0'.
		^ self ].
	name = 'vm_read_method_header' ifTrue: [
		| mp hp |
		mp := tg next: 'mptr'.
		hp := tg next: 'mhp'.
		bLines add: '  ' , mp , ' = inttoptr i64 %method to ptr'.
		bLines add: '  ' , hp , ' = getelementptr inbounds i8, ptr ' , mp , ', i64 8'.
		bLines add: '  ' , dst , ' = load i64, ptr ' , hp , ', align 8'.
		^ self ].
	name = 'vm_read_literal' ifTrue: [
		| mp idx64 off off16 lp |
		mp := tg next: 'mptr'.
		idx64 := tg next: 'lidx'.
		off := tg next: 'loff'.
		off16 := tg next: 'loff16'.
		lp := tg next: 'lp'.
		bLines add: '  ' , mp , ' = inttoptr i64 %method to ptr'.
		bLines add: '  ' , idx64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , off , ' = shl i64 ' , idx64 , ', 3'.
		bLines add: '  ' , off16 , ' = add i64 ' , off , ', 16'.
		bLines add: '  ' , lp , ' = getelementptr inbounds i8, ptr ' , mp , ', i64 ' , off16.
		bLines add: '  ' , dst , ' = load i64, ptr ' , lp , ', align 8'.
		^ self ].
	name = 'vm_get_temp_fp_off' ifTrue: [
		| p |
		p := tg next: 'fpp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 ' , args first.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ self ].
	name = 'vm_get_temp_dyn' ifTrue: [
		| addr |
		addr := self emitDynTempAddr: args first.
		bLines add: '  ' , dst , ' = load i64, ptr ' , addr , ', align 8'.
		^ self ].
	name = 'vm_frame_has_context' ifTrue: [
		| p bv |
		p := tg next: 'hcp'.
		bv := tg next: 'hcb'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 -22'.
		bLines add: '  ' , bv , ' = load i8, ptr ' , p , ', align 1'.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ self ].
	name = 'vm_frame_context' ifTrue: [
		| p |
		p := tg next: 'ctxp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 -16'.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ self ].
	name = 'vm_nil' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offNil dst: dst into: bLines.
		^ self ].
	name = 'vm_true' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offTrue dst: dst into: bLines.
		^ self ].
	name = 'vm_false' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offFalse dst: dst into: bLines.
		^ self ].
	name = 'vm_hidden_roots' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offHiddenRoots dst: dst into: bLines.
		^ self ].
	name = 'vm_special_selector' ifTrue: [
		| sels spP i64 i16 off ep |
		sels := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offSplSels into: bLines.
		spP := tg next: 'splp'.
		i64 := tg next: 'spli'.
		i16 := tg next: 'spl16'.
		off := tg next: 'sploff'.
		ep := tg next: 'splep'.
		bLines add: '  ' , spP , ' = inttoptr i64 ' , sels , ' to ptr'.
		bLines add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , i16 , ' = shl i64 ' , i64 , ', 4'.
		bLines add: '  ' , off , ' = add i64 ' , i16 , ', 8'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , spP , ', i64 ' , off.
		bLines add: '  ' , dst , ' = load i64, ptr ' , ep , ', align 8'.
		^ self ].
	name = 'vm_special_nargs' ifTrue: [
		| sels spP i64 i16 off ep val sh |
		sels := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offSplSels into: bLines.
		spP := tg next: 'splp'.
		i64 := tg next: 'spli'.
		i16 := tg next: 'spl16'.
		off := tg next: 'sploff'.
		ep := tg next: 'splep'.
		val := tg next: 'splv'.
		sh := tg next: 'splsh'.
		bLines add: '  ' , spP , ' = inttoptr i64 ' , sels , ' to ptr'.
		bLines add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , i16 , ' = shl i64 ' , i64 , ', 4'.
		bLines add: '  ' , off , ' = add i64 ' , i16 , ', 16'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , spP , ', i64 ' , off.
		bLines add: '  ' , val , ' = load i64, ptr ' , ep , ', align 8'.
		bLines add: '  ' , sh , ' = lshr i64 ' , val , ', 3'.
		bLines add: '  ' , dst , ' = trunc i64 ' , sh , ' to i32'.
		^ self ].
	name = 'vm_at_cache_entry' ifTrue: [
		self lowerAtCacheEntryDst: dst args: args.
		^ self ].
	name = 'vm_needs_write_barrier' ifTrue: [
		self lowerNeedsWriteBarrierDst: dst args: args.
		^ self ].
	name = 'vm_point_header' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offPointHdr dst: dst into: bLines.
		^ self ].
	name = 'vm_alloc_eden_try' ifTrue: [
		self lowerAllocEdenTryDst: dst args: args.
		^ self ].
	name = 'vm_mem_ldq' ifTrue: [
		| bp ep |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , dst , ' = load i64, ptr ' , ep , ', align 8'.
		^ self ].
	name = 'vm_mem_ldw' ifTrue: [
		| bp ep |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , dst , ' = load i32, ptr ' , ep , ', align 4'.
		^ self ].
	name = 'vm_mem_ldbu' ifTrue: [
		| bp ep bv |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bv := tg next: 'bv'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , bv , ' = load i8, ptr ' , ep , ', align 1'.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ self ].
	(name = 'vm_try_fuse_push_one_add' or: [ name = 'vm_peek_next_op' ]) ifTrue: [
		bLines add: '  ' , dst , ' = add i32 0, 0'.
		^ self ].
	name = 'vm_has_tos' ifTrue: [
		bLines add: '  ' , dst , ' = add i32 ' , (hasTos
				 ifTrue: [ '1' ]
				 ifFalse: [ '0' ]) , ', 0'.
		^ self ].

	(self tryLowerTerminatingIntrinsic: name args: args) ifTrue: [ ^ self ].
	self error: 'Unhandled returning intrinsic in ' , stencilName , ': ' , name
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> lowerVoidIntrinsic: name args: args [

	name = 'vm_stack_push' ifTrue: [
		self emitPush: args first.
		^ self ].
	name = 'vm_stack_replace_top' ifTrue: [
		hasTos
			ifTrue: [ curTos := args first ]
			ifFalse: [
				| spNew |
				spNew := tg next: 'sp'.
				bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1'.
				curSp := spNew.
				curTos := args first.
				hasTos := true ].
		^ self ].
	name = 'vm_stack_drop' ifTrue: [
		self emitDrop: args first asInteger.
		^ self ].
	name = 'vm_stack_drop_dyn' ifTrue: [
		| cnt64 spNew |
		self assertConsistent: hasTos not description: 'vm_stack_drop_dyn requires flushed stack'.
		cnt64 := tg next: 'drpc'.
		spNew := tg next: 'sp'.
		bLines add: '  ' , cnt64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , cnt64.
		curSp := spNew.
		^ self ].
	name = 'vm_stack_flush' ifTrue: [
		self emitFlush.
		^ self ].
	name = 'vm_set_temp_fp_off' ifTrue: [
		| p |
		p := tg next: 'fpp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 ' , args first.
		bLines add: '  store i64 ' , args second , ', ptr ' , p , ', align 8'.
		^ self ].
	name = 'vm_mem_stq' ifTrue: [
		| bp ep |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  store i64 ' , args third , ', ptr ' , ep , ', align 8'.
		^ self ].
	name = 'vm_mem_stb' ifTrue: [
		| bp ep b8 |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		b8 := tg next: 'b8'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , b8 , ' = trunc i32 ' , args third , ' to i8'.
		bLines add: '  store i8 ' , b8 , ', ptr ' , ep , ', align 1'.
		^ self ].
	(self tryLowerTerminatingIntrinsic: name args: args) ifTrue: [ ^ self ].
	self error: 'Unhandled void intrinsic in ' , stencilName , ': ' , name
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> profMap: aDictionary [

	profMap := aDictionary
]

{ #category : 'private - cfg' }
LLVMPass2CanonicalLowerer >> rewritePhiPairsIn: line labelRemap: labelRemap [
	"Rewrite `[ <val>, %<plbl> ]` occurrences in a phi instruction line through labelRemap."

	| n idx |
	n := line size.
	idx := 1.
	^ String streamContents: [ :s |
		  [ idx <= n ] whileTrue: [
			  | ch |
			  ch := line at: idx.
			  ch == $[
				  ifFalse: [
					  s nextPut: ch.
					  idx := idx + 1 ]
				  ifTrue: [
					  | rbr matched |
					  rbr := line indexOf: $] startingAt: idx + 1.
					  matched := false.
					  rbr > 0 ifTrue: [
						  | comma |
						  comma := line indexOf: $, startingAt: idx + 1.
						  (comma > 0 and: [ comma < rbr ]) ifTrue: [
							  | vStart val pStart pEnd trailIdx |
							  vStart := idx + 1.
							  [ vStart < comma and: [ (line at: vStart) isSeparator ] ] whileTrue: [
								  vStart := vStart + 1 ].
							  vStart < comma ifTrue: [
								  val := line copyFrom: vStart to: comma - 1.
								  (val includes: $]) ifFalse: [
									  pStart := comma + 1.
									  [ pStart < rbr and: [ (line at: pStart) isSeparator ] ] whileTrue: [
										  pStart := pStart + 1 ].
									  (pStart < rbr and: [ (line at: pStart) == $% ]) ifTrue: [
										  pEnd := pStart + 1.
										  [ pEnd < rbr and: [ LLVMCanonicalModule isIrIdentChar: (line at: pEnd) ] ]
											  whileTrue: [ pEnd := pEnd + 1 ].
										  pEnd > (pStart + 1) ifTrue: [
											  trailIdx := pEnd.
											  [ trailIdx < rbr and: [ (line at: trailIdx) isSeparator ] ]
												  whileTrue: [ trailIdx := trailIdx + 1 ].
											  trailIdx = rbr ifTrue: [
												  | plbl mapped |
												  plbl := line copyFrom: pStart + 1 to: pEnd - 1.
												  mapped := labelRemap at: plbl ifAbsent: [ plbl ].
												  s
													  nextPutAll: '[ ';
													  nextPutAll: val;
													  nextPutAll: ', %';
													  nextPutAll: mapped;
													  nextPutAll: ' ]'.
												  idx := rbr + 1.
												  matched := true ] ] ] ] ] ] ].
					  matched ifFalse: [
						  s nextPut: $[.
						  idx := idx + 1 ] ] ] ]
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> splitColdGeneric: aBoolean [

	splitColdGeneric := aBoolean
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> stencilName: aString [

	stencilName := aString
]

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> target: aString [

	target := aString
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> tryLowerTerminatingIntrinsic: name args: args [

	name = 'vm_dispatch_next' ifTrue: [
		LLVMPass2HoleHelpers
			emitFallthroughInto: bLines
			tg: tg
			cc: ccStr
			sp: curSp
			tos: curTos
			hasTos: hasTos.
		terminated := true.
		^ true ].
	name = 'vm_branch_rel' ifTrue: [
		flushOnBranch ifTrue: [ self emitFlush ].
		LLVMPass2HoleHelpers
			emitJumpTargetInto: bLines
			tg: tg
			cc: ccStr
			sp: curSp
			tos: curTos
			hasTos: hasTos.
		terminated := true.
		^ true ].
	name = 'vm_branch_back_rel' ifTrue: [
		self lowerBranchBackRel.
		^ true ].
	name = 'vm_branch_if_true' ifTrue: [
		self lowerBranchIfBoolean: true cond: args first.
		^ true ].
	name = 'vm_branch_if_false' ifTrue: [
		self lowerBranchIfBoolean: false cond: args first.
		^ true ].
	name = 'vm_branch_cond_i1' ifTrue: [
		| cond32 isT lT lF |
		cond32 := args first.
		isT := tg next: 'bct'.
		lT := tg label: 'btake'.
		lF := tg label: 'bfall'.
		bLines add: '  ' , isT , ' = icmp ne i32 ' , cond32 , ', 0'.
		bLines add: '  br i1 ' , isT , ', label %' , lT , ', label %' , lF.
		bLines add: lT , ':'.
		LLVMPass2HoleHelpers
			emitJumpTargetInto: bLines
			tg: tg
			cc: ccStr
			sp: curSp
			tos: '0'
			hasTos: false.
		bLines add: lF , ':'.
		LLVMPass2HoleHelpers
			emitFallthroughInto: bLines
			tg: tg
			cc: ccStr
			sp: curSp
			tos: '0'
			hasTos: false.
		terminated := true.
		^ true ].
	name = 'vm_cmp_branch_or_push' ifTrue: [
		| cond32 isT tv fv bv |
		cond32 := args first.
		isT := tg next: 'cmpt'.
		tv := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offTrue into: bLines.
		fv := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offFalse into: bLines.
		bv := tg next: 'cmpbv'.
		bLines add: '  ' , isT , ' = icmp ne i32 ' , cond32 , ', 0'.
		bLines add: '  ' , bv , ' = select i1 ' , isT , ', i64 ' , tv , ', i64 ' , fv.
		self emitPush: bv.
		LLVMPass2HoleHelpers
			emitFallthroughInto: bLines
			tg: tg
			cc: ccStr
			sp: curSp
			tos: curTos
			hasTos: hasTos.
		terminated := true.
		^ true ].
	name = 'vm_send_pic' ifTrue: [
		LLVMPass2HoleHelpers
			emitSendPicInto: bLines
			tg: tg
			cc: ccStr
			target: target
			curSp: curSp
			curTos: curTos
			hasTos: hasTos
			nargsArg: args first
			isSpecial: false.
		terminated := true.
		^ true ].
	name = 'vm_send_pic_special' ifTrue: [
		LLVMPass2HoleHelpers
			emitSendPicInto: bLines
			tg: tg
			cc: ccStr
			target: target
			curSp: curSp
			curTos: curTos
			hasTos: hasTos
			nargsArg: args first
			isSpecial: true.
		terminated := true.
		^ true ].
	name = 'vm_send_selector' ifTrue: [
		| selV nargsS callerIp |
		selV := args first.
		nargsS := args second.
		self emitFlush.
		callerIp := LLVMPass2HoleHelpers
			            emitCurIpInto: bLines
			            tg: tg
			            target: target
			            holeName: 'caller_ip_off'.
		(#( '0' '1' '2' ) includes: nargsS)
			ifTrue: [
				LLVMPass2HoleHelpers
					emitIndirectTailThunkInto: bLines
					tg: tg
					cc: ccStr
					thunkHole: '@__vm_hole_send_' , nargsS
					ip: callerIp
					sp: curSp
					fp: '%fp'
					tos: selV
					method: '%method' ]
			ifFalse: [
				| acp na64 |
				acp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offArgcP into: bLines.
				na64 := tg next: 'na64'.
				bLines add: '  ' , na64 , ' = zext i32 ' , nargsS , ' to i64'.
				bLines add: '  store i64 ' , na64 , ', ptr ' , acp , ', align 8'.
				LLVMPass2HoleHelpers
					emitIndirectTailThunkInto: bLines
					tg: tg
					cc: ccStr
					thunkHole: '@__vm_hole_send_dyn'
					ip: callerIp
					sp: curSp
					fp: '%fp'
					tos: selV
					method: '%method' ].
		terminated := true.
		^ true ].
	name = 'vm_send_super' ifTrue: [
		| selV supTag nargsS callerIp acp na64 stp st64 |
		selV := args first.
		supTag := args second.
		nargsS := args third.
		self emitFlush.
		callerIp := LLVMPass2HoleHelpers
			            emitCurIpInto: bLines
			            tg: tg
			            target: target
			            holeName: 'caller_ip_off'.
		acp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offArgcP into: bLines.
		na64 := tg next: 'na64'.
		bLines add: '  ' , na64 , ' = zext i32 ' , nargsS , ' to i64'.
		bLines add: '  store i64 ' , na64 , ', ptr ' , acp , ', align 8'.
		stp := tg next: 'stgp'.
		st64 := tg next: 'stg64'.
		bLines add:
			'  ' , stp , ' = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offOutTos printString.
		bLines add: '  ' , st64 , ' = zext i32 ' , supTag , ' to i64'.
		bLines add: '  store i64 ' , st64 , ', ptr ' , stp , ', align 8'.
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: '@__vm_hole_send_super'
			ip: callerIp
			sp: curSp
			fp: '%fp'
			tos: selV
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_send_closure_value' ifTrue: [
		| nargsS callerIp |
		nargsS := args first.
		self emitFlush.
		callerIp := LLVMPass2HoleHelpers
			            emitCurIpInto: bLines
			            tg: tg
			            target: target
			            holeName: 'caller_ip_off'.
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: '@__vm_hole_closure_' , nargsS
			ip: callerIp
			sp: curSp
			fp: '%fp'
			tos: '0'
			method: '%method'.
		terminated := true.
		^ true ].
	(name = 'vm_return_method' or: [ name = 'vm_return_block' ]) ifTrue: [
		self lowerReturnWithValue: args first.
		^ true ].
	name = 'vm_cold_generic' ifTrue: [
		splitColdGeneric
			ifTrue: [
				| rc tosArg |
				self
					assertConsistent: hasTos == (inTos = 1)
					description: 'split_cold_generic requires unmodified TOS state'.
				rc := tg next: 'rcg'.
				tosArg := hasTos
					          ifTrue: [ curTos ]
					          ifFalse: [ 'poison' ].
				bLines add:
					'  ' , rc , ' = musttail call ' , ccStr
					, 'i64 @__vm_hole_cold(ptr %vm, ptr poison, ptr ' , curSp
					, ', ptr %fp, i64 ' , tosArg , ', i64 %method)'.
				bLines add: '  ret i64 ' , rc ]
			ifFalse: [
				| cip th |
				cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
				th := hasTos
					      ifTrue: [ '@__vm_hole_thunk_generic_s1' ]
					      ifFalse: [ '@__vm_hole_thunk_generic_s0' ].
				LLVMPass2HoleHelpers
					emitIndirectTailThunkInto: bLines
					tg: tg
					cc: ccStr
					thunkHole: th
					ip: cip
					sp: curSp
					fp: '%fp'
					tos: (hasTos
							 ifTrue: [ curTos ]
							 ifFalse: [ '0' ])
					method: '%method' ].
		terminated := true.
		^ true ].
	name = 'vm_cold_arith_mixed' ifTrue: [
		| cip th |
		cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
		th := hasTos
			      ifTrue: [ '@__vm_hole_thunk_arith_mixed_s1' ]
			      ifFalse: [ '@__vm_hole_thunk_arith_mixed_s0' ].
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: th
			ip: cip
			sp: curSp
			fp: '%fp'
			tos: (hasTos
					 ifTrue: [ curTos ]
					 ifFalse: [ '0' ])
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_cold_float_box' ifTrue: [
		| cip bits |
		self assertConsistent: hasTos not description: 'vm_cold_float_box requires flushed stack'.
		cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
		bits := tg next: 'fbits'.
		bLines add: '  ' , bits , ' = bitcast double ' , args first , ' to i64'.
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: '@__vm_hole_thunk_float_box'
			ip: cip
			sp: curSp
			fp: '%fp'
			tos: bits
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_cold_marry_this_context' ifTrue: [
		self emitFlush.
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: '@__vm_hole_thunk_marry_this_context'
			ip: '@__vm_hole_next_pc'
			sp: curSp
			fp: '%fp'
			tos: '0'
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_cold_marry_for_closure' ifTrue: [
		| nc64 thFcl |
		self emitFlush.
		nc64 := tg next: 'nc64'.
		bLines add: '  ' , nc64 , ' = zext i32 ' , args first , ' to i64'.
		thFcl := inTos = 1
			         ifTrue: [ '@__vm_hole_thunk_marry_fcl_s1' ]
			         ifFalse: [ '@__vm_hole_thunk_marry_fcl_s0' ].
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: thFcl
			ip: '@__vm_hole_self'
			sp: curSp
			fp: '%fp'
			tos: nc64
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_cold_context_ivar' ifTrue: [
		| cip pNpc i64 |
		self emitFlush.
		cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
		pNpc := tg next: 'pnpc'.
		bLines add:
			'  ' , pNpc , ' = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr0 printString.
		bLines add: '  store ptr @__vm_hole_next_pc, ptr ' , pNpc , ', align 8'.
		i64 := tg next: 'ci64'.
		bLines add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64'.
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: '@__vm_hole_thunk_context_ivar'
			ip: cip
			sp: curSp
			fp: '%fp'
			tos: i64
			method: '%method'.
		terminated := true.
		^ true ].
	^ false
]

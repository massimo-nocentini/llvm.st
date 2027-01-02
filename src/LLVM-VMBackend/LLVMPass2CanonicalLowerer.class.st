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
	#superclass : 'LLVMNativeFunctionLowerer',
	#instVars : [
		'stencilName',
		'ccStr',
		'target',
		'fixedSlot',
		'fixedFpOff',
		'fixedNargs',
		'flushOnBranch',
		'splitColdGeneric'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'accessing' }
LLVMPass2CanonicalLowerer >> ccStr: aString [

	ccStr := aString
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

{ #category : 'initialization' }
LLVMPass2CanonicalLowerer >> initialize [

	super initialize.
	flushOnBranch := false.
	splitColdGeneric := false.
	terminatingSet := LLVMHotStateOffsets pass2TerminatingIntrinsics
]

{ #category : 'lowering' }
LLVMPass2CanonicalLowerer >> lower [

	| extraAttrs out |
	extraAttrs := ((stencilName beginsWith: 'push_full_closure_') or: [
		               stencilName beginsWith: 'push_new_array_' ])
		              ifTrue: [ ' optsize' ]
		              ifFalse: [ '' ].
	out := self lowerBlocksWithPrefix: 'st_' , stencilName , '_'.
	out addFirst:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind'
		, extraAttrs , ' {'.
	out add: '}'.
	^ String lf join: out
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
LLVMPass2CanonicalLowerer >> tryLowerOwnReturningIntrinsic: name dst: dst args: args [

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
		^ true ].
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
		^ true ].
	name = 'vm_imm_i32_1' ifTrue: [
		target = 'x86_64'
			ifTrue: [ bLines add: '  ' , dst , ' = ptrtoint ptr @__vm_imm_imm1 to i64' ]
			ifFalse: [
				| v32 |
				v32 := tg next: 'i32v'.
				bLines add: '  ' , v32 , ' = load i32, ptr @__vm_hole_imm1, align 4'.
				bLines add: '  ' , dst , ' = sext i32 ' , v32 , ' to i64' ].
		^ true ].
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
		^ true ].
	name = 'vm_get_temp_fp_off' ifTrue: [
		| p |
		p := tg next: 'fpp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 ' , args first.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ true ].
	(name = 'vm_try_fuse_push_one_add' or: [ name = 'vm_peek_next_op' ]) ifTrue: [
		bLines add: '  ' , dst , ' = add i32 0, 0'.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMPass2CanonicalLowerer >> tryLowerOwnVoidIntrinsic: name args: args [

	name = 'vm_set_temp_fp_off' ifTrue: [
		| p |
		p := tg next: 'fpp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 ' , args first.
		bLines add: '  store i64 ' , args second , ', ptr ' , p , ', align 8'.
		^ true ].
	^ false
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

{ #category : 'private - cfg' }
LLVMPass2CanonicalLowerer >> unitName [

	^ stencilName
]

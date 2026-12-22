"
Specialized Pass 2 Copy-and-Patch Entry-1 callee prologues, prologue cold
overflow stub, 4-way Polymorphic Inline Cache (PIC) cold companions, SmallInt
0-arg fast PIC send, monomorphic hardware-RSB super send PICs + cold companions,
and fused pushIvar + 0-arg PIC send stencils (`x86_64` and `aarch64`).
"
Class {
	#name : 'LLVMPass2PicAndPrologueStencils',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'emitting' }
LLVMPass2PicAndPrologueStencils class >> emitFusedPushIvarSendPic0StencilNamed: stencilName callingConvention: ccStr target: target inTos: inTos [
	"Fused pushIvar(0..15) + 0-arg PIC send (`self ivar msg`): eliminates intermediate
	 stack traffic and stencil boundary on OpalCompiler's hottest ivar->unary-send idiom!"

	| tg bLines curSp pSelf selfV selfP off64 pIv ivV |
	tg := LLVMTempNameGenerator prefix: 'fisp_' , stencilName , '_'.
	bLines := OrderedCollection with:
		          'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		          , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	inTos = 1
		ifTrue: [
			curSp := tg next: 'spf'.
			bLines add: '  ' , curSp , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
			bLines add: '  store i64 %tos, ptr ' , curSp , ', align 8' ]
		ifFalse: [ curSp := '%sp' ].
	pSelf := tg next: 'pself'.
	selfV := tg next: 'self'.
	selfP := tg next: 'selfp'.
	off64 := LLVMPass2HoleHelpers
		         emitImm64NonnegInto: bLines
		         tg: tg
		         target: target
		         name: 'imm0'.
	pIv := tg next: 'piv'.
	ivV := tg next: 'iv'.
	bLines add: '  ' , pSelf , ' = getelementptr inbounds i8, ptr %fp, i64 -32'.
	bLines add: '  ' , selfV , ' = load i64, ptr ' , pSelf , ', align 8'.
	bLines add: '  ' , selfP , ' = inttoptr i64 ' , selfV , ' to ptr'.
	bLines add: '  ' , pIv , ' = getelementptr inbounds i8, ptr ' , selfP , ', i64 ' , off64.
	bLines add: '  ' , ivV , ' = load i64, ptr ' , pIv , ', align 8'.
	LLVMPass2HoleHelpers
		emitSendPicInto: bLines
		tg: tg
		cc: ccStr
		target: target
		curSp: curSp
		curTos: ivV
		hasTos: true
		nargsArg: '0'
		isSpecial: false.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'private' }
LLVMPass2PicAndPrologueStencils class >> emitLoadSelectorPrefix: pfx isSpecial: isSpecialBoolean target: target tg: tg into: bLines [

	| sels spP sidx64 s16 soff sep sv mpM loff64 lp |
	isSpecialBoolean ifTrue: [
		sels := tg
			        emitLoadVmFieldType: 'i64'
			        offset: LLVMHotStateOffsets offSplSels
			        into: bLines.
		spP := tg next: pfx , 'sp'.
		sidx64 := LLVMPass2HoleHelpers
			          emitImm64NonnegInto: bLines
			          tg: tg
			          target: target
			          name: 'lit_off'.
		s16 := tg next: pfx , 's16'.
		soff := tg next: pfx , 'so'.
		sep := tg next: pfx , 'sep'.
		sv := tg next: pfx , 'sel'.
		bLines add: '  ' , spP , ' = inttoptr i64 ' , sels , ' to ptr'.
		bLines add: '  ' , s16 , ' = shl i64 ' , sidx64 , ', 4'.
		bLines add: '  ' , soff , ' = add i64 ' , s16 , ', 8'.
		bLines add: '  ' , sep , ' = getelementptr inbounds i8, ptr ' , spP , ', i64 ' , soff.
		bLines add: '  ' , sv , ' = load i64, ptr ' , sep , ', align 8'.
		^ sv ].
	mpM := tg next: pfx , 'mp'.
	loff64 := LLVMPass2HoleHelpers
		          emitImm64NonnegInto: bLines
		          tg: tg
		          target: target
		          name: 'lit_off'.
	lp := tg next: pfx , 'lp'.
	sv := tg next: pfx , 'sel'.
	bLines add: '  ' , mpM , ' = inttoptr i64 %method to ptr'.
	bLines add: '  ' , lp , ' = getelementptr inbounds i8, ptr ' , mpM , ', i64 ' , loff64.
	bLines add: '  ' , sv , ' = load i64, ptr ' , lp , ', align 8'.
	^ sv
]

{ #category : 'emitting' }
LLVMPass2PicAndPrologueStencils class >> emitPrologueColdStencilCallingConvention: ccStr target: target [

	| tg bLines newIp |
	tg := LLVMTempNameGenerator prefix: 'pro_cold_'.
	bLines := OrderedCollection with:
		          'define dso_local ' , ccStr
		          , 'i64 @stencil_jit_prologue_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	newIp := LLVMPass2HoleHelpers
		         emitCurIpInto: bLines
		         tg: tg
		         target: target
		         holeName: 'cur_ip_off'.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_overflow'
		ip: newIp
		sp: '%sp'
		fp: '%fp'
		tos: '0'
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'private' }
LLVMPass2PicAndPrologueStencils class >> emitPrologueNilsForFixedNn: fixedNn sp1: sp1 nilV: nilV target: target tg: tg into: bLines [

	| pk sp2 nn lNloop lAnils lEnt ni spL spL1 niDec nMore |
	fixedNn = 0 ifTrue: [ ^ sp1 ].
	fixedNn ifNotNil: [
		1 to: fixedNn do: [ :k |
			pk := tg next: 'n' , k printString.
			bLines add:
				'  ' , pk , ' = getelementptr inbounds i64, ptr ' , sp1
				, ', i64 -' , k printString.
			bLines add: '  store i64 ' , nilV , ', ptr ' , pk , ', align 8' ].
		sp2 := tg next: 'sp2'.
		bLines add:
			'  ' , sp2 , ' = getelementptr inbounds i64, ptr ' , sp1
			, ', i64 -' , fixedNn printString.
		^ sp2 ].
	nn := LLVMPass2HoleHelpers
		      emitImm32Into: bLines
		      tg: tg
		      target: target
		      name: 'imm1'.
	lNloop := tg label: 'nloop'.
	lAnils := tg label: 'anils'.
	lEnt := tg label: 'nent'.
	bLines add: '  br label %' , lEnt.
	bLines add: lEnt , ':'.
	bLines add: '  br label %' , lNloop.
	bLines add: lNloop , ':'.
	ni := tg next: 'ni'.
	spL := tg next: 'spl'.
	spL1 := tg next: 'spl1'.
	niDec := tg next: 'nidec'.
	nMore := tg next: 'nmore'.
	bLines add:
		'  ' , ni , ' = phi i32 [ ' , nn , ', %' , lEnt , ' ], [ '
		, niDec , ', %' , lNloop , ' ]'.
	bLines add:
		'  ' , spL , ' = phi ptr [ ' , sp1 , ', %' , lEnt , ' ], [ '
		, spL1 , ', %' , lNloop , ' ]'.
	bLines add:
		'  ' , spL1 , ' = getelementptr inbounds i64, ptr ' , spL
		, ', i64 -1'.
	bLines add: '  store i64 ' , nilV , ', ptr ' , spL1 , ', align 8'.
	bLines add: '  ' , niDec , ' = add i32 ' , ni , ', -1'.
	bLines add: '  ' , nMore , ' = icmp ne i32 ' , niDec , ', 0'.
	bLines add:
		'  br i1 ' , nMore , ', label %' , lNloop , ', label %'
		, lAnils , ', !llvm.loop !2'.
	bLines add: lAnils , ':'.
	^ spL1
]

{ #category : 'emitting' }
LLVMPass2PicAndPrologueStencils class >> emitPrologueStencilNamed: stencilName callingConvention: ccStr target: target fixedNa: fixedNa fixedNn: fixedNn [
	"Emit specialized Entry-1 callee fast prologue stencil.
	 Pushes the exact 6-word StackPage frame + compile-time-known nil temps, checks
	 stackLimit, and falls straight through into Entry 0 (PC 0 of the method)."

	| tg bLines nilV spR spBase sp1 f40 f32 f24 f16 f8 fl64 sp2 limP lim ovf lOvf lGo rOv rGo |
	tg := LLVMTempNameGenerator prefix: 'pro_' , stencilName , '_'.
	bLines := OrderedCollection with:
		          'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		          , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	nilV := tg
		        emitLoadVmFieldType: 'i64'
		        offset: LLVMHotStateOffsets offNil
		        into: bLines.

	fixedNa = 0
		ifTrue: [
			spR := tg next: 'spr'.
			bLines add: '  ' , spR , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
			bLines add: '  store i64 %tos, ptr ' , spR , ', align 8'.
			spBase := spR ]
		ifFalse: [ spBase := '%sp' ].

	sp1 := tg next: 'sp1'.
	f40 := tg next: 'f40'.
	f32 := tg next: 'f32'.
	f24 := tg next: 'f24'.
	f16 := tg next: 'f16'.
	f8 := tg next: 'f8'.
	bLines add: '  ' , sp1 , ' = getelementptr inbounds i8, ptr ' , spBase , ', i64 -48'.
	bLines add: '  ' , f40 , ' = getelementptr inbounds i8, ptr ' , sp1 , ', i64 40'.
	bLines add: '  store ptr %ip, ptr ' , f40 , ', align 8'.
	bLines add: '  ' , f32 , ' = getelementptr inbounds i8, ptr ' , sp1 , ', i64 32'.
	bLines add: '  store ptr %fp, ptr ' , f32 , ', align 8'.
	bLines add: '  ' , f24 , ' = getelementptr inbounds i8, ptr ' , sp1 , ', i64 24'.
	bLines add: '  store i64 %method, ptr ' , f24 , ', align 8'.
	bLines add: '  ' , f16 , ' = getelementptr inbounds i8, ptr ' , sp1 , ', i64 16'.
	bLines add: '  store i64 ' , nilV , ', ptr ' , f16 , ', align 8'.
	bLines add: '  ' , f8 , ' = getelementptr inbounds i8, ptr ' , sp1 , ', i64 8'.
	fixedNa
		ifNotNil: [
			bLines add:
				'  store i64 ' , (1 bitOr: (fixedNa bitShift: 8)) printString
				, ', ptr ' , f8 , ', align 8' ]
		ifNil: [
			fl64 := LLVMPass2HoleHelpers
				        emitImm64NonnegInto: bLines
				        tg: tg
				        target: target
				        name: 'imm0'.
			bLines add: '  store i64 ' , fl64 , ', ptr ' , f8 , ', align 8' ].
	bLines add: '  store i64 %tos, ptr ' , sp1 , ', align 8'.

	sp2 := self
		       emitPrologueNilsForFixedNn: fixedNn
		       sp1: sp1
		       nilV: nilV
		       target: target
		       tg: tg
		       into: bLines.

	limP := tg
		        emitLoadVmFieldType: 'ptr'
		        offset: LLVMHotStateOffsets offStackLimP
		        into: bLines.
	lim := tg next: 'lim'.
	ovf := tg next: 'ovf'.
	lOvf := tg label: 'ovf'.
	lGo := tg label: 'go'.
	bLines add: '  ' , lim , ' = load volatile ptr, ptr ' , limP , ', align 8'.
	bLines add: '  ' , ovf , ' = icmp ult ptr ' , sp2 , ', ' , lim.
	bLines add: '  br i1 ' , ovf , ', label %' , lOvf , ', label %' , lGo , ', !prof !1'.

	bLines add: lOvf , ':'.
	rOv := tg next: 'rov'.
	bLines add:
		'  ' , rOv , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_cold(ptr %vm, ptr poison, ptr ' , sp2 , ', ptr '
		, f32 , ', i64 poison, i64 %method)'.
	bLines add: '  ret i64 ' , rOv.

	bLines add: lGo , ':'.
	rGo := tg next: 'rgo'.
	bLines add:
		'  ' , rGo , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , sp2
		, ', ptr ' , f32 , ', i64 %tos, i64 %method)'.
	bLines add: '  ret i64 ' , rGo.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2PicAndPrologueStencils class >> emitSendPic0SmiS1StencilCallingConvention: ccStr target: target [
	"Ultra-lean 0-arg PIC send when %tos is statically guaranteed SmallInt (classTag == 1).
	 Falls back to send_pic_0_cold if Way 0 is empty or holds another class."

	| tg bLines tos32 smiB notSmi c0 c0M1 missM h0 lHit0 lCold cip0 pCm0 cm0 pEnt0 ft0 rsb rc |
	tg := LLVMTempNameGenerator prefix: 'picsmi_'.
	bLines := OrderedCollection with:
		          'define dso_local ' , ccStr
		          , 'i64 @stencil_send_pic_0_smi_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.

	tos32 := tg next: 't32'.
	smiB := tg next: 'smib'.
	notSmi := tg next: 'nsmi'.
	c0 := tg next: 'c0'.
	c0M1 := tg next: 'c0m1'.
	missM := tg next: 'missm'.
	h0 := tg next: 'h0'.
	lHit0 := tg label: 'hit0'.
	lCold := tg label: 'cold'.
	bLines add: '  ' , tos32 , ' = trunc i64 %tos to i32'.
	bLines add: '  ' , smiB , ' = and i32 ' , tos32 , ', 1'.
	bLines add: '  ' , notSmi , ' = xor i32 ' , smiB , ', 1'.
	bLines add: '  ' , c0 , ' = load i32, ptr @__vm_hole_pic0, align 4'.
	bLines add: '  ' , c0M1 , ' = sub i32 ' , c0 , ', 1'.
	bLines add: '  ' , missM , ' = or i32 ' , c0M1 , ', ' , notSmi.
	bLines add: '  ' , h0 , ' = icmp eq i32 ' , missM , ', 0'.
	bLines add: '  br i1 ' , h0 , ', label %' , lHit0 , ', label %' , lCold , ', !prof !0'.

	bLines add: lHit0 , ':'.
	cip0 := LLVMPass2HoleHelpers
		        emitCurIpInto: bLines
		        tg: tg
		        target: target
		        holeName: 'caller_ip_off'.
	pCm0 := tg next: 'pcm0'.
	cm0 := tg next: 'cm0'.
	pEnt0 := tg next: 'pent0'.
	ft0 := tg next: 'ft0'.
	bLines add: '  ' , pCm0 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 8'.
	bLines add: '  ' , cm0 , ' = load i64, ptr ' , pCm0 , ', align 8'.
	bLines add: '  ' , pEnt0 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 16'.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: pEnt0
		       cip: cip0
		       curSp: '%sp'
		       rcvr: '%tos'
		       cm: cm0.
	bLines add:
		'  ' , ft0 , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 ' , ft0.

	bLines add: lCold , ':'.
	rc := tg next: 'rcold'.
	bLines add:
		'  ' , rc , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'.
	bLines add: '  ret i64 ' , rc.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'private' }
LLVMPass2PicAndPrologueStencils class >> emitSendPicColdHitAndMissWithLabels: labels ways: ways rtag: rtag c3: c3 fixedNargs: fixedNargs isSpecial: isSpecialBoolean callingConvention: ccStr target: target tg: tg into: bLines [

	| lHit lCall lChkMega lMega lMiss useMega slotP pCm1 cm1 pEnt1 isFull selMg pMs0 rtMg64 pMs1 cmCall pentCall cip1 ft1 rsb |
	lHit := labels at: 4.
	lCall := labels at: 5.
	lChkMega := labels at: 6.
	lMega := labels at: 7.
	lMiss := labels at: 8.
	useMega := #( 0 1 2 ) includes: fixedNargs.

	bLines add: lHit , ':'.
	slotP := tg next: 'slotp'.
	pCm1 := tg next: 'pcm1'.
	cm1 := tg next: 'cm1'.
	pEnt1 := tg next: 'pent1'.
	bLines add:
		'  ' , slotP , ' = phi ptr [ ' , (ways at: 1) , ', %' , (labels at: 1)
		, ' ], [ ' , (ways at: 2) , ', %' , (labels at: 2) , ' ], [ '
		, (ways at: 3) , ', %' , (labels at: 3) , ' ]'.
	bLines add: '  ' , pCm1 , ' = getelementptr inbounds i8, ptr ' , slotP , ', i64 8'.
	bLines add: '  ' , cm1 , ' = load i64, ptr ' , pCm1 , ', align 8'.
	bLines add: '  ' , pEnt1 , ' = getelementptr inbounds i8, ptr ' , slotP , ', i64 16'.
	useMega
		ifTrue: [
			bLines add: '  br label %' , lCall.

			bLines add: lChkMega , ':'.
			isFull := tg next: 'isfull'.
			bLines add: '  ' , isFull , ' = icmp ne i32 ' , c3 , ', 0'.
			bLines add: '  br i1 ' , isFull , ', label %' , lMega , ', label %' , lMiss , ', !prof !0'.

			bLines add: lMega , ':'.
			selMg := self
				         emitLoadSelectorPrefix: 'mg'
				         isSpecial: isSpecialBoolean
				         target: target
				         tg: tg
				         into: bLines.
			pMs0 := tg next: 'pms0'.
			rtMg64 := tg next: 'rtmg'.
			pMs1 := tg next: 'pms1'.
			bLines add:
				'  ' , pMs0 , ' = getelementptr inbounds i8, ptr %vm, i64 '
				, LLVMHotStateOffsets offJitScr0 printString.
			bLines add: '  ' , rtMg64 , ' = zext i32 ' , rtag , ' to i64'.
			bLines add: '  store i64 ' , rtMg64 , ', ptr ' , pMs0 , ', align 8'.
			bLines add:
				'  ' , pMs1 , ' = getelementptr inbounds i8, ptr %vm, i64 '
				, LLVMHotStateOffsets offJitScr1 printString.
			bLines add: '  store ptr @__vm_hole_pic0, ptr ' , pMs1 , ', align 8'.
			bLines add: '  br label %' , lCall.

			bLines add: lCall , ':'.
			cmCall := tg next: 'cmc'.
			pentCall := tg next: 'pentc'.
			bLines add:
				'  ' , cmCall , ' = phi i64 [ ' , cm1 , ', %' , lHit , ' ], [ '
				, selMg , ', %' , lMega , ' ]'.
			bLines add:
				'  ' , pentCall , ' = phi ptr [ ' , pEnt1 , ', %' , lHit
				, ' ], [ @__vm_hole_thunk_mega_send_' , fixedNargs printString
				, ', %' , lMega , ' ]' ]
		ifFalse: [
			cmCall := cm1.
			pentCall := pEnt1 ].

	cip1 := LLVMPass2HoleHelpers
		        emitCurIpInto: bLines
		        tg: tg
		        target: target
		        holeName: 'caller_ip_off'.
	ft1 := tg next: 'ft1'.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: pentCall
		       cip: cip1
		       curSp: '%sp'
		       rcvr: '%tos'
		       cm: cmCall
		       indirectReg: true.
	bLines add:
		'  ' , ft1 , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 ' , ft1.

	self
		emitSendPicColdMissLabel: lMiss
		rtag: rtag
		fixedNargs: fixedNargs
		isSpecial: isSpecialBoolean
		callingConvention: ccStr
		target: target
		tg: tg
		into: bLines
]

{ #category : 'private' }
LLVMPass2PicAndPrologueStencils class >> emitSendPicColdMissLabel: lMiss rtag: rtag fixedNargs: fixedNargs isSpecial: isSpecialBoolean callingConvention: ccStr target: target tg: tg into: bLines [

	| spMiss callerIpM sel pS0 rtag64 pS1 acp na64 |
	bLines add: lMiss , ':'.
	spMiss := '%sp'.
	fixedNargs = 0 ifTrue: [
		spMiss := tg next: 'spm'.
		bLines add: '  ' , spMiss , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
		bLines add: '  store i64 %tos, ptr ' , spMiss , ', align 8' ].
	callerIpM := LLVMPass2HoleHelpers
		             emitCurIpInto: bLines
		             tg: tg
		             target: target
		             holeName: 'caller_ip_off'.
	sel := self
		       emitLoadSelectorPrefix: 'ms'
		       isSpecial: isSpecialBoolean
		       target: target
		       tg: tg
		       into: bLines.
	pS0 := tg next: 'ps0'.
	rtag64 := tg next: 'rt64'.
	pS1 := tg next: 'ps1'.
	acp := tg
		       emitLoadVmFieldType: 'ptr'
		       offset: LLVMHotStateOffsets offArgcP
		       into: bLines.
	bLines add:
		'  ' , pS0 , ' = getelementptr inbounds i8, ptr %vm, i64 '
		, LLVMHotStateOffsets offJitScr0 printString.
	bLines add: '  ' , rtag64 , ' = zext i32 ' , rtag , ' to i64'.
	bLines add: '  store i64 ' , rtag64 , ', ptr ' , pS0 , ', align 8'.
	bLines add:
		'  ' , pS1 , ' = getelementptr inbounds i8, ptr %vm, i64 '
		, LLVMHotStateOffsets offJitScr1 printString.
	bLines add: '  store ptr @__vm_hole_pic0, ptr ' , pS1 , ', align 8'.
	fixedNargs
		ifNotNil: [
			bLines add:
				'  store i64 ' , fixedNargs printString , ', ptr ' , acp
				, ', align 8' ]
		ifNil: [
			na64 := LLVMPass2HoleHelpers
				        emitImm64NonnegInto: bLines
				        tg: tg
				        target: target
				        name: 'imm0'.
			bLines add: '  store i64 ' , na64 , ', ptr ' , acp , ', align 8' ].
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_pic_miss'
		ip: callerIpM
		sp: spMiss
		fp: '%fp'
		tos: sel
		method: '%method'
]

{ #category : 'emitting' }
LLVMPass2PicAndPrologueStencils class >> emitSendPicColdStencilNamed: stencilName callingConvention: ccStr target: target fixedNargs: fixedNargs isSpecial: isSpecialBoolean [
	"Cold companion for send_pic_* (x86_64 & aarch64): probes Ways 1..3 (4-way PIC)
	 converging to ONE shared RSB call block, else calls thunk_pic_miss."

	| tg bLines tag tag32 isImm lPtr labels useMega rp rh rci rtag s1 c1 h1 s2 c2 h2 s3 c3 h3 |
	tg := LLVMTempNameGenerator prefix: 'picc_' , stencilName , '_'.
	bLines := OrderedCollection with:
		          'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		          , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.

	tag := tg next: 'tag'.
	tag32 := tg next: 'tag32'.
	isImm := tg next: 'isimm'.
	lPtr := tg label: 'pptr'.
	labels := {
		          (tg label: 'pw1').
		          (tg label: 'pw2').
		          (tg label: 'pw3').
		          (tg label: 'phit').
		          (tg label: 'pcall').
		          (tg label: 'pchkm').
		          (tg label: 'pmega').
		          (tg label: 'pmiss') }.
	useMega := #( 0 1 2 ) includes: fixedNargs.
	bLines add: '  ' , tag , ' = and i64 %tos, 7'.
	bLines add: '  ' , tag32 , ' = trunc i64 ' , tag , ' to i32'.
	bLines add: '  ' , isImm , ' = icmp ne i64 ' , tag , ', 0'.
	bLines add: '  br i1 ' , isImm , ', label %' , (labels at: 1) , ', label %' , lPtr.
	bLines add: lPtr , ':'.
	rp := tg next: 'rp'.
	rh := tg next: 'rh'.
	rci := tg next: 'rci'.
	bLines add: '  ' , rp , ' = inttoptr i64 %tos to ptr'.
	bLines add: '  ' , rh , ' = load i32, ptr ' , rp , ', align 4'.
	bLines add: '  ' , rci , ' = and i32 ' , rh , ', 4194303'.
	bLines add: '  br label %' , (labels at: 1).

	bLines add: (labels at: 1) , ':'.
	rtag := tg next: 'rtag'.
	s1 := tg next: 's1'.
	c1 := tg next: 'c1'.
	h1 := tg next: 'h1'.
	bLines add: '  ' , rtag , ' = phi i32 [ ' , tag32 , ', %0 ], [ ' , rci , ', %' , lPtr , ' ]'.
	bLines add: '  ' , s1 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 32'.
	bLines add: '  ' , c1 , ' = load i32, ptr ' , s1 , ', align 4'.
	bLines add: '  ' , h1 , ' = icmp eq i32 ' , c1 , ', ' , rtag.
	bLines add:
		'  br i1 ' , h1 , ', label %' , (labels at: 4) , ', label %'
		, (labels at: 2) , ', !prof !0'.

	bLines add: (labels at: 2) , ':'.
	s2 := tg next: 's2'.
	c2 := tg next: 'c2'.
	h2 := tg next: 'h2'.
	bLines add: '  ' , s2 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 64'.
	bLines add: '  ' , c2 , ' = load i32, ptr ' , s2 , ', align 4'.
	bLines add: '  ' , h2 , ' = icmp eq i32 ' , c2 , ', ' , rtag.
	bLines add:
		'  br i1 ' , h2 , ', label %' , (labels at: 4) , ', label %'
		, (labels at: 3).

	bLines add: (labels at: 3) , ':'.
	s3 := tg next: 's3'.
	c3 := tg next: 'c3'.
	h3 := tg next: 'h3'.
	bLines add: '  ' , s3 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 96'.
	bLines add: '  ' , c3 , ' = load i32, ptr ' , s3 , ', align 4'.
	bLines add: '  ' , h3 , ' = icmp eq i32 ' , c3 , ', ' , rtag.
	bLines add:
		'  br i1 ' , h3 , ', label %' , (labels at: 4) , ', label %'
		, (useMega ifTrue: [ labels at: 6 ] ifFalse: [ labels at: 8 ]).

	self
		emitSendPicColdHitAndMissWithLabels: labels
		ways: { s1. s2. s3 }
		rtag: rtag
		c3: c3
		fixedNargs: fixedNargs
		isSpecial: isSpecialBoolean
		callingConvention: ccStr
		target: target
		tg: tg
		into: bLines.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2PicAndPrologueStencils class >> emitSendSuperPicColdStencilNamed: stencilName callingConvention: ccStr target: target fixedNargs: fixedNargs [
	"Cold miss companion for send_super_pic_{0,1,2,n}: routes to llvmir_rt_jit_pic_miss
	 with jitScratch0 = 0x80000000 (SUPER_MISS_TAG). A nil fixedNargs reads the count from imm0."

	| tg bLines spMiss callerIpM mpM loff64 lp sel pS0 pS1 acp na64 |
	tg := LLVMTempNameGenerator prefix: 'supc_' , stencilName , '_'.
	bLines := OrderedCollection with:
		          'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		          , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	spMiss := '%sp'.
	fixedNargs = 0 ifTrue: [
		spMiss := tg next: 'spm'.
		bLines add: '  ' , spMiss , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
		bLines add: '  store i64 %tos, ptr ' , spMiss , ', align 8' ].
	callerIpM := LLVMPass2HoleHelpers
		             emitCurIpInto: bLines
		             tg: tg
		             target: target
		             holeName: 'caller_ip_off'.
	mpM := tg next: 'mp'.
	loff64 := LLVMPass2HoleHelpers
		          emitImm64NonnegInto: bLines
		          tg: tg
		          target: target
		          name: 'lit_off'.
	lp := tg next: 'lp'.
	sel := tg next: 'sel'.
	bLines add: '  ' , mpM , ' = inttoptr i64 %method to ptr'.
	bLines add: '  ' , lp , ' = getelementptr inbounds i8, ptr ' , mpM , ', i64 ' , loff64.
	bLines add: '  ' , sel , ' = load i64, ptr ' , lp , ', align 8'.
	pS0 := tg next: 'ps0'.
	pS1 := tg next: 'ps1'.
	acp := tg
		       emitLoadVmFieldType: 'ptr'
		       offset: LLVMHotStateOffsets offArgcP
		       into: bLines.
	bLines add:
		'  ' , pS0 , ' = getelementptr inbounds i8, ptr %vm, i64 '
		, LLVMHotStateOffsets offJitScr0 printString.
	bLines add: '  store i64 2147483648, ptr ' , pS0 , ', align 8'.
	bLines add:
		'  ' , pS1 , ' = getelementptr inbounds i8, ptr %vm, i64 '
		, LLVMHotStateOffsets offJitScr1 printString.
	bLines add: '  store ptr @__vm_hole_pic0, ptr ' , pS1 , ', align 8'.
	na64 := fixedNargs
		        ifNotNil: [ fixedNargs printString ]
		        ifNil: [
			        LLVMPass2HoleHelpers
				        emitImm64NonnegInto: bLines
				        tg: tg
				        target: target
				        name: 'imm0' ].
	bLines add: '  store i64 ' , na64 , ', ptr ' , acp , ', align 8'.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_pic_miss'
		ip: callerIpM
		sp: spMiss
		fp: '%fp'
		tos: sel
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2PicAndPrologueStencils class >> emitSendSuperPicStencilNamed: stencilName callingConvention: ccStr target: target fixedNargs: fixedNargs inTos: inTos [
	"Direct monomorphic hardware-RSB super send stencil (CompiledMethods only): 0..2 args, or
	 any count from imm0 when fixedNargs is nil."

	| tg bLines rcvr curSp naV pR pEnt0 ent0 hasE0 lChkFwd lPtr lHit lCold rtag isPtr rp rh rci isFwd cip0 pCm0 cm0 ft0 rsb rc |
	tg := LLVMTempNameGenerator prefix: 'sup_' , stencilName , '_'.
	bLines := OrderedCollection with:
		          'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		          , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	fixedNargs = 0
		ifTrue: [
			inTos = 1
				ifTrue: [
					rcvr := '%tos'.
					curSp := '%sp' ]
				ifFalse: [
					rcvr := tg next: 'rcvr'.
					curSp := tg next: 'sp0'.
					bLines add: '  ' , rcvr , ' = load i64, ptr %sp, align 8'.
					bLines add: '  ' , curSp , ' = getelementptr inbounds i64, ptr %sp, i64 1' ] ]
		ifFalse: [
			inTos = 1
				ifTrue: [
					curSp := tg next: 'spf'.
					bLines add: '  ' , curSp , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
					bLines add: '  store i64 %tos, ptr ' , curSp , ', align 8' ]
				ifFalse: [ curSp := '%sp' ].
			naV := fixedNargs
				       ifNotNil: [ fixedNargs printString ]
				       ifNil: [
					       LLVMPass2HoleHelpers
						       emitImm64NonnegInto: bLines
						       tg: tg
						       target: target
						       name: 'imm0' ].
			pR := tg next: 'pr'.
			rcvr := tg next: 'rcvr'.
			bLines add:
				'  ' , pR , ' = getelementptr inbounds i64, ptr ' , curSp
				, ', i64 ' , naV.
			bLines add: '  ' , rcvr , ' = load i64, ptr ' , pR , ', align 8' ].

	pEnt0 := tg next: 'pent0'.
	ent0 := tg next: 'ent0'.
	hasE0 := tg next: 'he0'.
	lChkFwd := tg label: 'chkfwd'.
	lPtr := tg label: 'ptr'.
	lHit := tg label: 'hit'.
	lCold := tg label: 'cold'.
	bLines add: '  ' , pEnt0 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 16'.
	bLines add: '  ' , ent0 , ' = load ptr, ptr ' , pEnt0 , ', align 8'.
	bLines add: '  ' , hasE0 , ' = icmp ne ptr ' , ent0 , ', null'.
	bLines add: '  br i1 ' , hasE0 , ', label %' , lChkFwd , ', label %' , lCold , ', !prof !0'.

	bLines add: lChkFwd , ':'.
	rtag := tg next: 'rt'.
	isPtr := tg next: 'isptr'.
	bLines add: '  ' , rtag , ' = and i64 ' , rcvr , ', 7'.
	bLines add: '  ' , isPtr , ' = icmp eq i64 ' , rtag , ', 0'.
	bLines add: '  br i1 ' , isPtr , ', label %' , lPtr , ', label %' , lHit , ', !prof !0'.

	bLines add: lPtr , ':'.
	rp := tg next: 'rp'.
	rh := tg next: 'rh'.
	rci := tg next: 'rci'.
	isFwd := tg next: 'isfwd'.
	bLines add: '  ' , rp , ' = inttoptr i64 ' , rcvr , ' to ptr'.
	bLines add: '  ' , rh , ' = load i32, ptr ' , rp , ', align 4'.
	bLines add: '  ' , rci , ' = and i32 ' , rh , ', 4194303'.
	bLines add: '  ' , isFwd , ' = icmp eq i32 ' , rci , ', 8'.
	bLines add: '  br i1 ' , isFwd , ', label %' , lCold , ', label %' , lHit , ', !prof !1'.

	bLines add: lHit , ':'.
	cip0 := LLVMPass2HoleHelpers
		        emitCurIpInto: bLines
		        tg: tg
		        target: target
		        holeName: 'caller_ip_off'.
	pCm0 := tg next: 'pcm0'.
	cm0 := tg next: 'cm0'.
	ft0 := tg next: 'ft0'.
	bLines add: '  ' , pCm0 , ' = getelementptr inbounds i8, ptr @__vm_hole_pic0, i64 8'.
	bLines add: '  ' , cm0 , ' = load i64, ptr ' , pCm0 , ', align 8'.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: pEnt0
		       cip: cip0
		       curSp: curSp
		       rcvr: rcvr
		       cm: cm0.
	bLines add:
		'  ' , ft0 , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 ' , ft0.

	bLines add: lCold , ':'.
	rc := tg next: 'rcold'.
	bLines add:
		'  ' , rc , ' = musttail call ' , ccStr
		, 'i64 @__vm_hole_cold(ptr %vm, ptr poison, ptr ' , curSp
		, ', ptr %fp, i64 ' , rcvr , ', i64 %method)'.
	bLines add: '  ret i64 ' , rc.
	bLines add: '}'.
	^ String lf join: bLines
]

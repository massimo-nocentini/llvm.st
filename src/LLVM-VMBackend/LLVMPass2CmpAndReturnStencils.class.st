"
Specialized Pass 2 Copy-and-Patch SmallInt-hot / SmallFloat64+Reflectivity-cold
ordered comparison and equality stencils, FP-offset remote temp vector stencils,
CompiledBlock Non-Local Return (NLR) stencils, and ReturnMap slow-path return
companions (`x86_64` and `aarch64`).
"
Class {
	#name : 'LLVMPass2CmpAndReturnStencils',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private' }
LLVMPass2CmpAndReturnStencils class >> emitDecodeNumber: oop tag: tag prefix: p failLabel: failLabel nextLabel: nextLabel into: bLines [
	"Convert the oop to a double: SmallFloat64, SmallInteger or BoxedFloat64. Anything else goes to
	 failLabel, and so does a SmallInteger of more than 54 bits, which a double cannot always represent.
	 Ends by opening the block nextLabel; answer the name of the double."

	bLines
		add: '  %' , p , '_is_sf = icmp eq i64 ' , tag , ', 4';
		add: '  br i1 %' , p , '_is_sf, label %' , p , '_sf, label %' , p , '_nsf, !prof !0';
		add: p , '_sf:'.
	self emitDecodeSmallFloat: oop prefix: p into: bLines.
	bLines
		add: '  br label %' , nextLabel;
		add: p , '_nsf:';
		add: '  %' , p , '_is_si = icmp eq i64 ' , tag , ', 1';
		add: '  br i1 %' , p , '_is_si, label %' , p , '_si, label %' , p , '_nsi, !prof !0';
		add: p , '_si:'.
	self emitExactDoubleFromSmallInteger: oop prefix: p failLabel: failLabel into: bLines.
	bLines
		add: '  br label %' , nextLabel;
		add: p , '_nsi:';
		add: '  %' , p , '_is_p = icmp eq i64 ' , tag , ', 0';
		add: '  br i1 %' , p , '_is_p, label %' , p , '_hd, label %' , failLabel;
		add: p , '_hd:';
		add: '  %' , p , '_op = inttoptr i64 ' , oop , ' to ptr';
		add: '  %' , p , '_h = load i32, ptr %' , p , '_op, align 4';
		add: '  %' , p , '_ci = and i32 %' , p , '_h, 4194303';
		add: '  %' , p , '_is_bx = icmp eq i32 %' , p , '_ci, 34';
		add: '  br i1 %' , p , '_is_bx, label %' , p , '_bx, label %' , failLabel;
		add: p , '_bx:';
		add: '  %' , p , '_dp = getelementptr inbounds i8, ptr %' , p , '_op, i64 8';
		add: '  %' , p , '_dbx = load double, ptr %' , p , '_dp, align 8';
		add: '  br label %' , nextLabel;
		add: nextLabel , ':';
		add: '  %' , p , '_d = phi double [ %' , p , '_dsf, %' , p , '_sf ], [ %' , p
			, '_dsi, %' , p , '_cvt ], [ %' , p , '_dbx, %' , p , '_bx ]'.
	^ '%' , p , '_d'
]

{ #category : 'private' }
LLVMPass2CmpAndReturnStencils class >> emitDecodeSmallFloat: oop prefix: p into: bLines [
	"Decode the SmallFloat64 oop into the double %<p>_dsf."

	bLines
		add: '  %' , p , '_rot0 = lshr i64 ' , oop , ', 3';
		add: '  %' , p , '_nz = icmp ugt i64 %' , p , '_rot0, 1';
		add: '  %' , p , '_adj = add i64 %' , p , '_rot0, 8070450532247928832';
		add: '  %' , p , '_rot1 = select i1 %' , p , '_nz, i64 %' , p , '_adj, i64 %' , p , '_rot0';
		add: '  %' , p , '_lo = lshr i64 %' , p , '_rot1, 1';
		add: '  %' , p , '_hi = shl i64 %' , p , '_rot1, 63';
		add: '  %' , p , '_bits = or i64 %' , p , '_lo, %' , p , '_hi';
		add: '  %' , p , '_dsf = bitcast i64 %' , p , '_bits to double'
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitEqColdStencilNamed: stencilName callingConvention: ccStr target: target inTos: inTos mode: mode negate: negateBoolean [
	"Cold companion for send_eq/ne and fused eq/ne + jfalse/jtrue:
	 1. Character == / ~= Character (Reflectivity-safe vm->charEqIsIdent bit 0 / bit 1)
	 2. SmallFloat64 == / ~= SmallFloat64, and SmallFloat64 with a SmallInteger of up to 54 bits
	 3. For =: verified eqIdentClasses[rtag & 255] == rtag & ByteSymbol == ByteSymbol
	 4. Direct hardware-RSB mega_send_1 (#= or #~=) for all other non-Float pointer classes
	 5. Otherwise -> @__vm_hole_thunk_arith_mixed_s{in_tos}"

	| tg bLines aV dropN th fbTos chMask sfPred idPred selOff spCall cipM rsb osp ofp otos om wantJmpOff wantFtOff omP offJ pOj oj32 offJ1 cipJ cip |
	tg := LLVMTempNameGenerator prefix: 'eqc_' , stencilName , '_'.
	bLines := OrderedCollection new: 180.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	inTos = 1
		ifTrue: [
			bLines add: '  %r = load i64, ptr %sp, align 8'.
			aV := '%tos'.
			dropN := 1.
			th := '@__vm_hole_thunk_arith_mixed_s1'.
			fbTos := '%tos' ]
		ifFalse: [
			bLines add: '  %a = load i64, ptr %sp, align 8'.
			bLines add: '  %p_r = getelementptr inbounds i64, ptr %sp, i64 1'.
			bLines add: '  %r = load i64, ptr %p_r, align 8'.
			aV := '%a'.
			dropN := 2.
			th := '@__vm_hole_thunk_arith_mixed_s0'.
			fbTos := '0' ].

	negateBoolean
		ifTrue: [
			chMask := 2.
			sfPred := 'une'.
			idPred := 'ne'.
			selOff := 8 + (7 * 16) ]
		ifFalse: [
			chMask := 1.
			sfPred := 'oeq'.
			idPred := 'eq'.
			selOff := 8 + (6 * 16) ].

	bLines
		add: '  %rt = and i64 %r, 7';
		add: '  %at = and i64 ' , aV , ', 7';
		add: '  ; 1. Fast Character = / ~= Character (Reflectivity-safe vm->charEqIsIdent)';
		add: '  %r_ch = icmp eq i64 %rt, 2';
		add: '  %a_ch = icmp eq i64 %at, 2';
		add: '  %both_ch = and i1 %r_ch, %a_ch';
		add: '  br i1 %both_ch, label %chk_cheq, label %chk_sf';
		add: 'chk_cheq:';
		add: '  %p_ce = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offCharEqId printString;
		add: '  %ce = load i32, ptr %p_ce, align 4';
		add: '  %ce_b = and i32 %ce, ' , chMask printString;
		add: '  %ce_ok = icmp ne i32 %ce_b, 0';
		add: '  br i1 %ce_ok, label %ret_ident, label %fb, !prof !0';
		add: 'chk_sf:';
		add: '  %r_sf = icmp eq i64 %rt, 4';
		add: '  %a_sf = icmp eq i64 %at, 4';
		add: '  %both_sf = and i1 %r_sf, %a_sf';
		add: '  br i1 %both_sf, label %do_sf, label %chk_mix';
		add: 'do_sf:';
		add: '  %r_rot0 = lshr i64 %r, 3';
		add: '  %r_nz = icmp ugt i64 %r_rot0, 1';
		add: '  %r_adj = add i64 %r_rot0, 8070450532247928832';
		add: '  %r_rot1 = select i1 %r_nz, i64 %r_adj, i64 %r_rot0';
		add: '  %r_lo = lshr i64 %r_rot1, 1';
		add: '  %r_hi = shl i64 %r_rot1, 63';
		add: '  %r_bits = or i64 %r_lo, %r_hi';
		add: '  %xd = bitcast i64 %r_bits to double';
		add: '  %a_rot0 = lshr i64 ' , aV , ', 3';
		add: '  %a_nz = icmp ugt i64 %a_rot0, 1';
		add: '  %a_adj = add i64 %a_rot0, 8070450532247928832';
		add: '  %a_rot1 = select i1 %a_nz, i64 %a_adj, i64 %a_rot0';
		add: '  %a_lo = lshr i64 %a_rot1, 1';
		add: '  %a_hi = shl i64 %a_rot1, 63';
		add: '  %a_bits = or i64 %a_lo, %a_hi';
		add: '  %yd = bitcast i64 %a_bits to double';
		add: '  %sf_eq = fcmp ' , sfPred , ' double %xd, %yd';
		add: '  br label %finish_bool';
		add: 'chk_mix:';
		add: '  ; One tag is 1 (SmallInteger) and the other 4 (SmallFloat64); the order does not matter for equality';
		add: '  %mx_or = or i64 %rt, %at';
		add: '  %is_mx = icmp eq i64 %mx_or, 5';
		add: '  br i1 %is_mx, label %do_mix, label %chk_tbl';
		add: 'do_mix:';
		add: '  %mx_ri = icmp eq i64 %rt, 1';
		add: '  %mx_i = select i1 %mx_ri, i64 %r, i64 ' , aV;
		add: '  %mx_f = select i1 %mx_ri, i64 ' , aV , ', i64 %r'.
	self emitExactDoubleFromSmallInteger: '%mx_i' prefix: 'mx' failLabel: 'fb' into: bLines.
	self emitDecodeSmallFloat: '%mx_f' prefix: 'mx' into: bLines.
	bLines
		add: '  %mx_eq = fcmp ' , sfPred , ' double %mx_dsi, %mx_dsf';
		add: '  br label %finish_bool';
		add: 'chk_tbl:';
		add: '  ; Extract rtag (1..7 for imm, header & 0x3FFFFF for ptr); reject forwarded r (rtag==0 || rtag==8)';
		add: '  %r_imm = icmp ne i64 %rt, 0';
		add: '  %rt32 = trunc i64 %rt to i32';
		add: '  br i1 %r_imm, label %have_rtag, label %ld_rci';
		add: 'ld_rci:';
		add: '  %rp = inttoptr i64 %r to ptr';
		add: '  %rh = load i32, ptr %rp, align 4';
		add: '  %rci = and i32 %rh, 4194303';
		add: '  %rfwd_m = and i32 %rh, 4194295';
		add: '  %r_fwd = icmp eq i32 %rfwd_m, 0';
		add: '  br i1 %r_fwd, label %fb, label %have_rtag, !prof !1';
		add: 'have_rtag:';
		add: '  %rtag = phi i32 [ %rt32, %chk_tbl ], [ %rci, %ld_rci ]'.

	negateBoolean
		ifTrue: [ bLines add: '  br label %chk_mega' ]
		ifFalse: [
			bLines
				add: '  ; Check Reflectivity-safe eqIdentClasses[rtag & 255] == rtag';
				add: '  %p_et = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offEqIdentTbl printString;
				add: '  %et = load ptr, ptr %p_et, align 8';
				add: '  %eix32 = and i32 %rtag, 255';
				add: '  %eix = zext i32 %eix32 to i64';
				add: '  %ep = getelementptr inbounds i32, ptr %et, i64 %eix';
				add: '  %ev = load i32, ptr %ep, align 4';
				add: '  %e_hit = icmp eq i32 %ev, %rtag';
				add: '  br i1 %e_hit, label %chk_afwd, label %chk_bsym';
				add: 'chk_afwd:';
				add: '  %a_ptr = icmp eq i64 %at, 0';
				add: '  br i1 %a_ptr, label %ld_afwd, label %ret_ident';
				add: 'ld_afwd:';
				add: '  %ap = inttoptr i64 ' , aV , ' to ptr';
				add: '  %ah = load i32, ptr %ap, align 4';
				add: '  %afm = and i32 %ah, 4194295';
				add: '  %a_fwd = icmp eq i32 %afm, 0';
				add: '  br i1 %a_fwd, label %fb, label %ret_ident, !prof !1';
				add: 'chk_bsym:';
				add: '  %p_bs = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offBsymEqCi printString;
				add: '  %bs_ci = load i32, ptr %p_bs, align 4';
				add: '  %is_bs = icmp eq i32 %rtag, %bs_ci';
				add: '  %a_is_p = icmp eq i64 %at, 0';
				add: '  %bs_go = and i1 %is_bs, %a_is_p';
				add: '  br i1 %bs_go, label %chk_a_bs, label %chk_mega';
				add: 'chk_a_bs:';
				add: '  %ap2 = inttoptr i64 ' , aV , ' to ptr';
				add: '  %ah2 = load i32, ptr %ap2, align 4';
				add: '  %aci2 = and i32 %ah2, 4194303';
				add: '  %a_is_bs = icmp eq i32 %aci2, %bs_ci';
				add: '  br i1 %a_is_bs, label %ret_ident, label %chk_mega' ].

	bLines
		add: 'chk_mega:';
		add: '  %r_is_p = icmp eq i64 %rt, 0';
		add: '  %not_bf = icmp ne i32 %rtag, 34';
		add: '  %go_mega = and i1 %r_is_p, %not_bf';
		add: '  br i1 %go_mega, label %do_mega, label %fb, !prof !0';
		add: 'do_mega:'.
	inTos = 1
		ifTrue: [
			bLines add: '  %sp_c = getelementptr inbounds i64, ptr %sp, i64 -1'.
			bLines add: '  store i64 %tos, ptr %sp_c, align 8'.
			spCall := '%sp_c' ]
		ifFalse: [ spCall := '%sp' ].
	bLines
		add: '  %p_ms0 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr0 printString;
		add: '  %rt_m64 = zext i32 %rtag to i64';
		add: '  store i64 %rt_m64, ptr %p_ms0, align 8';
		add: '  %p_ms1 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr1 printString;
		add: '  store ptr null, ptr %p_ms1, align 8';
		add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSplSels printString;
		add: '  %spls = load i64, ptr %p_spl, align 8';
		add: '  %splp = inttoptr i64 %spls to ptr';
		add: '  %p_sel = getelementptr inbounds i8, ptr %splp, i64 '
			, selOff printString;
		add: '  %sel = load i64, ptr %p_sel, align 8'.
	cipM := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: '@__vm_hole_thunk_mega_send_1'
		       cip: cipM
		       curSp: spCall
		       rcvr: '%r'
		       cm: '%sel'
		       indirectReg: false.
	osp := rsb at: 1.
	ofp := rsb at: 2.
	otos := rsb at: 3.
	om := rsb at: 4.
	mode = 'push'
		ifTrue: [
			bLines add:
				'  %rmg = musttail call ' , ccStr
				, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , osp
				, ', ptr ' , ofp , ', i64 ' , otos , ', i64 ' , om , ')'.
			bLines add: '  ret i64 %rmg' ]
		ifFalse: [
			wantJmpOff := mode = 'jfalse'
				              ifTrue: [ LLVMHotStateOffsets offFalse ]
				              ifFalse: [ LLVMHotStateOffsets offTrue ].
			wantFtOff := mode = 'jfalse'
				             ifTrue: [ LLVMHotStateOffsets offTrue ]
				             ifFalse: [ LLVMHotStateOffsets offFalse ].
			bLines
				add: '  %p_wj = getelementptr inbounds i8, ptr %vm, i64 '
					, wantJmpOff printString;
				add: '  %wj = load i64, ptr %p_wj, align 8';
				add: '  %is_wj = icmp eq i64 ' , otos , ', %wj';
				add: '  br i1 %is_wj, label %mg_jmp, label %mg_chk_ft';
				add: 'mg_jmp:';
				add: '  %rmj = musttail call ' , ccStr
					, 'i64 @__vm_hole_target(ptr %vm, ptr poison, ptr ' , osp
					, ', ptr ' , ofp , ', i64 poison, i64 ' , om , ')';
				add: '  ret i64 %rmj';
				add: 'mg_chk_ft:';
				add: '  %p_wf = getelementptr inbounds i8, ptr %vm, i64 '
					, wantFtOff printString;
				add: '  %wf = load i64, ptr %p_wf, align 8';
				add: '  %is_wf = icmp eq i64 ' , otos , ', %wf';
				add: '  br i1 %is_wf, label %mg_ft, label %mg_mbb, !prof !0';
				add: 'mg_ft:';
				add: '  %rmf = musttail call ' , ccStr
					, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , osp
					, ', ptr ' , ofp , ', i64 poison, i64 ' , om , ')';
				add: '  ret i64 %rmf';
				add: 'mg_mbb:'.
			omP := tg next: 'omp'.
			target = 'x86_64'
				ifTrue: [
					offJ := LLVMPass2HoleHelpers
						        emitImm64NonnegInto: bLines
						        tg: tg
						        target: target
						        name: 'cur_ip_off' ]
				ifFalse: [
					pOj := tg next: 'poj'.
					oj32 := tg next: 'oj32'.
					offJ := tg next: 'offj'.
					bLines add:
						'  ' , pOj
						, ' = call ptr asm sideeffect "", "=r,0"(ptr @__vm_hole_cur_ip_off)'.
					bLines add: '  ' , oj32 , ' = load i32, ptr ' , pOj , ', align 4'.
					bLines add: '  ' , offJ , ' = zext i32 ' , oj32 , ' to i64' ].
			offJ1 := tg next: 'offj1'.
			cipJ := tg next: 'cipj'.
			bLines add: '  ' , omP , ' = inttoptr i64 ' , om , ' to ptr'.
			bLines add: '  ' , offJ1 , ' = add i64 ' , offJ , ', 1'.
			bLines add:
				'  ' , cipJ , ' = getelementptr inbounds i8, ptr ' , omP , ', i64 '
				, offJ1.
			LLVMPass2HoleHelpers
				emitIndirectTailThunkInto: bLines
				tg: tg
				cc: ccStr
				thunkHole: '@__vm_hole_thunk_generic_s1'
				ip: cipJ
				sp: osp
				fp: ofp
				tos: otos
				method: om ].

	bLines
		add: 'ret_ident:';
		add: '  %id_eq = icmp ' , idPred , ' i64 %r, ' , aV;
		add: '  br label %finish_bool';
		add: 'finish_bool:';
		add: '  %eq_res = phi i1 [ %sf_eq, %do_sf ], [ %mx_eq, %mx_cvt ], [ %id_eq, %ret_ident ]';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 ' , dropN printString.

	mode = 'push'
		ifTrue: [
			bLines
				add: '  %p_t = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offTrue printString;
				add: '  %tv = load i64, ptr %p_t, align 8';
				add: '  %p_f = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offFalse printString;
				add: '  %fv = load i64, ptr %p_f, align 8';
				add: '  %bv = select i1 %eq_res, i64 %tv, i64 %fv';
				add: '  %rft = musttail call ' , ccStr
					, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %bv, i64 %method)';
				add: '  ret i64 %rft' ]
		ifFalse: [
			mode = 'jfalse'
				ifTrue: [ bLines add: '  br i1 %eq_res, label %do_fall, label %do_jmp' ]
				ifFalse: [ bLines add: '  br i1 %eq_res, label %do_jmp, label %do_fall' ].
			bLines
				add: 'do_jmp:';
				add: '  %rjt = musttail call ' , ccStr
					, 'i64 @__vm_hole_target(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
				add: '  ret i64 %rjt';
				add: 'do_fall:';
				add: '  %rft = musttail call ' , ccStr
					, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
				add: '  ret i64 %rft' ].

	bLines add: 'fb:'.
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: th
		ip: cip
		sp: '%sp'
		fp: '%fp'
		tos: fbTos
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'private' }
LLVMPass2CmpAndReturnStencils class >> emitExactDoubleFromSmallInteger: oop prefix: p failLabel: failLabel into: bLines [
	"Convert the SmallInteger oop into the double %<p>_dsi, in the block %<p>_cvt, when it is at
	 least -2^53 and less than 2^53, where the conversion is always exact. Otherwise go to failLabel."

	bLines
		add: '  %' , p , '_iv = ashr i64 ' , oop , ', 3';
		add: '  %' , p , '_bias = add i64 %' , p , '_iv, ' , (1 << 53) printString;
		add: '  %' , p , '_exact = icmp ult i64 %' , p , '_bias, ' , (1 << 54) printString;
		add: '  br i1 %' , p , '_exact, label %' , p , '_cvt, label %' , failLabel , ', !prof !0';
		add: p , '_cvt:';
		add: '  %' , p , '_dsi = sitofp i64 %' , p , '_iv to double'
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitFastEqStencilNamed: stencilName callingConvention: ccStr inTos: inTos mode: mode negate: negateBoolean [
	"Ultra-lean SmallInt-only hot stencil for send_eq/ne and fused eq/ne + jfalse/jtrue."

	| bLines aV dropN coldTos cmpP pred |
	bLines := OrderedCollection new: 30.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	inTos = 1
		ifTrue: [
			bLines add: '  %r = load i64, ptr %sp, align 8'.
			aV := '%tos'.
			dropN := 1.
			coldTos := '%tos' ]
		ifFalse: [
			bLines
				add: '  %a = load i64, ptr %sp, align 8';
				add: '  %p_r = getelementptr inbounds i64, ptr %sp, i64 1';
				add: '  %r = load i64, ptr %p_r, align 8'.
			aV := '%a'.
			dropN := 2.
			coldTos := 'poison' ].

	bLines
		add: '  %both = and i64 %r, ' , aV;
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %fast, label %cold, !prof !0';
		add: 'fast:'.

	mode = 'push'
		ifTrue: [
			cmpP := negateBoolean
				        ifTrue: [ 'ne' ]
				        ifFalse: [ 'eq' ].
			bLines
				add: '  %eq = icmp ' , cmpP , ' i64 %r, ' , aV;
				add: '  %p_t = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offTrue printString;
				add: '  %tv = load i64, ptr %p_t, align 8';
				add: '  %p_f = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offFalse printString;
				add: '  %fv = load i64, ptr %p_f, align 8';
				add: '  %bv = select i1 %eq, i64 %tv, i64 %fv';
				add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 ' , dropN printString;
				add: '  %rf = musttail call ' , ccStr
					, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %bv, i64 %method)';
				add: '  ret i64 %rf' ]
		ifFalse: [
			negateBoolean
				ifTrue: [
					pred := mode = 'jfalse'
						        ifTrue: [ 'eq' ]
						        ifFalse: [ 'ne' ] ]
				ifFalse: [
					pred := mode = 'jfalse'
						        ifTrue: [ 'ne' ]
						        ifFalse: [ 'eq' ] ].
			bLines
				add: '  %take = icmp ' , pred , ' i64 %r, ' , aV;
				add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 ' , dropN printString;
				add: '  br i1 %take, label %do_jmp, label %do_fall';
				add: 'do_jmp:';
				add: '  %rjt = musttail call ' , ccStr
					, 'i64 @__vm_hole_target(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
				add: '  ret i64 %rjt';
				add: 'do_fall:';
				add: '  %rft = musttail call ' , ccStr
					, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
				add: '  ret i64 %rft' ].

	bLines
		add: 'cold:';
		add: '  %rc = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 '
			, coldTos , ', i64 %method)';
		add: '  ret i64 %rc';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitFastOrdCmpStencilNamed: stencilName callingConvention: ccStr inTos: inTos icmpPred: icmpPred [
	"Ultra-lean SmallInt-only hot stencil for fused <, >, <=, >= + jfalse/jtrue."

	| bLines aV dropN coldTos |
	bLines := OrderedCollection new: 25.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	inTos = 1
		ifTrue: [
			bLines add: '  %r = load i64, ptr %sp, align 8'.
			aV := '%tos'.
			dropN := 1.
			coldTos := '%tos' ]
		ifFalse: [
			bLines
				add: '  %a = load i64, ptr %sp, align 8';
				add: '  %p_r = getelementptr inbounds i64, ptr %sp, i64 1';
				add: '  %r = load i64, ptr %p_r, align 8'.
			aV := '%a'.
			dropN := 2.
			coldTos := 'poison' ].
	bLines
		add: '  %both = and i64 %r, ' , aV;
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %fast, label %cold, !prof !0';
		add: 'fast:';
		add: '  %take = icmp ' , icmpPred , ' i64 %r, ' , aV;
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 ' , dropN printString;
		add: '  br i1 %take, label %do_jmp, label %do_fall';
		add: 'do_jmp:';
		add: '  %rjt = musttail call ' , ccStr
			, 'i64 @__vm_hole_target(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
		add: '  ret i64 %rjt';
		add: 'do_fall:';
		add: '  %rft = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
		add: '  ret i64 %rft';
		add: 'cold:';
		add: '  %rc = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 '
			, coldTos , ', i64 %method)';
		add: '  ret i64 %rc';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitFastOrdPushStencilNamed: stencilName callingConvention: ccStr inTos: inTos icmpPred: icmpPred [
	"Ultra-lean SmallInt-only hot stencil for <, >, <=, >= that pushes the Boolean."

	| bLines aV dropN coldTos |
	bLines := OrderedCollection new: 25.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	inTos = 1
		ifTrue: [
			bLines add: '  %r = load i64, ptr %sp, align 8'.
			aV := '%tos'.
			dropN := 1.
			coldTos := '%tos' ]
		ifFalse: [
			bLines
				add: '  %a = load i64, ptr %sp, align 8';
				add: '  %p_r = getelementptr inbounds i64, ptr %sp, i64 1';
				add: '  %r = load i64, ptr %p_r, align 8'.
			aV := '%a'.
			dropN := 2.
			coldTos := 'poison' ].
	bLines
		add: '  %both = and i64 %r, ' , aV;
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %fast, label %cold, !prof !0';
		add: 'fast:';
		add: '  %res = icmp ' , icmpPred , ' i64 %r, ' , aV;
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 ' , dropN printString.
	self emitPushBoolean: '%res' callingConvention: ccStr into: bLines.
	bLines
		add: 'cold:';
		add: '  %rc = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 '
			, coldTos , ', i64 %method)';
		add: '  ret i64 %rc';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitNumericOrdColdStencilNamed: stencilName callingConvention: ccStr target: target op: op mode: mode argument: argKind inTos: inTos [
	"Cold companion of the SmallInteger-only <, >, <=, >= stencils. Compares SmallInteger, SmallFloat64
	 and BoxedFloat64 operands in any combination without leaving JIT code.
	 mode: 'push' the Boolean, or 'jfalse' / 'jtrue' to the target.
	 argKind: 'stack' (both operands on the stack), 'imm' (constant SmallInteger imm0) or 'temp' (temporary
	 at frame offset imm0). For 'imm' and 'temp' the argument was never pushed and imm1 is the offset of the
	 comparison bytecode in the method.
	 Everything else (other classes, SmallIntegers of more than 54 bits) goes to the arith_mixed thunk at the
	 comparison bytecode; the JIT records a resume address for that bytecode, so it comes back here."

	| tg bLines rV aV dropN xd yd off pA fbSp cip |
	tg := LLVMTempNameGenerator prefix: 'noc_' , stencilName , '_'.
	bLines := OrderedCollection new: 100.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	rV := '%r'.
	argKind = 'stack'
		ifTrue: [
			inTos = 1
				ifTrue: [
					bLines add: '  %r = load i64, ptr %sp, align 8'.
					aV := '%tos'.
					dropN := 1 ]
				ifFalse: [
					bLines
						add: '  %a = load i64, ptr %sp, align 8';
						add: '  %p_r = getelementptr inbounds i64, ptr %sp, i64 1';
						add: '  %r = load i64, ptr %p_r, align 8'.
					aV := '%a'.
					dropN := 2 ] ]
		ifFalse: [
			inTos = 1
				ifTrue: [
					rV := '%tos'.
					dropN := 0 ]
				ifFalse: [
					bLines add: '  %r = load i64, ptr %sp, align 8'.
					dropN := 1 ].
			off := LLVMPass2HoleHelpers
				       emitImm64SignedInto: bLines
				       tg: tg
				       target: target
				       name: 'imm0'.
			argKind = 'imm'
				ifTrue: [ aV := off ]
				ifFalse: [
					pA := tg next: 'pa'.
					aV := tg next: 'av'.
					bLines add: '  ' , pA , ' = getelementptr inbounds i8, ptr %fp, i64 ' , off.
					bLines add: '  ' , aV , ' = load i64, ptr ' , pA , ', align 8' ] ].
	bLines add: '  %rt = and i64 ' , rV , ', 7'.
	xd := self
		      emitDecodeNumber: rV
		      tag: '%rt'
		      prefix: 'x'
		      failLabel: 'fb'
		      nextLabel: 'dec_a'
		      into: bLines.
	argKind = 'imm'
		ifTrue: [ "A 32-bit constant is always exact"
			yd := '%y_d'.
			bLines
				add: '  %y_iv = ashr i64 ' , aV , ', 3';
				add: '  %y_d = sitofp i64 %y_iv to double' ]
		ifFalse: [
			bLines add: '  %at = and i64 ' , aV , ', 7'.
			yd := self
				      emitDecodeNumber: aV
				      tag: '%at'
				      prefix: 'y'
				      failLabel: 'fb'
				      nextLabel: 'do_cmp'
				      into: bLines ].
	bLines
		add: '  %res = fcmp ' , (self orderedFcmpPredicateFor: op) , ' double ' , xd , ', ' , yd;
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 ' , dropN printString.
	mode = 'push'
		ifTrue: [ self emitPushBoolean: '%res' callingConvention: ccStr into: bLines ]
		ifFalse: [
			mode = 'jfalse'
				ifTrue: [ bLines add: '  br i1 %res, label %do_fall, label %do_jmp' ]
				ifFalse: [ bLines add: '  br i1 %res, label %do_jmp, label %do_fall' ].
			bLines
				add: 'do_jmp:';
				add: '  %rjt = musttail call ' , ccStr
					, 'i64 @__vm_hole_target(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
				add: '  ret i64 %rjt';
				add: 'do_fall:';
				add: '  %rft = musttail call ' , ccStr
					, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 poison, i64 %method)';
				add: '  ret i64 %rft' ].
	bLines add: 'fb:'.
	argKind = 'stack'
		ifTrue: [
			fbSp := '%sp'.
			cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target ]
		ifFalse: [
			fbSp := '%sp_a'.
			inTos = 1 ifTrue: [
				bLines
					add: '  %sp_r = getelementptr inbounds i64, ptr %sp, i64 -1';
					add: '  store i64 ' , rV , ', ptr %sp_r, align 8' ].
			bLines
				add: '  %sp_a = getelementptr inbounds i64, ptr %sp, i64 '
					, (inTos + 1) negated printString;
				add: '  store i64 ' , aV , ', ptr %sp_a, align 8'.
			cip := LLVMPass2HoleHelpers
				       emitCurIpInto: bLines
				       tg: tg
				       target: target
				       holeName: 'imm1' ].
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: ((argKind = 'stack' and: [ inTos = 1 ])
				 ifTrue: [ '@__vm_hole_thunk_arith_mixed_s1' ]
				 ifFalse: [ '@__vm_hole_thunk_arith_mixed_s0' ])
		ip: cip
		sp: fbSp
		fp: '%fp'
		tos: ((argKind = 'stack' and: [ inTos = 1 ])
				 ifTrue: [ '%tos' ]
				 ifFalse: [ '0' ])
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'private' }
LLVMPass2CmpAndReturnStencils class >> emitPushBoolean: i1Name callingConvention: ccStr into: bLines [
	"Continue at the next bytecode with true or false in TOS and %nsp as the stack pointer."

	bLines
		add: '  %p_t = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offTrue printString;
		add: '  %tv = load i64, ptr %p_t, align 8';
		add: '  %p_f = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offFalse printString;
		add: '  %fv = load i64, ptr %p_f, align 8';
		add: '  %bv = select i1 ' , i1Name , ', i64 %tv, i64 %fv';
		add: '  %rft = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %bv, i64 %method)';
		add: '  ret i64 %rft'
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitRemoteTempFpStencilsCallingConvention: ccStr target: target [
	"Specialized FP-offset + slot-offset remote temp stencils.
	 imm0 = signed FP offset to TempVector slot, imm1 = byte offset (8 + ri * 8) inside TempVector."

	| parts tg b fpOff elOff outSp valV outTos th fbTos cip |
	parts := OrderedCollection new: 6.
	#( 0 1 ) do: [ :inTos |
		tg := LLVMTempNameGenerator prefix: 'prtf_' , inTos printString , '_'.
		b := OrderedCollection with:
			     'define dso_local ' , ccStr , 'i64 @stencil_push_remote_temp_fp_s'
			     , inTos printString
			     , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
		fpOff := LLVMPass2HoleHelpers
			         emitImm64SignedInto: b
			         tg: tg
			         target: target
			         name: 'imm0'.
		elOff := LLVMPass2HoleHelpers
			         emitImm64NonnegInto: b
			         tg: tg
			         target: target
			         name: 'imm1'.
		inTos = 1
			ifTrue: [
				b add: '  %sp1 = getelementptr inbounds i64, ptr %sp, i64 -1'.
				b add: '  store i64 %tos, ptr %sp1, align 8'.
				outSp := '%sp1' ]
			ifFalse: [ outSp := '%sp' ].
		b
			add: '  %tvp = getelementptr inbounds i8, ptr %fp, i64 ' , fpOff;
			add: '  %tv = load i64, ptr %tvp, align 8';
			add: '  %tvo = inttoptr i64 %tv to ptr';
			add: '  %ep = getelementptr inbounds i8, ptr %tvo, i64 ' , elOff;
			add: '  %val = load i64, ptr %ep, align 8';
			add: '  %rf = musttail call ' , ccStr
				, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr ' , outSp
				, ', ptr %fp, i64 %val, i64 %method)';
			add: '  ret i64 %rf';
			add: '}'.
		parts add: (String lf join: b) ].

	{
		{ false. 'store_remote_temp_fp' }.
		{ true. 'pop_store_remote_temp_fp' } } do: [ :spec |
		| popFlag baseName |
		popFlag := spec first.
		baseName := spec second.
		#( 0 1 ) do: [ :inTos |
			tg := LLVMTempNameGenerator
				      prefix: 'srtf_' , baseName , '_' , inTos printString , '_'.
			b := OrderedCollection with:
				     'define dso_local ' , ccStr , 'i64 @stencil_' , baseName , '_s'
				     , inTos printString
				     , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
			fpOff := LLVMPass2HoleHelpers
				         emitImm64SignedInto: b
				         tg: tg
				         target: target
				         name: 'imm0'.
			elOff := LLVMPass2HoleHelpers
				         emitImm64NonnegInto: b
				         tg: tg
				         target: target
				         name: 'imm1'.
			inTos = 1
				ifTrue: [
					valV := '%tos'.
					outSp := '%sp'.
					outTos := popFlag
						          ifTrue: [ 'poison' ]
						          ifFalse: [ '%tos' ].
					th := '@__vm_hole_thunk_generic_s1'.
					fbTos := '%tos' ]
				ifFalse: [
					b add: '  %val = load i64, ptr %sp, align 8'.
					valV := '%val'.
					outSp := popFlag
						         ifTrue: [ '%sp_pop' ]
						         ifFalse: [ '%sp' ].
					outTos := 'poison'.
					th := '@__vm_hole_thunk_generic_s0'.
					fbTos := '0' ].
			b
				add: '  %tvp = getelementptr inbounds i8, ptr %fp, i64 ' , fpOff;
				add: '  %tv = load i64, ptr %tvp, align 8';
				add: '  %tvo = inttoptr i64 %tv to ptr';
				add: '  %vt = and i64 ' , valV , ', 7';
				add: '  %v_imm = icmp ne i64 %vt, 0';
				add: '  br i1 %v_imm, label %do_st, label %chk_wb, !prof !0';
				add: 'chk_wb:';
				add: '  %p_sm = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offSpaceMask printString;
				add: '  %sm = load i64, ptr %p_sm, align 8';
				add: '  %p_om = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offOldMask printString;
				add: '  %om = load i64, ptr %p_om, align 8';
				add: '  %p_ps = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offPermStart printString;
				add: '  %ps = load i64, ptr %p_ps, align 8';
				add: '  %tm = and i64 %tv, %sm';
				add: '  %is_old = icmp eq i64 %tm, %om';
				add: '  %is_perm = icmp uge i64 %tv, %ps';
				add: '  %slow_wb = or i1 %is_old, %is_perm';
				add: '  br i1 %slow_wb, label %fb, label %do_st, !prof !1';
				add: 'do_st:';
				add: '  %ep = getelementptr inbounds i8, ptr %tvo, i64 ' , elOff;
				add: '  store i64 ' , valV , ', ptr %ep, align 8'.
			(inTos = 0 and: [ popFlag ]) ifTrue: [
				b add: '  %sp_pop = getelementptr inbounds i64, ptr %sp, i64 1' ].
			b
				add: '  %rf = musttail call ' , ccStr
					, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr ' , outSp
					, ', ptr %fp, i64 ' , outTos , ', i64 %method)';
				add: '  ret i64 %rf';
				add: 'fb:'.
			cip := LLVMPass2HoleHelpers emitCurIpInto: b tg: tg target: target.
			LLVMPass2HoleHelpers
				emitIndirectTailThunkInto: b
				tg: tg
				cc: ccStr
				thunkHole: th
				ip: cip
				sp: '%sp'
				fp: '%fp'
				tos: fbTos
				method: '%method'.
			b add: '}'.
			parts add: (String lf join: b) ] ].
	^ (String lf , String lf) join: parts
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitReturnNlrStencilNamed: stencilName callingConvention: ccStr target: target valKind: valKind inTos: inTos [
	"Dedicated Non-Local Return stencil emitted ONLY for ops 88..92 inside CompiledBlocks.
	 Always invokes @__vm_hole_thunk_return."

	| tg bLines spV rv pR cip |
	tg := LLVMTempNameGenerator prefix: 'nlr_' , stencilName , '_'.
	bLines := OrderedCollection new: 20.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	spV := '%sp'.
	valKind = 'top'
		ifTrue: [
			inTos = 1
				ifTrue: [
					rv := '%tos'.
					spV := tg next: 'spfl'.
					bLines add: '  ' , spV , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
					bLines add: '  store i64 %tos, ptr ' , spV , ', align 8' ]
				ifFalse: [
					rv := tg next: 'rv'.
					bLines add: '  ' , rv , ' = load i64, ptr %sp, align 8' ] ]
		ifFalse: [
			inTos = 1 ifTrue: [
				spV := tg next: 'spfl'.
				bLines add: '  ' , spV , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
				bLines add: '  store i64 %tos, ptr ' , spV , ', align 8' ].
			valKind = 'rcvr'
				ifTrue: [
					pR := tg next: 'pr'.
					rv := tg next: 'rv'.
					bLines add: '  ' , pR , ' = getelementptr inbounds i8, ptr %fp, i64 -32'.
					bLines add: '  ' , rv , ' = load i64, ptr ' , pR , ', align 8' ]
				ifFalse: [
					valKind = 'true'
						ifTrue: [
							rv := tg
								      emitLoadVmFieldType: 'i64'
								      offset: LLVMHotStateOffsets offTrue
								      into: bLines ]
						ifFalse: [
							valKind = 'false'
								ifTrue: [
									rv := tg
										      emitLoadVmFieldType: 'i64'
										      offset: LLVMHotStateOffsets offFalse
										      into: bLines ]
								ifFalse: [
									rv := tg
										      emitLoadVmFieldType: 'i64'
										      offset: LLVMHotStateOffsets offNil
										      into: bLines ] ] ] ].
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_return'
		ip: cip
		sp: spV
		fp: '%fp'
		tos: rv
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'private' }
LLVMPass2CmpAndReturnStencils class >> emitReturnSlowFastTailWithNewSp: newSp cfp: cfp callingConvention: ccStr tg: tg into: bLines [

	| cipp cip cmp newM rm cipI cipHi rh rmIx rmBo rmE rmIp rmHit lRmhit lRmmiss resP resPc hitIp rRet newIp |
	cipp := tg next: 'cipp'.
	cip := tg next: 'cip'.
	cmp := tg next: 'cmp'.
	newM := tg next: 'nm'.
	rm := tg
		      emitLoadVmFieldType: 'ptr'
		      offset: LLVMHotStateOffsets offRetmap
		      into: bLines.
	cipI := tg next: 'cipi'.
	cipHi := tg next: 'ciphi'.
	rh := tg next: 'rh'.
	rmIx := tg next: 'rmix'.
	rmBo := tg next: 'rmbo'.
	rmE := tg next: 'rme'.
	rmIp := tg next: 'rmip'.
	rmHit := tg next: 'rmhit'.
	lRmhit := tg label: 'rmhit'.
	lRmmiss := tg label: 'rmmiss'.
	bLines add: '  ' , cipp , ' = getelementptr inbounds i8, ptr %fp, i64 8'.
	bLines add: '  ' , cip , ' = load ptr, ptr ' , cipp , ', align 8'.
	bLines add: '  ' , cmp , ' = getelementptr inbounds i8, ptr ' , cfp , ', i64 -8'.
	bLines add: '  ' , newM , ' = load i64, ptr ' , cmp , ', align 8'.
	bLines add: '  ' , cipI , ' = ptrtoint ptr ' , cip , ' to i64'.
	bLines add: '  ' , cipHi , ' = lshr i64 ' , cipI , ', 17'.
	bLines add: '  ' , rh , ' = xor i64 ' , cipI , ', ' , cipHi.
	bLines add: '  ' , rmIx , ' = and i64 ' , rh , ', 131071'.
	bLines add: '  ' , rmBo , ' = shl i64 ' , rmIx , ', 4'.
	bLines add: '  ' , rmE , ' = getelementptr inbounds i8, ptr ' , rm , ', i64 ' , rmBo.
	bLines add: '  ' , rmIp , ' = load ptr, ptr ' , rmE , ', align 8'.
	bLines add: '  ' , rmHit , ' = icmp eq ptr ' , rmIp , ', ' , cip.
	bLines add:
		'  br i1 ' , rmHit , ', label %' , lRmhit , ', label %'
		, lRmmiss , ', !prof !0'.

	bLines add: lRmhit , ':'.
	resP := tg next: 'resp'.
	resPc := tg next: 'respc'.
	hitIp := tg next: 'hip'.
	rRet := tg next: 'rret'.
	bLines add: '  ' , resP , ' = getelementptr inbounds i8, ptr ' , rmE , ', i64 8'.
	bLines add: '  ' , resPc , ' = load ptr, ptr ' , resP , ', align 8'.
	bLines add: '  ' , hitIp , ' = getelementptr inbounds i8, ptr ' , cip , ', i64 1'.
	bLines add:
		'  ' , rRet , ' = musttail call ' , ccStr , 'i64 ' , resPc
		, '(ptr %vm, ptr ' , hitIp , ', ptr ' , newSp , ', ptr ' , cfp
		, ', i64 %tos, i64 ' , newM , ')'.
	bLines add: '  ret i64 ' , rRet.

	bLines add: lRmmiss , ':'.
	newIp := tg next: 'nip'.
	bLines add: '  ' , newIp , ' = getelementptr inbounds i8, ptr ' , cip , ', i64 1'.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_return_miss'
		ip: newIp
		sp: newSp
		fp: cfp
		tos: '%tos'
		method: newM
]

{ #category : 'emitting' }
LLVMPass2CmpAndReturnStencils class >> emitReturnSlowStencilNamed: stencilName callingConvention: ccStr target: target fixedNargs: fixedNargs flushTos: flushTosBoolean isBlockRet: isBlockRetBoolean [
	"Cold companion for vm_return_method / vm_return_block (x86_64 & aarch64) when
	 sp == vm->jitBaseRsp."

	| tg bLines needFl flp fl cfp lSlowBase lFast isBlk lSlowBlk lChkBase cipB spB isBase cipC spC newSp sh na na64 na8 spOff |
	tg := LLVMTempNameGenerator prefix: 'rslow_' , stencilName , '_'.
	bLines := OrderedCollection new: 80.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.

	needFl := isBlockRetBoolean not or: [ fixedNargs isNil ].
	fl := ''.
	needFl ifTrue: [
		flp := tg next: 'flp'.
		fl := tg next: 'fl'.
		bLines add: '  ' , flp , ' = getelementptr inbounds i8, ptr %fp, i64 -24'.
		bLines add: '  ' , fl , ' = load i32, ptr ' , flp , ', align 4' ].
	cfp := tg next: 'cfp'.
	lSlowBase := tg label: 'rsbase'.
	lFast := tg label: 'rfast'.
	bLines add: '  ' , cfp , ' = load ptr, ptr %fp, align 8'.
	isBlockRetBoolean ifFalse: [
		isBlk := tg next: 'isblk'.
		lSlowBlk := tg label: 'rsblk'.
		lChkBase := tg label: 'rcbase'.
		bLines add: '  ' , isBlk , ' = icmp uge i32 ' , fl , ', 16777216'.
		bLines add:
			'  br i1 ' , isBlk , ', label %' , lSlowBlk , ', label %'
			, lChkBase , ', !prof !1'.
		bLines add: lSlowBlk , ':'.
		cipB := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
		spB := '%sp'.
		flushTosBoolean ifTrue: [
			spB := tg next: 'spb'.
			bLines add: '  ' , spB , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
			bLines add: '  store i64 %tos, ptr ' , spB , ', align 8' ].
		LLVMPass2HoleHelpers
			emitIndirectTailThunkInto: bLines
			tg: tg
			cc: ccStr
			thunkHole: '@__vm_hole_thunk_return'
			ip: cipB
			sp: spB
			fp: '%fp'
			tos: '%tos'
			method: '%method'.
		bLines add: lChkBase , ':' ].
	isBase := tg next: 'isbase'.
	bLines add: '  ' , isBase , ' = icmp eq ptr ' , cfp , ', null'.
	bLines add:
		'  br i1 ' , isBase , ', label %' , lSlowBase , ', label %'
		, lFast , ', !prof !1'.
	bLines add: lSlowBase , ':'.
	cipC := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	spC := '%sp'.
	flushTosBoolean ifTrue: [
		spC := tg next: 'spc'.
		bLines add: '  ' , spC , ' = getelementptr inbounds i64, ptr %sp, i64 -1'.
		bLines add: '  store i64 %tos, ptr ' , spC , ', align 8' ].
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_caller_return'
		ip: cipC
		sp: spC
		fp: '%fp'
		tos: '%tos'
		method: '%method'.
	bLines add: lFast , ':'.
	fixedNargs
		ifNotNil: [
			newSp := tg next: 'nsp'.
			bLines add:
				'  ' , newSp , ' = getelementptr inbounds i8, ptr %fp, i64 '
				, ((fixedNargs * 8) + 24) printString ]
		ifNil: [
			sh := tg next: 'sh'.
			na := tg next: 'na'.
			na64 := tg next: 'na64'.
			na8 := tg next: 'na8'.
			spOff := tg next: 'spoff'.
			newSp := tg next: 'nsp'.
			bLines add: '  ' , sh , ' = lshr i32 ' , fl , ', 8'.
			bLines add: '  ' , na , ' = and i32 ' , sh , ', 255'.
			bLines add: '  ' , na64 , ' = zext i32 ' , na , ' to i64'.
			bLines add: '  ' , na8 , ' = shl i64 ' , na64 , ', 3'.
			bLines add: '  ' , spOff , ' = add i64 ' , na8 , ', 24'.
			bLines add:
				'  ' , newSp , ' = getelementptr inbounds i8, ptr %fp, i64 ' , spOff ].

	self
		emitReturnSlowFastTailWithNewSp: newSp
		cfp: cfp
		callingConvention: ccStr
		tg: tg
		into: bLines.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'private' }
LLVMPass2CmpAndReturnStencils class >> orderedFcmpPredicateFor: op [
	"Ordered predicates: any comparison with NaN is false."

	op = 'lt' ifTrue: [ ^ 'olt' ].
	op = 'gt' ifTrue: [ ^ 'ogt' ].
	op = 'le' ifTrue: [ ^ 'ole' ].
	op = 'ge' ifTrue: [ ^ 'oge' ].
	self error: 'Unknown comparison: ' , op printString
]

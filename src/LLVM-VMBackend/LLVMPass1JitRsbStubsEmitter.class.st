"
Orchestrator emitting all 60 Pass 1 direct hardware-RSB PIC primitive stubs,
FullBlockClosure activation + slow-path `_impl` stubs, `perform:` /
`perform:with:` / `perform:withArguments:` dispatchers, and 2-way megamorphic
send + miss `_impl` stubs across `x86_64` (`ghccc`) and `aarch64`
(`preserve_nonecc`).

Ported 100% faithfully from `emit_jit_rsb_stubs(arch, cc)` in
the former Python tool `lower_pass1.py`.
"
Class {
	#name : 'LLVMPass1JitRsbStubsEmitter',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'helpers' }
LLVMPass1JitRsbStubsEmitter class >> appendRsbRetSp: spVar res: resVar retAsm: retAsm to: lines [

	self
		appendRsbRetSp: spVar
		res: resVar
		tag: ''
		retAsm: retAsm
		to: lines
]

{ #category : 'helpers' }
LLVMPass1JitRsbStubsEmitter class >> appendRsbRetSp: spVar res: resVar tag: tagString retAsm: retAsm to: lines [

	lines
		add: '  %p_cm' , tagString , ' = getelementptr inbounds i8, ptr %fp, i64 -8';
		add: '  %cm' , tagString , ' = load i64, ptr %p_cm' , tagString , ', align 8';
		add: '  ' , retAsm , '(ptr %vm, ptr ' , spVar , ', ptr %fp, i64 ' , resVar
			, ', i64 %cm' , tagString , ')';
		add: '  unreachable'
]

{ #category : 'helpers' }
LLVMPass1JitRsbStubsEmitter class >> appendTailFallbackNargs: nargsInt callingConvention: ccString to: lines [

	self
		appendTailFallbackNargs: nargsInt
		tag: ''
		callingConvention: ccString
		to: lines
]

{ #category : 'helpers' }
LLVMPass1JitRsbStubsEmitter class >> appendTailFallbackNargs: nargsInt tag: tagString callingConvention: ccString to: lines [

	lines
		add: '  %rfb' , tagString , ' = musttail call ' , ccString
			, ' i64 @llvmir_jit_prim_fallback_' , nargsInt printString
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m)';
		add: '  ret i64 %rfb' , tagString
]

{ #category : 'private' }
LLVMPass1JitRsbStubsEmitter class >> appendBasicNewArgDispatchAndAllocCallingConvention: cc retAsm: retAsm to: lines [

	lines
		add: 'dispatch_fmt:';
		add: '  %sp_fmt0 = lshr i64 %spec, 19';
		add: '  %sp_fmt = and i64 %sp_fmt0, 31';
		add: '  switch i64 %sp_fmt, label %slow [';
		add: '    i64 2, label %fmt_arr';
		add: '    i64 16, label %fmt_byte';
		add: '    i64 3, label %fmt_fixvar';
		add: '    i64 4, label %fmt_fixvar';
		add: '  ]';
		add: 'fmt_arr:';
		add: '  br label %try_alloc';
		add: 'fmt_fixvar:';
		add: '  %ff0 = lshr i64 %spec, 3';
		add: '  %ff = and i64 %ff0, 65535';
		add: '  %fv_ns = add i64 %ff, %nel';
		add: '  br label %try_alloc';
		add: 'fmt_byte:';
		add: '  %nb7 = add i64 %nel, 7';
		add: '  %b_ns = lshr i64 %nb7, 3';
		add: '  %b_rem0 = sub i64 8, %nel';
		add: '  %b_rem = and i64 %b_rem0, 7';
		add: '  %b_fmt = add i64 16, %b_rem';
		add: '  br label %try_alloc';
		add: 'try_alloc:';
		add: '  %nslots = phi i64 [ %nel, %fmt_arr ], [ %fv_ns, %fmt_fixvar ], [ %b_ns, %fmt_byte ]';
		add: '  %hfmt   = phi i64 [ 2, %fmt_arr ], [ %sp_fmt, %fmt_fixvar ], [ %b_fmt, %fmt_byte ]';
		add: '  %fillv  = phi i64 [ %nil, %fmt_arr ], [ %nil, %fmt_fixvar ], [ 0, %fmt_byte ]';
		add: '  %ns_ok = icmp ult i64 %nslots, 255';
		add: '  br i1 %ns_ok, label %chk_eden, label %slow, !prof !0';
		add: 'chk_eden:';
		add: '  %n_nz = icmp ne i64 %nslots, 0';
		add: '  %n_alloc = select i1 %n_nz, i64 %nslots, i64 1';
		add: '  %by0 = shl i64 %n_alloc, 3';
		add: '  %by = add i64 %by0, 8';
		add: '  %p_fsp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offFreeStartP printString;
		add: '  %fsp = load ptr, ptr %p_fsp, align 8';
		add: '  %fs = load i64, ptr %fsp, align 8';
		add: '  %p_stp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offScavThrP printString;
		add: '  %stp = load ptr, ptr %p_stp, align 8';
		add: '  %st = load i64, ptr %stp, align 8';
		add: '  %nfs = add i64 %fs, %by';
		add: '  %fits = icmp ule i64 %nfs, %st';
		add: '  br i1 %fits, label %do_alloc, label %slow, !prof !0';
		add: 'do_alloc:';
		add: '  store i64 %nfs, ptr %fsp, align 8';
		add: '  %objp = inttoptr i64 %fs to ptr';
		add: '  %h_ns = shl i64 %nslots, 56';
		add: '  %h_f = shl i64 %hfmt, 24';
		add: '  %h0 = or i64 %h_ns, %h_f';
		add: '  %h1 = or i64 %h0, %ci64';
		add: '  store i64 %h1, ptr %objp, align 8';
		add: '  %fval = select i1 %n_nz, i64 %fillv, i64 0';
		add: '  br label %fill_loop';
		add: 'fill_loop:';
		add: '  %fi = phi i64 [ 0, %do_alloc ], [ %fi_n, %fill_loop ]';
		add: '  %fi8 = shl i64 %fi, 3';
		add: '  %foff = add i64 %fi8, 8';
		add: '  %fp_el = getelementptr inbounds i8, ptr %objp, i64 %foff';
		add: '  store i64 %fval, ptr %fp_el, align 8';
		add: '  %fi_n = add nuw nsw i64 %fi, 1';
		add: '  %fdone = icmp eq i64 %fi_n, %n_alloc';
		add: '  br i1 %fdone, label %done, label %fill_loop, !llvm.loop !2';
		add: 'done:';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 2'.
	self
		appendRsbRetSp: '%nsp'
		res: '%fs'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	self
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'private' }
LLVMPass1JitRsbStubsEmitter class >> appendPerformMegaProbeNargs32: nargs32 nargsHigh: nargsHigh computedBy: nargsLines to: lines [
	"Look up %sel for the class of %rcvr in the megamorphic cache, and fill it from the methodCache.
	 Continue at `dispatch`, from mega_hit0, mega_hit1 or fill_hit, or at `slow`, where nothing has
	 changed yet."

	lines
		add: 'chk_sfwd:';
		add: '  %sp_p = inttoptr i64 %sel to ptr';
		add: '  %sh = load i32, ptr %sp_p, align 4';
		add: '  %sf = and i32 %sh, 4194295';
		add: '  %sfwd = icmp eq i32 %sf, 0';
		add: '  br i1 %sfwd, label %slow, label %get_ct, !prof !1';
		add: 'get_ct:';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %r_imm = icmp ne i64 %rt, 0';
		add: '  br i1 %r_imm, label %have_ct, label %ld_ct';
		add: 'ld_ct:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %rh = load i32, ptr %rp, align 4';
		add: '  %rci = and i32 %rh, 4194303';
		add: '  %rci64 = zext i32 %rci to i64';
		add: '  br label %have_ct';
		add: 'have_ct:';
		add: '  %ctag = phi i64 [ %rt, %get_ct ], [ %rci64, %ld_ct ]';
		add: '  %ct_nz = icmp ne i64 %ctag, 0';
		add: '  %ct_nf = icmp ne i64 %ctag, 8';
		add: '  %ct_ok = and i1 %ct_nz, %ct_nf';
		add: '  br i1 %ct_ok, label %mega_probe, label %slow, !prof !0';
		add: 'mega_probe:';
		addAll: nargsLines;
		add: '  %want_ctna = or i64 %ctag, ' , nargsHigh;
		add: '  %p_mg = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitMega printString;
		add: '  %mg = load ptr, ptr %p_mg, align 8';
		add: '  %s_sh3 = lshr i64 %sel, 3';
		add: '  %s_sh14 = lshr i64 %sel, 14';
		add: '  %msh = xor i64 %s_sh3, %s_sh14';
		add: '  %ct_sh5 = shl i64 %ctag, 5';
		add: '  %ct_sr6 = lshr i64 %ctag, 6';
		add: '  %ch0 = xor i64 %ctag, %ct_sh5';
		add: '  %mch = xor i64 %ch0, %ct_sr6';
		add: '  %mh = xor i64 %msh, %mch';
		add: '  %set_ix = and i64 %mh, 2047';
		add: '  %mbo = shl i64 %set_ix, 6';
		add: '  %me0 = getelementptr inbounds i8, ptr %mg, i64 %mbo';
		add: '  %e0_sel = load i64, ptr %me0, align 8';
		add: '  %p_e0ct = getelementptr inbounds i8, ptr %me0, i64 8';
		add: '  %e0_ctna = load i64, ptr %p_e0ct, align 8';
		add: '  %ok0_sel = icmp eq i64 %e0_sel, %sel';
		add: '  %ok0_ct = icmp eq i64 %e0_ctna, %want_ctna';
		add: '  %mhit0 = and i1 %ok0_sel, %ok0_ct';
		add: '  br i1 %mhit0, label %mega_hit0, label %mega_way1, !prof !0';
		add: 'mega_hit0:';
		add: '  %p_e0cm = getelementptr inbounds i8, ptr %me0, i64 16';
		add: '  %e0cm = load i64, ptr %p_e0cm, align 8';
		add: '  %p_e0tgt = getelementptr inbounds i8, ptr %me0, i64 24';
		add: '  %e0tgt = load ptr, ptr %p_e0tgt, align 8';
		add: '  br label %dispatch';
		add: 'mega_way1:';
		add: '  %me1 = getelementptr inbounds i8, ptr %me0, i64 32';
		add: '  %e1_sel = load i64, ptr %me1, align 8';
		add: '  %p_e1ct = getelementptr inbounds i8, ptr %me1, i64 8';
		add: '  %e1_ctna = load i64, ptr %p_e1ct, align 8';
		add: '  %ok1_sel = icmp eq i64 %e1_sel, %sel';
		add: '  %ok1_ct = icmp eq i64 %e1_ctna, %want_ctna';
		add: '  %mhit1 = and i1 %ok1_sel, %ok1_ct';
		add: '  br i1 %mhit1, label %mega_hit1, label %mega_fill, !prof !0';
		add: 'mega_hit1:';
		add: '  %p_e1cm = getelementptr inbounds i8, ptr %me1, i64 16';
		add: '  %e1cm = load i64, ptr %p_e1cm, align 8';
		add: '  %p_e1tgt = getelementptr inbounds i8, ptr %me1, i64 24';
		add: '  %e1tgt = load ptr, ptr %p_e1tgt, align 8';
		add: '  br label %dispatch';
		add: 'mega_fill:';
		add: '  %ftgt = call ptr @llvmir_jit_mega_fill_aligned(ptr %vm, i64 %sel, i64 %ctag, i32 ' , nargs32 , ')';
		add: '  %has_f = icmp ne ptr %ftgt, null';
		add: '  br i1 %has_f, label %fill_hit, label %slow, !prof !0';
		add: 'fill_hit:';
		add: '  %p_fcm = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr1 printString;
		add: '  %fcm = load i64, ptr %p_fcm, align 8';
		add: '  br label %dispatch'
]

{ #category : 'private' }
LLVMPass1JitRsbStubsEmitter class >> appendPerformPureAndQuick: pNa callingConvention: cc retAsm: retAsm to: lines [

	| callNa |
	callNa := pNa + 1.
	lines
		add: 'do_pure:';
		add: '  %p_jc = getelementptr inbounds i8, ptr %ent, i64 56';
		add: '  %jc = load ptr, ptr %p_jc, align 8';
		add: '  %has_jc = icmp ne ptr %jc, null';
		add: '  %p_hc = getelementptr inbounds i8, ptr %ent, i64 52';
		add: '  %hc = load i32, ptr %p_hc, align 4';
		add: '  %is_p2jit = icmp eq i32 %hc, 0';
		add: '  %p_nn = getelementptr inbounds i8, ptr %ent, i64 44';
		add: '  %nn32 = load i32, ptr %p_nn, align 4';
		add: '  %nn_ok = icmp ult i32 %nn32, 254';
		add: '  %p_fl = getelementptr inbounds i8, ptr %ent, i64 48';
		add: '  %fl32 = load i32, ptr %p_fl, align 4';
		add: '  %fl_na0 = lshr i32 %fl32, 8';
		add: '  %fl_na = and i32 %fl_na0, 255';
		add: '  %na_ok = icmp eq i32 %fl_na, ' , pNa printString;
		add: '  %ok1 = and i1 %has_jc, %is_p2jit';
		add: '  %ok2 = and i1 %nn_ok, %na_ok';
		add: '  %ok_all = and i1 %ok1, %ok2';
		add: '  br i1 %ok_all, label %push_fr, label %slow, !prof !0';
		add: 'push_fr:'.
	pNa = 0 ifFalse: [
		lines
			add: '  %a1 = load i64, ptr %sp, align 8';
			add: '  store i64 %a1, ptr %p_sel, align 8' ].
	lines
		add: '  %p_cm = getelementptr inbounds i8, ptr %ent, i64 24';
		add: '  %nm = load i64, ptr %p_cm, align 8';
		add: '  %p_nil = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offNil printString;
		add: '  %nil = load i64, ptr %p_nil, align 8';
		add: '  %fl64 = zext i32 %fl32 to i64';
		add: '  %sp_base = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %sp1 = getelementptr inbounds i8, ptr %sp_base, i64 -48';
		add: '  %f40 = getelementptr inbounds i8, ptr %sp1, i64 40';
		add: '  store ptr %ip, ptr %f40, align 8';
		add: '  %f32 = getelementptr inbounds i8, ptr %sp1, i64 32';
		add: '  store ptr %fp, ptr %f32, align 8';
		add: '  %f24 = getelementptr inbounds i8, ptr %sp1, i64 24';
		add: '  store i64 %nm, ptr %f24, align 8';
		add: '  %f16 = getelementptr inbounds i8, ptr %sp1, i64 16';
		add: '  store i64 %nil, ptr %f16, align 8';
		add: '  %f8 = getelementptr inbounds i8, ptr %sp1, i64 8';
		add: '  store i64 %fl64, ptr %f8, align 8';
		add: '  store i64 %rcvr, ptr %sp1, align 8';
		add: '  %has_nils = icmp ne i32 %nn32, 0';
		add: '  br i1 %has_nils, label %nil_pre, label %chk_lim, !prof !1';
		add: 'nil_pre:';
		add: '  %nn64 = zext i32 %nn32 to i64';
		add: '  br label %nil_loop';
		add: 'nil_loop:';
		add: '  %ni = phi i64 [ 0, %nil_pre ], [ %ni_n, %nil_loop ]';
		add: '  %sp_n = phi ptr [ %sp1, %nil_pre ], [ %sp_n1, %nil_loop ]';
		add: '  %sp_n1 = getelementptr inbounds i64, ptr %sp_n, i64 -1';
		add: '  store i64 %nil, ptr %sp_n1, align 8';
		add: '  %ni_n = add nuw nsw i64 %ni, 1';
		add: '  %ndone = icmp eq i64 %ni_n, %nn64';
		add: '  br i1 %ndone, label %chk_lim, label %nil_loop, !llvm.loop !2';
		add: 'chk_lim:';
		add: '  %sp2 = phi ptr [ %sp1, %push_fr ], [ %sp_n1, %nil_loop ]';
		add: '  %p_limp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offStackLimP printString;
		add: '  %limp = load ptr, ptr %p_limp, align 8';
		add: '  %lim = load volatile ptr, ptr %limp, align 8';
		add: '  %ovf = icmp ult ptr %sp2, %lim';
		add: '  br i1 %ovf, label %do_ovf, label %go_jit, !prof !1';
		add: 'do_ovf:';
		add: '  %p_io = getelementptr inbounds i8, ptr %ent, i64 40';
		add: '  %io32 = load i32, ptr %p_io, align 4';
		add: '  %io64 = zext i32 %io32 to i64';
		add: '  %nmp = inttoptr i64 %nm to ptr';
		add: '  %new_ip = getelementptr inbounds i8, ptr %nmp, i64 %io64';
		add: '  %ro = musttail call ' , cc
			, ' i64 @llvmir_thunk_overflow(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %nm)';
		add: '  ret i64 %ro';
		add: 'go_jit:';
		add: '  %rj = musttail call ' , cc
			, ' i64 %jc(ptr %vm, ptr poison, ptr %sp2, ptr %f32, i64 0, i64 %nm)';
		add: '  ret i64 %rj'.
	pNa = 0
		ifTrue: [
			lines
				add: 'chk_q:';
				add: '  %is_q = icmp ule i64 %pf, 519';
				add: '  br i1 %is_q, label %do_q, label %slow, !prof !0';
				add: 'do_q:';
				add: '  %q_iv = icmp uge i64 %pf, 264';
				add: '  br i1 %q_iv, label %q_ldiv, label %q_const, !prof !0';
				add: 'q_ldiv:';
				add: '  ; Matches StackInterpreter>>executeQuickPrimitive & Cogit>>genQuickReturnInstVar';
				add: '  ; (Opal never emits quick-return ivar primitives 264..266 for Context slots 0..2).';
				add: '  %qi = sub nsw i64 %pf, 264';
				add: '  %qo = shl nuw nsw i64 %qi, 3';
				add: '  %qo8 = add nuw nsw i64 %qo, 8';
				add: '  %qrp = inttoptr i64 %rcvr to ptr';
				add: '  %qp = getelementptr inbounds i8, ptr %qrp, i64 %qo8';
				add: '  %qv = load i64, ptr %qp, align 8';
				add: '  br label %q_ret';
				add: 'q_const:';
				add: '  %q256 = icmp eq i64 %pf, 256';
				add: '  %q257 = icmp eq i64 %pf, 257';
				add: '  %q258 = icmp eq i64 %pf, 258';
				add: '  %q259 = icmp eq i64 %pf, 259';
				add: '  %p_qt = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offTrue printString;
				add: '  %qt = load i64, ptr %p_qt, align 8';
				add: '  %p_qf = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offFalse printString;
				add: '  %qf = load i64, ptr %p_qf, align 8';
				add: '  %p_qn = getelementptr inbounds i8, ptr %vm, i64 '
					, LLVMHotStateOffsets offNil printString;
				add: '  %qn = load i64, ptr %p_qn, align 8';
				add: '  %qs0 = sub nsw i64 %pf, 261';
				add: '  %qs1 = shl nsw i64 %qs0, 3';
				add: '  %qs = or i64 %qs1, 1';
				add: '  %qv3 = select i1 %q259, i64 %qn, i64 %qs';
				add: '  %qv2 = select i1 %q258, i64 %qf, i64 %qv3';
				add: '  %qv1 = select i1 %q257, i64 %qt, i64 %qv2';
				add: '  %qv0 = select i1 %q256, i64 %rcvr, i64 %qv1';
				add: '  br label %q_ret';
				add: 'q_ret:';
				add: '  %qres = phi i64 [ %qv, %q_ldiv ], [ %qv0, %q_const ]';
				add: '  %qnsp = getelementptr inbounds i64, ptr %sp, i64 2'.
			self
				appendRsbRetSp: '%qnsp'
				res: '%qres'
				tag: '_q'
				retAsm: retAsm
				to: lines ]
		ifFalse: [
			lines
				add: 'chk_q:';
				add: '  br label %slow' ].
	lines add: 'slow:'.
	self
		appendTailFallbackNargs: callNa
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'private' }
LLVMPass1JitRsbStubsEmitter class >> appendPerformWithArgsDispatchCallingConvention: cc to: lines [

	lines
		add: 'dispatch:';
		add: '  %tgt_cm = phi i64 [ %e0cm, %mega_hit0 ], [ %e1cm, %mega_hit1 ], [ %fcm, %fill_hit ]';
		add: '  %tgt_fn = phi ptr [ %e0tgt, %mega_hit0 ], [ %e1tgt, %mega_hit1 ], [ %ftgt, %fill_hit ]';
		add: '  switch i8 %ns8, label %slow [';
		add: '    i8 0, label %d0';
		add: '    i8 1, label %d1';
		add: '    i8 2, label %d2';
		add: '    i8 3, label %d3';
		add: '    i8 4, label %d4';
		add: '  ]';
		add: 'd0:';
		add: '  %sp0 = getelementptr inbounds i64, ptr %sp, i64 3';
		add: '  %r0 = musttail call ' , cc
			, ' i64 %tgt_fn(ptr %vm, ptr %ip, ptr %sp0, ptr %fp, i64 %rcvr, i64 %tgt_cm)';
		add: '  ret i64 %r0';
		add: 'd1:';
		add: '  %p_a0_1 = getelementptr inbounds i8, ptr %ap, i64 8';
		add: '  %a0_1 = load i64, ptr %p_a0_1, align 8';
		add: '  store i64 %a0_1, ptr %p_sel, align 8';
		add: '  %r1 = musttail call ' , cc
			, ' i64 %tgt_fn(ptr %vm, ptr %ip, ptr %p_sel, ptr %fp, i64 %rcvr, i64 %tgt_cm)';
		add: '  ret i64 %r1';
		add: 'd2:';
		add: '  %p_a0_2 = getelementptr inbounds i8, ptr %ap, i64 8';
		add: '  %a0_2 = load i64, ptr %p_a0_2, align 8';
		add: '  %p_a1_2 = getelementptr inbounds i8, ptr %ap, i64 16';
		add: '  %a1_2 = load i64, ptr %p_a1_2, align 8';
		add: '  store i64 %a0_2, ptr %p_sel, align 8';
		add: '  store i64 %a1_2, ptr %sp, align 8';
		add: '  %r2 = musttail call ' , cc
			, ' i64 %tgt_fn(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %tgt_cm)';
		add: '  ret i64 %r2';
		add: 'd3:';
		add: '  %p_a0_3 = getelementptr inbounds i8, ptr %ap, i64 8';
		add: '  %a0_3 = load i64, ptr %p_a0_3, align 8';
		add: '  %p_a1_3 = getelementptr inbounds i8, ptr %ap, i64 16';
		add: '  %a1_3 = load i64, ptr %p_a1_3, align 8';
		add: '  %p_a2_3 = getelementptr inbounds i8, ptr %ap, i64 24';
		add: '  %a2_3 = load i64, ptr %p_a2_3, align 8';
		add: '  store i64 %a0_3, ptr %p_sel, align 8';
		add: '  store i64 %a1_3, ptr %sp, align 8';
		add: '  %sp3 = getelementptr inbounds i64, ptr %sp, i64 -1';
		add: '  store i64 %a2_3, ptr %sp3, align 8';
		add: '  %r3 = musttail call ' , cc
			, ' i64 %tgt_fn(ptr %vm, ptr %ip, ptr %sp3, ptr %fp, i64 %rcvr, i64 %tgt_cm)';
		add: '  ret i64 %r3';
		add: 'd4:';
		add: '  %p_a0_4 = getelementptr inbounds i8, ptr %ap, i64 8';
		add: '  %a0_4 = load i64, ptr %p_a0_4, align 8';
		add: '  %p_a1_4 = getelementptr inbounds i8, ptr %ap, i64 16';
		add: '  %a1_4 = load i64, ptr %p_a1_4, align 8';
		add: '  %p_a2_4 = getelementptr inbounds i8, ptr %ap, i64 24';
		add: '  %a2_4 = load i64, ptr %p_a2_4, align 8';
		add: '  %p_a3_4 = getelementptr inbounds i8, ptr %ap, i64 32';
		add: '  %a3_4 = load i64, ptr %p_a3_4, align 8';
		add: '  store i64 %a0_4, ptr %p_sel, align 8';
		add: '  store i64 %a1_4, ptr %sp, align 8';
		add: '  %sp4a = getelementptr inbounds i64, ptr %sp, i64 -1';
		add: '  store i64 %a2_4, ptr %sp4a, align 8';
		add: '  %sp4b = getelementptr inbounds i64, ptr %sp, i64 -2';
		add: '  store i64 %a3_4, ptr %sp4b, align 8';
		add: '  %r4 = musttail call ' , cc
			, ' i64 %tgt_fn(ptr %vm, ptr %ip, ptr %sp4b, ptr %fp, i64 %rcvr, i64 %tgt_cm)';
		add: '  ret i64 %r4';
		add: 'slow:'.
	self
		appendTailFallbackNargs: 2
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'utilities' }
LLVMPass1JitRsbStubsEmitter class >> callingConventionForArch: archString [

	archString = 'x86_64' ifTrue: [ ^ 'ghccc' ].
	archString = 'aarch64' ifTrue: [ ^ 'preserve_nonecc' ].
	self error: 'Unsupported Pass-1 JIT RSB architecture: ' , archString printString
]

{ #category : 'emitting' }
LLVMPass1JitRsbStubsEmitter class >> emitForArch: archString [

	^ self
		  emitForArch: archString
		  callingConvention: (self callingConventionForArch: archString)
]

{ #category : 'emitting' }
LLVMPass1JitRsbStubsEmitter class >> emitForArch: archString callingConvention: ccString [
	"Emit Single-Source-of-Truth direct hardware-RSB PIC primitive stubs and
	 FullBlockClosure activation stubs (compiled natively for BOTH x86-64 and AArch64)."

	| retAsm lines |
	retAsm := self retAsmForArch: archString.
	lines := OrderedCollection new: 4000.

	self emitHeaderDeclarationsCallingConvention: ccString into: lines.

	"0-arg Direct RSB PIC Primitive Stubs"
	self emitPrimClassCallingConvention: ccString retAsm: retAsm into: lines.
	LLVMPass1JitRsbArithCmpStubs
		emitPrimAsFloatCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimHashMultiplyCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimImmAsIntCallingConvention: ccString retAsm: retAsm into: lines.
	self emitPrimIdHashCallingConvention: ccString retAsm: retAsm into: lines.
	LLVMPass1JitRsbCollectionClosureStubs
		emitPrimSizeCallingConvention: ccString retAsm: retAsm into: lines.
	self
		emitPrimCloneCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimBasicNewCallingConvention: ccString retAsm: retAsm into: lines.

	"1-arg Direct RSB PIC Primitive Stubs"
	LLVMPass1JitRsbArithCmpStubs
		emitPrimBitXorCallingConvention: ccString retAsm: retAsm into: lines.
	#( #( 'bitand' 'and' ) #( 'bitor' 'or' ) ) do: [ :spec |
		LLVMPass1JitRsbArithCmpStubs
			emitPrimBitwiseNamed: spec first
			op: spec second
			callingConvention: ccString
			retAsm: retAsm
			into: lines ].
	LLVMPass1JitRsbArithCmpStubs
		emitPrimBitShiftCallingConvention: ccString retAsm: retAsm into: lines.
	#(
		#( 'add' '@llvm.sadd.with.overflow.i64' )
		#( 'sub' '@llvm.ssub.with.overflow.i64' )
	) do: [ :spec |
		LLVMPass1JitRsbArithCmpStubs
			emitPrimAddSubNamed: spec first
			intrinsic: spec second
			callingConvention: ccString
			retAsm: retAsm
			into: lines ].
	LLVMPass1JitRsbArithCmpStubs
		emitPrimMulCallingConvention: ccString retAsm: retAsm into: lines.
	#( #( 'mod' 'urem' ) #( 'intdiv' 'udiv' ) ) do: [ :spec |
		LLVMPass1JitRsbArithCmpStubs
			emitPrimDivModNamed: spec first
			divOp: spec second
			callingConvention: ccString
			retAsm: retAsm
			into: lines ].
	#(
		#( 'lt' 'slt' )
		#( 'gt' 'sgt' )
		#( 'le' 'sle' )
		#( 'ge' 'sge' )
		#( 'eq' 'eq' )
		#( 'ne' 'ne' )
	) do: [ :spec |
		LLVMPass1JitRsbArithCmpStubs
			emitPrimCompareNamed: spec first
			predicate: spec second
			callingConvention: ccString
			retAsm: retAsm
			into: lines ].
	self emitPrimBasicNewArgCallingConvention: ccString retAsm: retAsm into: lines.
	LLVMPass1JitRsbArithCmpStubs
		emitPrimAsCharCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimSmiAsCharCallingConvention: ccString retAsm: retAsm into: lines.
	#( #( 'identical' 'eq' ) #( 'not_identical' 'ne' ) ) do: [ :spec |
		LLVMPass1JitRsbArithCmpStubs
			emitPrimIdentityNamed: spec first
			predicate: spec second
			callingConvention: ccString
			retAsm: retAsm
			into: lines ].

	"1-arg to 4-arg Collection & String Direct RSB PIC Primitive Stubs"
	LLVMPass1JitRsbCollectionClosureStubs
		emitPrimAtCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimStringAtCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimObjectAtCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimStringCompareCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimAtPutCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimStringAtPutCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimStringHashCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimIndexOfAsciiCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimStringReplaceCallingConvention: ccString retAsm: retAsm into: lines.

	"Direct Hardware-RSB FullBlockClosure Activation Stubs (0, 1, 2 args + NoCS)"
	{
		{ 0. false }.
		{ 1. false }.
		{ 2. false }.
		{ 0. true } } do: [ :spec |
		| na isNocs |
		na := spec first.
		isNocs := spec second.
		LLVMPass1JitRsbCollectionClosureStubs
			emitPicBlockStubNargs: na
			isNoContextSwitch: isNocs
			callingConvention: ccString
			into: lines.
		isNocs ifFalse: [
			LLVMPass1JitRsbCollectionClosureStubs
				emitPicBlockSlowImplNargs: na
				callingConvention: ccString
				into: lines ] ].

	"Additional Direct Hardware-RSB PIC Leaf Stubs & perform: / megamorphic Stubs"
	self emitPrimMakePointCallingConvention: ccString retAsm: retAsm into: lines.
	LLVMPass1JitRsbArithCmpStubs
		emitPrimTruncatedCallingConvention: ccString retAsm: retAsm into: lines.
	LLVMPass1JitRsbCollectionClosureStubs
		emitPrimIntAtCallingConvention: ccString retAsm: retAsm into: lines;
		emitPrimIntAtPutCallingConvention: ccString retAsm: retAsm into: lines.
	#( 0 1 ) do: [ :pNa |
		self
			emitPrimPerform: pNa
			callingConvention: ccString
			retAsm: retAsm
			into: lines ].
	#( 2 3 ) do: [ :pNa |
		self emitPrimPerformShifting: pNa callingConvention: ccString into: lines ].
	self
		emitPrimPerformWithArgsCallingConvention: ccString retAsm: retAsm into: lines;
		emitQuickInstVarCallingConvention: ccString retAsm: retAsm into: lines.
	0 to: 2 do: [ :na |
		self
			emitMegaSendAndMiss: na
			callingConvention: ccString
			into: lines ].

	^ (String lf join: lines) , String lf
]

{ #category : 'emitting - header' }
LLVMPass1JitRsbStubsEmitter class >> emitHeaderDeclarationsCallingConvention: cc into: lines [

	lines
		add: '';
		add: '; =========================================================================';
		add: '; Direct Hardware-RSB PIC Primitive & FullBlockClosure Stubs (x86-64 & AArch64)';
		add: '; =========================================================================';
		add: 'declare ' , cc
			, ' i64 @llvmir_thunk_overflow(ptr, ptr, ptr, ptr, i64, i64) nounwind'.
	0 to: 4 do: [ :na |
		lines add: 'declare ' , cc , ' i64 @llvmir_jit_prim_fallback_' , na printString
			, '(ptr, ptr, ptr, ptr, i64, i64) cold noinline nounwind' ].
	0 to: 2 do: [ :na |
		lines add: 'declare ' , cc , ' i64 @llvmir_jit_pic_block_slow_' , na printString
			, '(ptr, ptr, ptr, ptr, i64, i64) cold noinline nounwind' ].
	0 to: 2 do: [ :na |
		lines add: 'declare ' , cc , ' i64 @llvmir_jit_mega_miss_' , na printString
			, '(ptr, ptr, ptr, ptr, i64, i64) cold noinline nounwind' ]
]

{ #category : 'emitting - megamorphic' }
LLVMPass1JitRsbStubsEmitter class >> emitMegaSendAndMiss: na callingConvention: cc into: lines [

	| spMissArg naHi |
	spMissArg := na = 0 ifTrue: [ '%sp_m' ] ifFalse: [ '%sp' ].
	naHi := na bitShift: 32.
	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_mega_send_' , na printString
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %sel) nounwind "no-builtins" {';
		add: '  %p_ct = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr0 printString;
		add: '  %ctag = load i64, ptr %p_ct, align 8';
		add: '  %ct_nz = icmp ne i64 %ctag, 0';
		add: '  %ct_nf = icmp ne i64 %ctag, 8';
		add: '  %ct_ok = and i1 %ct_nz, %ct_nf';
		add: '  br i1 %ct_ok, label %mega_probe, label %miss, !prof !0';
		add: 'mega_probe:';
		add: '  %p_mg = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitMega printString;
		add: '  %mg = load ptr, ptr %p_mg, align 8';
		add: '  %s_sh3 = lshr i64 %sel, 3';
		add: '  %s_sh14 = lshr i64 %sel, 14';
		add: '  %msh = xor i64 %s_sh3, %s_sh14';
		add: '  %ct_sh5 = shl i64 %ctag, 5';
		add: '  %ct_sr6 = lshr i64 %ctag, 6';
		add: '  %ch0 = xor i64 %ctag, %ct_sh5';
		add: '  %mch = xor i64 %ch0, %ct_sr6';
		add: '  %mh = xor i64 %msh, %mch';
		add: '  %set_ix = and i64 %mh, 2047';
		add: '  %mbo = shl i64 %set_ix, 6';
		add: '  %me0 = getelementptr inbounds i8, ptr %mg, i64 %mbo';
		add: '  %want_ctna = or i64 %ctag, ' , naHi printString;
		add: '  %e0_sel = load i64, ptr %me0, align 8';
		add: '  %p_e0ct = getelementptr inbounds i8, ptr %me0, i64 8';
		add: '  %e0_ctna = load i64, ptr %p_e0ct, align 8';
		add: '  %ok0_sel = icmp eq i64 %e0_sel, %sel';
		add: '  %ok0_ct = icmp eq i64 %e0_ctna, %want_ctna';
		add: '  %mhit0 = and i1 %ok0_sel, %ok0_ct';
		add: '  br i1 %mhit0, label %mega_hit0, label %mega_way1, !prof !0';
		add: 'mega_hit0:';
		add: '  %p_e0cm = getelementptr inbounds i8, ptr %me0, i64 16';
		add: '  %e0cm = load i64, ptr %p_e0cm, align 8';
		add: '  %p_e0tgt = getelementptr inbounds i8, ptr %me0, i64 24';
		add: '  %e0tgt = load ptr, ptr %p_e0tgt, align 8';
		add: '  %r_hit0 = musttail call ' , cc
			, ' i64 %e0tgt(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %e0cm)';
		add: '  ret i64 %r_hit0';
		add: 'mega_way1:';
		add: '  %me1 = getelementptr inbounds i8, ptr %me0, i64 32';
		add: '  %e1_sel = load i64, ptr %me1, align 8';
		add: '  %p_e1ct = getelementptr inbounds i8, ptr %me1, i64 8';
		add: '  %e1_ctna = load i64, ptr %p_e1ct, align 8';
		add: '  %ok1_sel = icmp eq i64 %e1_sel, %sel';
		add: '  %ok1_ct = icmp eq i64 %e1_ctna, %want_ctna';
		add: '  %mhit1 = and i1 %ok1_sel, %ok1_ct';
		add: '  br i1 %mhit1, label %mega_hit1, label %mega_fill, !prof !0';
		add: 'mega_hit1:';
		add: '  %p_e1cm = getelementptr inbounds i8, ptr %me1, i64 16';
		add: '  %e1cm = load i64, ptr %p_e1cm, align 8';
		add: '  %p_e1tgt = getelementptr inbounds i8, ptr %me1, i64 24';
		add: '  %e1tgt = load ptr, ptr %p_e1tgt, align 8';
		add: '  %r_hit1 = musttail call ' , cc
			, ' i64 %e1tgt(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %e1cm)';
		add: '  ret i64 %r_hit1';
		add: 'mega_fill:';
		add: '  %ftgt = call ptr @llvmir_jit_mega_fill_aligned(ptr %vm, i64 %sel, i64 %ctag, i32 '
			, na printString , ')';
		add: '  %has_f = icmp ne ptr %ftgt, null';
		add: '  br i1 %has_f, label %fill_hit, label %miss, !prof !0';
		add: 'fill_hit:';
		add: '  %p_fcm = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr1 printString;
		add: '  %fcm = load i64, ptr %p_fcm, align 8';
		add: '  %r_fh = musttail call ' , cc
			, ' i64 %ftgt(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %fcm)';
		add: '  ret i64 %r_fh';
		add: 'miss:';
		add: '  %rm = musttail call ' , cc , ' i64 @llvmir_jit_mega_miss_' , na printString
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %sel)';
		add: '  ret i64 %rm';
		add: '}';
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_mega_miss_' , na printString
			, '_impl(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %sel) cold noinline nounwind {'.
	na = 0 ifTrue: [
		lines
			add: '  %sp_m = getelementptr inbounds i64, ptr %sp, i64 -1';
			add: '  store i64 %rcvr, ptr %sp_m, align 8' ].
	lines
		add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offArgcP printString;
		add: '  %acp = load ptr, ptr %p_acp, align 8';
		add: '  store i64 ' , na printString , ', ptr %acp, align 8';
		add: '  %p_cm = getelementptr inbounds i8, ptr %fp, i64 -8';
		add: '  %caller_m = load i64, ptr %p_cm, align 8';
		add: '  %rm = musttail call ' , cc
			, ' i64 @llvmir_jit_thunk_pic_miss_impl(ptr %vm, ptr %ip, ptr ' , spMissArg
			, ', ptr %fp, i64 %sel, i64 %caller_m)';
		add: '  ret i64 %rm';
		add: '}'
]

{ #category : 'emitting - object' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimBasicNewArgCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_basic_new_arg(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %at = and i64 %arg, 1';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %a_smi = icmp ne i64 %at, 0';
		add: '  %r_ptr = icmp eq i64 %rt, 0';
		add: '  %ok0 = and i1 %a_smi, %r_ptr';
		add: '  br i1 %ok0, label %chk_n, label %slow, !prof !0';
		add: 'chk_n:';
		add: '  %nel = ashr i64 %arg, 3';
		add: '  %nel_ok = icmp ult i64 %nel, 2033';
		add: '  br i1 %nel_ok, label %chk_beh, label %slow, !prof !0';
		add: 'chk_beh:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %rh = load i32, ptr %rp, align 4';
		add: '  %rfmt0 = lshr i32 %rh, 24';
		add: '  %rfmt = and i32 %rfmt0, 31';
		add: '  %rf_ok = icmp ule i32 %rfmt, 5';
		add: '  %p_rns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %rns = load i8, ptr %p_rns, align 1';
		add: '  %rns_ok = icmp ugt i8 %rns, 2';
		add: '  %b_ok = and i1 %rf_ok, %rns_ok';
		add: '  br i1 %b_ok, label %chk_spec, label %slow, !prof !0';
		add: 'chk_spec:';
		add: '  %p_spec = getelementptr inbounds i8, ptr %rp, i64 24';
		add: '  %spec = load i64, ptr %p_spec, align 8';
		add: '  %spec_t = and i64 %spec, 7';
		add: '  %spec_smi = icmp eq i64 %spec_t, 1';
		add: '  %p_ci = getelementptr inbounds i8, ptr %rp, i64 4';
		add: '  %ci_raw = load i32, ptr %p_ci, align 4';
		add: '  %ci = and i32 %ci_raw, 4194303';
		add: '  %ci_nz = icmp ne i32 %ci, 0';
		add: '  %ok1 = and i1 %spec_smi, %ci_nz';
		add: '  br i1 %ok1, label %chk_ctbl, label %slow, !prof !0';
		add: 'chk_ctbl:';
		add: '  %p_hr = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offHiddenRoots printString;
		add: '  %hr = load i64, ptr %p_hr, align 8';
		add: '  %hrp = inttoptr i64 %hr to ptr';
		add: '  %ci64 = zext i32 %ci to i64';
		add: '  %maj = lshr i64 %ci64, 10';
		add: '  %maj8 = shl i64 %maj, 3';
		add: '  %majoff = add i64 %maj8, 8';
		add: '  %pagep = getelementptr inbounds i8, ptr %hrp, i64 %majoff';
		add: '  %page = load i64, ptr %pagep, align 8';
		add: '  %p_nil = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offNil printString;
		add: '  %nil = load i64, ptr %p_nil, align 8';
		add: '  %pg_ok = icmp ne i64 %page, %nil';
		add: '  br i1 %pg_ok, label %chk_ctbl2, label %slow, !prof !0';
		add: 'chk_ctbl2:';
		add: '  %pageptr = inttoptr i64 %page to ptr';
		add: '  %min = and i64 %ci64, 1023';
		add: '  %min8 = shl i64 %min, 3';
		add: '  %minoff = add i64 %min8, 8';
		add: '  %clsp = getelementptr inbounds i8, ptr %pageptr, i64 %minoff';
		add: '  %cls = load i64, ptr %clsp, align 8';
		add: '  %cmatch = icmp eq i64 %cls, %rcvr';
		add: '  br i1 %cmatch, label %dispatch_fmt, label %slow, !prof !0'.
	self
		appendBasicNewArgDispatchAndAllocCallingConvention: cc
		retAsm: retAsm
		to: lines
]

{ #category : 'emitting - object' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimBasicNewCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_basic_new(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %rptr_ok = icmp eq i64 %rt, 0';
		add: '  br i1 %rptr_ok, label %chk_beh, label %slow, !prof !0';
		add: 'chk_beh:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %rh = load i32, ptr %rp, align 4';
		add: '  %rfmt0 = lshr i32 %rh, 24';
		add: '  %rfmt = and i32 %rfmt0, 31';
		add: '  %rf_ok = icmp ule i32 %rfmt, 5';
		add: '  %p_rns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %rns = load i8, ptr %p_rns, align 1';
		add: '  %rns_ok = icmp ugt i8 %rns, 2';
		add: '  %b_ok = and i1 %rf_ok, %rns_ok';
		add: '  br i1 %b_ok, label %chk_spec, label %slow, !prof !0';
		add: 'chk_spec:';
		add: '  %p_spec = getelementptr inbounds i8, ptr %rp, i64 24';
		add: '  %spec = load i64, ptr %p_spec, align 8';
		add: '  %spec_t = and i64 %spec, 7';
		add: '  %spec_smi = icmp eq i64 %spec_t, 1';
		add: '  %p_ci = getelementptr inbounds i8, ptr %rp, i64 4';
		add: '  %ci_raw = load i32, ptr %p_ci, align 4';
		add: '  %ci = and i32 %ci_raw, 4194303';
		add: '  %ci_nz = icmp ne i32 %ci, 0';
		add: '  %sp_fmt0 = lshr i64 %spec, 19';
		add: '  %sp_fmt = and i64 %sp_fmt0, 31';
		add: '  %sp_ok = icmp ule i64 %sp_fmt, 1';
		add: '  %nf0 = lshr i64 %spec, 3';
		add: '  %nf = and i64 %nf0, 65535';
		add: '  %nf_ok = icmp ult i64 %nf, 255';
		add: '  %ok1 = and i1 %spec_smi, %ci_nz';
		add: '  %ok2 = and i1 %sp_ok, %nf_ok';
		add: '  %ok_all = and i1 %ok1, %ok2';
		add: '  br i1 %ok_all, label %chk_ctbl, label %slow, !prof !0';
		add: 'chk_ctbl:';
		add: '  %p_hr = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offHiddenRoots printString;
		add: '  %hr = load i64, ptr %p_hr, align 8';
		add: '  %hrp = inttoptr i64 %hr to ptr';
		add: '  %ci64 = zext i32 %ci to i64';
		add: '  %maj = lshr i64 %ci64, 10';
		add: '  %maj8 = shl i64 %maj, 3';
		add: '  %majoff = add i64 %maj8, 8';
		add: '  %pagep = getelementptr inbounds i8, ptr %hrp, i64 %majoff';
		add: '  %page = load i64, ptr %pagep, align 8';
		add: '  %p_nil = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offNil printString;
		add: '  %nil = load i64, ptr %p_nil, align 8';
		add: '  %pg_ok = icmp ne i64 %page, %nil';
		add: '  br i1 %pg_ok, label %chk_ctbl2, label %slow, !prof !0';
		add: 'chk_ctbl2:';
		add: '  %pageptr = inttoptr i64 %page to ptr';
		add: '  %min = and i64 %ci64, 1023';
		add: '  %min8 = shl i64 %min, 3';
		add: '  %minoff = add i64 %min8, 8';
		add: '  %clsp = getelementptr inbounds i8, ptr %pageptr, i64 %minoff';
		add: '  %cls = load i64, ptr %clsp, align 8';
		add: '  %cmatch = icmp eq i64 %cls, %rcvr';
		add: '  br i1 %cmatch, label %try_alloc, label %slow, !prof !0';
		add: 'try_alloc:';
		add: '  %n_nz = icmp ne i64 %nf, 0';
		add: '  %n_alloc = select i1 %n_nz, i64 %nf, i64 1';
		add: '  %by0 = shl i64 %n_alloc, 3';
		add: '  %by = add i64 %by0, 8';
		add: '  %p_fsp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offFreeStartP printString;
		add: '  %fsp = load ptr, ptr %p_fsp, align 8';
		add: '  %fs = load i64, ptr %fsp, align 8';
		add: '  %p_stp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offScavThrP printString;
		add: '  %stp = load ptr, ptr %p_stp, align 8';
		add: '  %st = load i64, ptr %stp, align 8';
		add: '  %nfs = add i64 %fs, %by';
		add: '  %fits = icmp ule i64 %nfs, %st';
		add: '  br i1 %fits, label %do_alloc, label %slow, !prof !0';
		add: 'do_alloc:';
		add: '  store i64 %nfs, ptr %fsp, align 8';
		add: '  %objp = inttoptr i64 %fs to ptr';
		add: '  %h_ns = shl i64 %nf, 56';
		add: '  %h_fmt = shl i64 %sp_fmt, 24';
		add: '  %h0 = or i64 %h_ns, %h_fmt';
		add: '  %h1 = or i64 %h0, %ci64';
		add: '  store i64 %h1, ptr %objp, align 8';
		add: '  br i1 %n_nz, label %fill_loop, label %fill_zero';
		add: 'fill_zero:';
		add: '  %pz = getelementptr inbounds i8, ptr %objp, i64 8';
		add: '  store i64 0, ptr %pz, align 8';
		add: '  br label %done';
		add: 'fill_loop:';
		add: '  %fi = phi i64 [ 0, %do_alloc ], [ %fi_n, %fill_loop ]';
		add: '  %fi8 = shl i64 %fi, 3';
		add: '  %foff = add i64 %fi8, 8';
		add: '  %fp_el = getelementptr inbounds i8, ptr %objp, i64 %foff';
		add: '  store i64 %nil, ptr %fp_el, align 8';
		add: '  %fi_n = add nuw nsw i64 %fi, 1';
		add: '  %fdone = icmp eq i64 %fi_n, %nf';
		add: '  br i1 %fdone, label %done, label %fill_loop, !llvm.loop !2';
		add: 'done:'.
	self
		appendRsbRetSp: '%sp'
		res: '%fs'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	self
		appendTailFallbackNargs: 0
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - object' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimClassCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_class(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %tag = and i64 %rcvr, 7';
		add: '  %is_imm = icmp ne i64 %tag, 0';
		add: '  br i1 %is_imm, label %lookup, label %load_ci';
		add: 'load_ci:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %rh = load i32, ptr %rp, align 4';
		add: '  %rci = and i32 %rh, 4194303';
		add: '  %rci64 = zext i32 %rci to i64';
		add: '  br label %lookup';
		add: 'lookup:';
		add: '  %ci = phi i64 [ %tag, %0 ], [ %rci64, %load_ci ]';
		add: '  %p_hr = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offHiddenRoots printString;
		add: '  %hr = load i64, ptr %p_hr, align 8';
		add: '  %hrp = inttoptr i64 %hr to ptr';
		add: '  %maj = lshr i64 %ci, 10';
		add: '  %maj8 = shl i64 %maj, 3';
		add: '  %majoff = add i64 %maj8, 8';
		add: '  %pagep = getelementptr inbounds i8, ptr %hrp, i64 %majoff';
		add: '  %page = load i64, ptr %pagep, align 8';
		add: '  %pageptr = inttoptr i64 %page to ptr';
		add: '  %min = and i64 %ci, 1023';
		add: '  %min8 = shl i64 %min, 3';
		add: '  %minoff = add i64 %min8, 8';
		add: '  %clsp = getelementptr inbounds i8, ptr %pageptr, i64 %minoff';
		add: '  %cls = load i64, ptr %clsp, align 8'.
	self
		appendRsbRetSp: '%sp'
		res: '%cls'
		retAsm: retAsm
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - object' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimCloneCallingConvention: cc retAsm: retAsm into: lines [

	| cloneHdrMask |
	cloneHdrMask := 16rFF0000001F3FFFFF - (1 bitShift: 64).
	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_clone(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %is_ptr = icmp eq i64 %rt, 0';
		add: '  br i1 %is_ptr, label %ld_hdr, label %ret_imm, !prof !0';
		add: 'ret_imm:'.
	self
		appendRsbRetSp: '%sp'
		res: '%rcvr'
		tag: '_imm'
		retAsm: retAsm
		to: lines.
	lines
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr64 = load i64, ptr %rp, align 8';
		add: '  %ci = and i64 %hdr64, 4194303';
		add: '  %ci_ge32 = icmp uge i64 %ci, 32';
		add: '  %ci_nctx = icmp ne i64 %ci, 36';
		add: '  %fmt0 = lshr i64 %hdr64, 24';
		add: '  %fmt = and i64 %fmt0, 31';
		add: '  %f_ptr = icmp ule i64 %fmt, 4';
		add: '  %f_ge9 = icmp uge i64 %fmt, 9';
		add: '  %f_lt24 = icmp ult i64 %fmt, 24';
		add: '  %f_bits = and i1 %f_ge9, %f_lt24';
		add: '  %f_ok = or i1 %f_ptr, %f_bits';
		add: '  %ns = lshr i64 %hdr64, 56';
		add: '  %ns_ok = icmp ult i64 %ns, 64';
		add: '  %ok1 = and i1 %ci_ge32, %ci_nctx';
		add: '  %ok2 = and i1 %f_ok, %ns_ok';
		add: '  %ok_all = and i1 %ok1, %ok2';
		add: '  br i1 %ok_all, label %chk_eden, label %slow, !prof !0';
		add: 'chk_eden:';
		add: '  %n_nz = icmp ne i64 %ns, 0';
		add: '  %n_alloc = select i1 %n_nz, i64 %ns, i64 1';
		add: '  %by0 = shl i64 %n_alloc, 3';
		add: '  %by = add i64 %by0, 8';
		add: '  %p_fsp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offFreeStartP printString;
		add: '  %fsp = load ptr, ptr %p_fsp, align 8';
		add: '  %fs = load i64, ptr %fsp, align 8';
		add: '  %p_stp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offScavThrP printString;
		add: '  %stp = load ptr, ptr %p_stp, align 8';
		add: '  %st = load i64, ptr %stp, align 8';
		add: '  %nfs = add i64 %fs, %by';
		add: '  %fits = icmp ule i64 %nfs, %st';
		add: '  br i1 %fits, label %do_copy, label %slow, !prof !0';
		add: 'do_copy:';
		add: '  %objp = inttoptr i64 %fs to ptr';
		add: '  br i1 %n_nz, label %copy_kind, label %fill_zero';
		add: 'fill_zero:';
		add: '  %pz = getelementptr inbounds i8, ptr %objp, i64 8';
		add: '  store i64 0, ptr %pz, align 8';
		add: '  br label %commit';
		add: 'copy_kind:';
		add: '  br i1 %f_ptr, label %ptr_loop, label %raw_loop';
		add: 'ptr_loop:';
		add: '  %pi = phi i64 [ 0, %copy_kind ], [ %pi_n, %st_ptr ]';
		add: '  %pi8 = shl i64 %pi, 3';
		add: '  %poff = add i64 %pi8, 8';
		add: '  %psrc = getelementptr inbounds i8, ptr %rp, i64 %poff';
		add: '  %slot = load i64, ptr %psrc, align 8';
		add: '  %stag = and i64 %slot, 7';
		add: '  %sptr = icmp eq i64 %stag, 0';
		add: '  br i1 %sptr, label %chk_fwd, label %st_ptr';
		add: 'chk_fwd:';
		add: '  %sop = inttoptr i64 %slot to ptr';
		add: '  %shdr = load i32, ptr %sop, align 4';
		add: '  %sfwd = and i32 %shdr, 4194295';
		add: '  %is_fwd = icmp eq i32 %sfwd, 0';
		add: '  br i1 %is_fwd, label %slow, label %st_ptr, !prof !1';
		add: 'st_ptr:';
		add: '  %pdst = getelementptr inbounds i8, ptr %objp, i64 %poff';
		add: '  store i64 %slot, ptr %pdst, align 8';
		add: '  %pi_n = add nuw nsw i64 %pi, 1';
		add: '  %pdone = icmp eq i64 %pi_n, %ns';
		add: '  br i1 %pdone, label %commit, label %ptr_loop, !llvm.loop !2';
		add: 'raw_loop:';
		add: '  %ri = phi i64 [ 0, %copy_kind ], [ %ri_n, %raw_loop ]';
		add: '  %ri8 = shl i64 %ri, 3';
		add: '  %roff = add i64 %ri8, 8';
		add: '  %rsrc = getelementptr inbounds i8, ptr %rp, i64 %roff';
		add: '  %rw = load i64, ptr %rsrc, align 8';
		add: '  %rdst = getelementptr inbounds i8, ptr %objp, i64 %roff';
		add: '  store i64 %rw, ptr %rdst, align 8';
		add: '  %ri_n = add nuw nsw i64 %ri, 1';
		add: '  %rdone = icmp eq i64 %ri_n, %ns';
		add: '  br i1 %rdone, label %commit, label %raw_loop, !llvm.loop !2';
		add: 'commit:';
		add: '  %new_hdr = and i64 %hdr64, ' , cloneHdrMask printString;
		add: '  store i64 %new_hdr, ptr %objp, align 8';
		add: '  store i64 %nfs, ptr %fsp, align 8'.
	self
		appendRsbRetSp: '%sp'
		res: '%fs'
		tag: '_ok'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	self
		appendTailFallbackNargs: 0
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - object' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimIdHashCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_id_hash(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %t = and i64 %rcvr, 7';
		add: '  %is_ptr = icmp eq i64 %t, 0';
		add: '  br i1 %is_ptr, label %ld_h, label %slow, !prof !0';
		add: 'ld_h:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %p_h = getelementptr inbounds i8, ptr %rp, i64 4';
		add: '  %hraw = load i32, ptr %p_h, align 4';
		add: '  %h = and i32 %hraw, 4194303';
		add: '  %nz = icmp ne i32 %h, 0';
		add: '  br i1 %nz, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %h64 = zext i32 %h to i64';
		add: '  %hsh = shl i64 %h64, 3';
		add: '  %res = or i64 %hsh, 1'.
	self
		appendRsbRetSp: '%sp'
		res: '%res'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	self
		appendTailFallbackNargs: 0
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - object' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimMakePointCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_make_point(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %y = load i64, ptr %sp, align 8';
		add: '  %xt = and i64 %rcvr, 5';
		add: '  %x_imm = icmp ne i64 %xt, 0';
		add: '  br i1 %x_imm, label %chk_y, label %chk_xbf, !prof !0';
		add: 'chk_xbf:';
		add: '  %x0 = and i64 %rcvr, 7';
		add: '  %xp = icmp eq i64 %x0, 0';
		add: '  br i1 %xp, label %ld_xbf, label %slow, !prof !0';
		add: 'ld_xbf:';
		add: '  %xptr = inttoptr i64 %rcvr to ptr';
		add: '  %xh = load i32, ptr %xptr, align 4';
		add: '  %xci = and i32 %xh, 4194303';
		add: '  %xbf = icmp eq i32 %xci, 34';
		add: '  br i1 %xbf, label %chk_y, label %slow, !prof !0';
		add: 'chk_y:';
		add: '  %yt = and i64 %y, 5';
		add: '  %y_imm = icmp ne i64 %yt, 0';
		add: '  br i1 %y_imm, label %alloc, label %chk_ybf, !prof !0';
		add: 'chk_ybf:';
		add: '  %y0 = and i64 %y, 7';
		add: '  %yp = icmp eq i64 %y0, 0';
		add: '  br i1 %yp, label %ld_ybf, label %slow, !prof !0';
		add: 'ld_ybf:';
		add: '  %yptr = inttoptr i64 %y to ptr';
		add: '  %yh = load i32, ptr %yptr, align 4';
		add: '  %yci = and i32 %yh, 4194303';
		add: '  %ybf = icmp eq i32 %yci, 34';
		add: '  br i1 %ybf, label %alloc, label %slow, !prof !0';
		add: 'alloc:';
		add: '  %p_ph = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offPointHdr printString;
		add: '  %phdr = load i64, ptr %p_ph, align 8';
		add: '  %ph_ok = icmp ne i64 %phdr, 0';
		add: '  br i1 %ph_ok, label %try_eden, label %slow, !prof !0';
		add: 'try_eden:';
		add: '  %p_fsp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offFreeStartP printString;
		add: '  %fsp = load ptr, ptr %p_fsp, align 8';
		add: '  %p_stp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offScavThrP printString;
		add: '  %stp = load ptr, ptr %p_stp, align 8';
		add: '  %fs = load i64, ptr %fsp, align 8';
		add: '  %thr = load i64, ptr %stp, align 8';
		add: '  %nfs = add i64 %fs, 24';
		add: '  %fits = icmp ule i64 %nfs, %thr';
		add: '  br i1 %fits, label %do_alloc, label %slow, !prof !0';
		add: 'do_alloc:';
		add: '  store i64 %nfs, ptr %fsp, align 8';
		add: '  %ptp = inttoptr i64 %fs to ptr';
		add: '  store i64 %phdr, ptr %ptp, align 8';
		add: '  %px = getelementptr inbounds i8, ptr %ptp, i64 8';
		add: '  store i64 %rcvr, ptr %px, align 8';
		add: '  %py = getelementptr inbounds i8, ptr %ptp, i64 16';
		add: '  store i64 %y, ptr %py, align 8';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 2'.
	self
		appendRsbRetSp: '%nsp'
		res: '%fs'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	self
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting' }
LLVMPass1JitRsbStubsEmitter class >> emitQuickInstVarCallingConvention: cc retAsm: retAsm into: lines [
	"Answer an instance variable. llvmir_jit_quick_stubs has a stub for each of the first 32; this one
	 serves the others, and takes the index from the callPrimitive bytecode of the method."

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_quick_inst_var(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %mp = inttoptr i64 %callee_m to ptr';
		add: '  %p_hd = getelementptr inbounds i8, ptr %mp, i64 8';
		add: '  %hd = load i64, ptr %p_hd, align 8';
		add: '  %lits = and i64 %hd, 262136';
		add: '  %p_lit = getelementptr inbounds i8, ptr %mp, i64 %lits';
		add: '  %p_ix = getelementptr inbounds i8, ptr %p_lit, i64 17';
		add: '  %ix16 = load i16, ptr %p_ix, align 1';
		add: '  %ix = zext i16 %ix16 to i64';
		add: '  %off = shl nuw nsw i64 %ix, 3';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %p_0 = getelementptr inbounds i8, ptr %rp, i64 -2104 ; 8 - (264 * 8)';
		add: '  %p_iv = getelementptr inbounds i8, ptr %p_0, i64 %off';
		add: '  %res = load i64, ptr %p_iv, align 8'.
	self
		appendRsbRetSp: '%sp'
		res: '%res'
		retAsm: retAsm
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - perform' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimPerform: pNa callingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_prim_perform_' , pNa printString
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {'.
	pNa = 0
		ifTrue: [ lines add: '  %sel = load i64, ptr %sp, align 8' ]
		ifFalse: [
			lines
				add: '  %p_sel = getelementptr inbounds i64, ptr %sp, i64 1';
				add: '  %sel = load i64, ptr %p_sel, align 8' ].
	lines
		add: '  %st = and i64 %sel, 7';
		add: '  %s_ptr = icmp eq i64 %st, 0';
		add: '  br i1 %s_ptr, label %chk_sfwd, label %slow, !prof !0';
		add: 'chk_sfwd:';
		add: '  %sp_p = inttoptr i64 %sel to ptr';
		add: '  %sh = load i32, ptr %sp_p, align 4';
		add: '  %sf = and i32 %sh, 4194295';
		add: '  %sfwd = icmp eq i32 %sf, 0';
		add: '  br i1 %sfwd, label %slow, label %get_ct, !prof !1';
		add: 'get_ct:';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %r_imm = icmp ne i64 %rt, 0';
		add: '  br i1 %r_imm, label %have_ct, label %ld_ct';
		add: 'ld_ct:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %rh = load i32, ptr %rp, align 4';
		add: '  %rci = and i32 %rh, 4194303';
		add: '  %rci64 = zext i32 %rci to i64';
		add: '  br label %have_ct';
		add: 'have_ct:';
		add: '  %ctag = phi i64 [ %rt, %get_ct ], [ %rci64, %ld_ct ]';
		add: '  %ct_nz = icmp ne i64 %ctag, 0';
		add: '  %ct_nf = icmp ne i64 %ctag, 8';
		add: '  %ct_ok = and i1 %ct_nz, %ct_nf';
		add: '  br i1 %ct_ok, label %probe0, label %slow, !prof !0';
		add: 'probe0:';
		add: '  %sel32 = trunc i64 %sel to i32';
		add: '  %ct32 = trunc i64 %ctag to i32';
		add: '  %ctsh = shl i32 %ct32, 3';
		add: '  %h = xor i32 %sel32, %ctsh';
		add: '  %p_mc = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offMc printString;
		add: '  %mc_base = load ptr, ptr %p_mc, align 8';
		add: '  %m0 = and i32 %h, 32760';
		add: '  %m64_0 = zext i32 %m0 to i64';
		add: '  %bo0 = shl i64 %m64_0, 3';
		add: '  %e0 = getelementptr inbounds i8, ptr %mc_base, i64 %bo0';
		add: '  %es0_p = getelementptr inbounds i8, ptr %e0, i64 8';
		add: '  %es0 = load i64, ptr %es0_p, align 8';
		add: '  %ec0_p = getelementptr inbounds i8, ptr %e0, i64 16';
		add: '  %ec0 = load i64, ptr %ec0_p, align 8';
		add: '  %ms0 = icmp eq i64 %es0, %sel';
		add: '  %mc0 = icmp eq i64 %ec0, %ctag';
		add: '  %hit0 = and i1 %ms0, %mc0';
		add: '  br i1 %hit0, label %hit, label %probe1, !prof !0';
		add: 'probe1:';
		add: '  %h1 = lshr i32 %h, 1';
		add: '  %m1 = and i32 %h1, 32760';
		add: '  %m64_1 = zext i32 %m1 to i64';
		add: '  %bo1 = shl i64 %m64_1, 3';
		add: '  %e1 = getelementptr inbounds i8, ptr %mc_base, i64 %bo1';
		add: '  %es1_p = getelementptr inbounds i8, ptr %e1, i64 8';
		add: '  %es1 = load i64, ptr %es1_p, align 8';
		add: '  %ec1_p = getelementptr inbounds i8, ptr %e1, i64 16';
		add: '  %ec1 = load i64, ptr %ec1_p, align 8';
		add: '  %ms1 = icmp eq i64 %es1, %sel';
		add: '  %mc1 = icmp eq i64 %ec1, %ctag';
		add: '  %hit1 = and i1 %ms1, %mc1';
		add: '  br i1 %hit1, label %hit, label %probe2';
		add: 'probe2:';
		add: '  %h2 = lshr i32 %h, 2';
		add: '  %m2 = and i32 %h2, 32760';
		add: '  %m64_2 = zext i32 %m2 to i64';
		add: '  %bo2 = shl i64 %m64_2, 3';
		add: '  %e2 = getelementptr inbounds i8, ptr %mc_base, i64 %bo2';
		add: '  %es2_p = getelementptr inbounds i8, ptr %e2, i64 8';
		add: '  %es2 = load i64, ptr %es2_p, align 8';
		add: '  %ec2_p = getelementptr inbounds i8, ptr %e2, i64 16';
		add: '  %ec2 = load i64, ptr %ec2_p, align 8';
		add: '  %ms2 = icmp eq i64 %es2, %sel';
		add: '  %mc2 = icmp eq i64 %ec2, %ctag';
		add: '  %hit2 = and i1 %ms2, %mc2';
		add: '  br i1 %hit2, label %hit, label %slow';
		add: 'hit:';
		add: '  %ent = phi ptr [ %e0, %probe0 ], [ %e1, %probe1 ], [ %e2, %probe2 ]';
		add: '  %p_pf = getelementptr inbounds i8, ptr %ent, i64 32';
		add: '  %pf = load i64, ptr %p_pf, align 8';
		add: '  %is_pure = icmp eq i64 %pf, 0';
		add: '  br i1 %is_pure, label %do_pure, label %chk_q, !prof !0'.
	self
		appendPerformPureAndQuick: pNa
		callingConvention: cc
		retAsm: retAsm
		to: lines
]

{ #category : 'emitting - perform' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimPerformShifting: pNa callingConvention: cc into: lines [
	"perform:with:with: and perform:with:with:with:. The target comes from the megamorphic cache. Move
	 the pNa arguments over the selector and jump to it."

	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_prim_perform_' , pNa printString
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %p_sel = getelementptr inbounds i64, ptr %sp, i64 ' , pNa printString;
		add: '  %sel = load i64, ptr %p_sel, align 8';
		add: '  %st = and i64 %sel, 7';
		add: '  %s_ptr = icmp eq i64 %st, 0';
		add: '  br i1 %s_ptr, label %chk_sfwd, label %slow, !prof !0'.
	self
		appendPerformMegaProbeNargs32: pNa printString
		nargsHigh: (pNa bitShift: 32) printString
		computedBy: #(  )
		to: lines.
	lines
		add: 'dispatch:';
		add: '  %tgt_cm = phi i64 [ %e0cm, %mega_hit0 ], [ %e1cm, %mega_hit1 ], [ %fcm, %fill_hit ]';
		add: '  %tgt_fn = phi ptr [ %e0tgt, %mega_hit0 ], [ %e1tgt, %mega_hit1 ], [ %ftgt, %fill_hit ]'.
	pNa - 1 to: 0 by: -1 do: [ :i |
		| n |
		n := i printString.
		lines
			add: '  %p_a' , n , ' = getelementptr inbounds i64, ptr %sp, i64 ' , n;
			add: '  %a' , n , ' = load i64, ptr %p_a' , n , ', align 8';
			add: '  %p_d' , n , ' = getelementptr inbounds i64, ptr %sp, i64 ' , (i + 1) printString;
			add: '  store i64 %a' , n , ', ptr %p_d' , n , ', align 8' ].
	lines
		add: '  %r = musttail call ' , cc
			, ' i64 %tgt_fn(ptr %vm, ptr %ip, ptr %p_d0, ptr %fp, i64 %rcvr, i64 %tgt_cm)';
		add: '  ret i64 %r';
		add: 'slow:'.
	self
		appendTailFallbackNargs: pNa + 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - perform' }
LLVMPass1JitRsbStubsEmitter class >> emitPrimPerformWithArgsCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_perform_with_args(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %args = load i64, ptr %sp, align 8';
		add: '  %p_sel = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %sel = load i64, ptr %p_sel, align 8';
		add: '  %atag = and i64 %args, 7';
		add: '  %stag = and i64 %sel, 7';
		add: '  %btag = or i64 %atag, %stag';
		add: '  %both_ptr = icmp eq i64 %btag, 0';
		add: '  br i1 %both_ptr, label %chk_arr, label %slow, !prof !0';
		add: 'chk_arr:';
		add: '  %ap = inttoptr i64 %args to ptr';
		add: '  %ah = load i32, ptr %ap, align 4';
		add: '  %aci = and i32 %ah, 4194303';
		add: '  %is_arr = icmp eq i32 %aci, 51';
		add: '  br i1 %is_arr, label %chk_na, label %slow, !prof !0';
		add: 'chk_na:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %ap, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %na_ok = icmp ule i8 %ns8, 4';
		add: '  br i1 %na_ok, label %chk_sfwd, label %slow, !prof !0'.
	self
		appendPerformMegaProbeNargs32: '%na32'
		nargsHigh: '%na_hi'
		computedBy: #(
			'  %na64 = zext i8 %ns8 to i64'
			'  %na32 = zext i8 %ns8 to i32'
			'  %na_hi = shl i64 %na64, 32' )
		to: lines.
	self appendPerformWithArgsDispatchCallingConvention: cc to: lines
]

{ #category : 'utilities' }
LLVMPass1JitRsbStubsEmitter class >> retAsmForArch: archString [

	^ archString = 'aarch64'
		  ifTrue: [
		  'call void asm sideeffect "ret", "{x20},{x22},{x23},{x24},{x25},~{memory}"' ]
		  ifFalse: [
		  'call void asm sideeffect "retq", "{r13},{r12},{rbx},{r14},{rsi},~{memory}"' ]
]

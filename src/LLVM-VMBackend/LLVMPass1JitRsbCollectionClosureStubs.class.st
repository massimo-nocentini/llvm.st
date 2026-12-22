"
Modular helper emitting Pass 1 direct hardware-RSB PIC collection, string,
ByteArray/WordArray/CompiledCode indexing, string search/hash/replace, and
FullBlockClosure activation + slow-path `_impl` stubs across `x86_64` (`ghccc`)
and `aarch64` (`preserve_nonecc`).
"
Class {
	#name : 'LLVMPass1JitRsbCollectionClosureStubs',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private' }
LLVMPass1JitRsbCollectionClosureStubs class >> appendPicBlockCopyAndNilsNargs: na callingConvention: cc isNoContextSwitch: isNocs to: lines [

	lines
		add: 'chk_nc:';
		add: '  br i1 %is_nc0, label %after_copy, label %chk_nc1, !prof !0';
		add: 'chk_nc1:';
		add: '  %is_nc1 = icmp eq i8 %ns8, 5';
		add: '  br i1 %is_nc1, label %do_nc1, label %chk_nc2, !prof !0';
		add: 'do_nc1:';
		add: '  %p_c0a = getelementptr inbounds i8, ptr %rptr, i64 40';
		add: '  %c0a = load i64, ptr %p_c0a, align 8';
		add: '  %sp_c1a = getelementptr inbounds i8, ptr %sp1, i64 -8';
		add: '  store i64 %c0a, ptr %sp_c1a, align 8';
		add: '  br label %after_copy';
		add: 'chk_nc2:';
		add: '  %is_nc2 = icmp eq i8 %ns8, 6';
		add: '  br i1 %is_nc2, label %do_nc2, label %copy_pre, !prof !0';
		add: 'do_nc2:';
		add: '  %p_c0b = getelementptr inbounds i8, ptr %rptr, i64 40';
		add: '  %c0b = load i64, ptr %p_c0b, align 8';
		add: '  %p_c1b = getelementptr inbounds i8, ptr %rptr, i64 48';
		add: '  %c1b = load i64, ptr %p_c1b, align 8';
		add: '  %sp_c1b = getelementptr inbounds i8, ptr %sp1, i64 -8';
		add: '  store i64 %c0b, ptr %sp_c1b, align 8';
		add: '  %sp_c2b = getelementptr inbounds i8, ptr %sp1, i64 -16';
		add: '  store i64 %c1b, ptr %sp_c2b, align 8';
		add: '  br label %after_copy';
		add: 'copy_pre:';
		add: '  %ns64_p = zext i8 %ns8 to i64';
		add: '  %nc_p = sub i64 %ns64_p, 4';
		add: '  %has_nc = icmp sgt i64 %nc_p, 0';
		add: '  br i1 %has_nc, label %copy_loop, label %after_copy, !prof !0';
		add: 'copy_loop:';
		add: '  %ci = phi i64 [ 0, %copy_pre ], [ %ci_next, %copy_loop ]';
		add: '  %sp_c = phi ptr [ %sp1, %copy_pre ], [ %sp_c1, %copy_loop ]';
		add: '  %ci8 = shl i64 %ci, 3';
		add: '  %coff = add i64 %ci8, 40';
		add: '  %cp = getelementptr inbounds i8, ptr %rptr, i64 %coff';
		add: '  %cv = load i64, ptr %cp, align 8';
		add: '  %sp_c1 = getelementptr inbounds i64, ptr %sp_c, i64 -1';
		add: '  store i64 %cv, ptr %sp_c1, align 8';
		add: '  %ci_next = add nuw nsw i64 %ci, 1';
		add: '  %c_done = icmp eq i64 %ci_next, %nc_p';
		add: '  br i1 %c_done, label %after_copy, label %copy_loop, !llvm.loop !2';
		add: 'after_copy:';
		add: '  %sp2 = phi ptr [ %sp1, %chk_nc ], [ %sp_c1a, %do_nc1 ], [ %sp_c2b, %do_nc2 ], [ %sp1, %copy_pre ], [ %sp_c1, %copy_loop ]';
		add: '  br i1 %is_zn, label %after_nils, label %chk_nils, !prof !0';
		add: 'chk_nils:';
		add: '  %cb_ptr = inttoptr i64 %cb to ptr';
		add: '  %p_hd = getelementptr inbounds i8, ptr %cb_ptr, i64 8';
		add: '  %hd = load i64, ptr %p_hd, align 8';
		add: '  %nt0 = lshr i64 %hd, 21';
		add: '  %nt = and i64 %nt0, 63';
		add: '  %ns64 = zext i8 %ns8 to i64';
		add: '  %nc = sub i64 %ns64, 4';
		add: '  %ac_nc = add i64 ' , na printString , ', %nc';
		add: '  %has_nils = icmp ult i64 %ac_nc, %nt';
		add: '  br i1 %has_nils, label %nil_loop, label %after_nils, !prof !1';
		add: 'nil_loop:';
		add: '  %ni = phi i64 [ %ac_nc, %chk_nils ], [ %ni_next, %nil_loop ]';
		add: '  %sp_n = phi ptr [ %sp2, %chk_nils ], [ %sp_n1, %nil_loop ]';
		add: '  %sp_n1 = getelementptr inbounds i64, ptr %sp_n, i64 -1';
		add: '  store i64 %nil, ptr %sp_n1, align 8';
		add: '  %ni_next = add nuw nsw i64 %ni, 1';
		add: '  %n_done = icmp eq i64 %ni_next, %nt';
		add: '  br i1 %n_done, label %after_nils, label %nil_loop, !llvm.loop !2';
		add: 'after_nils:';
		add: '  %sp3 = phi ptr [ %sp1, %do_act ], [ %sp2, %after_copy ], [ %sp2, %chk_nils ], [ %sp_n1, %nil_loop ]';
		add: '  %p_limp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offStackLimP printString;
		add: '  %limp = load ptr, ptr %p_limp, align 8';
		add: '  %lim = load volatile ptr, ptr %limp, align 8';
		add: '  %ovf = icmp ult ptr %sp3, %lim';
		add: '  br i1 %ovf, label %do_ovf, label %go_jit, !prof !1';
		add: 'do_ovf:'.
	isNocs
		ifTrue: [
			lines
				add: '  %ro = musttail call ' , cc
					, ' i64 @llvmir_jit_prim_fallback_0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m)';
				add: '  ret i64 %ro' ]
		ifFalse: [
			lines
				add: '  %cb_ptr_o = inttoptr i64 %cb to ptr';
				add: '  %p_hdo = getelementptr inbounds i8, ptr %cb_ptr_o, i64 8';
				add: '  %hdo = load i64, ptr %p_hdo, align 8';
				add: '  %lbytes = and i64 %hdo, 262136';
				add: '  %ip_off = add i64 %lbytes, 16';
				add: '  %new_ip = getelementptr inbounds i8, ptr %cb_ptr_o, i64 %ip_off';
				add: '  %ro = musttail call ' , cc
					, ' i64 @llvmir_thunk_overflow(ptr %vm, ptr %new_ip, ptr %sp3, ptr %f32, i64 0, i64 %cb)';
				add: '  ret i64 %ro' ]
]

{ #category : 'private' }
LLVMPass1JitRsbCollectionClosureStubs class >> appendPrimAtFixVarAndBitsCallingConvention: cc retAsm: retAsm to: lines [
	"Formats 3/4 (fixed + indexable pointers), 10-11 (32-bit), 12-15 (16-bit) and
	 9 (64-bit; an element above SmallInteger maxVal needs a LargePositiveInteger: slow)."

	lines
		add: 'chk_fixvar:';
		add: '  %is_f3 = icmp eq i32 %fmt, 3';
		add: '  %is_f4 = icmp eq i32 %fmt, 4';
		add: '  %is_fv = or i1 %is_f3, %is_f4';
		add: '  br i1 %is_fv, label %do_fixvar, label %chk_w32';
		add: 'do_fixvar:';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %ci_ge32 = icmp uge i32 %ci, 32';
		add: '  %ci_nctx = icmp ne i32 %ci, 36';
		add: '  %ci_ok = and i1 %ci_ge32, %ci_nctx';
		add: '  br i1 %ci_ok, label %fv_ctbl, label %slow, !prof !0';
		add: 'fv_ctbl:';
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
		add: '  br i1 %pg_ok, label %fv_ctbl2, label %slow, !prof !0';
		add: 'fv_ctbl2:';
		add: '  %pageptr = inttoptr i64 %page to ptr';
		add: '  %min = and i64 %ci64, 1023';
		add: '  %min8 = shl i64 %min, 3';
		add: '  %minoff = add i64 %min8, 8';
		add: '  %clsp = getelementptr inbounds i8, ptr %pageptr, i64 %minoff';
		add: '  %cls = load i64, ptr %clsp, align 8';
		add: '  %cls_ok = icmp ne i64 %cls, %nil';
		add: '  br i1 %cls_ok, label %fv_spec, label %slow, !prof !0';
		add: 'fv_spec:';
		add: '  %clsptr = inttoptr i64 %cls to ptr';
		add: '  %p_spec = getelementptr inbounds i8, ptr %clsptr, i64 24';
		add: '  %spec = load i64, ptr %p_spec, align 8';
		add: '  %spec_t = and i64 %spec, 1';
		add: '  %spec_smi = icmp ne i64 %spec_t, 0';
		add: '  %ff0 = lshr i64 %spec, 3';
		add: '  %ff = and i64 %ff0, 65535';
		add: '  %ns_ge = icmp uge i64 %ns, %ff';
		add: '  %stsz = sub i64 %ns, %ff';
		add: '  %inb_fv = icmp ult i64 %ix, %stsz';
		add: '  %fv_ok1 = and i1 %spec_smi, %ns_ge';
		add: '  %fv_ok2 = and i1 %fv_ok1, %inb_fv';
		add: '  br i1 %fv_ok2, label %fv_ok, label %slow, !prof !0';
		add: 'fv_ok:';
		add: '  %fv_ix = add i64 %ix, %ff';
		add: '  br label %ld_arr';
		add: 'chk_w32:';
		add: '  %f32_hi = and i32 %fmt, -2';
		add: '  %is_w32 = icmp eq i32 %f32_hi, 10';
		add: '  br i1 %is_w32, label %do_w32, label %chk_w16';
		add: 'do_w32:';
		add: '  %ns2x = shl i64 %ns, 1';
		add: '  %wrem = and i32 %fmt, 1';
		add: '  %wrem64 = zext i32 %wrem to i64';
		add: '  %wlen = sub i64 %ns2x, %wrem64';
		add: '  %inb_w = icmp ult i64 %ix, %wlen';
		add: '  br i1 %inb_w, label %ld_w32, label %slow, !prof !0';
		add: 'ld_w32:';
		add: '  %wix4 = shl i64 %ix, 2';
		add: '  %woff = add i64 %wix4, 8';
		add: '  %wp = getelementptr inbounds i8, ptr %rp, i64 %woff';
		add: '  %w32 = load i32, ptr %wp, align 4';
		add: '  %w64 = zext i32 %w32 to i64';
		add: '  %wsh = shl i64 %w64, 3';
		add: '  %wv = or i64 %wsh, 1';
		add: '  %nsp_w = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_w'
		res: '%wv'
		tag: '_w'
		retAsm: retAsm
		to: lines.
	lines
		add: 'chk_w16:';
		add: '  %f16_hi = and i32 %fmt, -4';
		add: '  %is_w16 = icmp eq i32 %f16_hi, 12';
		add: '  br i1 %is_w16, label %do_w16, label %chk_w64';
		add: 'do_w16:';
		add: '  %ns4x = shl i64 %ns, 2';
		add: '  %hodd = and i32 %fmt, 3';
		add: '  %hodd64 = zext i32 %hodd to i64';
		add: '  %hlen = sub i64 %ns4x, %hodd64';
		add: '  %inb_h = icmp ult i64 %ix, %hlen';
		add: '  br i1 %inb_h, label %ld_w16, label %slow, !prof !0';
		add: 'ld_w16:';
		add: '  %hix2 = shl i64 %ix, 1';
		add: '  %hoff = add i64 %hix2, 8';
		add: '  %hp = getelementptr inbounds i8, ptr %rp, i64 %hoff';
		add: '  %h16 = load i16, ptr %hp, align 2';
		add: '  %h64 = zext i16 %h16 to i64';
		add: '  br label %ret_int';
		add: 'chk_w64:';
		add: '  %is_w64 = icmp eq i32 %fmt, 9';
		add: '  %inb_q = icmp ult i64 %ix, %ns';
		add: '  %qok = and i1 %is_w64, %inb_q';
		add: '  br i1 %qok, label %ld_w64, label %slow, !prof !0';
		add: 'ld_w64:';
		add: '  %qix8 = shl i64 %ix, 3';
		add: '  %qoff = add i64 %qix8, 8';
		add: '  %qp = getelementptr inbounds i8, ptr %rp, i64 %qoff';
		add: '  %q64 = load i64, ptr %qp, align 8';
		add: '  %q_smi = icmp ult i64 %q64, 1152921504606846976';
		add: '  br i1 %q_smi, label %ret_int, label %slow, !prof !0';
		add: 'ret_int:';
		add: '  %iu = phi i64 [ %h64, %ld_w16 ], [ %q64, %ld_w64 ]';
		add: '  %ish = shl i64 %iu, 3';
		add: '  %iv = or i64 %ish, 1';
		add: '  %nsp_i = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_i'
		res: '%iv'
		tag: '_i'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'private' }
LLVMPass1JitRsbCollectionClosureStubs class >> appendPrimAtPutFixVarAndBitsCallingConvention: cc retAsm: retAsm to: lines [
	"Formats 16-23 (bytes), 3/4 (fixed + indexable pointers), 10-11 (32-bit), 12-15 (16-bit)
	 and 9 (64-bit). The bits formats take non-negative SmallIntegers that fit the element;
	 negative values (huge once shifted unsigned), LargeIntegers and all other objects go
	 to the C primitive, which stores or fails with the right error code."

	lines
		add: 'chk_byte:';
		add: '  %fhi = and i32 %fmt, -8';
		add: '  %is_b = icmp eq i32 %fhi, 16';
		add: '  br i1 %is_b, label %do_byte, label %chk_fixvar';
		add: 'chk_fixvar:';
		add: '  %is_f3 = icmp eq i32 %fmt, 3';
		add: '  %is_f4 = icmp eq i32 %fmt, 4';
		add: '  %is_fv = or i1 %is_f3, %is_f4';
		add: '  br i1 %is_fv, label %do_fixvar, label %chk_int';
		add: 'do_fixvar:';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %ci_ge32 = icmp uge i32 %ci, 32';
		add: '  %ci_nctx = icmp ne i32 %ci, 36';
		add: '  %ci_ok = and i1 %ci_ge32, %ci_nctx';
		add: '  br i1 %ci_ok, label %fv_ctbl, label %slow, !prof !0';
		add: 'fv_ctbl:';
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
		add: '  br i1 %pg_ok, label %fv_ctbl2, label %slow, !prof !0';
		add: 'fv_ctbl2:';
		add: '  %pageptr = inttoptr i64 %page to ptr';
		add: '  %min = and i64 %ci64, 1023';
		add: '  %min8 = shl i64 %min, 3';
		add: '  %minoff = add i64 %min8, 8';
		add: '  %clsp = getelementptr inbounds i8, ptr %pageptr, i64 %minoff';
		add: '  %cls = load i64, ptr %clsp, align 8';
		add: '  %cls_ok = icmp ne i64 %cls, %nil';
		add: '  br i1 %cls_ok, label %fv_spec, label %slow, !prof !0';
		add: 'fv_spec:';
		add: '  %clsptr = inttoptr i64 %cls to ptr';
		add: '  %p_spec = getelementptr inbounds i8, ptr %clsptr, i64 24';
		add: '  %spec = load i64, ptr %p_spec, align 8';
		add: '  %spec_t = and i64 %spec, 1';
		add: '  %spec_smi = icmp ne i64 %spec_t, 0';
		add: '  %ff0 = lshr i64 %spec, 3';
		add: '  %ff = and i64 %ff0, 65535';
		add: '  %ns_ge = icmp uge i64 %ns, %ff';
		add: '  %stsz = sub i64 %ns, %ff';
		add: '  %inb_fv = icmp ult i64 %ix, %stsz';
		add: '  %fv_ok1 = and i1 %spec_smi, %ns_ge';
		add: '  %fv_ok2 = and i1 %fv_ok1, %inb_fv';
		add: '  br i1 %fv_ok2, label %fv_ok, label %slow, !prof !0';
		add: 'fv_ok:';
		add: '  %fv_ix = add i64 %ix, %ff';
		add: '  br label %chk_wb';
		add: 'do_byte:';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %flo = and i32 %fmt, 7';
		add: '  %flo64 = zext i32 %flo to i64';
		add: '  %blen = sub i64 %ns8x, %flo64';
		add: '  %inb_b = icmp ult i64 %ix, %blen';
		add: '  %vtb = and i64 %val, 7';
		add: '  %vsmi = icmp eq i64 %vtb, 1';
		add: '  %bv = lshr i64 %val, 3';
		add: '  %b_ok = icmp ult i64 %bv, 256';
		add: '  %bok1 = and i1 %inb_b, %vsmi';
		add: '  %bok = and i1 %bok1, %b_ok';
		add: '  br i1 %bok, label %st_byte, label %slow, !prof !0';
		add: 'st_byte:';
		add: '  %boff = add i64 %ix, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %b8 = trunc i64 %bv to i8';
		add: '  store i8 %b8, ptr %bp, align 1';
		add: '  %nsp_b = getelementptr inbounds i64, ptr %sp, i64 3'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_b'
		res: '%val'
		tag: '_b'
		retAsm: retAsm
		to: lines.
	lines
		add: 'chk_int:';
		add: '  %ivt = and i64 %val, 7';
		add: '  %iv_smi = icmp eq i64 %ivt, 1';
		add: '  %iv = lshr i64 %val, 3';
		add: '  br i1 %iv_smi, label %chk_w32, label %slow, !prof !0';
		add: 'chk_w32:';
		add: '  %f32_hi = and i32 %fmt, -2';
		add: '  %is_w32 = icmp eq i32 %f32_hi, 10';
		add: '  br i1 %is_w32, label %do_w32, label %chk_w16, !prof !0';
		add: 'do_w32:';
		add: '  %ns2x = shl i64 %ns, 1';
		add: '  %wrem = and i32 %fmt, 1';
		add: '  %wrem64 = zext i32 %wrem to i64';
		add: '  %wlen = sub i64 %ns2x, %wrem64';
		add: '  %inb_w = icmp ult i64 %ix, %wlen';
		add: '  %w_ok = icmp ult i64 %iv, 4294967296';
		add: '  %wok = and i1 %inb_w, %w_ok';
		add: '  br i1 %wok, label %st_w32, label %slow, !prof !0';
		add: 'st_w32:';
		add: '  %wix4 = shl i64 %ix, 2';
		add: '  %woff = add i64 %wix4, 8';
		add: '  %wp = getelementptr inbounds i8, ptr %rp, i64 %woff';
		add: '  %w32 = trunc i64 %iv to i32';
		add: '  store i32 %w32, ptr %wp, align 4';
		add: '  br label %ret_int';
		add: 'chk_w16:';
		add: '  %f16_hi = and i32 %fmt, -4';
		add: '  %is_w16 = icmp eq i32 %f16_hi, 12';
		add: '  br i1 %is_w16, label %do_w16, label %chk_w64';
		add: 'do_w16:';
		add: '  %ns4x = shl i64 %ns, 2';
		add: '  %hodd = and i32 %fmt, 3';
		add: '  %hodd64 = zext i32 %hodd to i64';
		add: '  %hlen = sub i64 %ns4x, %hodd64';
		add: '  %inb_h = icmp ult i64 %ix, %hlen';
		add: '  %h_ok = icmp ult i64 %iv, 65536';
		add: '  %hok = and i1 %inb_h, %h_ok';
		add: '  br i1 %hok, label %st_w16, label %slow, !prof !0';
		add: 'st_w16:';
		add: '  %hix2 = shl i64 %ix, 1';
		add: '  %hoff = add i64 %hix2, 8';
		add: '  %hp = getelementptr inbounds i8, ptr %rp, i64 %hoff';
		add: '  %h16 = trunc i64 %iv to i16';
		add: '  store i16 %h16, ptr %hp, align 2';
		add: '  br label %ret_int';
		add: 'chk_w64:';
		add: '  %is_w64 = icmp eq i32 %fmt, 9';
		add: '  %inb_q = icmp ult i64 %ix, %ns';
		add: '  %q_ok = icmp sge i64 %val, 0';
		add: '  %qok1 = and i1 %is_w64, %inb_q';
		add: '  %qok = and i1 %qok1, %q_ok';
		add: '  br i1 %qok, label %st_w64, label %slow, !prof !0';
		add: 'st_w64:';
		add: '  %qix8 = shl i64 %ix, 3';
		add: '  %qoff = add i64 %qix8, 8';
		add: '  %qp = getelementptr inbounds i8, ptr %rp, i64 %qoff';
		add: '  store i64 %iv, ptr %qp, align 8';
		add: '  br label %ret_int';
		add: 'ret_int:';
		add: '  %nsp_i = getelementptr inbounds i64, ptr %sp, i64 3'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_i'
		res: '%val'
		tag: '_i'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 2
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'private' }
LLVMPass1JitRsbCollectionClosureStubs class >> appendPrimStringReplaceCopyPathsCallingConvention: cc retAsm: retAsm to: lines [

	lines
		add: 'byte_bnds:';
		add: '  %d8 = shl i64 %dns, 3';
		add: '  %dlo = and i32 %df, 7';
		add: '  %dlo64 = zext i32 %dlo to i64';
		add: '  %dlen = sub i64 %d8, %dlo64';
		add: '  %s8 = shl i64 %sns, 3';
		add: '  %slo = and i32 %sf, 7';
		add: '  %slo64 = zext i32 %slo to i64';
		add: '  %slen = sub i64 %s8, %slo64';
		add: '  %c_db = icmp sle i64 %stop, %dlen';
		add: '  %c_sb = icmp sle i64 %rend0, %slen';
		add: '  %bok = and i1 %c_db, %c_sb';
		add: '  br i1 %bok, label %copy_prep, label %slow, !prof !0';
		add: 'copy_prep:';
		add: '  %is_z_b = icmp eq i64 %cnt, 0';
		add: '  br i1 %is_z_b, label %done, label %copy_prep2, !prof !1';
		add: 'copy_prep2:';
		add: '  %use_simd_cp = icmp uge i64 %cnt, 64';
		add: '  br i1 %use_simd_cp, label %slow, label %copy_go, !prof !1';
		add: 'copy_go:';
		add: '  %doff = add i64 %start, 7';
		add: '  %soff = add i64 %rstart, 7';
		add: '  %dst_p = getelementptr inbounds i8, ptr %dp, i64 %doff';
		add: '  %src_p = getelementptr inbounds i8, ptr %sp_, i64 %soff';
		add: '  %has_8 = icmp uge i64 %cnt, 8';
		add: '  br i1 %has_8, label %loop8, label %tail_chk';
		add: 'loop8:';
		add: '  %i8 = phi i64 [ 0, %copy_go ], [ %i8n, %loop8 ]';
		add: '  %sp8 = getelementptr inbounds i8, ptr %src_p, i64 %i8';
		add: '  %dp8 = getelementptr inbounds i8, ptr %dst_p, i64 %i8';
		add: '  %w = load i64, ptr %sp8, align 1';
		add: '  store i64 %w, ptr %dp8, align 1';
		add: '  %i8n = add nuw nsw i64 %i8, 8';
		add: '  %rem8 = sub i64 %cnt, %i8n';
		add: '  %more8 = icmp uge i64 %rem8, 8';
		add: '  br i1 %more8, label %loop8, label %tail_chk, !llvm.loop !2';
		add: 'tail_chk:';
		add: '  %it0 = phi i64 [ 0, %copy_go ], [ %i8n, %loop8 ]';
		add: '  %has_t = icmp ult i64 %it0, %cnt';
		add: '  br i1 %has_t, label %loopt, label %done';
		add: 'loopt:';
		add: '  %it = phi i64 [ %it0, %tail_chk ], [ %itn, %loopt ]';
		add: '  %spt = getelementptr inbounds i8, ptr %src_p, i64 %it';
		add: '  %dpt = getelementptr inbounds i8, ptr %dst_p, i64 %it';
		add: '  %b = load i8, ptr %spt, align 1';
		add: '  store i8 %b, ptr %dpt, align 1';
		add: '  %itn = add nuw nsw i64 %it, 1';
		add: '  %moret = icmp ult i64 %itn, %cnt';
		add: '  br i1 %moret, label %loopt, label %done, !llvm.loop !2';
		add: 'arr_bnds:';
		add: '  %ca_db = icmp sle i64 %stop, %dns';
		add: '  %ca_sb = icmp sle i64 %rend0, %sns';
		add: '  %aok = and i1 %ca_db, %ca_sb';
		add: '  br i1 %aok, label %arr_prep, label %slow, !prof !0';
		add: 'arr_prep:';
		add: '  %is_z_a = icmp eq i64 %cnt, 0';
		add: '  br i1 %is_z_a, label %done, label %arr_wb, !prof !1';
		add: 'arr_wb:';
		add: '  %p_sm = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSpaceMask printString;
		add: '  %sm = load i64, ptr %p_sm, align 8';
		add: '  %p_om = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offOldMask printString;
		add: '  %om = load i64, ptr %p_om, align 8';
		add: '  %p_ps = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offPermStart printString;
		add: '  %ps = load i64, ptr %p_ps, align 8';
		add: '  %rm_ = and i64 %rcvr, %sm';
		add: '  %is_old = icmp eq i64 %rm_, %om';
		add: '  %is_perm = icmp uge i64 %rcvr, %ps';
		add: '  %hrem = and i32 %dh, 536870912';
		add: '  %c_unrem = icmp eq i32 %hrem, 0';
		add: '  %old_unrem = and i1 %is_old, %c_unrem';
		add: '  %need_wb = or i1 %is_perm, %old_unrem';
		add: '  br i1 %need_wb, label %slow, label %arr_go, !prof !1';
		add: 'arr_go:';
		add: '  %da8 = shl i64 %start_m1, 3';
		add: '  %daoff = add i64 %da8, 8';
		add: '  %rs_m1 = sub i64 %rstart, 1';
		add: '  %sa8 = shl i64 %rs_m1, 3';
		add: '  %saoff = add i64 %sa8, 8';
		add: '  %adst_p = getelementptr inbounds i8, ptr %dp, i64 %daoff';
		add: '  %asrc_p = getelementptr inbounds i8, ptr %sp_, i64 %saoff';
		add: '  br label %arr_loop';
		add: 'arr_loop:';
		add: '  %ai = phi i64 [ 0, %arr_go ], [ %ain, %arr_loop ]';
		add: '  %ai8 = shl i64 %ai, 3';
		add: '  %asp = getelementptr inbounds i8, ptr %asrc_p, i64 %ai8';
		add: '  %adp = getelementptr inbounds i8, ptr %adst_p, i64 %ai8';
		add: '  %aw = load i64, ptr %asp, align 8';
		add: '  store i64 %aw, ptr %adp, align 8';
		add: '  %ain = add nuw nsw i64 %ai, 1';
		add: '  %amore = icmp ult i64 %ain, %cnt';
		add: '  br i1 %amore, label %arr_loop, label %done, !llvm.loop !2';
		add: 'done:';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 5'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%rcvr'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 4
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - closures' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPicBlockSlowImplNargs: na callingConvention: cc into: lines [

	| expNaSmi spFrameBase spFbBase |
	expNaSmi := (na bitShift: 3) bitOr: 1.
	spFrameBase := na = 0 ifTrue: [ '%sp0' ] ifFalse: [ '%sp' ].
	spFbBase := na = 0 ifTrue: [ '%sp_fb0' ] ifFalse: [ '%sp' ].
	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_pic_block_slow_' , na printString
			, '_impl(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) cold noinline nounwind {';
		add: '  %rptr = inttoptr i64 %rcvr to ptr';
		add: '  %p_na = getelementptr inbounds i8, ptr %rptr, i64 24';
		add: '  %c_na = load i64, ptr %p_na, align 8';
		add: '  %ok_na = icmp eq i64 %c_na, ' , expNaSmi printString;
		add: '  br i1 %ok_na, label %chk_ns, label %to_fb, !prof !0';
		add: 'chk_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rptr, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %ok_ns = icmp ne i8 %ns8, -1';
		add: '  br i1 %ok_ns, label %chk_cb, label %to_fb, !prof !0';
		add: 'chk_cb:';
		add: '  %p_cb = getelementptr inbounds i8, ptr %rptr, i64 16';
		add: '  %cb = load i64, ptr %p_cb, align 8';
		add: '  %cb_tag = and i64 %cb, 7';
		add: '  %cb_ok = icmp eq i64 %cb_tag, 0';
		add: '  br i1 %cb_ok, label %chk_cbf, label %to_fb, !prof !0';
		add: 'chk_cbf:';
		add: '  %cbp = inttoptr i64 %cb to ptr';
		add: '  %cbh = load i32, ptr %cbp, align 4';
		add: '  %cbf0 = lshr i32 %cbh, 24';
		add: '  %cbf = and i32 %cbf0, 31';
		add: '  %cbf_ok = icmp uge i32 %cbf, 24';
		add: '  br i1 %cbf_ok, label %chk_br, label %to_fb, !prof !0';
		add: 'chk_br:';
		add: '  %p_br = getelementptr inbounds i8, ptr %rptr, i64 32';
		add: '  %br = load i64, ptr %p_br, align 8';
		add: '  %br_tag = and i64 %br, 7';
		add: '  %br_ptr_b = icmp eq i64 %br_tag, 0';
		add: '  br i1 %br_ptr_b, label %chk_brfwd, label %do_act_p1';
		add: 'chk_brfwd:';
		add: '  %brp = inttoptr i64 %br to ptr';
		add: '  %brh = load i32, ptr %brp, align 4';
		add: '  %brf = and i32 %brh, 4194295';
		add: '  %br_fwd = icmp eq i32 %brf, 0';
		add: '  br i1 %br_fwd, label %to_fb, label %do_act_p1, !prof !1';
		add: 'do_act_p1:'.
	na = 0 ifTrue: [
		lines
			add: '  %sp0 = getelementptr inbounds i64, ptr %sp, i64 -1';
			add: '  store i64 %rcvr, ptr %sp0, align 8' ].
	lines
		add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offArgcP printString;
		add: '  %acp = load ptr, ptr %p_acp, align 8';
		add: '  store i64 ' , na printString , ', ptr %acp, align 8';
		add: '  %p_cm = getelementptr inbounds i8, ptr %fp, i64 -8';
		add: '  %cm = load i64, ptr %p_cm, align 8';
		add: '  %ra = musttail call ' , cc
			, ' i64 @llvmir_activate_closure(ptr %vm, ptr %ip, ptr ' , spFrameBase
			, ', ptr %fp, i64 0, i64 %cm)';
		add: '  ret i64 %ra';
		add: 'to_fb:'.
	na = 0 ifTrue: [
		lines
			add: '  %sp_fb0 = getelementptr inbounds i64, ptr %sp, i64 -1';
			add: '  store i64 %rcvr, ptr %sp_fb0, align 8' ].
	lines
		add: '  %fb_mode = call i32 @llvmir_rt_jit_prim_fallback(ptr %vm, ptr %ip, ptr '
			, spFbBase , ', ptr %fp, i64 %callee_m, i32 ' , (na bitOr: 256) printString , ')';
		add: '  %fb_m64 = zext i32 %fb_mode to i64';
		add: '  %rfb = musttail call ' , cc
			, ' i64 @llvmir_jit_prim_fallback_slow_dispatch(ptr %vm, ptr poison, ptr poison, ptr poison, i64 %fb_m64, i64 poison)';
		add: '  ret i64 %rfb';
		add: '}'
]

{ #category : 'emitting - closures' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPicBlockStubNargs: na isNoContextSwitch: isNocs callingConvention: cc into: lines [

	| expNaSmi flVal fnName slowTarget spFrameBase |
	expNaSmi := (na bitShift: 3) bitOr: 1.
	flVal := (na bitShift: 8) bitOr: 16777217.
	fnName := isNocs
		          ifTrue: [ 'llvmir_jit_pic_block_0_nocs' ]
		          ifFalse: [ 'llvmir_jit_pic_block_' , na printString ].
	slowTarget := isNocs
		              ifTrue: [ '@llvmir_jit_prim_fallback_0' ]
		              ifFalse: [ '@llvmir_jit_pic_block_slow_' , na printString ].
	spFrameBase := na = 0 ifTrue: [ '%sp0' ] ifFalse: [ '%sp' ].
	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @' , fnName
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %rptr = inttoptr i64 %rcvr to ptr';
		add: '  %p_na = getelementptr inbounds i8, ptr %rptr, i64 24';
		add: '  %c_na = load i64, ptr %p_na, align 8';
		add: '  %ok_na = icmp eq i64 %c_na, ' , expNaSmi printString;
		add: '  br i1 %ok_na, label %chk_mtbl, label %slow, !prof !0';
		add: 'chk_mtbl:';
		add: '  %p_cb = getelementptr inbounds i8, ptr %rptr, i64 16';
		add: '  %cb = load i64, ptr %p_cb, align 8';
		add: '  %p_mt = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitMtbl printString;
		add: '  %mt = load ptr, ptr %p_mt, align 8';
		add: '  %cb_sh = lshr i64 %cb, 4';
		add: '  %cb_ix = and i64 %cb_sh, 16383';
		add: '  %cb_bo = shl i64 %cb_ix, 4';
		add: '  %cb_me = getelementptr inbounds i8, ptr %mt, i64 %cb_bo';
		add: '  %cb_mm = load i64, ptr %cb_me, align 8';
		add: '  %cb_hit = icmp eq i64 %cb_mm, %cb';
		add: '  br i1 %cb_hit, label %chk_blkbit, label %slow, !prof !0';
		add: 'chk_blkbit:';
		add: '  %p_cbj = getelementptr inbounds i8, ptr %cb_me, i64 8';
		add: '  %cbj_raw = load i64, ptr %p_cbj, align 8';
		add: '  %is_blk_code = and i64 %cbj_raw, 1';
		add: '  %ok_blk = icmp ne i64 %is_blk_code, 0';
		add: '  br i1 %ok_blk, label %chk_ns, label %slow, !prof !0';
		add: 'chk_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rptr, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %ok_ns = icmp ne i8 %ns8, -1';
		add: '  br i1 %ok_ns, label %chk_br, label %slow, !prof !0';
		add: 'chk_br:';
		add: '  %p_br = getelementptr inbounds i8, ptr %rptr, i64 32';
		add: '  %br = load i64, ptr %p_br, align 8';
		add: '  %br_tag = and i64 %br, 7';
		add: '  %br_is_ptr = icmp eq i64 %br_tag, 0';
		add: '  br i1 %br_is_ptr, label %chk_brfwd, label %do_act';
		add: 'chk_brfwd:';
		add: '  %br_ptr = inttoptr i64 %br to ptr';
		add: '  %br_h = load i32, ptr %br_ptr, align 4';
		add: '  %br_f = and i32 %br_h, 4194295';
		add: '  %br_fwd = icmp eq i32 %br_f, 0';
		add: '  br i1 %br_fwd, label %slow, label %do_act, !prof !1';
		add: 'do_act:';
		add: '  %p_nil = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offNil printString;
		add: '  %nil = load i64, ptr %p_nil, align 8'.
	na = 0 ifTrue: [
		lines
			add: '  %sp0 = getelementptr inbounds i64, ptr %sp, i64 -1';
			add: '  store i64 %rcvr, ptr %sp0, align 8' ].
	lines
		add: '  %sp1 = getelementptr inbounds i8, ptr ' , spFrameBase , ', i64 -48';
		add: '  %f40 = getelementptr inbounds i8, ptr %sp1, i64 40';
		add: '  store ptr %ip, ptr %f40, align 8';
		add: '  %f32 = getelementptr inbounds i8, ptr %sp1, i64 32';
		add: '  store ptr %fp, ptr %f32, align 8';
		add: '  %f24 = getelementptr inbounds i8, ptr %sp1, i64 24';
		add: '  store i64 %cb, ptr %f24, align 8';
		add: '  %f16 = getelementptr inbounds i8, ptr %sp1, i64 16';
		add: '  store i64 %nil, ptr %f16, align 8';
		add: '  %f8 = getelementptr inbounds i8, ptr %sp1, i64 8';
		add: '  store i64 ' , flVal printString , ', ptr %f8, align 8';
		add: '  store i64 %br, ptr %sp1, align 8';
		add: '  %is_nc0 = icmp eq i8 %ns8, 4';
		add: '  %has_zn = and i64 %cbj_raw, 2';
		add: '  %is_zn = icmp ne i64 %has_zn, 0';
		add: '  %ultra_fast = and i1 %is_nc0, %is_zn';
		add: '  br i1 %ultra_fast, label %after_nils, label %chk_nc, !prof !0'.
	self
		appendPicBlockCopyAndNilsNargs: na
		callingConvention: cc
		isNoContextSwitch: isNocs
		to: lines.
	lines
		add: 'go_jit:';
		add: '  %cbj_clr = and i64 %cbj_raw, -4';
		add: '  %cbj = inttoptr i64 %cbj_clr to ptr';
		add: '  %rj = musttail call ' , cc
			, ' i64 %cbj(ptr %vm, ptr poison, ptr %sp3, ptr %f32, i64 0, i64 %cb)';
		add: '  ret i64 %rj';
		add: 'slow:';
		add: '  %rs = musttail call ' , cc , ' i64 ' , slowTarget
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m)';
		add: '  ret i64 %rs';
		add: '}'
]

{ #category : 'emitting - indexing' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimAtCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_at(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %at = and i64 %arg, 1';
		add: '  %r_ptr = icmp eq i64 %rt, 0';
		add: '  %a_smi = icmp ne i64 %at, 0';
		add: '  %ok = and i1 %r_ptr, %a_smi';
		add: '  br i1 %ok, label %ld_hdr, label %slow, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %have_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %have_ns';
		add: 'have_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %ix0 = ashr i64 %arg, 3';
		add: '  %ix = add i64 %ix0, -1';
		add: '  %is_arr = icmp eq i32 %fmt, 2';
		add: '  br i1 %is_arr, label %do_arr, label %chk_byte';
		add: 'do_arr:';
		add: '  %inb_a = icmp ult i64 %ix, %ns';
		add: '  br i1 %inb_a, label %ld_arr, label %slow, !prof !0';
		add: 'ld_arr:';
		add: '  %slot_ix = phi i64 [ %ix, %do_arr ], [ %fv_ix, %fv_ok ]';
		add: '  %ix8 = shl i64 %slot_ix, 3';
		add: '  %aoff = add i64 %ix8, 8';
		add: '  %ap = getelementptr inbounds i8, ptr %rp, i64 %aoff';
		add: '  %av = load i64, ptr %ap, align 8';
		add: '  %nsp_a = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_a'
		res: '%av'
		tag: '_a'
		retAsm: retAsm
		to: lines.
	lines
		add: 'chk_byte:';
		add: '  %is_b = icmp uge i32 %fmt, 16';
		add: '  br i1 %is_b, label %do_byte, label %chk_fixvar';
		add: 'do_byte:';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %flo = and i32 %fmt, 7';
		add: '  %flo64 = zext i32 %flo to i64';
		add: '  %blen = sub i64 %ns8x, %flo64';
		add: '  %is_cm = icmp uge i32 %fmt, 24';
		add: '  br i1 %is_cm, label %do_cm, label %chk_bbnd';
		add: 'do_cm:';
		add: '  %cm_ns_ok = icmp ne i64 %ns, 0';
		add: '  br i1 %cm_ns_ok, label %do_cm2, label %slow, !prof !0';
		add: 'do_cm2:';
		add: '  %p_mhd = getelementptr inbounds i8, ptr %rp, i64 8';
		add: '  %mhd = load i64, ptr %p_mhd, align 8';
		add: '  %mhd_t = and i64 %mhd, 1';
		add: '  %mhd_smi = icmp ne i64 %mhd_t, 0';
		add: '  %nl0 = lshr i64 %mhd, 3';
		add: '  %nl = and i64 %nl0, 32767';
		add: '  %nl1 = add nuw nsw i64 %nl, 1';
		add: '  %min_ix = shl i64 %nl1, 3';
		add: '  %ge_min = icmp uge i64 %ix, %min_ix';
		add: '  %lt_cm = icmp ult i64 %ix, %blen';
		add: '  %cm_b1 = and i1 %mhd_smi, %ge_min';
		add: '  %cm_ok = and i1 %cm_b1, %lt_cm';
		add: '  br i1 %cm_ok, label %ld_byte, label %slow, !prof !0';
		add: 'chk_bbnd:';
		add: '  %inb_b = icmp ult i64 %ix, %blen';
		add: '  br i1 %inb_b, label %ld_byte, label %slow, !prof !0';
		add: 'ld_byte:';
		add: '  %boff = add i64 %ix, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %b8 = load i8, ptr %bp, align 1';
		add: '  %b64 = zext i8 %b8 to i64';
		add: '  %bsh = shl i64 %b64, 3';
		add: '  %bv = or i64 %bsh, 1';
		add: '  %nsp_b = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_b'
		res: '%bv'
		tag: '_b'
		retAsm: retAsm
		to: lines.
	self
		appendPrimAtFixVarAndBitsCallingConvention: cc
		retAsm: retAsm
		to: lines
]

{ #category : 'emitting - indexing' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimAtPutCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_at_put(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %val = load i64, ptr %sp, align 8';
		add: '  %p_ix = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %ix_o = load i64, ptr %p_ix, align 8';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %it = and i64 %ix_o, 1';
		add: '  %r_ptr = icmp eq i64 %rt, 0';
		add: '  %i_smi = icmp ne i64 %it, 0';
		add: '  %ok0 = and i1 %r_ptr, %i_smi';
		add: '  br i1 %ok0, label %ld_hdr, label %slow, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %imm = and i32 %hdr, 8388608';
		add: '  %mut = icmp eq i32 %imm, 0';
		add: '  br i1 %mut, label %ld_ns, label %slow, !prof !0';
		add: 'ld_ns:';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %have_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %have_ns';
		add: 'have_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %ix0 = ashr i64 %ix_o, 3';
		add: '  %ix = add i64 %ix0, -1';
		add: '  %is_arr = icmp eq i32 %fmt, 2';
		add: '  br i1 %is_arr, label %do_arr, label %chk_byte';
		add: 'do_arr:';
		add: '  %inb_a = icmp ult i64 %ix, %ns';
		add: '  br i1 %inb_a, label %chk_wb, label %slow, !prof !0';
		add: 'chk_wb:';
		add: '  %slot_ix = phi i64 [ %ix, %do_arr ], [ %fv_ix, %fv_ok ]';
		add: '  %vt = and i64 %val, 7';
		add: '  %vptr = icmp eq i64 %vt, 0';
		add: '  br i1 %vptr, label %wb_ptr, label %st_arr, !prof !1';
		add: 'wb_ptr:';
		add: '  %p_sm = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSpaceMask printString;
		add: '  %sm = load i64, ptr %p_sm, align 8';
		add: '  %p_om = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offOldMask printString;
		add: '  %om = load i64, ptr %p_om, align 8';
		add: '  %p_ps = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offPermStart printString;
		add: '  %ps = load i64, ptr %p_ps, align 8';
		add: '  %rm_ = and i64 %rcvr, %sm';
		add: '  %is_old = icmp eq i64 %rm_, %om';
		add: '  %is_perm = icmp uge i64 %rcvr, %ps';
		add: '  %r_chk = or i1 %is_old, %is_perm';
		add: '  br i1 %r_chk, label %wb_old, label %st_arr';
		add: 'wb_old:';
		add: '  %p_nm = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offNewMask printString;
		add: '  %nm = load i64, ptr %p_nm, align 8';
		add: '  %vm_ = and i64 %val, %sm';
		add: '  %c_new = icmp eq i64 %vm_, %nm';
		add: '  %hrem = and i32 %hdr, 536870912';
		add: '  %c_unrem = icmp eq i32 %hrem, 0';
		add: '  %old_wb = and i1 %c_new, %c_unrem';
		add: '  %need_wb = or i1 %is_perm, %old_wb';
		add: '  br i1 %need_wb, label %slow, label %st_arr, !prof !1';
		add: 'st_arr:';
		add: '  %ix8 = shl i64 %slot_ix, 3';
		add: '  %aoff = add i64 %ix8, 8';
		add: '  %ap = getelementptr inbounds i8, ptr %rp, i64 %aoff';
		add: '  store i64 %val, ptr %ap, align 8';
		add: '  %nsp_a = getelementptr inbounds i64, ptr %sp, i64 3'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_a'
		res: '%val'
		tag: '_a'
		retAsm: retAsm
		to: lines.
	self
		appendPrimAtPutFixVarAndBitsCallingConvention: cc
		retAsm: retAsm
		to: lines
]

{ #category : 'emitting - string' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimIndexOfAsciiCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_index_of_ascii(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %start_o = load i64, ptr %sp, align 8';
		add: '  %p_str = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %str_o = load i64, ptr %p_str, align 8';
		add: '  %p_ch = getelementptr inbounds i64, ptr %sp, i64 2';
		add: '  %ch_o = load i64, ptr %p_ch, align 8';
		add: '  %both_s = and i64 %start_o, %ch_o';
		add: '  %smi_ok = and i64 %both_s, 1';
		add: '  %st = and i64 %str_o, 7';
		add: '  %ok1 = icmp ne i64 %smi_ok, 0';
		add: '  %ok2 = icmp eq i64 %st, 0';
		add: '  %ok0 = and i1 %ok1, %ok2';
		add: '  br i1 %ok0, label %chk_start, label %slow, !prof !0';
		add: 'chk_start:';
		add: '  %start = ashr i64 %start_o, 3';
		add: '  %ch = ashr i64 %ch_o, 3';
		add: '  %st_ok = icmp sge i64 %start, 1';
		add: '  br i1 %st_ok, label %chk_fmt, label %slow, !prof !0';
		add: 'chk_fmt:';
		add: '  %sp_ = inttoptr i64 %str_o to ptr';
		add: '  %hdr = load i32, ptr %sp_, align 4';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %fhi = and i32 %fmt, -8';
		add: '  %is_b = icmp eq i32 %fhi, 16';
		add: '  br i1 %is_b, label %ld_ns, label %slow, !prof !0';
		add: 'ld_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %sp_, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %sp_, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %have_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %have_ns';
		add: 'have_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %flo = and i32 %fmt, 7';
		add: '  %flo64 = zext i32 %flo to i64';
		add: '  %blen = sub i64 %ns8x, %flo64';
		add: '  %pos0 = add i64 %start, -1';
		add: '  %ch_in = icmp ult i64 %ch, 256';
		add: '  %in_rng = icmp ult i64 %pos0, %blen';
		add: '  %run = and i1 %ch_in, %in_rng';
		add: '  br i1 %run, label %loop_pre, label %not_found';
		add: 'loop_pre:';
		add: '  %rem_scan = sub i64 %blen, %pos0';
		add: '  %use_simd_idx = icmp uge i64 %rem_scan, 32';
		add: '  br i1 %use_simd_idx, label %slow, label %loop_go, !prof !1';
		add: 'loop_go:';
		add: '  %ch8 = trunc i64 %ch to i8';
		add: '  br label %loop';
		add: 'loop:';
		add: '  %pos = phi i64 [ %pos0, %loop_go ], [ %pnext, %loop_next ]';
		add: '  %boff = add i64 %pos, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %sp_, i64 %boff';
		add: '  %b8 = load i8, ptr %bp, align 1';
		add: '  %eq = icmp eq i8 %b8, %ch8';
		add: '  br i1 %eq, label %found, label %loop_next';
		add: 'loop_next:';
		add: '  %pnext = add nuw nsw i64 %pos, 1';
		add: '  %more = icmp ult i64 %pnext, %blen';
		add: '  br i1 %more, label %loop, label %not_found, !llvm.loop !2';
		add: 'found:';
		add: '  %pos1 = add i64 %pos, 1';
		add: '  %psh = shl i64 %pos1, 3';
		add: '  %res_f = or i64 %psh, 1';
		add: '  %nsp_f = getelementptr inbounds i64, ptr %sp, i64 4'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_f'
		res: '%res_f'
		tag: '_f'
		retAsm: retAsm
		to: lines.
	lines
		add: 'not_found:';
		add: '  %nsp_n = getelementptr inbounds i64, ptr %sp, i64 4'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_n'
		res: '1'
		tag: '_n'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 3
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - indexing' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimIntAtCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_int_at(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %ix = load i64, ptr %sp, align 8';
		add: '  %rtag = and i64 %rcvr, 7';
		add: '  %rptr_ok = icmp eq i64 %rtag, 0';
		add: '  %ix_smi = and i64 %ix, 1';
		add: '  %ix_ok = icmp ne i64 %ix_smi, 0';
		add: '  %ok0 = and i1 %rptr_ok, %ix_ok';
		add: '  br i1 %ok0, label %ld_hdr, label %slow, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %got_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %got_ns';
		add: 'got_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %i_raw = ashr i64 %ix, 3';
		add: '  %i = add i64 %i_raw, -1';
		add: '  %is_l0 = icmp uge i32 %fmt, 10';
		add: '  %is_l1 = icmp ule i32 %fmt, 11';
		add: '  %is_long = and i1 %is_l0, %is_l1';
		add: '  br i1 %is_long, label %do_long, label %chk_byte, !prof !0';
		add: 'do_long:';
		add: '  %ns2 = shl i64 %ns, 1';
		add: '  %f1 = and i32 %fmt, 1';
		add: '  %f1_64 = zext i32 %f1 to i64';
		add: '  %llen = sub i64 %ns2, %f1_64';
		add: '  %linb = icmp ult i64 %i, %llen';
		add: '  br i1 %linb, label %ld_long, label %slow, !prof !0';
		add: 'ld_long:';
		add: '  %i4 = shl i64 %i, 2';
		add: '  %loff = add i64 %i4, 8';
		add: '  %lp = getelementptr inbounds i8, ptr %rp, i64 %loff';
		add: '  %lv32 = load i32, ptr %lp, align 4';
		add: '  %lv64 = sext i32 %lv32 to i64';
		add: '  br label %ret_smi';
		add: 'chk_byte:';
		add: '  %is_b0 = icmp uge i32 %fmt, 16';
		add: '  %is_b1 = icmp ule i32 %fmt, 23';
		add: '  %is_byte = and i1 %is_b0, %is_b1';
		add: '  br i1 %is_byte, label %do_byte, label %slow, !prof !0';
		add: 'do_byte:';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %f7 = and i32 %fmt, 7';
		add: '  %f7_64 = zext i32 %f7 to i64';
		add: '  %blen = sub i64 %ns8x, %f7_64';
		add: '  %binb = icmp ult i64 %i, %blen';
		add: '  br i1 %binb, label %ld_byte, label %slow, !prof !0';
		add: 'ld_byte:';
		add: '  %boff = add i64 %i, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %bv8 = load i8, ptr %bp, align 1';
		add: '  %bv64 = sext i8 %bv8 to i64';
		add: '  br label %ret_smi';
		add: 'ret_smi:';
		add: '  %iv = phi i64 [ %lv64, %ld_long ], [ %bv64, %ld_byte ]';
		add: '  %s0 = shl i64 %iv, 3';
		add: '  %res = or i64 %s0, 1';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%res'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - indexing' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimIntAtPutCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_int_at_put(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %val = load i64, ptr %sp, align 8';
		add: '  %p_ix = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %ix = load i64, ptr %p_ix, align 8';
		add: '  %rtag = and i64 %rcvr, 7';
		add: '  %rptr_ok = icmp eq i64 %rtag, 0';
		add: '  %both_smi = and i64 %ix, %val';
		add: '  %smi_ok = and i64 %both_smi, 1';
		add: '  %s_ok = icmp ne i64 %smi_ok, 0';
		add: '  %ok0 = and i1 %rptr_ok, %s_ok';
		add: '  br i1 %ok0, label %ld_hdr, label %slow, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %imm = and i32 %hdr, 8388608';
		add: '  %mut = icmp eq i32 %imm, 0';
		add: '  br i1 %mut, label %ld_ns, label %slow, !prof !0';
		add: 'ld_ns:';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %got_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %got_ns';
		add: 'got_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %i_raw = ashr i64 %ix, 3';
		add: '  %i = add i64 %i_raw, -1';
		add: '  %v = ashr i64 %val, 3';
		add: '  %is_l0 = icmp uge i32 %fmt, 10';
		add: '  %is_l1 = icmp ule i32 %fmt, 11';
		add: '  %is_long = and i1 %is_l0, %is_l1';
		add: '  br i1 %is_long, label %do_long, label %chk_byte, !prof !0';
		add: 'do_long:';
		add: '  %vr31 = ashr i64 %v, 31';
		add: '  %vr31_1 = add i64 %vr31, 1';
		add: '  %vl_ok = icmp ule i64 %vr31_1, 1';
		add: '  %ns2 = shl i64 %ns, 1';
		add: '  %f1 = and i32 %fmt, 1';
		add: '  %f1_64 = zext i32 %f1 to i64';
		add: '  %llen = sub i64 %ns2, %f1_64';
		add: '  %linb = icmp ult i64 %i, %llen';
		add: '  %lok = and i1 %vl_ok, %linb';
		add: '  br i1 %lok, label %st_long, label %slow, !prof !0';
		add: 'st_long:';
		add: '  %i4 = shl i64 %i, 2';
		add: '  %loff = add i64 %i4, 8';
		add: '  %lp = getelementptr inbounds i8, ptr %rp, i64 %loff';
		add: '  %v32 = trunc i64 %v to i32';
		add: '  store i32 %v32, ptr %lp, align 4';
		add: '  br label %ret_val';
		add: 'chk_byte:';
		add: '  %is_b0 = icmp uge i32 %fmt, 16';
		add: '  %is_b1 = icmp ule i32 %fmt, 23';
		add: '  %is_byte = and i1 %is_b0, %is_b1';
		add: '  br i1 %is_byte, label %do_byte, label %slow, !prof !0';
		add: 'do_byte:';
		add: '  %vr7 = ashr i64 %v, 7';
		add: '  %vr7_1 = add i64 %vr7, 1';
		add: '  %vb_ok = icmp ule i64 %vr7_1, 1';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %f7 = and i32 %fmt, 7';
		add: '  %f7_64 = zext i32 %f7 to i64';
		add: '  %blen = sub i64 %ns8x, %f7_64';
		add: '  %binb = icmp ult i64 %i, %blen';
		add: '  %bok = and i1 %vb_ok, %binb';
		add: '  br i1 %bok, label %st_byte, label %slow, !prof !0';
		add: 'st_byte:';
		add: '  %boff = add i64 %i, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %v8 = trunc i64 %v to i8';
		add: '  store i8 %v8, ptr %bp, align 1';
		add: '  br label %ret_val';
		add: 'ret_val:';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 3'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%val'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 2
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - indexing' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimObjectAtCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_object_at(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %at = and i64 %arg, 1';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %a_smi = icmp ne i64 %at, 0';
		add: '  %r_ptr = icmp eq i64 %rt, 0';
		add: '  %ok = and i1 %a_smi, %r_ptr';
		add: '  br i1 %ok, label %chk_b, label %slow, !prof !0';
		add: 'chk_b:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %p_hd = getelementptr inbounds i8, ptr %rp, i64 8';
		add: '  %hd = load i64, ptr %p_hd, align 8';
		add: '  %nl0 = lshr i64 %hd, 3';
		add: '  %nl = and i64 %nl0, 32767';
		add: '  %ix0 = ashr i64 %arg, 3';
		add: '  %ix1 = add i64 %ix0, -1';
		add: '  %inb = icmp ule i64 %ix1, %nl';
		add: '  br i1 %inb, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %ix8 = shl i64 %ix1, 3';
		add: '  %off = add i64 %ix8, 8';
		add: '  %ep = getelementptr inbounds i8, ptr %rp, i64 %off';
		add: '  %val = load i64, ptr %ep, align 8';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%val'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - indexing' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimSizeCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_size(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %t = and i64 %rcvr, 7';
		add: '  %is_ptr = icmp eq i64 %t, 0';
		add: '  br i1 %is_ptr, label %ld_hdr, label %slow, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %have_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %have_ns';
		add: 'have_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %is_arr = icmp eq i32 %fmt, 2';
		add: '  %is_64 = icmp eq i32 %fmt, 9';
		add: '  %is_word = or i1 %is_arr, %is_64';
		add: '  br i1 %is_word, label %ret_len, label %chk_byte';
		add: 'chk_byte:';
		add: '  %is_byte = icmp uge i32 %fmt, 16';
		add: '  br i1 %is_byte, label %do_byte, label %chk_fixvar';
		add: 'do_byte:';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %flo = and i32 %fmt, 7';
		add: '  %flo64 = zext i32 %flo to i64';
		add: '  %blen = sub i64 %ns8x, %flo64';
		add: '  br label %ret_len';
		add: 'chk_fixvar:';
		add: '  %is_f3 = icmp eq i32 %fmt, 3';
		add: '  %is_f4 = icmp eq i32 %fmt, 4';
		add: '  %is_fv = or i1 %is_f3, %is_f4';
		add: '  br i1 %is_fv, label %do_fixvar, label %chk_long';
		add: 'do_fixvar:';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %ci_ge32 = icmp uge i32 %ci, 32';
		add: '  %ci_nctx = icmp ne i32 %ci, 36';
		add: '  %ci_ok = and i1 %ci_ge32, %ci_nctx';
		add: '  br i1 %ci_ok, label %fv_ctbl, label %slow, !prof !0';
		add: 'fv_ctbl:';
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
		add: '  br i1 %pg_ok, label %fv_ctbl2, label %slow, !prof !0';
		add: 'fv_ctbl2:';
		add: '  %pageptr = inttoptr i64 %page to ptr';
		add: '  %min = and i64 %ci64, 1023';
		add: '  %min8 = shl i64 %min, 3';
		add: '  %minoff = add i64 %min8, 8';
		add: '  %clsp = getelementptr inbounds i8, ptr %pageptr, i64 %minoff';
		add: '  %cls = load i64, ptr %clsp, align 8';
		add: '  %cls_ok = icmp ne i64 %cls, %nil';
		add: '  br i1 %cls_ok, label %fv_spec, label %slow, !prof !0';
		add: 'fv_spec:';
		add: '  %clsptr = inttoptr i64 %cls to ptr';
		add: '  %p_spec = getelementptr inbounds i8, ptr %clsptr, i64 24';
		add: '  %spec = load i64, ptr %p_spec, align 8';
		add: '  %spec_t = and i64 %spec, 1';
		add: '  %spec_smi = icmp ne i64 %spec_t, 0';
		add: '  %ff0 = lshr i64 %spec, 3';
		add: '  %ff = and i64 %ff0, 65535';
		add: '  %ns_ge = icmp uge i64 %ns, %ff';
		add: '  %fv_ok = and i1 %spec_smi, %ns_ge';
		add: '  br i1 %fv_ok, label %fv_done, label %slow, !prof !0';
		add: 'fv_done:';
		add: '  %fvlen = sub i64 %ns, %ff';
		add: '  br label %ret_len';
		add: 'chk_long:';
		add: '  %is_32 = icmp uge i32 %fmt, 10';
		add: '  %lt_16 = icmp ult i32 %fmt, 16';
		add: '  %is_mid = and i1 %is_32, %lt_16';
		add: '  br i1 %is_mid, label %do_mid, label %slow, !prof !0';
		add: 'do_mid:';
		add: '  %is_16 = icmp uge i32 %fmt, 12';
		add: '  br i1 %is_16, label %do_short, label %do_32';
		add: 'do_short:';
		add: '  %ns4x = shl i64 %ns, 2';
		add: '  %srem = and i32 %fmt, 3';
		add: '  %srem64 = zext i32 %srem to i64';
		add: '  %slen = sub i64 %ns4x, %srem64';
		add: '  br label %ret_len';
		add: 'do_32:';
		add: '  %ns2x = shl i64 %ns, 1';
		add: '  %lrem = and i32 %fmt, 1';
		add: '  %lrem64 = zext i32 %lrem to i64';
		add: '  %llen = sub i64 %ns2x, %lrem64';
		add: '  br label %ret_len';
		add: 'ret_len:';
		add: '  %len = phi i64 [ %ns, %have_ns ], [ %blen, %do_byte ], [ %fvlen, %fv_done ], [ %slen, %do_short ], [ %llen, %do_32 ]';
		add: '  %lsh = shl i64 %len, 3';
		add: '  %res = or i64 %lsh, 1'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%sp'
		res: '%res'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 0
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - string' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimStringAtCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_string_at(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %at = and i64 %arg, 1';
		add: '  %r_ptr = icmp eq i64 %rt, 0';
		add: '  %a_smi = icmp ne i64 %at, 0';
		add: '  %ok = and i1 %r_ptr, %a_smi';
		add: '  br i1 %ok, label %ld_hdr, label %slow, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %fhi = and i32 %fmt, -8';
		add: '  %is_b = icmp eq i32 %fhi, 16';
		add: '  br i1 %is_b, label %ld_ns, label %slow, !prof !0';
		add: 'ld_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %have_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %have_ns';
		add: 'have_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %ix0 = ashr i64 %arg, 3';
		add: '  %ix = add i64 %ix0, -1';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %flo = and i32 %fmt, 7';
		add: '  %flo64 = zext i32 %flo to i64';
		add: '  %blen = sub i64 %ns8x, %flo64';
		add: '  %inb = icmp ult i64 %ix, %blen';
		add: '  br i1 %inb, label %ld_b, label %slow, !prof !0';
		add: 'ld_b:';
		add: '  %boff = add i64 %ix, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %b8 = load i8, ptr %bp, align 1';
		add: '  %b64 = zext i8 %b8 to i64';
		add: '  %bsh = shl i64 %b64, 3';
		add: '  %cv = or i64 %bsh, 2';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%cv'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - string' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimStringAtPutCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_string_at_put(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %val = load i64, ptr %sp, align 8';
		add: '  %p_ix = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %ix_o = load i64, ptr %p_ix, align 8';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %it = and i64 %ix_o, 1';
		add: '  %vt = and i64 %val, 7';
		add: '  %r_ptr = icmp eq i64 %rt, 0';
		add: '  %i_smi = icmp ne i64 %it, 0';
		add: '  %v_ch = icmp eq i64 %vt, 2';
		add: '  %bv = lshr i64 %val, 3';
		add: '  %b_ok = icmp ult i64 %bv, 256';
		add: '  %ok1 = and i1 %r_ptr, %i_smi';
		add: '  %ok2 = and i1 %v_ch, %b_ok';
		add: '  %ok0 = and i1 %ok1, %ok2';
		add: '  br i1 %ok0, label %ld_hdr, label %slow, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %rcvr to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %imm = and i32 %hdr, 8388608';
		add: '  %mut = icmp eq i32 %imm, 0';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %fhi = and i32 %fmt, -8';
		add: '  %is_b = icmp eq i32 %fhi, 16';
		add: '  %ok_h = and i1 %mut, %is_b';
		add: '  br i1 %ok_h, label %ld_ns, label %slow, !prof !0';
		add: 'ld_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %have_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %have_ns';
		add: 'have_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %ix0 = ashr i64 %ix_o, 3';
		add: '  %ix = add i64 %ix0, -1';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %flo = and i32 %fmt, 7';
		add: '  %flo64 = zext i32 %flo to i64';
		add: '  %blen = sub i64 %ns8x, %flo64';
		add: '  %inb = icmp ult i64 %ix, %blen';
		add: '  br i1 %inb, label %st_b, label %slow, !prof !0';
		add: 'st_b:';
		add: '  %boff = add i64 %ix, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %b8 = trunc i64 %bv to i8';
		add: '  store i8 %b8, ptr %bp, align 1';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 3'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%val'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 2
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - string' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimStringCompareCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_string_compare(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %rt = and i64 %rcvr, 7';
		add: '  %at = and i64 %arg, 7';
		add: '  %both = or i64 %rt, %at';
		add: '  %both_ptr = icmp eq i64 %both, 0';
		add: '  br i1 %both_ptr, label %chk_fmts, label %slow, !prof !0';
		add: 'chk_fmts:';
		add: '  %p1 = inttoptr i64 %rcvr to ptr';
		add: '  %h1 = load i32, ptr %p1, align 4';
		add: '  %f10 = lshr i32 %h1, 24';
		add: '  %f1 = and i32 %f10, 31';
		add: '  %f1hi = and i32 %f1, -8';
		add: '  %ok1 = icmp eq i32 %f1hi, 16';
		add: '  %p2 = inttoptr i64 %arg to ptr';
		add: '  %h2 = load i32, ptr %p2, align 4';
		add: '  %f20 = lshr i32 %h2, 24';
		add: '  %f2 = and i32 %f20, 31';
		add: '  %f2hi = and i32 %f2, -8';
		add: '  %ok2 = icmp eq i32 %f2hi, 16';
		add: '  %fok = and i1 %ok1, %ok2';
		add: '  br i1 %fok, label %ld_l1, label %slow, !prof !0';
		add: 'ld_l1:';
		add: '  %p_ns1 = getelementptr inbounds i8, ptr %p1, i64 7';
		add: '  %ns1_8 = load i8, ptr %p_ns1, align 1';
		add: '  %ov1 = icmp eq i8 %ns1_8, -1';
		add: '  br i1 %ov1, label %ov1_b, label %sm1_b, !prof !1';
		add: 'ov1_b:';
		add: '  %po1 = getelementptr inbounds i8, ptr %p1, i64 -8';
		add: '  %ro1 = load i64, ptr %po1, align 8';
		add: '  %ns1_big = and i64 %ro1, 72057594037927935';
		add: '  br label %ld_l2';
		add: 'sm1_b:';
		add: '  %ns1_sm = zext i8 %ns1_8 to i64';
		add: '  br label %ld_l2';
		add: 'ld_l2:';
		add: '  %ns1 = phi i64 [ %ns1_big, %ov1_b ], [ %ns1_sm, %sm1_b ]';
		add: '  %p_ns2 = getelementptr inbounds i8, ptr %p2, i64 7';
		add: '  %ns2_8 = load i8, ptr %p_ns2, align 1';
		add: '  %ov2 = icmp eq i8 %ns2_8, -1';
		add: '  br i1 %ov2, label %ov2_b, label %sm2_b, !prof !1';
		add: 'ov2_b:';
		add: '  %po2 = getelementptr inbounds i8, ptr %p2, i64 -8';
		add: '  %ro2 = load i64, ptr %po2, align 8';
		add: '  %ns2_big = and i64 %ro2, 72057594037927935';
		add: '  br label %cmp_prep';
		add: 'sm2_b:';
		add: '  %ns2_sm = zext i8 %ns2_8 to i64';
		add: '  br label %cmp_prep';
		add: 'cmp_prep:';
		add: '  %ns2 = phi i64 [ %ns2_big, %ov2_b ], [ %ns2_sm, %sm2_b ]';
		add: '  %l1a = shl i64 %ns1, 3';
		add: '  %f1lo = and i32 %f1, 7';
		add: '  %f1lo64 = zext i32 %f1lo to i64';
		add: '  %len1 = sub i64 %l1a, %f1lo64';
		add: '  %l2a = shl i64 %ns2, 3';
		add: '  %f2lo = and i32 %f2, 7';
		add: '  %f2lo64 = zext i32 %f2lo to i64';
		add: '  %len2 = sub i64 %l2a, %f2lo64';
		add: '  %lt_len = icmp ult i64 %len1, %len2';
		add: '  %minl = select i1 %lt_len, i64 %len1, i64 %len2';
		add: '  %use_simd = icmp uge i64 %minl, 32';
		add: '  br i1 %use_simd, label %slow, label %chk_has_b, !prof !1';
		add: 'chk_has_b:';
		add: '  %has_b = icmp ne i64 %minl, 0';
		add: '  br i1 %has_b, label %loop, label %eq_prefix';
		add: 'loop:';
		add: '  %i = phi i64 [ 0, %chk_has_b ], [ %inext, %loop_next ]';
		add: '  %off = add i64 %i, 8';
		add: '  %bp1 = getelementptr inbounds i8, ptr %p1, i64 %off';
		add: '  %bp2 = getelementptr inbounds i8, ptr %p2, i64 %off';
		add: '  %c1_8 = load i8, ptr %bp1, align 1';
		add: '  %c2_8 = load i8, ptr %bp2, align 1';
		add: '  %same = icmp eq i8 %c1_8, %c2_8';
		add: '  br i1 %same, label %loop_next, label %diff_byte';
		add: 'loop_next:';
		add: '  %inext = add nuw nsw i64 %i, 1';
		add: '  %more = icmp ult i64 %inext, %minl';
		add: '  br i1 %more, label %loop, label %eq_prefix, !llvm.loop !2';
		add: 'diff_byte:';
		add: '  %c1 = zext i8 %c1_8 to i64';
		add: '  %c2 = zext i8 %c2_8 to i64';
		add: '  %cdiff = sub i64 %c1, %c2';
		add: '  br label %finish';
		add: 'eq_prefix:';
		add: '  %ldiff = sub i64 %len1, %len2';
		add: '  br label %finish';
		add: 'finish:';
		add: '  %diff = phi i64 [ %cdiff, %diff_byte ], [ %ldiff, %eq_prefix ]';
		add: '  %dsh = shl i64 %diff, 3';
		add: '  %res = or i64 %dsh, 1';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%res'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - string' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimStringHashCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_string_hash(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %ih_o = load i64, ptr %sp, align 8';
		add: '  %p_str = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %str_o = load i64, ptr %p_str, align 8';
		add: '  %iht = and i64 %ih_o, 1';
		add: '  %st = and i64 %str_o, 7';
		add: '  %ih_ok = icmp ne i64 %iht, 0';
		add: '  %s_ptr = icmp eq i64 %st, 0';
		add: '  %ok0 = and i1 %ih_ok, %s_ptr';
		add: '  br i1 %ok0, label %chk_fmt, label %slow, !prof !0';
		add: 'chk_fmt:';
		add: '  %sp_ = inttoptr i64 %str_o to ptr';
		add: '  %hdr = load i32, ptr %sp_, align 4';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %fhi = and i32 %fmt, -8';
		add: '  %is_b = icmp eq i32 %fhi, 16';
		add: '  br i1 %is_b, label %ld_ns, label %slow, !prof !0';
		add: 'ld_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %sp_, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %ovf_ns, label %sm_ns, !prof !1';
		add: 'ovf_ns:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %sp_, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %have_ns';
		add: 'sm_ns:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %have_ns';
		add: 'have_ns:';
		add: '  %ns = phi i64 [ %ns_big, %ovf_ns ], [ %ns_sm, %sm_ns ]';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %flo = and i32 %fmt, 7';
		add: '  %flo64 = zext i32 %flo to i64';
		add: '  %blen = sub i64 %ns8x, %flo64';
		add: '  %h0_64 = ashr i64 %ih_o, 3';
		add: '  %h0 = trunc i64 %h0_64 to i32';
		add: '  %has_b = icmp ne i64 %blen, 0';
		add: '  br i1 %has_b, label %loop, label %done';
		add: 'loop:';
		add: '  %i = phi i64 [ 0, %have_ns ], [ %inext, %loop ]';
		add: '  %h = phi i32 [ %h0, %have_ns ], [ %hnext, %loop ]';
		add: '  %boff = add i64 %i, 8';
		add: '  %bp = getelementptr inbounds i8, ptr %sp_, i64 %boff';
		add: '  %b8 = load i8, ptr %bp, align 1';
		add: '  %b32 = zext i8 %b8 to i32';
		add: '  %h1 = add i32 %h, %b32';
		add: '  %hnext = mul i32 %h1, 1664525';
		add: '  %inext = add nuw nsw i64 %i, 1';
		add: '  %more = icmp ult i64 %inext, %blen';
		add: '  br i1 %more, label %loop, label %done, !llvm.loop !2';
		add: 'done:';
		add: '  %hfin = phi i32 [ %h0, %have_ns ], [ %hnext, %loop ]';
		add: '  %h28 = and i32 %hfin, 268435455';
		add: '  %h64 = zext i32 %h28 to i64';
		add: '  %hsh = shl i64 %h64, 3';
		add: '  %res = or i64 %hsh, 1';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 3'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp'
		res: '%res'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 2
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - string' }
LLVMPass1JitRsbCollectionClosureStubs class >> emitPrimStringReplaceCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_string_replace(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %rs_o = load i64, ptr %sp, align 8';
		add: '  %p_repl = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %repl = load i64, ptr %p_repl, align 8';
		add: '  %p_stop = getelementptr inbounds i64, ptr %sp, i64 2';
		add: '  %stop_o = load i64, ptr %p_stop, align 8';
		add: '  %p_start = getelementptr inbounds i64, ptr %sp, i64 3';
		add: '  %start_o = load i64, ptr %p_start, align 8';
		add: '';
		add: '  %s1 = and i64 %start_o, %stop_o';
		add: '  %s2 = and i64 %s1, %rs_o';
		add: '  %smi_ok = and i64 %s2, 1';
		add: '  %ptrs = or i64 %rcvr, %repl';
		add: '  %pt = and i64 %ptrs, 7';
		add: '  %ok1 = icmp ne i64 %smi_ok, 0';
		add: '  %ok2 = icmp eq i64 %pt, 0';
		add: '  %diff_obj = icmp ne i64 %rcvr, %repl';
		add: '  %ok12 = and i1 %ok1, %ok2';
		add: '  %ok0 = and i1 %ok12, %diff_obj';
		add: '  br i1 %ok0, label %chk_hdrs, label %slow, !prof !0';
		add: 'chk_hdrs:';
		add: '  %dp = inttoptr i64 %rcvr to ptr';
		add: '  %dh = load i32, ptr %dp, align 4';
		add: '  %dimm = and i32 %dh, 8388608';
		add: '  %dmut = icmp eq i32 %dimm, 0';
		add: '  br i1 %dmut, label %chk_fmts, label %slow, !prof !0';
		add: 'chk_fmts:';
		add: '  %df0 = lshr i32 %dh, 24';
		add: '  %df = and i32 %df0, 31';
		add: '  %sp_ = inttoptr i64 %repl to ptr';
		add: '  %sh = load i32, ptr %sp_, align 4';
		add: '  %sf0 = lshr i32 %sh, 24';
		add: '  %sf = and i32 %sf0, 31';
		add: '  %dfhi = and i32 %df, -8';
		add: '  %dok = icmp eq i32 %dfhi, 16';
		add: '  %sfhi = and i32 %sf, -8';
		add: '  %sok = icmp eq i32 %sfhi, 16';
		add: '  %both_b = and i1 %dok, %sok';
		add: '  br i1 %both_b, label %ld_dlen, label %chk_arr';
		add: 'chk_arr:';
		add: '  %da_ok = icmp eq i32 %df, 2';
		add: '  %sa_ok = icmp eq i32 %sf, 2';
		add: '  %both_a = and i1 %da_ok, %sa_ok';
		add: '  br i1 %both_a, label %ld_dlen, label %slow, !prof !0';
		add: 'ld_dlen:';
		add: '  %is_arr_cp = phi i1 [ false, %chk_fmts ], [ true, %chk_arr ]';
		add: '  %p_dns = getelementptr inbounds i8, ptr %dp, i64 7';
		add: '  %dns8 = load i8, ptr %p_dns, align 1';
		add: '  %dov = icmp eq i8 %dns8, -1';
		add: '  br i1 %dov, label %dov_b, label %dsm_b, !prof !1';
		add: 'dov_b:';
		add: '  %pdo = getelementptr inbounds i8, ptr %dp, i64 -8';
		add: '  %rdo = load i64, ptr %pdo, align 8';
		add: '  %dns_big = and i64 %rdo, 72057594037927935';
		add: '  br label %ld_slen';
		add: 'dsm_b:';
		add: '  %dns_sm = zext i8 %dns8 to i64';
		add: '  br label %ld_slen';
		add: 'ld_slen:';
		add: '  %dns = phi i64 [ %dns_big, %dov_b ], [ %dns_sm, %dsm_b ]';
		add: '  %p_sns = getelementptr inbounds i8, ptr %sp_, i64 7';
		add: '  %sns8 = load i8, ptr %p_sns, align 1';
		add: '  %sov = icmp eq i8 %sns8, -1';
		add: '  br i1 %sov, label %sov_b, label %ssm_b, !prof !1';
		add: 'sov_b:';
		add: '  %pso = getelementptr inbounds i8, ptr %sp_, i64 -8';
		add: '  %rso = load i64, ptr %pso, align 8';
		add: '  %sns_big = and i64 %rso, 72057594037927935';
		add: '  br label %chk_bnds';
		add: 'ssm_b:';
		add: '  %sns_sm = zext i8 %sns8 to i64';
		add: '  br label %chk_bnds';
		add: 'chk_bnds:';
		add: '  %sns = phi i64 [ %sns_big, %sov_b ], [ %sns_sm, %ssm_b ]';
		add: '  %start = ashr i64 %start_o, 3';
		add: '  %stop = ashr i64 %stop_o, 3';
		add: '  %rstart = ashr i64 %rs_o, 3';
		add: '  %start_m1 = sub i64 %start, 1';
		add: '  %c_st = icmp sge i64 %start, 1';
		add: '  %c_le = icmp sge i64 %stop, %start_m1';
		add: '  %c_rs = icmp sge i64 %rstart, 1';
		add: '  %cnt0 = sub i64 %stop, %start';
		add: '  %cnt = add i64 %cnt0, 1';
		add: '  %rend0 = add i64 %rstart, %cnt0';
		add: '  %b_pre1 = and i1 %c_st, %c_le';
		add: '  %b_pre = and i1 %b_pre1, %c_rs';
		add: '  br i1 %b_pre, label %kind_bnds, label %slow, !prof !0';
		add: 'kind_bnds:';
		add: '  br i1 %is_arr_cp, label %arr_bnds, label %byte_bnds'.
	self
		appendPrimStringReplaceCopyPathsCallingConvention: cc
		retAsm: retAsm
		to: lines
]

"
Specialized Pass 2 Copy-and-Patch SmallInt-hot / SmallFloat64+megamorphic-cold
split stencils for `+`, `-`, `*`, `at:`, `at:put:`, fused `at:put:; pop`,
`size`, and fused FP-temp SmallFloat64 arithmetic/comparison cold companions
(`x86_64` and `aarch64`).
"
Class {
	#name : 'LLVMPass2ArithAndCollectionStencils',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitArithColdS1StencilNamed: stencilName callingConvention: ccStr target: target opKind: opKind [
	"Cold companion for send_{add,sub,mul}_fast_s1:
	 1. Handles SmallFloat64 x SmallFloat64 AND mixed SmallInt/SmallFloat64 inline.
	 2. Dispatches non-numeric pointer receivers via hardware-RSB @llvmir_jit_mega_send_1.
	 3. SmallInt overflow / BoxedFloat64 / immediate non-numeric -> @__vm_hole_thunk_arith_mixed_s1."

	| fop spIdx tg bLines cip rsb cipFb |
	opKind = 'add'
		ifTrue: [
			fop := 'fadd'.
			spIdx := 0 ]
		ifFalse: [
			opKind = 'sub'
				ifTrue: [
					fop := 'fsub'.
					spIdx := 1 ]
				ifFalse: [
					fop := 'fmul'.
					spIdx := 8 ] ].
	tg := LLVMTempNameGenerator prefix: 'ac_' , opKind , '_'.
	bLines := OrderedCollection new: 120.
	bLines
		add: 'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
		add: '  %r = load i64, ptr %sp, align 8';
		add: '  %rt = and i64 %r, 7';
		add: '  %at = and i64 %tos, 7';
		add: '  %r_smi = icmp eq i64 %rt, 1';
		add: '  %a_smi = icmp eq i64 %at, 1';
		add: '  %both_smi = and i1 %r_smi, %a_smi';
		add: '  br i1 %both_smi, label %fb, label %chk_fp, !prof !1';
		add: 'chk_fp:';
		add: '  %r_sf = icmp eq i64 %rt, 4';
		add: '  %a_sf = icmp eq i64 %at, 4';
		add: '  %r_num = or i1 %r_smi, %r_sf';
		add: '  %a_num = or i1 %a_smi, %a_sf';
		add: '  %both_num = and i1 %r_num, %a_num';
		add: '  br i1 %both_num, label %dec_r, label %chk_ptr, !prof !0';
		add: 'dec_r:';
		add: '  br i1 %r_sf, label %dec_r_sf, label %dec_r_smi, !prof !0';
		add: 'dec_r_sf:';
		add: '  %r_rot0 = lshr i64 %r, 3';
		add: '  %r_nz = icmp ugt i64 %r_rot0, 1';
		add: '  %r_adj = add i64 %r_rot0, 8070450532247928832';
		add: '  %r_rot1 = select i1 %r_nz, i64 %r_adj, i64 %r_rot0';
		add: '  %r_lo = lshr i64 %r_rot1, 1';
		add: '  %r_hi = shl i64 %r_rot1, 63';
		add: '  %r_bits = or i64 %r_lo, %r_hi';
		add: '  %xd_sf = bitcast i64 %r_bits to double';
		add: '  br label %dec_a';
		add: 'dec_r_smi:';
		add: '  %r_iv = ashr i64 %r, 3';
		add: '  %xd_smi = sitofp i64 %r_iv to double';
		add: '  br label %dec_a';
		add: 'dec_a:';
		add: '  %xd = phi double [ %xd_sf, %dec_r_sf ], [ %xd_smi, %dec_r_smi ]';
		add: '  br i1 %a_sf, label %dec_a_sf, label %dec_a_smi, !prof !0';
		add: 'dec_a_sf:';
		add: '  %a_rot0 = lshr i64 %tos, 3';
		add: '  %a_nz = icmp ugt i64 %a_rot0, 1';
		add: '  %a_adj = add i64 %a_rot0, 8070450532247928832';
		add: '  %a_rot1 = select i1 %a_nz, i64 %a_adj, i64 %a_rot0';
		add: '  %a_lo = lshr i64 %a_rot1, 1';
		add: '  %a_hi = shl i64 %a_rot1, 63';
		add: '  %a_bits = or i64 %a_lo, %a_hi';
		add: '  %yd_sf = bitcast i64 %a_bits to double';
		add: '  br label %do_fp';
		add: 'dec_a_smi:';
		add: '  %a_iv = ashr i64 %tos, 3';
		add: '  %yd_smi = sitofp i64 %a_iv to double';
		add: '  br label %do_fp';
		add: 'do_fp:';
		add: '  %yd = phi double [ %yd_sf, %dec_a_sf ], [ %yd_smi, %dec_a_smi ]';
		add: '  %res_d = ' , fop , ' double %xd, %yd';
		add: '  %dbits = bitcast double %res_d to i64';
		add: '  %dlo = shl i64 %dbits, 1';
		add: '  %dhi = lshr i64 %dbits, 63';
		add: '  %drot = or i64 %dlo, %dhi';
		add: '  %disz = icmp ule i64 %drot, 1';
		add: '  br i1 %disz, label %enc_z, label %enc_nz, !prof !1';
		add: 'enc_z:';
		add: '  %ez0 = shl i64 %drot, 3';
		add: '  %ez = or i64 %ez0, 4';
		add: '  br label %finish_sf';
		add: 'enc_nz:';
		add: '  %drot2 = sub i64 %drot, 8070450532247928832';
		add: '  %dchk = add i64 %drot2, -2';
		add: '  %dfits = icmp ult i64 %dchk, 2305843009213693950';
		add: '  br i1 %dfits, label %enc_f, label %fb, !prof !0';
		add: 'enc_f:';
		add: '  %ef0 = shl i64 %drot2, 3';
		add: '  %ef = or i64 %ef0, 4';
		add: '  br label %finish_sf';
		add: 'finish_sf:';
		add: '  %sf_oop = phi i64 [ %ez, %enc_z ], [ %ef, %enc_f ]';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %rft = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %sf_oop, i64 %method)';
		add: '  ret i64 %rft';
		add: 'chk_ptr:';
		add: '  %r_ptr = icmp eq i64 %rt, 0';
		add: '  br i1 %r_ptr, label %ld_hdr, label %fb, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %r to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %nf0 = icmp ne i32 %ci, 0';
		add: '  %nf8 = icmp ne i32 %ci, 8';
		add: '  %ok_m = and i1 %nf0, %nf8';
		add: '  br i1 %ok_m, label %do_mega, label %fb, !prof !0';
		add: 'do_mega:';
		add: '  %sp_c = getelementptr inbounds i64, ptr %sp, i64 -1';
		add: '  store i64 %tos, ptr %sp_c, align 8';
		add: '  %p_s0 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr0 printString;
		add: '  %ci64 = zext i32 %ci to i64';
		add: '  store i64 %ci64, ptr %p_s0, align 8';
		add: '  %p_s1 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr1 printString;
		add: '  store ptr null, ptr %p_s1, align 8';
		add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSplSels printString;
		add: '  %spls = load i64, ptr %p_spl, align 8';
		add: '  %splp = inttoptr i64 %spls to ptr';
		add: '  %p_sel = getelementptr inbounds i8, ptr %splp, i64 '
			, (8 + (spIdx * 16)) printString;
		add: '  %sel = load i64, ptr %p_sel, align 8'.
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: '@__vm_hole_thunk_mega_send_1'
		       cip: cip
		       curSp: '%sp_c'
		       rcvr: '%r'
		       cm: '%sel'
		       indirectReg: true.
	bLines add:
		'  %rmg = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 %rmg'.
	bLines add: 'fb:'.
	cipFb := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_arith_mixed_s1'
		ip: cipFb
		sp: '%sp'
		fp: '%fp'
		tos: '%tos'
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitAtColdS1StencilCallingConvention: ccStr target: target [
	"Cold companion for send_at_fast_s1:
	 1. ByteString & ByteArray inline (Reflectivity-safe ClassIndex, zero atCache misses).
	 2. The class whose #at: is primitiveIntegerAt on 32-bit elements (IntegerArray) inline:
	    one compare of format, classIndex and the learned hot state value.
	 3. All other non-forwarded classes: direct RSB call to @llvmir_jit_mega_send_1.
	 4. Array/ByteString/ByteArray misses: generic fallback."

	| tg bLines cip rsb cipFb |
	tg := LLVMTempNameGenerator prefix: 'atc_'.
	bLines := OrderedCollection new: 100.
	bLines
		add: 'define dso_local ' , ccStr
			, 'i64 @stencil_send_at_cold_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
		add: '  %r = load i64, ptr %sp, align 8';
		add: '  %rtag = and i64 %r, 7';
		add: '  %r_ptr = icmp eq i64 %rtag, 0';
		add: '  br i1 %r_ptr, label %ld_hdr, label %fb, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %r to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %ixtag = and i64 %tos, 1';
		add: '  %ix_smi = icmp ne i64 %ixtag, 0';
		add: '  %p_sci = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offBstrAtCi printString;
		add: '  %sci = load i32, ptr %p_sci, align 4';
		add: '  %is_str = icmp eq i32 %ci, %sci';
		add: '  %p_bci = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offBarrAtCi printString;
		add: '  %bci = load i32, ptr %p_bci, align 4';
		add: '  %is_ba = icmp eq i32 %ci, %bci';
		add: '  %is_any_b = or i1 %is_str, %is_ba';
		add: '  %do_b = and i1 %is_any_b, %ix_smi';
		add: '  br i1 %do_b, label %b_ns, label %chk_i32';
		add: 'b_ns:';
		add: '  %p_bns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %bns8 = load i8, ptr %p_bns, align 1';
		add: '  %b_ovf = icmp eq i8 %bns8, -1';
		add: '  br i1 %b_ovf, label %b_ovfb, label %b_smb, !prof !1';
		add: 'b_ovfb:';
		add: '  %p_bovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_bovf = load i64, ptr %p_bovf, align 8';
		add: '  %bns_big = and i64 %raw_bovf, 72057594037927935';
		add: '  br label %b_chk';
		add: 'b_smb:';
		add: '  %bns_sm = zext i8 %bns8 to i64';
		add: '  br label %b_chk';
		add: 'b_chk:';
		add: '  %bns = phi i64 [ %bns_big, %b_ovfb ], [ %bns_sm, %b_smb ]';
		add: '  %bns8x = shl i64 %bns, 3';
		add: '  %bfmt0 = lshr i32 %hdr, 24';
		add: '  %brem = and i32 %bfmt0, 7';
		add: '  %brem64 = zext i32 %brem to i64';
		add: '  %blen = sub i64 %bns8x, %brem64';
		add: '  %bi_raw = ashr i64 %tos, 3';
		add: '  %bi = add i64 %bi_raw, -1';
		add: '  %b_inb = icmp ult i64 %bi, %blen';
		add: '  br i1 %b_inb, label %b_ld, label %fb, !prof !0';
		add: 'b_ld:';
		add: '  %boff = add i64 %bi, 8';
		add: '  %bep = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %b8 = load i8, ptr %bep, align 1';
		add: '  %b64 = zext i8 %b8 to i64';
		add: '  %bsh = shl i64 %b64, 3';
		add: '  %btag = select i1 %is_str, i64 2, i64 1';
		add: '  %bval = or i64 %bsh, %btag';
		add: '  %nsp_b = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %rf_b = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp_b, ptr %fp, i64 %bval, i64 %method)';
		add: '  ret i64 %rf_b';
		add: 'chk_i32:';
		add: '  %hm = and i32 %hdr, 507510783';
		add: '  %p_i32 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offInt32AtMatch printString;
		add: '  %i32m = load i32, ptr %p_i32, align 4';
		add: '  %is_i32 = icmp eq i32 %hm, %i32m';
		add: '  %do_w = and i1 %is_i32, %ix_smi';
		add: '  br i1 %do_w, label %w_ns, label %chk_mega';
		add: 'w_ns:';
		add: '  %p_wns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %wns8 = load i8, ptr %p_wns, align 1';
		add: '  %w_ovf = icmp eq i8 %wns8, -1';
		add: '  br i1 %w_ovf, label %w_ovfb, label %w_smb, !prof !1';
		add: 'w_ovfb:';
		add: '  %p_wovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_wovf = load i64, ptr %p_wovf, align 8';
		add: '  %wns_big = and i64 %raw_wovf, 72057594037927935';
		add: '  br label %w_chk';
		add: 'w_smb:';
		add: '  %wns_sm = zext i8 %wns8 to i64';
		add: '  br label %w_chk';
		add: 'w_chk:';
		add: '  %wns = phi i64 [ %wns_big, %w_ovfb ], [ %wns_sm, %w_smb ]';
		add: '  %wns2x = shl i64 %wns, 1';
		add: '  %wfmt0 = lshr i32 %hdr, 24';
		add: '  %wrem = and i32 %wfmt0, 1';
		add: '  %wrem64 = zext i32 %wrem to i64';
		add: '  %wlen = sub i64 %wns2x, %wrem64';
		add: '  %wi_raw = ashr i64 %tos, 3';
		add: '  %wi = add i64 %wi_raw, -1';
		add: '  %w_inb = icmp ult i64 %wi, %wlen';
		add: '  br i1 %w_inb, label %w_ld, label %chk_mega, !prof !0';
		add: 'w_ld:';
		add: '  %wi4 = shl i64 %wi, 2';
		add: '  %woff = add i64 %wi4, 8';
		add: '  %wep = getelementptr inbounds i8, ptr %rp, i64 %woff';
		add: '  %w32 = load i32, ptr %wep, align 4';
		add: '  %w64 = sext i32 %w32 to i64';
		add: '  %wsh = shl i64 %w64, 3';
		add: '  %wval = or i64 %wsh, 1';
		add: '  %nsp_w = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %rf_w = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp_w, ptr %fp, i64 %wval, i64 %method)';
		add: '  ret i64 %rf_w';
		add: 'chk_mega:';
		add: '  %nf0 = icmp ne i32 %ci, 0';
		add: '  %nf8 = icmp ne i32 %ci, 8';
		add: '  %n50 = icmp ne i32 %ci, 50';
		add: '  %n51 = icmp ne i32 %ci, 51';
		add: '  %n52 = icmp ne i32 %ci, 52';
		add: '  %ok1 = and i1 %nf0, %nf8';
		add: '  %ok2 = and i1 %n50, %n51';
		add: '  %ok3 = and i1 %ok1, %ok2';
		add: '  %ok_m = and i1 %ok3, %n52';
		add: '  br i1 %ok_m, label %do_mega, label %fb, !prof !0';
		add: 'do_mega:';
		add: '  %sp_c = getelementptr inbounds i64, ptr %sp, i64 -1';
		add: '  store i64 %tos, ptr %sp_c, align 8';
		add: '  %p_s0 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr0 printString;
		add: '  %ci64 = zext i32 %ci to i64';
		add: '  store i64 %ci64, ptr %p_s0, align 8';
		add: '  %p_s1 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr1 printString;
		add: '  store ptr null, ptr %p_s1, align 8';
		add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSplSels printString;
		add: '  %spls = load i64, ptr %p_spl, align 8';
		add: '  %splp = inttoptr i64 %spls to ptr';
		add: '  %p_sel = getelementptr inbounds i8, ptr %splp, i64 '
			, (8 + (16 * 16)) printString;
		add: '  %sel = load i64, ptr %p_sel, align 8'.
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: '@__vm_hole_thunk_mega_send_1'
		       cip: cip
		       curSp: '%sp_c'
		       rcvr: '%r'
		       cm: '%sel'
		       indirectReg: true.
	bLines add:
		'  %rmg = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 %rmg'.
	bLines add: 'fb:'.
	cipFb := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_generic_s1'
		ip: cipFb
		sp: '%sp'
		fp: '%fp'
		tos: '%tos'
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitAtPutColdS1StencilNamed: stencilName callingConvention: ccStr target: target popResult: popResultBoolean [
	"Cold companion for send_at_put[_pop]_fast_s1:
	 1. ByteString & ByteArray inline (Reflectivity-safe ClassIndex + mutable bit).
	 2. The class whose #at:put: is primitiveIntegerAtPut on 32-bit elements (IntegerArray)
	    inline: one compare of format, immutable bit, classIndex and the learned hot state value.
	 3. All other non-forwarded classes: direct hardware-RSB call to @llvmir_jit_mega_send_2.
	 4. Array/ByteString/ByteArray misses: generic fallback."

	| tg retTos bLines cip rsb ftTos cipFb |
	tg := LLVMTempNameGenerator prefix: 'apc_' , stencilName , '_'.
	retTos := popResultBoolean
		          ifTrue: [ 'poison' ]
		          ifFalse: [ '%tos' ].
	bLines := OrderedCollection new: 115.
	bLines
		add: 'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
		add: '  %ix = load i64, ptr %sp, align 8';
		add: '  %p_r = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %r = load i64, ptr %p_r, align 8';
		add: '  %rtag = and i64 %r, 7';
		add: '  %r_ptr = icmp eq i64 %rtag, 0';
		add: '  br i1 %r_ptr, label %ld_hdr, label %fb, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %r to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %mci = and i32 %hdr, 12582911';
		add: '  %ixtag = and i64 %ix, 1';
		add: '  %ix_smi = icmp ne i64 %ixtag, 0';
		add: '  %p_sci = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offBstrApCi printString;
		add: '  %sci = load i32, ptr %p_sci, align 4';
		add: '  %is_str = icmp eq i32 %mci, %sci';
		add: '  %p_bci = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offBarrApCi printString;
		add: '  %bci = load i32, ptr %p_bci, align 4';
		add: '  %is_ba = icmp eq i32 %mci, %bci';
		add: '  %is_any_b = or i1 %is_str, %is_ba';
		add: '  %do_b = and i1 %is_any_b, %ix_smi';
		add: '  br i1 %do_b, label %b_chk_val, label %chk_i32';
		add: 'b_chk_val:';
		add: '  %want_t = select i1 %is_str, i64 2, i64 1';
		add: '  %vt_b = and i64 %tos, 7';
		add: '  %vt_ok = icmp eq i64 %vt_b, %want_t';
		add: '  %bval = lshr i64 %tos, 3';
		add: '  %bv_ok = icmp ult i64 %bval, 256';
		add: '  %v_ok = and i1 %vt_ok, %bv_ok';
		add: '  br i1 %v_ok, label %b_ns, label %fb, !prof !0';
		add: 'b_ns:';
		add: '  %p_bns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %bns8 = load i8, ptr %p_bns, align 1';
		add: '  %b_ovf = icmp eq i8 %bns8, -1';
		add: '  br i1 %b_ovf, label %b_ovfb, label %b_smb, !prof !1';
		add: 'b_ovfb:';
		add: '  %p_bovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_bovf = load i64, ptr %p_bovf, align 8';
		add: '  %bns_big = and i64 %raw_bovf, 72057594037927935';
		add: '  br label %b_chk';
		add: 'b_smb:';
		add: '  %bns_sm = zext i8 %bns8 to i64';
		add: '  br label %b_chk';
		add: 'b_chk:';
		add: '  %bns = phi i64 [ %bns_big, %b_ovfb ], [ %bns_sm, %b_smb ]';
		add: '  %bns8x = shl i64 %bns, 3';
		add: '  %bfmt0 = lshr i32 %hdr, 24';
		add: '  %brem = and i32 %bfmt0, 7';
		add: '  %brem64 = zext i32 %brem to i64';
		add: '  %blen = sub i64 %bns8x, %brem64';
		add: '  %bi_raw = ashr i64 %ix, 3';
		add: '  %bi = add i64 %bi_raw, -1';
		add: '  %b_inb = icmp ult i64 %bi, %blen';
		add: '  br i1 %b_inb, label %b_st, label %fb, !prof !0';
		add: 'b_st:';
		add: '  %boff = add i64 %bi, 8';
		add: '  %bep = getelementptr inbounds i8, ptr %rp, i64 %boff';
		add: '  %b8 = trunc i64 %bval to i8';
		add: '  store i8 %b8, ptr %bep, align 1';
		add: '  %nsp_b = getelementptr inbounds i64, ptr %sp, i64 2';
		add: '  %rf_b = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp_b, ptr %fp, i64 '
			, retTos , ', i64 %method)';
		add: '  ret i64 %rf_b';
		add: 'chk_i32:';
		add: '  %hm = and i32 %hdr, 515899391';
		add: '  %p_i32 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offInt32ApMatch printString;
		add: '  %i32m = load i32, ptr %p_i32, align 4';
		add: '  %is_i32 = icmp eq i32 %hm, %i32m';
		add: '  %do_w = and i1 %is_i32, %ix_smi';
		add: '  br i1 %do_w, label %w_chk_val, label %chk_mega';
		add: 'w_chk_val:';
		add: '  %wvt = and i64 %tos, 7';
		add: '  %wvt_ok = icmp eq i64 %wvt, 1';
		add: '  %wval = ashr i64 %tos, 3';
		add: '  %wval_b = add i64 %wval, 2147483648';
		add: '  %wv_rng = icmp ult i64 %wval_b, 4294967296';
		add: '  %wv_ok = and i1 %wvt_ok, %wv_rng';
		add: '  br i1 %wv_ok, label %w_ns, label %chk_mega, !prof !0';
		add: 'w_ns:';
		add: '  %p_wns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %wns8 = load i8, ptr %p_wns, align 1';
		add: '  %w_ovf = icmp eq i8 %wns8, -1';
		add: '  br i1 %w_ovf, label %w_ovfb, label %w_smb, !prof !1';
		add: 'w_ovfb:';
		add: '  %p_wovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_wovf = load i64, ptr %p_wovf, align 8';
		add: '  %wns_big = and i64 %raw_wovf, 72057594037927935';
		add: '  br label %w_chk';
		add: 'w_smb:';
		add: '  %wns_sm = zext i8 %wns8 to i64';
		add: '  br label %w_chk';
		add: 'w_chk:';
		add: '  %wns = phi i64 [ %wns_big, %w_ovfb ], [ %wns_sm, %w_smb ]';
		add: '  %wns2x = shl i64 %wns, 1';
		add: '  %wfmt0 = lshr i32 %hdr, 24';
		add: '  %wrem = and i32 %wfmt0, 1';
		add: '  %wrem64 = zext i32 %wrem to i64';
		add: '  %wlen = sub i64 %wns2x, %wrem64';
		add: '  %wi_raw = ashr i64 %ix, 3';
		add: '  %wi = add i64 %wi_raw, -1';
		add: '  %w_inb = icmp ult i64 %wi, %wlen';
		add: '  br i1 %w_inb, label %w_st, label %chk_mega, !prof !0';
		add: 'w_st:';
		add: '  %wi4 = shl i64 %wi, 2';
		add: '  %woff = add i64 %wi4, 8';
		add: '  %wep = getelementptr inbounds i8, ptr %rp, i64 %woff';
		add: '  %w32 = trunc i64 %wval to i32';
		add: '  store i32 %w32, ptr %wep, align 4';
		add: '  %nsp_w = getelementptr inbounds i64, ptr %sp, i64 2';
		add: '  %rf_w = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp_w, ptr %fp, i64 '
			, retTos , ', i64 %method)';
		add: '  ret i64 %rf_w';
		add: 'chk_mega:';
		add: '  %nf0 = icmp ne i32 %ci, 0';
		add: '  %nf8 = icmp ne i32 %ci, 8';
		add: '  %n50 = icmp ne i32 %ci, 50';
		add: '  %n51 = icmp ne i32 %ci, 51';
		add: '  %n52 = icmp ne i32 %ci, 52';
		add: '  %ok1 = and i1 %nf0, %nf8';
		add: '  %ok2 = and i1 %n50, %n51';
		add: '  %ok3 = and i1 %ok1, %ok2';
		add: '  %ok_m = and i1 %ok3, %n52';
		add: '  br i1 %ok_m, label %do_mega, label %fb, !prof !0';
		add: 'do_mega:';
		add: '  %sp_c = getelementptr inbounds i64, ptr %sp, i64 -1';
		add: '  store i64 %tos, ptr %sp_c, align 8';
		add: '  %p_s0 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr0 printString;
		add: '  %ci64 = zext i32 %ci to i64';
		add: '  store i64 %ci64, ptr %p_s0, align 8';
		add: '  %p_s1 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr1 printString;
		add: '  store ptr null, ptr %p_s1, align 8';
		add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSplSels printString;
		add: '  %spls = load i64, ptr %p_spl, align 8';
		add: '  %splp = inttoptr i64 %spls to ptr';
		add: '  %p_sel = getelementptr inbounds i8, ptr %splp, i64 '
			, (8 + (17 * 16)) printString;
		add: '  %sel = load i64, ptr %p_sel, align 8'.
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: '@__vm_hole_thunk_mega_send_2'
		       cip: cip
		       curSp: '%sp_c'
		       rcvr: '%r'
		       cm: '%sel'
		       indirectReg: true.
	ftTos := popResultBoolean
		         ifTrue: [ 'poison' ]
		         ifFalse: [ rsb at: 3 ].
	bLines add:
		'  %rmg = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , ftTos , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 %rmg'.
	bLines add: 'fb:'.
	cipFb := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: '@__vm_hole_thunk_generic_s1'
		ip: cipFb
		sp: '%sp'
		fp: '%fp'
		tos: '%tos'
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitFastAddsubS1StencilNamed: stencilName callingConvention: ccStr isSub: isSubBoolean [
	"34-byte SmallInt-only hot stencil for send_add_s1 / send_sub_s1.
	 Splits SmallFloat64 + overflow + mixed types to @__vm_hole_cold."

	| intrinsic bLines |
	intrinsic := isSubBoolean
		             ifTrue: [ '@llvm.ssub.with.overflow.i64' ]
		             ifFalse: [ '@llvm.sadd.with.overflow.i64' ].
	bLines := OrderedCollection new: 25.
	bLines
		add: 'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
		add: '  %r = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %r, %tos';
		add: '  %is_smi = and i64 %both, 1';
		add: '  %ok_smi = icmp ne i64 %is_smi, 0';
		add: '  br i1 %ok_smi, label %smi, label %cold1, !prof !0';
		add: 'smi:';
		add: '  %a0 = add i64 %tos, -1';
		add: '  %ov_res = call { i64, i1 } ' , intrinsic , '(i64 %r, i64 %a0)';
		add: '  %s = extractvalue { i64, i1 } %ov_res, 0';
		add: '  %ov = extractvalue { i64, i1 } %ov_res, 1';
		add: '  br i1 %ov, label %cold2, label %done, !prof !1';
		add: 'done:';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %rf = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %s, i64 %method)';
		add: '  ret i64 %rf';
		add: 'cold1:';
		add: '  %rc1 = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)';
		add: '  ret i64 %rc1';
		add: 'cold2:';
		add: '  %rc2 = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)';
		add: '  ret i64 %rc2';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitFastAtPutS1StencilNamed: stencilName callingConvention: ccStr popResult: popResultBoolean [
	"Ultra-lean Array-only hot stencil for send_at_put_s1 (and fused at:put:; pop)."

	| retTos bLines |
	retTos := popResultBoolean
		          ifTrue: [ 'poison' ]
		          ifFalse: [ '%tos' ].
	bLines := OrderedCollection new: 80.
	bLines
		add: 'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
		add: '  %ix = load i64, ptr %sp, align 8';
		add: '  %p_r = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %r = load i64, ptr %p_r, align 8';
		add: '  %rtag = and i64 %r, 7';
		add: '  %ixtag = and i64 %ix, 1';
		add: '  %ixbad = xor i64 %ixtag, 1';
		add: '  %tbad = or i64 %rtag, %ixbad';
		add: '  %tok = icmp eq i64 %tbad, 0';
		add: '  br i1 %tok, label %ld_hdr, label %cold, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %r to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %mci = and i32 %hdr, 12582911';
		add: '  %p_aci = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offArrApCi printString;
		add: '  %aci = load i32, ptr %p_aci, align 4';
		add: '  %is_arr = icmp eq i32 %mci, %aci';
		add: '  br i1 %is_arr, label %arr_ns, label %cold, !prof !0';
		add: 'arr_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %arr_ovf, label %arr_sm';
		add: 'arr_ovf:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %arr_b';
		add: 'arr_sm:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %arr_b';
		add: 'arr_b:';
		add: '  %ns = phi i64 [ %ns_big, %arr_ovf ], [ %ns_sm, %arr_sm ]';
		add: '  %i_raw = ashr i64 %ix, 3';
		add: '  %i = add i64 %i_raw, -1';
		add: '  %inb = icmp ult i64 %i, %ns';
		add: '  br i1 %inb, label %chk_wb, label %cold, !prof !0';
		add: 'chk_wb:';
		add: '  %vtag = and i64 %tos, 7';
		add: '  %vptr = icmp eq i64 %vtag, 0';
		add: '  br i1 %vptr, label %wb_ptr, label %do_st';
		add: 'wb_ptr:';
		add: '  %p_sm = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSpaceMask printString;
		add: '  %sm = load i64, ptr %p_sm, align 8';
		add: '  %p_nm = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offNewMask printString;
		add: '  %nm = load i64, ptr %p_nm, align 8';
		add: '  %p_ps = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offPermStart printString;
		add: '  %ps = load i64, ptr %p_ps, align 8';
		add: '  %rm_ = and i64 %r, %sm';
		add: '  %r_new = icmp eq i64 %rm_, %nm';
		add: '  %is_perm = icmp uge i64 %r, %ps';
		add: '  %not_perm = xor i1 %is_perm, true';
		add: '  %r_young = and i1 %r_new, %not_perm';
		add: '  br i1 %r_young, label %do_st, label %wb_old, !prof !0';
		add: 'wb_old:';
		add: '  %vm_ = and i64 %tos, %sm';
		add: '  %c_new = icmp eq i64 %vm_, %nm';
		add: '  %hrem = and i32 %hdr, 536870912';
		add: '  %c_unrem = icmp eq i32 %hrem, 0';
		add: '  %old_wb = and i1 %c_new, %c_unrem';
		add: '  %need_wb = or i1 %is_perm, %old_wb';
		add: '  br i1 %need_wb, label %cold, label %do_st, !prof !1';
		add: 'do_st:';
		add: '  %el_off = shl i64 %i, 3';
		add: '  %el_off8 = add i64 %el_off, 8';
		add: '  %ep = getelementptr inbounds i8, ptr %rp, i64 %el_off8';
		add: '  store i64 %tos, ptr %ep, align 8';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 2';
		add: '  %rf = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 '
			, retTos , ', i64 %method)';
		add: '  ret i64 %rf';
		add: 'cold:';
		add: '  %rc = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)';
		add: '  ret i64 %rc';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitFastAtS1StencilNamed: stencilName callingConvention: ccStr [
	"Ultra-lean Array-only hot stencil for send_at_s1."

	| bLines |
	bLines := OrderedCollection new: 55.
	bLines
		add: 'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
		add: '  %r = load i64, ptr %sp, align 8';
		add: '  %rtag = and i64 %r, 7';
		add: '  %ixtag = and i64 %tos, 1';
		add: '  %ixbad = xor i64 %ixtag, 1';
		add: '  %tbad = or i64 %rtag, %ixbad';
		add: '  %tok = icmp eq i64 %tbad, 0';
		add: '  br i1 %tok, label %ld_hdr, label %cold, !prof !0';
		add: 'ld_hdr:';
		add: '  %rp = inttoptr i64 %r to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %p_aci = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offArrAtCi printString;
		add: '  %aci = load i32, ptr %p_aci, align 4';
		add: '  %is_arr = icmp eq i32 %ci, %aci';
		add: '  br i1 %is_arr, label %arr_ns, label %cold, !prof !0';
		add: 'arr_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %arr_ovf, label %arr_sm';
		add: 'arr_ovf:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %arr_b';
		add: 'arr_sm:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %arr_b';
		add: 'arr_b:';
		add: '  %ns = phi i64 [ %ns_big, %arr_ovf ], [ %ns_sm, %arr_sm ]';
		add: '  %i_raw = ashr i64 %tos, 3';
		add: '  %i = add i64 %i_raw, -1';
		add: '  %inb = icmp ult i64 %i, %ns';
		add: '  br i1 %inb, label %arr_ld, label %cold, !prof !0';
		add: 'arr_ld:';
		add: '  %el_off = shl i64 %i, 3';
		add: '  %el_off8 = add i64 %el_off, 8';
		add: '  %ep = getelementptr inbounds i8, ptr %rp, i64 %el_off8';
		add: '  %val = load i64, ptr %ep, align 8';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %rf = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %val, i64 %method)';
		add: '  ret i64 %rf';
		add: 'cold:';
		add: '  %rc = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)';
		add: '  ret i64 %rc';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitFastMulS1StencilNamed: stencilName callingConvention: ccStr [
	"Ultra-lean SmallInt-only hot stencil for send_mul_s1."

	| bLines |
	bLines := OrderedCollection new: 32.
	bLines
		add: 'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
		add: '  %r = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %r, %tos';
		add: '  %is_smi = and i64 %both, 1';
		add: '  %ok_smi = icmp ne i64 %is_smi, 0';
		add: '  br i1 %ok_smi, label %smi, label %cold1, !prof !0';
		add: 'smi:';
		add: '  %rv = ashr i64 %r, 3';
		add: '  %av = ashr i64 %tos, 3';
		add: '  %ov_res = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %rv, i64 %av)';
		add: '  %p = extractvalue { i64, i1 } %ov_res, 0';
		add: '  %ov = extractvalue { i64, i1 } %ov_res, 1';
		add: '  %p_hi = ashr i64 %p, 60';
		add: '  %p_hi1 = add i64 %p_hi, 1';
		add: '  %out_smi = icmp ugt i64 %p_hi1, 1';
		add: '  %bad = or i1 %ov, %out_smi';
		add: '  br i1 %bad, label %cold2, label %done, !prof !1';
		add: 'done:';
		add: '  %psh = shl i64 %p, 3';
		add: '  %res = or i64 %psh, 1';
		add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 1';
		add: '  %rf = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %res, i64 %method)';
		add: '  ret i64 %rf';
		add: 'cold1:';
		add: '  %rc1 = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)';
		add: '  ret i64 %rc1';
		add: 'cold2:';
		add: '  %rc2 = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)';
		add: '  ret i64 %rc2';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitFastSizeStencilNamed: stencilName callingConvention: ccStr inTos: inTos [
	"Ultra-lean Array-only hot stencil for send_size (op 114)."

	| rV nspExpr coldTos bLines |
	inTos = 1
		ifTrue: [
			rV := '%tos'.
			nspExpr := '%sp'.
			coldTos := '%tos' ]
		ifFalse: [
			rV := '%r'.
			nspExpr := '%nsp'.
			coldTos := 'poison' ].
	bLines := OrderedCollection new: 40.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	inTos = 1 ifFalse: [ bLines add: '  %r = load i64, ptr %sp, align 8' ].
	bLines
		add: '  %rt = and i64 ' , rV , ', 7';
		add: '  %is_p = icmp eq i64 %rt, 0';
		add: '  br i1 %is_p, label %ld_h, label %cold, !prof !0';
		add: 'ld_h:';
		add: '  %rp = inttoptr i64 ' , rV , ' to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %is_arr = icmp eq i32 %ci, 51';
		add: '  br i1 %is_arr, label %arr_ns, label %cold, !prof !0';
		add: 'arr_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %arr_ovf, label %arr_sm';
		add: 'arr_ovf:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %done';
		add: 'arr_sm:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %done';
		add: 'done:';
		add: '  %ns = phi i64 [ %ns_big, %arr_ovf ], [ %ns_sm, %arr_sm ]';
		add: '  %sh = shl i64 %ns, 3';
		add: '  %res = or i64 %sh, 1'.
	inTos = 1 ifFalse: [
		bLines add: '  %nsp = getelementptr inbounds i64, ptr %sp, i64 1' ].
	bLines
		add: '  %rf = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr ' , nspExpr
			, ', ptr %fp, i64 %res, i64 %method)';
		add: '  ret i64 %rf';
		add: 'cold:';
		add: '  %rc = musttail call ' , ccStr
			, 'i64 @__vm_hole_cold(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 '
			, coldTos , ', i64 %method)';
		add: '  ret i64 %rc';
		add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitFusedTempFloatColdStencilNamed: stencilName callingConvention: ccStr target: target kind: kind [
	"Cold companion for fused_{add,sub}_temp_s1 and fused_add_temps_store_s0: handles SmallFloat64 inline before falling back to
	 @__vm_hole_thunk_generic_s{0,1}."

	| tg bLines o32 off0 o32b off1 pR rV pA aV fbTh fbTos notSfLbl fop spIdx cipM rsb cip |
	tg := LLVMTempNameGenerator prefix: 'ftf_' , stencilName , '_'.
	bLines := OrderedCollection new: 120.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	target = 'x86_64'
		ifTrue: [
			off0 := tg next: 'off0'.
			bLines add: '  ' , off0 , ' = ptrtoint ptr @__vm_imm_imm0 to i64' ]
		ifFalse: [
			o32 := tg next: 'o32'.
			off0 := tg next: 'off0'.
			bLines add: '  ' , o32 , ' = load i32, ptr @__vm_hole_imm0, align 4'.
			bLines add: '  ' , off0 , ' = sext i32 ' , o32 , ' to i64' ].

	kind = 'add_temps_store'
		ifTrue: [
			target = 'x86_64'
				ifTrue: [
					off1 := tg next: 'off1'.
					bLines add: '  ' , off1 , ' = ptrtoint ptr @__vm_imm_imm1 to i64' ]
				ifFalse: [
					o32b := tg next: 'o32b'.
					off1 := tg next: 'off1'.
					bLines add: '  ' , o32b , ' = load i32, ptr @__vm_hole_imm1, align 4'.
					bLines add: '  ' , off1 , ' = sext i32 ' , o32b , ' to i64' ].
			pR := tg next: 'pr'.
			rV := tg next: 'rv'.
			pA := tg next: 'pa'.
			aV := tg next: 'av'.
			bLines add: '  ' , pR , ' = getelementptr inbounds i8, ptr %fp, i64 ' , off0.
			bLines add: '  ' , rV , ' = load i64, ptr ' , pR , ', align 8'.
			bLines add: '  ' , pA , ' = getelementptr inbounds i8, ptr %fp, i64 ' , off1.
			bLines add: '  ' , aV , ' = load i64, ptr ' , pA , ', align 8'.
			fbTh := '@__vm_hole_thunk_generic_s0'.
			fbTos := '0' ]
		ifFalse: [
			rV := '%tos'.
			pA := tg next: 'pa'.
			aV := tg next: 'av'.
			bLines add: '  ' , pA , ' = getelementptr inbounds i8, ptr %fp, i64 ' , off0.
			bLines add: '  ' , aV , ' = load i64, ptr ' , pA , ', align 8'.
			fbTh := '@__vm_hole_thunk_generic_s1'.
			fbTos := '%tos' ].

	notSfLbl := (#( 'add' 'sub' ) includes: kind)
		            ifTrue: [ 'chk_ptr' ]
		            ifFalse: [ 'fb' ].
	bLines
		add: '  %rt = and i64 ' , rV , ', 7';
		add: '  %at = and i64 ' , aV , ', 7';
		add: '  %r_sf = icmp eq i64 %rt, 4';
		add: '  %a_sf = icmp eq i64 %at, 4';
		add: '  %both_sf = and i1 %r_sf, %a_sf';
		add: '  br i1 %both_sf, label %decode, label %' , notSfLbl , ', !prof !0';
		add: 'decode:';
		add: '  %r_rot0 = lshr i64 ' , rV , ', 3';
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
		add: '  %yd = bitcast i64 %a_bits to double'.

	fop := kind = 'sub'
		       ifTrue: [ 'fsub' ]
		       ifFalse: [ 'fadd' ].
	bLines
		add: '  %res_d = ' , fop , ' double %xd, %yd';
		add: '  %dbits = bitcast double %res_d to i64';
		add: '  %dlo = shl i64 %dbits, 1';
		add: '  %dhi = lshr i64 %dbits, 63';
		add: '  %drot = or i64 %dlo, %dhi';
		add: '  %disz = icmp ule i64 %drot, 1';
		add: '  br i1 %disz, label %enc_z, label %enc_nz, !prof !1';
		add: 'enc_z:';
		add: '  %ez0 = shl i64 %drot, 3';
		add: '  %ez = or i64 %ez0, 4';
		add: '  br label %finish_sf';
		add: 'enc_nz:';
		add: '  %drot2 = sub i64 %drot, 8070450532247928832';
		add: '  %dchk = add i64 %drot2, -2';
		add: '  %dfits = icmp ult i64 %dchk, 2305843009213693950';
		add: '  br i1 %dfits, label %enc_f, label %fb, !prof !0';
		add: 'enc_f:';
		add: '  %ef0 = shl i64 %drot2, 3';
		add: '  %ef = or i64 %ef0, 4';
		add: '  br label %finish_sf';
		add: 'finish_sf:';
		add: '  %sf_oop = phi i64 [ %ez, %enc_z ], [ %ef, %enc_f ]'.
	kind = 'add_temps_store'
		ifTrue: [
			bLines add: '  store i64 %sf_oop, ptr ' , pR , ', align 8'.
			bLines add:
				'  %rft = musttail call ' , ccStr
				, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 poison, i64 %method)' ]
		ifFalse: [
			bLines add:
				'  %rft = musttail call ' , ccStr
				, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sf_oop, i64 %method)' ].
	bLines add: '  ret i64 %rft'.
	(#( 'add' 'sub' ) includes: kind) ifTrue: [
		spIdx := kind = 'add'
			         ifTrue: [ 0 ]
			         ifFalse: [ 1 ].
		bLines
			add: 'chk_ptr:';
			add: '  %r_ptr = icmp eq i64 %rt, 0';
			add: '  br i1 %r_ptr, label %ld_hdr, label %fb, !prof !0';
			add: 'ld_hdr:';
			add: '  %rp = inttoptr i64 ' , rV , ' to ptr';
			add: '  %hdr = load i32, ptr %rp, align 4';
			add: '  %ci = and i32 %hdr, 4194303';
			add: '  %nf0 = icmp ne i32 %ci, 0';
			add: '  %nf8 = icmp ne i32 %ci, 8';
			add: '  %ok_m = and i1 %nf0, %nf8';
			add: '  br i1 %ok_m, label %do_mega, label %fb, !prof !0';
			add: 'do_mega:';
			add: '  %sp_r = getelementptr inbounds i64, ptr %sp, i64 -1';
			add: '  store i64 ' , rV , ', ptr %sp_r, align 8';
			add: '  %sp_c = getelementptr inbounds i64, ptr %sp, i64 -2';
			add: '  store i64 ' , aV , ', ptr %sp_c, align 8';
			add: '  %p_s0 = getelementptr inbounds i8, ptr %vm, i64 '
				, LLVMHotStateOffsets offJitScr0 printString;
			add: '  %ci64 = zext i32 %ci to i64';
			add: '  store i64 %ci64, ptr %p_s0, align 8';
			add: '  %p_s1 = getelementptr inbounds i8, ptr %vm, i64 '
				, LLVMHotStateOffsets offJitScr1 printString;
			add: '  store ptr null, ptr %p_s1, align 8';
			add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 '
				, LLVMHotStateOffsets offSplSels printString;
			add: '  %spls = load i64, ptr %p_spl, align 8';
			add: '  %splp = inttoptr i64 %spls to ptr';
			add: '  %p_sel = getelementptr inbounds i8, ptr %splp, i64 '
				, (8 + (spIdx * 16)) printString;
			add: '  %sel = load i64, ptr %p_sel, align 8'.
		cipM := LLVMPass2HoleHelpers
			        emitCurIpInto: bLines
			        tg: tg
			        target: target
			        holeName: 'caller_ip_off'.
		rsb := LLVMPass2HoleHelpers
			       emitRsbCallInto: bLines
			       tg: tg
			       target: target
			       entryPtr: '@__vm_hole_thunk_mega_send_1'
			       cip: cipM
			       curSp: '%sp_c'
			       rcvr: rV
			       cm: '%sel'
			       indirectReg: true.
		bLines add:
			'  %rmg = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
			, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 '
			, (rsb at: 4) , ')'.
		bLines add: '  ret i64 %rmg' ].

	bLines add: 'fb:'.
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: fbTh
		ip: cip
		sp: '%sp'
		fp: '%fp'
		tos: fbTos
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

{ #category : 'emitting' }
LLVMPass2ArithAndCollectionStencils class >> emitSizeColdStencilNamed: stencilName callingConvention: ccStr target: target inTos: inTos [
	"Cold companion for send_size_fast_s{0,1}:
	 1. ByteString (52) & verified ByteArray (vm->byteArraySizeClassIdx) inline byte length.
	 2. All other non-forwarded classes: direct hardware-RSB call to @llvmir_jit_mega_send_0.
	 3. Unpromoted ByteArray or forwarded/immediate: generic fallback."

	| tg bLines rV spPost fbTh fbTos cip rsb cipFb |
	tg := LLVMTempNameGenerator prefix: 'szc_' , stencilName , '_'.
	bLines := OrderedCollection new: 85.
	bLines add:
		'define dso_local ' , ccStr , 'i64 @stencil_' , stencilName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	inTos = 1
		ifTrue: [
			rV := '%tos'.
			spPost := '%sp'.
			fbTh := '@__vm_hole_thunk_generic_s1'.
			fbTos := '%tos' ]
		ifFalse: [
			bLines add: '  %r = load i64, ptr %sp, align 8'.
			bLines add: '  %sp_p = getelementptr inbounds i64, ptr %sp, i64 1'.
			rV := '%r'.
			spPost := '%sp_p'.
			fbTh := '@__vm_hole_thunk_generic_s0'.
			fbTos := '0' ].

	bLines
		add: '  %rt = and i64 ' , rV , ', 7';
		add: '  %is_p = icmp eq i64 %rt, 0';
		add: '  br i1 %is_p, label %ld_h, label %fb, !prof !0';
		add: 'ld_h:';
		add: '  %rp = inttoptr i64 ' , rV , ' to ptr';
		add: '  %hdr = load i32, ptr %rp, align 4';
		add: '  %ci = and i32 %hdr, 4194303';
		add: '  %fmt0 = lshr i32 %hdr, 24';
		add: '  %fmt = and i32 %fmt0, 31';
		add: '  %is_bs = icmp eq i32 %ci, 52';
		add: '  %p_bci = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offBarrSzCi printString;
		add: '  %bci = load i32, ptr %p_bci, align 4';
		add: '  %is_ba = icmp eq i32 %ci, %bci';
		add: '  %is_bcls = or i1 %is_bs, %is_ba';
		add: '  %is_bfmt = icmp uge i32 %fmt, 16';
		add: '  %do_b = and i1 %is_bcls, %is_bfmt';
		add: '  br i1 %do_b, label %b_ns, label %chk_mega, !prof !0';
		add: 'b_ns:';
		add: '  %p_ns = getelementptr inbounds i8, ptr %rp, i64 7';
		add: '  %ns8 = load i8, ptr %p_ns, align 1';
		add: '  %is_ovf = icmp eq i8 %ns8, -1';
		add: '  br i1 %is_ovf, label %b_ovf, label %b_sm, !prof !1';
		add: 'b_ovf:';
		add: '  %p_ovf = getelementptr inbounds i8, ptr %rp, i64 -8';
		add: '  %raw_ovf = load i64, ptr %p_ovf, align 8';
		add: '  %ns_big = and i64 %raw_ovf, 72057594037927935';
		add: '  br label %b_done';
		add: 'b_sm:';
		add: '  %ns_sm = zext i8 %ns8 to i64';
		add: '  br label %b_done';
		add: 'b_done:';
		add: '  %ns = phi i64 [ %ns_big, %b_ovf ], [ %ns_sm, %b_sm ]';
		add: '  %ns8x = shl i64 %ns, 3';
		add: '  %rem = and i32 %fmt, 7';
		add: '  %rem64 = zext i32 %rem to i64';
		add: '  %blen = sub i64 %ns8x, %rem64';
		add: '  %bsh = shl i64 %blen, 3';
		add: '  %bres = or i64 %bsh, 1';
		add: '  %rf_b = musttail call ' , ccStr
			, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr %ip, ptr ' , spPost
			, ', ptr %fp, i64 %bres, i64 %method)';
		add: '  ret i64 %rf_b';
		add: 'chk_mega:';
		add: '  %nf0 = icmp ne i32 %ci, 0';
		add: '  %nf8 = icmp ne i32 %ci, 8';
		add: '  %n50 = icmp ne i32 %ci, 50';
		add: '  %n52 = icmp ne i32 %ci, 52';
		add: '  %ok1 = and i1 %nf0, %nf8';
		add: '  %ok2 = and i1 %n50, %n52';
		add: '  %ok_m = and i1 %ok1, %ok2';
		add: '  br i1 %ok_m, label %do_mega, label %fb, !prof !0';
		add: 'do_mega:';
		add: '  %p_s0 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr0 printString;
		add: '  %ci64 = zext i32 %ci to i64';
		add: '  store i64 %ci64, ptr %p_s0, align 8';
		add: '  %p_s1 = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offJitScr1 printString;
		add: '  store ptr null, ptr %p_s1, align 8';
		add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offSplSels printString;
		add: '  %spls = load i64, ptr %p_spl, align 8';
		add: '  %splp = inttoptr i64 %spls to ptr';
		add: '  %p_sel = getelementptr inbounds i8, ptr %splp, i64 '
			, (8 + (18 * 16)) printString;
		add: '  %sel = load i64, ptr %p_sel, align 8'.
	cip := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	rsb := LLVMPass2HoleHelpers
		       emitRsbCallInto: bLines
		       tg: tg
		       target: target
		       entryPtr: '@__vm_hole_thunk_mega_send_0'
		       cip: cip
		       curSp: spPost
		       rcvr: rV
		       cm: '%sel'
		       indirectReg: true.
	bLines add:
		'  %rmg = musttail call ' , ccStr
		, 'i64 @__vm_hole_fallthrough(ptr %vm, ptr poison, ptr ' , (rsb at: 1)
		, ', ptr ' , (rsb at: 2) , ', i64 ' , (rsb at: 3) , ', i64 ' , (rsb at: 4) , ')'.
	bLines add: '  ret i64 %rmg'.
	bLines add: 'fb:'.
	cipFb := LLVMPass2HoleHelpers emitCurIpInto: bLines tg: tg target: target.
	LLVMPass2HoleHelpers
		emitIndirectTailThunkInto: bLines
		tg: tg
		cc: ccStr
		thunkHole: fbTh
		ip: cipFb
		sp: '%sp'
		fp: '%fp'
		tos: fbTos
		method: '%method'.
	bLines add: '}'.
	^ String lf join: bLines
]

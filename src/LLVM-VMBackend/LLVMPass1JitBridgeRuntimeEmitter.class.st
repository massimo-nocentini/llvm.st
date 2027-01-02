"
Emits `JIT_BRIDGE_IR` (Pass 2 Copy-and-Patch JIT runtime bridge thunks, x86-64
16-byte stack-realigning shims, RSB-preserving marry/context-ivar thunks,
ReturnMap State-1 resume helpers, compile thunks, PIC-miss / primitive-fallback
slow dispatchers, and `llvmir_jit_callee_tierup_stub`) and implements
`transformSharedRuntimeForJIT:` (`transform_shared_runtime_for_jit` from
the former Python tool `lower_pass1.py`).
"
Class {
	#name : 'LLVMPass1JitBridgeRuntimeEmitter',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private - constants' }
LLVMPass1JitBridgeRuntimeEmitter class >> closeBraceMarker [

	^ String lf , '}' , String lf
]

{ #category : 'private - jit bridge sections' }
LLVMPass1JitBridgeRuntimeEmitter class >> emitCalleeTierupStubInto: lines [

	lines addAll: #(
		''
		'; Installed in PIC slot target_entry while callee is not yet compiled.'
		'; Called from send_pic via hardware `call` BEFORE frame push (its asm wrapper'
		'; resets %rsp = vm->jitBaseRsp!). Pushes the real StackPage frame, checks'
		'; stackLimit, checks jitMethodTable (in case callee compiled via another site),'
		'; ticks tier-up counter, or dispatches Pass 1 at callee''s first bytecode.'
		'define dso_local ghccc i64 @llvmir_jit_callee_tierup_stub(ptr %vm, ptr %caller_ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %method) nounwind {'
		'  %mp = inttoptr i64 %method to ptr'
		'  %p_hd = getelementptr inbounds i8, ptr %mp, i64 8'
		'  %hd = load i64, ptr %p_hd, align 8'
		'  %lbytes = and i64 %hd, 262136'
		'  %ip_off = add i64 %lbytes, 16'
		'  %new_ip = getelementptr inbounds i8, ptr %mp, i64 %ip_off'
		'  %na_sh = lshr i64 %hd, 27'
		'  %na = and i64 %na_sh, 15'
		'  %nt_sh = lshr i64 %hd, 21'
		'  %nt = and i64 %nt_sh, 63'
		'  %has_ex = icmp ugt i64 %nt, %na'
		'  %diff = sub i64 %nt, %na'
		'  %nn64 = select i1 %has_ex, i64 %diff, i64 0'
		'  %nn = trunc i64 %nn64 to i32'
		'  %is_na0 = icmp eq i64 %na, 0'
		'  br i1 %is_na0, label %push_rcvr, label %frame_base'
		'push_rcvr:'
		'  %sp_r = getelementptr inbounds i64, ptr %sp, i64 -1'
		'  store i64 %rcvr, ptr %sp_r, align 8'
		'  br label %frame_base'
		'frame_base:'
		'  %sp0 = phi ptr [ %sp_r, %push_rcvr ], [ %sp, %0 ]'
	).
	lines add: '  %p_nil = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNil printString.
	lines addAll: #(
		'  %nil = load i64, ptr %p_nil, align 8'
		'  %sp1 = getelementptr inbounds i8, ptr %sp0, i64 -48'
		'  %f40 = getelementptr inbounds i8, ptr %sp1, i64 40'
		'  store ptr %caller_ip, ptr %f40, align 8'
		'  %f32 = getelementptr inbounds i8, ptr %sp1, i64 32'
		'  store ptr %fp, ptr %f32, align 8'
		'  %f24 = getelementptr inbounds i8, ptr %sp1, i64 24'
		'  store i64 %method, ptr %f24, align 8'
		'  %f16 = getelementptr inbounds i8, ptr %sp1, i64 16'
		'  store i64 %nil, ptr %f16, align 8'
		'  %na_fl = shl i64 %na, 8'
		'  %fl = or i64 %na_fl, 1'
		'  %f8 = getelementptr inbounds i8, ptr %sp1, i64 8'
		'  store i64 %fl, ptr %f8, align 8'
		'  store i64 %rcvr, ptr %sp1, align 8'
		'  %has_nils = icmp ne i32 %nn, 0'
		'  br i1 %has_nils, label %nil_loop, label %after_nils, !prof !1'
		'nil_loop:'
		'  %ni = phi i32 [ %nn, %frame_base ], [ %ni_dec, %nil_loop ]'
		'  %sp_l = phi ptr [ %sp1, %frame_base ], [ %sp_l1, %nil_loop ]'
		'  %sp_l1 = getelementptr inbounds i64, ptr %sp_l, i64 -1'
		'  store i64 %nil, ptr %sp_l1, align 8'
		'  %ni_dec = add i32 %ni, -1'
		'  %n_more = icmp ne i32 %ni_dec, 0'
		'  br i1 %n_more, label %nil_loop, label %after_nils, !llvm.loop !2'
		'after_nils:'
		'  %sp2 = phi ptr [ %sp1, %frame_base ], [ %sp_l1, %nil_loop ]'
	).
	lines add: '  %p_limp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offStackLimP printString.
	lines addAll: #(
		'  %limp = load ptr, ptr %p_limp, align 8'
		'  %lim = load volatile ptr, ptr %limp, align 8'
		'  %ovf = icmp ult ptr %sp2, %lim'
		'  br i1 %ovf, label %do_ovf, label %chk_mtbl, !prof !1'
		'do_ovf:'
		'  %ro = musttail call ghccc i64 @llvmir_thunk_overflow(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %method)'
		'  ret i64 %ro'
		'chk_mtbl:'
	).
	lines add: '  %p_mt = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitMtbl printString.
	lines addAll: #(
		'  %mt = load ptr, ptr %p_mt, align 8'
		'  %sh = lshr i64 %method, 4'
		'  %ix = and i64 %sh, 16383'
		'  %bo = shl i64 %ix, 4'
		'  %me = getelementptr inbounds i8, ptr %mt, i64 %bo'
		'  %mm = load i64, ptr %me, align 8'
		'  %hit = icmp eq i64 %mm, %method'
		'  br i1 %hit, label %go_jit, label %chk_cnt, !prof !0'
		'go_jit:'
		'  %p_mc = getelementptr inbounds i8, ptr %me, i64 8'
		'  %mc_raw = load i64, ptr %p_mc, align 8'
		'  %mc_clr = and i64 %mc_raw, -4'
		'  %mc = inttoptr i64 %mc_clr to ptr'
		'  %rj = musttail call ghccc i64 %mc(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %method)'
		'  ret i64 %rj'
		'chk_cnt:'
	).
	lines add: '  %p_bc = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offBlkCnts printString.
	lines addAll: #(
		'  %bcnt = load ptr, ptr %p_bc, align 8'
		'  %cix = and i64 %sh, 4095'
		'  %cp = getelementptr inbounds i32, ptr %bcnt, i64 %cix'
		'  %cv = load i32, ptr %cp, align 4'
		'  %cv1 = add i32 %cv, 1'
		'  store i32 %cv1, ptr %cp, align 4'
		'  %hot = icmp eq i32 %cv1, 16'
		'  br i1 %hot, label %do_comp, label %go_p1, !prof !1'
		'do_comp:'
		'  %rc = musttail call ghccc i64 @llvmir_jit_thunk_compile_block(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %method)'
		'  ret i64 %rc'
		'go_p1:'
		'  %b = load i8, ptr %new_ip, align 1'
		'  %bi = zext i8 %b to i64'
		'  %sl = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %bi'
		'  %fn = load ptr, ptr %sl, align 8'
		'  %r1 = musttail call ghccc i64 %fn(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %method)'
		'  ret i64 %r1'
		'}'
	)
]

{ #category : 'private - jit bridge sections' }
LLVMPass1JitBridgeRuntimeEmitter class >> emitCompileAndFallbackDispatchThunksInto: lines [

	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_jit_thunk_compile(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method) cold noinline nounwind {'
		'  %mc = inttoptr i64 %mc_int to ptr'
		'  %ok = call i32 @llvmir_rt_jit_compile(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, ptr %mc)'
		'  %is_ok = icmp ne i32 %ok, 0'
		'  br i1 %is_ok, label %go_jit, label %go_p1'
		'go_jit:'
	).
	lines add: '  %p_je = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString.
	lines addAll: #(
		'  %je = load ptr, ptr %p_je, align 8'
		'  store ptr null, ptr %p_je, align 8'
		'  %rj = musttail call ghccc i64 %je(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %rj'
		'go_p1:'
		'  %bc = load i8, ptr %ip, align 1'
		'  %bi = zext i8 %bc to i64'
		'  %sl = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %bi'
		'  %fn = load ptr, ptr %sl, align 8'
		'  %r1 = musttail call ghccc i64 %fn(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r1'
		'}'
		''
		'define internal ghccc i64 @llvmir_jit_thunk_compile_block(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  %ok = call i32 @llvmir_rt_jit_compile_block(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'
		'  %is_ok = icmp ne i32 %ok, 0'
		'  br i1 %is_ok, label %go_jit, label %go_p1'
		'go_jit:'
	).
	lines add: '  %p_je = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString.
	lines addAll: #(
		'  %je = load ptr, ptr %p_je, align 8'
		'  store ptr null, ptr %p_je, align 8'
		'  %rj = musttail call ghccc i64 %je(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %rj'
		'go_p1:'
		'  %bc = load i8, ptr %ip, align 1'
		'  %bi = zext i8 %bc to i64'
		'  %sl = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %bi'
		'  %fn = load ptr, ptr %sl, align 8'
		'  %r1 = musttail call ghccc i64 %fn(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r1'
		'}'
		''
		'define dso_local ghccc i64 @llvmir_jit_thunk_pic_miss_impl(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method) cold noinline nounwind {'
		'  %mode = call i32 @llvmir_rt_jit_pic_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, i64 %sel)'
		'  %m64 = zext i32 %mode to i64'
		'  %r = musttail call ghccc i64 @llvmir_jit_prim_fallback_slow_dispatch(ptr %vm, ptr poison, ptr poison, ptr poison, i64 %m64, i64 poison)'
		'  ret i64 %r'
		'}'
		''
		'define dso_local ghccc i64 @llvmir_jit_prim_fallback_slow_dispatch(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mode64, i64 %method) cold noinline nounwind {'
		'  %mode = trunc i64 %mode64 to i32'
	).
	lines
		add: '  %p_ip = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutIp printString;
		add: '  %nip = load ptr, ptr %p_ip, align 8';
		add: '  %p_sp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutSp printString;
		add: '  %nsp = load ptr, ptr %p_sp, align 8';
		add: '  %p_fp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutFp printString;
		add: '  %nfp = load ptr, ptr %p_fp, align 8';
		add: '  %p_m = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutMethod printString;
		add: '  %nm = load i64, ptr %p_m, align 8'.
	lines addAll: #(
		'  switch i32 %mode, label %m_p1_s0 ['
		'    i32 1, label %m_p1_s1'
		'    i32 2, label %m_jit_s0'
		'    i32 3, label %m_jit_s1'
		'    i32 5, label %m_jit_s1'
		'  ]'
		'm_jit_s0:'
	).
	lines add: '  %p_je0 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString.
	lines addAll: #(
		'  %je0 = load ptr, ptr %p_je0, align 8'
		'  store ptr null, ptr %p_je0, align 8'
		'  %rj0 = musttail call ghccc i64 %je0(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)'
		'  ret i64 %rj0'
		'm_jit_s1:'
	).
	lines
		add: '  %p_je1 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString;
		add: '  %je1 = load ptr, ptr %p_je1, align 8';
		add: '  store ptr null, ptr %p_je1, align 8';
		add: '  %p_t1 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString.
	lines addAll: #(
		'  %nt1 = load i64, ptr %p_t1, align 8'
		'  %rj1 = musttail call ghccc i64 %je1(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %nt1, i64 %nm)'
		'  ret i64 %rj1'
		'm_p1_s1:'
	).
	lines add: '  %p_t2 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString.
	lines addAll: #(
		'  %nt2 = load i64, ptr %p_t2, align 8'
		'  %bc1 = load i8, ptr %nip, align 1'
		'  %bi1 = zext i8 %bc1 to i64'
		'  %sl1 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi1'
		'  %fn1 = load ptr, ptr %sl1, align 8'
		'  %r1 = musttail call ghccc i64 %fn1(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %nt2, i64 %nm)'
		'  ret i64 %r1'
		'm_p1_s0:'
		'  %bc0 = load i8, ptr %nip, align 1'
		'  %bi0 = zext i8 %bc0 to i64'
		'  %sl0 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %bi0'
		'  %fn0 = load ptr, ptr %sl0, align 8'
		'  %r0 = musttail call ghccc i64 %fn0(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)'
		'  ret i64 %r0'
		'}'
	)
]

{ #category : 'private - jit bridge sections' }
LLVMPass1JitBridgeRuntimeEmitter class >> emitDeclarationsAndAlignedShimsInto: lines [

	lines addAll: #(
		'; ========================================================================='
		'; Pass 2 Copy-and-Patch JIT Runtime Bridge Thunks (permanent in interp_pass1.o)'
		'; ========================================================================='
		'declare i32 @llvmir_rt_jit_compile(ptr, ptr, ptr, ptr, i64, ptr) cold noinline nounwind'
		'declare i32 @llvmir_rt_jit_compile_block(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
		'declare i32 @llvmir_rt_jit_pic_miss(ptr, ptr, ptr, ptr, i64, i64) cold noinline nounwind'
		'declare i32 @llvmir_rt_jit_prim_fallback(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
		'declare ptr @llvmir_rt_jit_return_miss(ptr, ptr, i64) cold noinline nounwind'
		'declare ptr @llvmir_rt_jit_mega_fill(ptr, i64, i64, i32) cold noinline nounwind'
		'declare void @llvmir_rt_marry_for_closure_leaf(ptr, ptr, ptr, i64, i32) cold noinline nounwind'
		'declare i64 @llvmir_rt_marry_this_context_leaf(ptr, ptr, ptr, i64) cold noinline nounwind'
		'declare i64 @llvmir_rt_context_ivar_leaf(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
		''
		'; x86-64 stack-realigning ccc shims: JIT hardware RSB calls run at rsp = baseRsp - 8*depth,'
		'; so odd call depths enter with rsp == 8 (mod 16). Calling C through a cold ccc "stackrealign"'
		'; shim guarantees 16-byte SysV alignment on x86-64 (zero cost on hot paths; no-op on AArch64).'
		'define internal ptr @llvmir_jit_mega_fill_aligned(ptr %vm, i64 %sel, i64 %ctag, i32 %na) cold noinline nounwind "stackrealign" {'
		'  %r = call ptr @llvmir_rt_jit_mega_fill(ptr %vm, i64 %sel, i64 %ctag, i32 %na)'
		'  ret ptr %r'
		'}'
		''
		'define internal void @llvmir_jit_marry_fcl_aligned(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %nc) cold noinline nounwind "stackrealign" {'
		'  call void @llvmir_rt_marry_for_closure_leaf(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %nc)'
		'  ret void'
		'}'
		''
		'define internal i64 @llvmir_jit_marry_ctx_aligned(ptr %vm, ptr %sp, ptr %fp, i64 %method) cold noinline nounwind "stackrealign" {'
		'  %r = call i64 @llvmir_rt_marry_this_context_leaf(ptr %vm, ptr %sp, ptr %fp, i64 %method)'
		'  ret i64 %r'
		'}'
		''
		'define internal i64 @llvmir_jit_ctx_ivar_aligned(ptr %vm, ptr %cip, ptr %sp, ptr %fp, i64 %method, i32 %iv) cold noinline nounwind "stackrealign" {'
		'  %r = call i64 @llvmir_rt_context_ivar_leaf(ptr %vm, ptr %cip, ptr %sp, ptr %fp, i64 %method, i32 %iv)'
		'  ret i64 %r'
		'}'
	)
]

{ #category : 'private - jit bridge sections' }
LLVMPass1JitBridgeRuntimeEmitter class >> emitMarryAndContextIvarThunksInto: lines [

	lines addAll: #(
		''
		'; RSB-preserving Pass 2 JIT marry/context-ivar thunks (never drop to Pass 1 or wipe RSB!):'
		'; marryFrameSP / instVarofContext use Spur''s ee allocation reserve and never run GC synchronously.'
		'define dso_local ghccc i64 @llvmir_jit_thunk_marry_fcl_s0(ptr %vm, ptr %restart_pc, ptr %sp, ptr %fp, i64 %nc64, i64 %method) cold noinline nounwind {'
		'  %nc = trunc i64 %nc64 to i32'
		'  call void @llvmir_jit_marry_fcl_aligned(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %nc)'
		'  %r = musttail call ghccc i64 %restart_pc(ptr %vm, ptr poison, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r'
		'}'
		''
		'define dso_local ghccc i64 @llvmir_jit_thunk_marry_fcl_s1(ptr %vm, ptr %restart_pc, ptr %sp, ptr %fp, i64 %nc64, i64 %method) cold noinline nounwind {'
		'  %nc = trunc i64 %nc64 to i32'
		'  call void @llvmir_jit_marry_fcl_aligned(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %nc)'
		'  %tos = load i64, ptr %sp, align 8'
		'  %sp1 = getelementptr inbounds i64, ptr %sp, i64 1'
		'  %r = musttail call ghccc i64 %restart_pc(ptr %vm, ptr poison, ptr %sp1, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %r'
		'}'
		''
		'define dso_local ghccc i64 @llvmir_jit_thunk_marry_ctx(ptr %vm, ptr %next_pc, ptr %sp, ptr %fp, i64 %unused, i64 %method) cold noinline nounwind {'
		'  %ctx = call i64 @llvmir_jit_marry_ctx_aligned(ptr %vm, ptr %sp, ptr %fp, i64 %method)'
		'  %r = musttail call ghccc i64 %next_pc(ptr %vm, ptr poison, ptr %sp, ptr %fp, i64 %ctx, i64 %method)'
		'  ret i64 %r'
		'}'
		''
		'define dso_local ghccc i64 @llvmir_jit_thunk_ctx_ivar(ptr %vm, ptr %cip, ptr %sp, ptr %fp, i64 %idx64, i64 %method) cold noinline nounwind {'
		'  %iv = trunc i64 %idx64 to i32'
		'  %val = call i64 @llvmir_jit_ctx_ivar_aligned(ptr %vm, ptr %cip, ptr %sp, ptr %fp, i64 %method, i32 %iv)'
	).
	lines add: '  %p_npc = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitScr0 printString.
	lines addAll: #(
		'  %npc = load ptr, ptr %p_npc, align 8'
		'  %r = musttail call ghccc i64 %npc(ptr %vm, ptr poison, ptr %sp, ptr %fp, i64 %val, i64 %method)'
		'  ret i64 %r'
		'}'
	)
]

{ #category : 'private - jit bridge sections' }
LLVMPass1JitBridgeRuntimeEmitter class >> emitResumeAndReturnMissThunksInto: lines [

	lines addAll: #(
		''
		'; Fast State-1 resume helper: if caller_ip (= ip - 1) is in ReturnMap, jump straight'
		'; back into the JITted caller; otherwise dispatch Pass 1 vm_dispatch_s1.'
		'define internal ghccc i64 @llvmir_jit_resume_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		'  %cip = getelementptr inbounds i8, ptr %ip, i64 -1'
	).
	lines add: '  %p_rm = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offRetmap printString.
	lines addAll: #(
		'  %rm = load ptr, ptr %p_rm, align 8'
		'  %cip_i = ptrtoint ptr %cip to i64'
		'  %cip_hi = lshr i64 %cip_i, 17'
		'  %rh = xor i64 %cip_i, %cip_hi'
		'  %ix = and i64 %rh, 131071'
		'  %bo = shl i64 %ix, 4'
		'  %re = getelementptr inbounds i8, ptr %rm, i64 %bo'
		'  %re_ip = load ptr, ptr %re, align 8'
		'  %hit = icmp eq ptr %re_ip, %cip'
		'  br i1 %hit, label %go_jit, label %go_p1, !prof !0'
		'go_jit:'
		'  %p_rpc = getelementptr inbounds i8, ptr %re, i64 8'
		'  %rpc = load ptr, ptr %p_rpc, align 8'
		'  %rj = musttail call ghccc i64 %rpc(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %rj'
		'go_p1:'
		'  %bc = load i8, ptr %ip, align 1'
		'  %bi = zext i8 %bc to i64'
		'  %sl = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi'
		'  %fn = load ptr, ptr %sl, align 8'
		'  %r1 = musttail call ghccc i64 %fn(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %r1'
		'}'
		''
		'; Same, but a miss looks the resume address up in the PC table of the method and puts it'
		'; (or a negative entry) back in the ReturnMap.'
		'define internal ghccc i64 @llvmir_jit_resume_or_heal_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		'  %cip = getelementptr inbounds i8, ptr %ip, i64 -1'
	).
	lines add: '  %p_rm = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offRetmap printString.
	lines addAll: #(
		'  %rm = load ptr, ptr %p_rm, align 8'
		'  %cip_i = ptrtoint ptr %cip to i64'
		'  %cip_hi = lshr i64 %cip_i, 17'
		'  %rh = xor i64 %cip_i, %cip_hi'
		'  %ix = and i64 %rh, 131071'
		'  %bo = shl i64 %ix, 4'
		'  %re = getelementptr inbounds i8, ptr %rm, i64 %bo'
		'  %re_ip = load ptr, ptr %re, align 8'
		'  %hit = icmp eq ptr %re_ip, %cip'
		'  br i1 %hit, label %go_jit, label %miss, !prof !0'
		'go_jit:'
		'  %p_rpc = getelementptr inbounds i8, ptr %re, i64 8'
		'  %rpc = load ptr, ptr %p_rpc, align 8'
		'  %rj = musttail call ghccc i64 %rpc(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %rj'
		'miss:'
		'  %r1 = musttail call ghccc i64 @llvmir_jit_thunk_return_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %r1'
		'}'
		''
		'define dso_local ghccc i64 @llvmir_jit_resume_p1_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		'  %bc = load i8, ptr %ip, align 1'
		'  %bi = zext i8 %bc to i64'
		'  %sl = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi'
		'  %fn = load ptr, ptr %sl, align 8'
		'  %r1 = musttail call ghccc i64 %fn(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %r1'
		'}'
		''
		'define dso_local ghccc i64 @llvmir_jit_thunk_return_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  %res = call ptr @llvmir_rt_jit_return_miss(ptr %vm, ptr %ip, i64 %method)'
		'  %ok = icmp ne ptr %res, null'
		'  br i1 %ok, label %go_jit, label %go_p1'
		'go_jit:'
		'  %rj = musttail call ghccc i64 %res(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %rj'
		'go_p1:'
		'  %bc = load i8, ptr %ip, align 1'
		'  %bi = zext i8 %bc to i64'
		'  %sl = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi'
		'  %fn = load ptr, ptr %sl, align 8'
		'  %r1 = musttail call ghccc i64 %fn(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'
		'  ret i64 %r1'
		'}'
	)
]

{ #category : 'emitting' }
LLVMPass1JitBridgeRuntimeEmitter class >> jitBridgeIr [
	"Answer the exact `JIT_BRIDGE_IR` string from the former Python tool `lower_pass1.py`."

	| lines |
	lines := OrderedCollection new: 340.
	lines add: ''.
	self
		emitDeclarationsAndAlignedShimsInto: lines;
		emitMarryAndContextIvarThunksInto: lines;
		emitResumeAndReturnMissThunksInto: lines;
		emitCompileAndFallbackDispatchThunksInto: lines;
		emitCalleeTierupStubInto: lines.
	lines add: ''.
	^ String lf join: lines
]

{ #category : 'accessing' }
LLVMPass1JitBridgeRuntimeEmitter class >> jitExportedSharedFunctionNames [
	"Answer `JIT_EXPORTED_SHARED_FNS` in the exact tuple order of the former lower_pass1.py."

	^ #(
		  'llvmir_thunk_generic_s0'
		  'llvmir_thunk_generic_s1'
		  'llvmir_thunk_arith_mixed_s0'
		  'llvmir_thunk_arith_mixed_s1'
		  'llvmir_thunk_float_box'
		  'llvmir_thunk_marry_this_context'
		  'llvmir_thunk_marry_for_closure'
		  'llvmir_thunk_context_ivar'
		  'llvmir_thunk_overflow'
		  'llvmir_thunk_events'
		  'llvmir_thunk_return'
		  'llvmir_thunk_caller_return'
		  'llvmir_closure_0'
		  'llvmir_closure_1'
	  )
]

{ #category : 'private - rewriting' }
LLVMPass1JitBridgeRuntimeEmitter class >> replaceFirstOccurrenceOf: oldString with: newString in: textString missingMessage: errMsg [

	| idx |
	idx := textString findString: oldString startingAt: 1.
	idx = 0 ifTrue: [ Error signal: errMsg ].
	^ (textString copyFrom: 1 to: idx - 1) , newString
	  , (textString copyFrom: idx + oldString size to: textString size)
]

{ #category : 'private - transforms' }
LLVMPass1JitBridgeRuntimeEmitter class >> rewriteActivateClosureForJIT: irString [
	"Step 4: Enter JIT for CompiledBlocks inside llvmir_activate_closure."

	| oldDisp newDispLines newDisp |
	oldDisp := String lf join: #(
		'do_disp:'
		'  %bc = load i8, ptr %new_ip, align 1'
		'  %idx = zext i8 %bc to i64'
		'  %slot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %idx'
		'  %fn = load ptr, ptr %slot, align 8'
		'  %rd = musttail call ghccc i64 %fn(ptr %vm, ptr %new_ip, ptr %sp3, ptr %f32, i64 0, i64 %cb)'
		'  ret i64 %rd'
	).
	newDispLines := OrderedCollection new: 40.
	newDispLines
		add: 'do_disp:';
		add: '  %p_mt = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitMtbl printString.
	newDispLines addAll: #(
		'  %mt = load ptr, ptr %p_mt, align 8'
		'  %cb_sh = lshr i64 %cb, 4'
		'  %cb_ix = and i64 %cb_sh, 16383'
		'  %cb_bo = shl i64 %cb_ix, 4'
		'  %cb_me = getelementptr inbounds i8, ptr %mt, i64 %cb_bo'
		'  %cb_mm = load i64, ptr %cb_me, align 8'
		'  %cb_hit = icmp eq i64 %cb_mm, %cb'
		'  br i1 %cb_hit, label %cb_jit, label %cb_cnt, !prof !0'
		'cb_jit:'
		'  %p_cbj = getelementptr inbounds i8, ptr %cb_me, i64 8'
		'  %cbj_raw = load i64, ptr %p_cbj, align 8'
		'  %cbj_clr = and i64 %cbj_raw, -4'
		'  %cbj = inttoptr i64 %cbj_clr to ptr'
		'  %rcbj = musttail call ghccc i64 %cbj(ptr %vm, ptr %new_ip, ptr %sp3, ptr %f32, i64 0, i64 %cb)'
		'  ret i64 %rcbj'
		'cb_cnt:'
	).
	newDispLines add: '  %p_bcnt = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offBlkCnts printString.
	newDispLines addAll: #(
		'  %bcnt = load ptr, ptr %p_bcnt, align 8'
		'  %bc_ix = and i64 %cb_sh, 4095'
		'  %bc_p = getelementptr inbounds i32, ptr %bcnt, i64 %bc_ix'
		'  %bc_v = load i32, ptr %bc_p, align 4'
		'  %bc_v1 = add i32 %bc_v, 1'
		'  store i32 %bc_v1, ptr %bc_p, align 4'
		'  %bc_hot = icmp eq i32 %bc_v1, 16'
		'  br i1 %bc_hot, label %cb_comp, label %cb_p1, !prof !1'
		'cb_comp:'
		'  %rcbc = musttail call ghccc i64 @llvmir_jit_thunk_compile_block(ptr %vm, ptr %new_ip, ptr %sp3, ptr %f32, i64 0, i64 %cb)'
		'  ret i64 %rcbc'
		'cb_p1:'
		'  %bc = load i8, ptr %new_ip, align 1'
		'  %idx = zext i8 %bc to i64'
		'  %slot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %idx'
		'  %fn = load ptr, ptr %slot, align 8'
		'  %rd = musttail call ghccc i64 %fn(ptr %vm, ptr %new_ip, ptr %sp3, ptr %f32, i64 0, i64 %cb)'
		'  ret i64 %rd'
	).
	newDisp := String lf join: newDispLines.
	^ self
		  transformFunctionMarkedBy: 'define internal ghccc i64 @llvmir_activate_closure('
		  in: irString
		  with: [ :seg |
			  self
				  replaceFirstOccurrenceOf: oldDisp
				  with: newDisp
				  in: seg
				  missingMessage: 'activate_closure do_disp mismatch' ]
]

{ #category : 'private - transforms' }
LLVMPass1JitBridgeRuntimeEmitter class >> rewriteArithMixedAndCallPrimThunksForJIT: irString [
	"Steps 2b & 3: Allow llvmir_thunk_arith_mixed_s0 and llvmir_thunk_call_prim (leaf C primitive
	 resume) to enter JIT directly while clearing st->jitOutEntry. The modes of llvmir_rt_arith_mixed:
	 1 = result in out_tos, look up the resume address of the bytecode in the ReturnMap;
	 2 = enter the callee at jitOutEntry in State 0; 3 = resume at jitOutEntry in State 1."

	| ir oldAm newAm oldS1 newS1 oldTail newTail |
	oldAm := String lf join: #(
		'  %c = icmp ne i32 %is_s1, 0'
		'  br i1 %c, label %ret_s1, label %ret_s0'
	).
	newAm := String lf join: {
		'  switch i32 %is_s1, label %ret_s0 ['.
		'    i32 1, label %ret_s1'.
		'    i32 2, label %ret_jit0'.
		'    i32 3, label %ret_jit1'.
		'  ]'.
		'ret_jit0:'.
		'  %p_je_am = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString.
		'  %je_am = load ptr, ptr %p_je_am, align 8'.
		'  store ptr null, ptr %p_je_am, align 8'.
		'  %rjam = musttail call ghccc i64 %je_am(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)'.
		'  ret i64 %rjam'.
		'ret_jit1:'.
		'  %p_je_a1 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString.
		'  %je_a1 = load ptr, ptr %p_je_a1, align 8'.
		'  store ptr null, ptr %p_je_a1, align 8'.
		'  %p_t_a1 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString.
		'  %tos_a1 = load i64, ptr %p_t_a1, align 8'.
		'  %rja1 = musttail call ghccc i64 %je_a1(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %tos_a1, i64 %nm)'.
		'  ret i64 %rja1' }.
	oldS1 := String lf join: #(
		'  %bc1 = load i8, ptr %nip, align 1'
		'  %idx1 = zext i8 %bc1 to i64'
		'  %slot1 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %idx1'
		'  %fn1 = load ptr, ptr %slot1, align 8'
		'  %r1 = musttail call ghccc i64 %fn1(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %ntos, i64 %nm)'
	).
	newS1 := '  %r1 = musttail call ghccc i64 @llvmir_jit_resume_or_heal_s1(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %ntos, i64 %nm)'.
	ir := self
		      transformFunctionMarkedBy: 'define dso_local ghccc i64 @llvmir_thunk_arith_mixed_s0('
		      in: irString
		      with: [ :seg |
			      self
				      replaceFirstOccurrenceOf: oldS1
				      with: newS1
				      in: (self
						       replaceFirstOccurrenceOf: oldAm
						       with: newAm
						       in: seg
						       missingMessage: 'arith_mixed_s0 branch mismatch')
				      missingMessage: 'arith_mixed_s0 State 1 dispatch mismatch' ].

	oldTail := String lf join: #(
		'  %bc = load i8, ptr %nip, align 1'
		'  %idx = zext i8 %bc to i64'
		'  %slot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %idx'
		'  %fn = load ptr, ptr %slot, align 8'
		'  %r = musttail call ghccc i64 %fn(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)'
		'  ret i64 %r'
	).
	newTail := (String lf join: {
		'  %p_je = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString.
		'  %je = load ptr, ptr %p_je, align 8'.
		'  %has_je = icmp ne ptr %je, null'.
		'  br i1 %has_je, label %go_jit, label %go_p1'.
		'go_jit:'.
		'  store ptr null, ptr %p_je, align 8'.
		'  %p_ot = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString.
		'  %ot = load i64, ptr %p_ot, align 8'.
		'  %rj = musttail call ghccc i64 %je(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %ot, i64 %nm)'.
		'  ret i64 %rj'.
		'go_p1:' }) , String lf , oldTail.
	^ self
		  transformFunctionMarkedBy: 'define internal ghccc i64 @llvmir_thunk_call_prim('
		  in: ir
		  with: [ :seg |
			  self
				  replaceFirstOccurrenceOf: oldTail
				  with: newTail
				  in: seg
				  missingMessage: 'call_prim tail mismatch' ]
]

{ #category : 'private - transforms' }
LLVMPass1JitBridgeRuntimeEmitter class >> rewriteResumeThunksForJIT: irString [
	"Step 2: Allow llvmir_thunk_overflow, llvmir_thunk_events, llvmir_thunk_generic_s0,
	 llvmir_thunk_return, and llvmir_thunk_caller_return to resume directly in JIT."

	| ir oldTail |
	ir := irString.
	oldTail := String lf join: #(
		'  %bc = load i8, ptr %nip, align 1'
		'  %idx = zext i8 %bc to i64'
		'  %slot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %idx'
		'  %fn = load ptr, ptr %slot, align 8'
		'  %r = musttail call ghccc i64 %fn(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)'
		'  ret i64 %r'
	).
	#(
		#( 'llvmir_thunk_overflow' false )
		#( 'llvmir_thunk_events' false )
		#( 'llvmir_thunk_generic_s0' false )
		#( 'llvmir_thunk_return' true )
		#( 'llvmir_thunk_caller_return' true )
	) do: [ :spec |
		| th passTos tailLines tosArg newTail |
		th := spec first.
		passTos := spec second.
		tailLines := OrderedCollection new: 14.
		tailLines
			add: '  %p_je = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offJitOutent printString;
			add: '  %je = load ptr, ptr %p_je, align 8';
			add: '  %has_je = icmp ne ptr %je, null';
			add: '  br i1 %has_je, label %go_jit, label %go_p1, !prof !0';
			add: 'go_jit:';
			add: '  store ptr null, ptr %p_je, align 8'.
		passTos
			ifTrue: [
				tailLines
					add: '  %p_jtos = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString;
					add: '  %jtos = load i64, ptr %p_jtos, align 8'.
				tosArg := '%jtos' ]
			ifFalse: [ tosArg := '0' ].
		tailLines
			add: '  %rj = musttail call ghccc i64 %je(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 ' , tosArg , ', i64 %nm)';
			add: '  ret i64 %rj';
			add: 'go_p1:'.
		newTail := (String lf join: tailLines) , String lf , oldTail.
		ir := self
			      transformFunctionMarkedBy: 'define dso_local ghccc i64 @' , th , '('
			      in: ir
			      with: [ :seg |
				      self
					      replaceFirstOccurrenceOf: oldTail
					      with: newTail
					      in: seg
					      missingMessage: th , ' tail mismatch' ] ].
	^ ir
]

{ #category : 'private - transforms' }
LLVMPass1JitBridgeRuntimeEmitter class >> rewriteSendHotPrimExitsForJIT: irString [
	"Step 5: Route all 7 inline hot-primitive exits in llvmir_send_hot_prim through llvmir_jit_resume_s1."

	^ self
		  transformFunctionMarkedBy: 'define internal ghccc i64 @llvmir_send_hot_prim('
		  in: irString
		  with: [ :initialSeg |
			  | seg |
			  seg := initialSeg.
			  #(
				  #( 'c' '%clso' )
				  #( 'i' '%bv' )
				  #( 'n' '%fs' )
				  #( 'a' '%av' )
				  #( 'b' '%bv2' )
				  #( 'p1' '%ap_v' )
				  #( 'p2' '%ap_v' )
			  ) do: [ :spec |
				  | sfx valVar retVar oldEx newEx |
				  sfx := spec first.
				  valVar := spec second.
				  retVar := (#( 'p1' 'p2' ) includes: sfx)
					            ifTrue: [ '%r' , sfx , '_r' ]
					            ifFalse: [ '%r' , sfx ].
				  oldEx := String lf join: {
						           '  %bc_' , sfx , ' = load i8, ptr %ip_' , sfx , ', align 1'.
						           '  %bi_' , sfx , ' = zext i8 %bc_' , sfx , ' to i64'.
						           '  %sl_' , sfx , ' = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_' , sfx.
						           '  %fn_' , sfx , ' = load ptr, ptr %sl_' , sfx , ', align 8'.
						           '  ' , retVar , ' = musttail call ghccc i64 %fn_' , sfx , '(ptr %vm, ptr %ip_' , sfx , ', ptr %sp_' , sfx , ', ptr %fp, i64 ' , valVar , ', i64 %method)'.
						           '  ret i64 ' , retVar }.
				  newEx := String lf join: {
						           '  ' , retVar , ' = musttail call ghccc i64 @llvmir_jit_resume_s1(ptr %vm, ptr %ip_' , sfx , ', ptr %sp_' , sfx , ', ptr %fp, i64 ' , valVar , ', i64 %method)'.
						           '  ret i64 ' , retVar }.
				  seg := self
					         replaceFirstOccurrenceOf: oldEx
					         with: newEx
					         in: seg
					         missingMessage: 'hot_prim exit ' , sfx , ' mismatch' ].
			  seg ]
]

{ #category : 'private - rewriting' }
LLVMPass1JitBridgeRuntimeEmitter class >> transformFunctionMarkedBy: markerString in: irString with: aBlock [

	| start closeIdx seg |
	start := irString findString: markerString startingAt: 1.
	start = 0 ifTrue: [ Error signal: 'missing ' , markerString ].
	closeIdx := irString findString: self closeBraceMarker startingAt: start.
	closeIdx = 0 ifTrue: [ Error signal: 'missing closing brace for ' , markerString ].
	seg := irString copyFrom: start to: closeIdx - 1.
	^ (irString copyFrom: 1 to: start - 1) , (aBlock value: seg)
	  , (irString copyFrom: closeIdx to: irString size)
]

{ #category : 'transforming' }
LLVMPass1JitBridgeRuntimeEmitter class >> transformSharedRuntimeForJIT: irString [
	"Pure-Smalltalk port of `transform_shared_runtime_for_jit(ir)` from the former lower_pass1.py:
	 1. Export thunks/closure helpers referenced by Pass 2 stencils (`dso_local`).
	 2. Allow overflow/events/generic_s0/return/caller_return thunks to resume in JIT.
	 2b. Allow `llvmir_thunk_arith_mixed_s0` to enter or resume in the JIT.
	 3. Allow `llvmir_thunk_call_prim` to resume directly into JIT caller after leaf C prim.
	 4. Enter JIT for CompiledBlocks inside `llvmir_activate_closure`.
	 5. Route all 7 inline hot-primitive exits in `llvmir_send_hot_prim` through `llvmir_jit_resume_s1`.
	 6. Append `JIT_BRIDGE_IR`."

	| ir |
	ir := irString.
	self jitExportedSharedFunctionNames do: [ :fn |
		| oldHdr newHdr |
		oldHdr := 'define internal ghccc i64 @' , fn , '('.
		newHdr := 'define dso_local ghccc i64 @' , fn , '('.
		ir := self
			      replaceFirstOccurrenceOf: oldHdr
			      with: newHdr
			      in: ir
			      missingMessage: 'missing ' , oldHdr ].
	ir := self rewriteResumeThunksForJIT: ir.
	ir := self rewriteArithMixedAndCallPrimThunksForJIT: ir.
	ir := self rewriteActivateClosureForJIT: ir.
	ir := self rewriteSendHotPrimExitsForJIT: ir.
	^ ir , self jitBridgeIr
]

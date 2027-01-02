"
Pure-Smalltalk emitter for Pass 1 shared `ghccc` fast runtime helpers, cold C-ABI
bridge thunks (`SHARED_RUNTIME_IR`), 3-probe `methodCache` send helpers
(`emitSendHelperNamed:fixedNargs:isSuper:jit:aot:`), `JIT_EXPORTED_SHARED_FNS`
(`jitExportedSharedFunctionNames`), and Pass 2 hybrid JIT transformations
(`sharedRuntimeIrWithJIT:` / `transformSharedRuntimeForJIT:`), ported 1-to-1 from
the former Python tool `lower_pass1.py` (lines 1216-3224).
"
Class {
	#name : 'LLVMPass1SharedRuntimeEmitter',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitActivateClosureInto: lines [

	lines addAll: #(
		''
		'; ========================================================================='
		'; Fast FullBlockClosure Activation (shared by bytecodes 121/122 & send hit)'
		'; Expects: %tos = mc_entry_int (0 for bytecodes 121/122), *argumentCountPtr = ac'
		'; ========================================================================='
		'define internal ghccc i64 @llvmir_activate_closure(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method) nounwind {'
	).
	lines add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString.
	lines addAll: #(
		'  %acp = load ptr, ptr %p_acp, align 8'
		'  %ac = load i64, ptr %acp, align 8'
		'  %rp = getelementptr inbounds i64, ptr %sp, i64 %ac'
		'  %rcvr = load i64, ptr %rp, align 8'
		'  %rptr = inttoptr i64 %rcvr to ptr'
		''
		'  ; Check numArgs == (ac << 3) | 1, numSlots != 255, compiledBlock is non-imm CompiledCode, blockRcvr not fwd'
		'  %p_na = getelementptr inbounds i8, ptr %rptr, i64 24'
		'  %c_na = load i64, ptr %p_na, align 8'
		'  %exp_na0 = shl i64 %ac, 3'
		'  %exp_na = or i64 %exp_na0, 1'
		'  %ok_na = icmp eq i64 %c_na, %exp_na'
		'  br i1 %ok_na, label %chk_ns, label %fail, !prof !0'
		'chk_ns:'
		'  %p_ns = getelementptr inbounds i8, ptr %rptr, i64 7'
		'  %ns8 = load i8, ptr %p_ns, align 1'
		'  %ok_ns = icmp ne i8 %ns8, -1'
		'  br i1 %ok_ns, label %chk_cb, label %fail, !prof !0'
		'chk_cb:'
		'  %p_cb = getelementptr inbounds i8, ptr %rptr, i64 16'
		'  %cb = load i64, ptr %p_cb, align 8'
		'  %cb_tag = and i64 %cb, 7'
		'  %cb_ptr_ok = icmp eq i64 %cb_tag, 0'
		'  br i1 %cb_ptr_ok, label %chk_cbfmt, label %fail, !prof !0'
		'chk_cbfmt:'
		'  %cb_ptr = inttoptr i64 %cb to ptr'
		'  %cb_h = load i32, ptr %cb_ptr, align 4'
		'  %cb_f0 = lshr i32 %cb_h, 24'
		'  %cb_f = and i32 %cb_f0, 31'
		'  %ok_cbf = icmp uge i32 %cb_f, 24'
		'  br i1 %ok_cbf, label %chk_br, label %fail, !prof !0'
		'chk_br:'
		'  %p_br = getelementptr inbounds i8, ptr %rptr, i64 32'
		'  %br = load i64, ptr %p_br, align 8'
		'  %br_tag = and i64 %br, 7'
		'  %br_is_ptr = icmp eq i64 %br_tag, 0'
		'  br i1 %br_is_ptr, label %chk_brfwd, label %do_activate'
		'chk_brfwd:'
		'  %br_ptr = inttoptr i64 %br to ptr'
		'  %br_h = load i32, ptr %br_ptr, align 4'
		'  %br_f = and i32 %br_h, 4194295'
		'  %br_fwd = icmp eq i32 %br_f, 0'
		'  br i1 %br_fwd, label %fail, label %do_activate, !prof !1'
		''
		'do_activate:'
	).
	lines add: '  %p_nil = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNil printString.
	lines addAll: #(
		'  %nil = load i64, ptr %p_nil, align 8'
		'  %p_hd = getelementptr inbounds i8, ptr %cb_ptr, i64 8'
		'  %hd = load i64, ptr %p_hd, align 8'
		'  %ns64 = zext i8 %ns8 to i64'
		'  %nc = sub i64 %ns64, 4'
		''
		'  ; Push 6-word real StackPage frame'
		'  %sp1 = getelementptr inbounds i8, ptr %sp, i64 -48'
		'  %f40 = getelementptr inbounds i8, ptr %sp1, i64 40'
		'  store ptr %ip, ptr %f40, align 8'
		'  %f32 = getelementptr inbounds i8, ptr %sp1, i64 32'
		'  store ptr %fp, ptr %f32, align 8'
		'  %f24 = getelementptr inbounds i8, ptr %sp1, i64 24'
		'  store i64 %cb, ptr %f24, align 8'
		'  %f16 = getelementptr inbounds i8, ptr %sp1, i64 16'
		'  store i64 %nil, ptr %f16, align 8'
		'  %ac_sh = shl i64 %ac, 8'
		'  %fl0 = or i64 %ac_sh, 16777217'
		'  %f8 = getelementptr inbounds i8, ptr %sp1, i64 8'
		'  store i64 %fl0, ptr %f8, align 8'
		'  store i64 %br, ptr %sp1, align 8'
		''
		'  ; Copy nc copied values onto stack'
		'  %has_nc = icmp sgt i64 %nc, 0'
		'  br i1 %has_nc, label %copy_loop, label %after_copy'
		'copy_loop:'
		'  %ci = phi i64 [ 0, %do_activate ], [ %ci_next, %copy_loop ]'
		'  %sp_c = phi ptr [ %sp1, %do_activate ], [ %sp_c1, %copy_loop ]'
		'  %ci8 = shl i64 %ci, 3'
		'  %coff = add i64 %ci8, 40'
		'  %cp = getelementptr inbounds i8, ptr %rptr, i64 %coff'
		'  %cv = load i64, ptr %cp, align 8'
		'  %sp_c1 = getelementptr inbounds i64, ptr %sp_c, i64 -1'
		'  store i64 %cv, ptr %sp_c1, align 8'
		'  %ci_next = add nuw nsw i64 %ci, 1'
		'  %c_done = icmp eq i64 %ci_next, %nc'
		'  br i1 %c_done, label %after_copy, label %copy_loop'
		'after_copy:'
		'  %sp2 = phi ptr [ %sp1, %do_activate ], [ %sp_c1, %copy_loop ]'
		'  %nt0 = lshr i64 %hd, 21'
		'  %nt = and i64 %nt0, 63'
		'  %ac_nc = add i64 %ac, %nc'
		'  %has_nils = icmp ult i64 %ac_nc, %nt'
		'  br i1 %has_nils, label %nil_loop, label %after_nils'
		'nil_loop:'
		'  %ni = phi i64 [ %ac_nc, %after_copy ], [ %ni_next, %nil_loop ]'
		'  %sp_n = phi ptr [ %sp2, %after_copy ], [ %sp_n1, %nil_loop ]'
		'  %sp_n1 = getelementptr inbounds i64, ptr %sp_n, i64 -1'
		'  store i64 %nil, ptr %sp_n1, align 8'
		'  %ni_next = add nuw nsw i64 %ni, 1'
		'  %n_done = icmp eq i64 %ni_next, %nt'
		'  br i1 %n_done, label %after_nils, label %nil_loop'
		'after_nils:'
		'  %sp3 = phi ptr [ %sp2, %after_copy ], [ %sp_n1, %nil_loop ]'
		'  %lbytes = and i64 %hd, 262136'
		'  %ip_off = add i64 %lbytes, 16'
		'  %new_ip = getelementptr inbounds i8, ptr %cb_ptr, i64 %ip_off'
		''
		'  ; Stack overflow / heartbeat interrupt check'
	).
	lines add: '  %p_limp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offStackLimP printString.
	lines addAll: #(
		'  %limp = load ptr, ptr %p_limp, align 8'
		'  %lim = load volatile ptr, ptr %limp, align 8'
		'  %ovf = icmp ult ptr %sp3, %lim'
		'  br i1 %ovf, label %do_ovf, label %do_disp, !prof !1'
		'do_ovf:'
		'  %ro = musttail call ghccc i64 @llvmir_thunk_overflow(ptr %vm, ptr %new_ip, ptr %sp3, ptr %f32, i64 0, i64 %cb)'
		'  ret i64 %ro'
		'do_disp:'
		'  %bc = load i8, ptr %new_ip, align 1'
		'  %idx = zext i8 %bc to i64'
		'  %slot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %idx'
		'  %fn = load ptr, ptr %slot, align 8'
		'  %rd = musttail call ghccc i64 %fn(ptr %vm, ptr %new_ip, ptr %sp3, ptr %f32, i64 0, i64 %cb)'
		'  ret i64 %rd'
		''
		'fail:'
		'  %has_mc = icmp ne i64 %mc_int, 0'
		'  br i1 %has_mc, label %fail_exec, label %fail_send'
		'fail_exec:'
		'  %re = musttail call ghccc i64 @llvmir_thunk_exec_method(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method)'
		'  ret i64 %re'
		'fail_send:'
	).
	lines add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offSplSels printString.
	lines addAll: #(
		'  %spl = load i64, ptr %p_spl, align 8'
		'  %splp = inttoptr i64 %spl to ptr'
		'  %is1 = icmp ne i64 %ac, 0'
		'  %sel_off = select i1 %is1, i64 424, i64 408'
		'  %selp = getelementptr inbounds i8, ptr %splp, i64 %sel_off'
		'  %sel = load i64, ptr %selp, align 8'
		'  %fs_h = load i32, ptr %rptr, align 4'
		'  %fs_ci = and i32 %fs_h, 4194303'
		'  %fs_ci64 = zext i32 %fs_ci to i64'
	).
	lines add: '  %p_ct = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString.
	lines addAll: #(
		'  store i64 %fs_ci64, ptr %p_ct, align 8'
		'  %rs = musttail call ghccc i64 @llvmir_thunk_send_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method)'
		'  ret i64 %rs'
		'}'
	)
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitClosureValueHelpersInto: lines [

	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_closure_0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		'  %rcvr = load i64, ptr %sp, align 8'
		'  %tag = and i64 %rcvr, 7'
		'  %is_ptr = icmp eq i64 %tag, 0'
		'  br i1 %is_ptr, label %chk_cls, label %send_val, !prof !0'
		'chk_cls:'
		'  %rp = inttoptr i64 %rcvr to ptr'
		'  %h = load i32, ptr %rp, align 4'
		'  %ci = and i32 %h, 4194303'
		'  %is_fcl0 = icmp eq i32 %ci, 38'
	).
	lines add: '  %p_ccl = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offCleanClCi printString.
	lines addAll: #(
		'  %ccl = load i32, ptr %p_ccl, align 4'
		'  %is_ccl = icmp eq i32 %ci, %ccl'
		'  %is_fcl = or i1 %is_fcl0, %is_ccl'
		'  br i1 %is_fcl, label %go_fcl, label %send_val, !prof !0'
		'go_fcl:'
	).
	lines add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString.
	lines addAll: #(
		'  %acp = load ptr, ptr %p_acp, align 8'
		'  store i64 0, ptr %acp, align 8'
		'  %rf = musttail call ghccc i64 @llvmir_activate_closure(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %rf'
		'send_val:'
	).
	lines add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offSplSels printString.
	lines addAll: #(
		'  %spl = load i64, ptr %p_spl, align 8'
		'  %splp = inttoptr i64 %spl to ptr'
		'  %selp = getelementptr inbounds i8, ptr %splp, i64 408'
		'  %sel = load i64, ptr %selp, align 8'
		'  %rs = musttail call ghccc i64 @llvmir_send_0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method)'
		'  ret i64 %rs'
		'}'
		''
		'define internal ghccc i64 @llvmir_closure_1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		'  %rp1 = getelementptr inbounds i64, ptr %sp, i64 1'
		'  %rcvr = load i64, ptr %rp1, align 8'
		'  %tag = and i64 %rcvr, 7'
		'  %is_ptr = icmp eq i64 %tag, 0'
		'  br i1 %is_ptr, label %chk_cls, label %send_val, !prof !0'
		'chk_cls:'
		'  %rp = inttoptr i64 %rcvr to ptr'
		'  %h = load i32, ptr %rp, align 4'
		'  %ci = and i32 %h, 4194303'
		'  %is_fcl0 = icmp eq i32 %ci, 38'
	).
	lines add: '  %p_ccl = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offCleanClCi printString.
	lines addAll: #(
		'  %ccl = load i32, ptr %p_ccl, align 4'
		'  %is_ccl = icmp eq i32 %ci, %ccl'
		'  %is_fcl = or i1 %is_fcl0, %is_ccl'
		'  br i1 %is_fcl, label %go_fcl, label %send_val, !prof !0'
		'go_fcl:'
	).
	lines add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString.
	lines addAll: #(
		'  %acp = load ptr, ptr %p_acp, align 8'
		'  store i64 1, ptr %acp, align 8'
		'  %rf = musttail call ghccc i64 @llvmir_activate_closure(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %rf'
		'send_val:'
	).
	lines add: '  %p_spl = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offSplSels printString.
	lines addAll: #(
		'  %spl = load i64, ptr %p_spl, align 8'
		'  %splp = inttoptr i64 %spl to ptr'
		'  %selp = getelementptr inbounds i8, ptr %splp, i64 424'
		'  %sel = load i64, ptr %selp, align 8'
		'  %rs = musttail call ghccc i64 @llvmir_send_1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method)'
		'  ret i64 %rs'
		'}'
	)
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitColdArithFloatMarryContextThunksInto: lines [

	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_arith_mixed_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  %sp1 = getelementptr inbounds i64, ptr %sp, i64 -1'
		'  store i64 %tos, ptr %sp1, align 8'
		'  %r = musttail call ghccc i64 @llvmir_thunk_arith_mixed_s0(ptr %vm, ptr %ip, ptr %sp1, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r'
		'}'
		''
		'define internal ghccc i64 @llvmir_thunk_arith_mixed_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  %is_s1 = call i32 @llvmir_rt_arith_mixed(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'
	).
	self emitLoadOutRegsInto: lines.
	lines addAll: #(
		'  %c = icmp ne i32 %is_s1, 0'
		'  br i1 %c, label %ret_s1, label %ret_s0'
		'ret_s1:'
	).
	lines add: '  %p_t = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString.
	lines addAll: #(
		'  %ntos = load i64, ptr %p_t, align 8'
		'  %bc1 = load i8, ptr %nip, align 1'
		'  %idx1 = zext i8 %bc1 to i64'
		'  %slot1 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %idx1'
		'  %fn1 = load ptr, ptr %slot1, align 8'
		'  %r1 = musttail call ghccc i64 %fn1(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %ntos, i64 %nm)'
		'  ret i64 %r1'
		'ret_s0:'
		'  %bc0 = load i8, ptr %nip, align 1'
		'  %idx0 = zext i8 %bc0 to i64'
		'  %slot0 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %idx0'
		'  %fn0 = load ptr, ptr %slot0, align 8'
		'  %r0 = musttail call ghccc i64 %fn0(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)'
		'  ret i64 %r0'
		'}'
		''
		'define internal ghccc i64 @llvmir_thunk_float_box(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %dbits, i64 %method) cold noinline nounwind {'
		'  %d = bitcast i64 %dbits to double'
		'  call void @llvmir_rt_float_box(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, double %d)'
	).
	self emitDispatchOutState1TailInto: lines.
	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_marry_this_context(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  call void @llvmir_rt_marry_this_context(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'
	).
	self emitDispatchOutState1TailInto: lines.
	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_marry_for_closure(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %nc64, i64 %method) cold noinline nounwind {'
		'  %nc = trunc i64 %nc64 to i32'
		'  call void @llvmir_rt_marry_for_closure(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, i32 %nc)'
	).
	self emitDispatchOutState0TailInto: lines.
	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_context_ivar(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %idx64, i64 %method) cold noinline nounwind {'
		'  %iv = trunc i64 %idx64 to i32'
		'  call void @llvmir_rt_context_ivar(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, i32 %iv)'
	).
	self emitDispatchOutState1TailInto: lines
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitColdGenericOverflowEventsReturnThunksInto: lines [

	lines addAll: #(
		''
		'; ========================================================================='
		'; Cold ghccc Thunks (noinline cold: hot handlers NEVER spill or touch rsp!)'
		'; ========================================================================='
		'define internal ghccc i64 @llvmir_thunk_generic_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  %sp1 = getelementptr inbounds i64, ptr %sp, i64 -1'
		'  store i64 %tos, ptr %sp1, align 8'
		'  %r = musttail call ghccc i64 @llvmir_thunk_generic_s0(ptr %vm, ptr %ip, ptr %sp1, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r'
		'}'
		''
		'define internal ghccc i64 @llvmir_thunk_generic_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  call void @llvmir_rt_generic(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'
	).
	self emitDispatchOutState0TailInto: lines.
	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_overflow(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  call void @llvmir_rt_overflow(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'
	).
	self emitDispatchOutState0TailInto: lines.
	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_events(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {'
		'  call void @llvmir_rt_events(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'
	).
	self emitDispatchOutState0TailInto: lines.
	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_return(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %retv, i64 %method) cold noinline nounwind {'
		'  call void @llvmir_rt_return(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, i64 %retv, i32 0)'
	).
	self emitDispatchOutState0TailInto: lines.
	lines addAll: #(
		''
		'define internal ghccc i64 @llvmir_thunk_caller_return(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %retv, i64 %method) cold noinline nounwind {'
		'  call void @llvmir_rt_return(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, i64 %retv, i32 1)'
	).
	self emitDispatchOutState0TailInto: lines
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitColdSendPrimExecThunksInto: lines [

	lines addAll: #(
		''
		'; Cold send-miss thunk: vm->out_tos holds classTag, *vm->argumentCountPtr holds nargs, %tos holds selector'
		'define internal ghccc i64 @llvmir_thunk_send_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method) cold noinline nounwind {'
	).
	lines
		add: '  %p_ct = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString;
		add: '  %ct64 = load i64, ptr %p_ct, align 8';
		add: '  %ct = trunc i64 %ct64 to i32';
		add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString;
		add: '  %acp = load ptr, ptr %p_acp, align 8';
		add: '  %na64 = load i64, ptr %acp, align 8';
		add: '  %na = trunc i64 %na64 to i32';
		add: '  call void @llvmir_rt_send_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, i64 %sel, i32 %ct, i32 %na)'.
	self emitDispatchOutState0TailInto: lines.

	lines addAll: #(
		''
		'; Cold primitive call thunk: %tos holds mc_entry (ptrtoint), *vm->argumentCountPtr holds nargs'
		'define internal ghccc i64 @llvmir_thunk_call_prim(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method) cold noinline nounwind {'
		'  %mc = inttoptr i64 %mc_int to ptr'
	).
	lines
		add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString;
		add: '  %acp = load ptr, ptr %p_acp, align 8';
		add: '  %na64 = load i64, ptr %acp, align 8';
		add: '  %na = trunc i64 %na64 to i32';
		add: '  call void @llvmir_rt_call_prim(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, ptr %mc, i32 %na)'.
	self emitDispatchOutState0TailInto: lines.

	lines addAll: #(
		''
		'; Cold exec-method thunk (for failed closure activation with a real methodCache entry)'
		'define internal ghccc i64 @llvmir_thunk_exec_method(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method) cold noinline nounwind {'
		'  %mc = inttoptr i64 %mc_int to ptr'
	).
	lines
		add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString;
		add: '  %acp = load ptr, ptr %p_acp, align 8';
		add: '  %na64 = load i64, ptr %acp, align 8';
		add: '  %na = trunc i64 %na64 to i32';
		add: '  call void @llvmir_rt_exec_method(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, ptr %mc, i32 %na)'.
	self emitDispatchOutState0TailInto: lines
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitCompareAndBranchHelpersInto: lines [

	lines addAll: #(
		''
		'; ========================================================================='
		'; Shared Fast Compare-and-Branch Fusion Helpers (zero boolean push on if/loop!)'
		'; ========================================================================='
		'define internal ghccc i64 @llvmir_cmp_true(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		'  %p1 = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %nb = load i8, ptr %p1, align 1'
		'  %nbm = and i8 %nb, -8'
		'  %is_sjf = icmp eq i8 %nbm, -64'
		'  br i1 %is_sjf, label %skip2, label %chk_jf8, !prof !0'
		'skip2:'
		'  %ip2 = getelementptr inbounds i8, ptr %ip, i64 2'
		'  %bc2 = load i8, ptr %ip2, align 1'
		'  %i2 = zext i8 %bc2 to i64'
		'  %s2 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i2'
		'  %f2 = load ptr, ptr %s2, align 8'
		'  %r2 = musttail call ghccc i64 %f2(ptr %vm, ptr %ip2, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r2'
		'chk_jf8:'
		'  %is_jf8 = icmp eq i8 %nb, -17'
		'  br i1 %is_jf8, label %skip3, label %chk_sjt'
		'skip3:'
		'  %ip3 = getelementptr inbounds i8, ptr %ip, i64 3'
		'  %bc3 = load i8, ptr %ip3, align 1'
		'  %i3 = zext i8 %bc3 to i64'
		'  %s3 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i3'
		'  %f3 = load ptr, ptr %s3, align 8'
		'  %r3 = musttail call ghccc i64 %f3(ptr %vm, ptr %ip3, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r3'
		'chk_sjt:'
		'  %is_sjt = icmp eq i8 %nbm, -72'
		'  br i1 %is_sjt, label %take_sjt, label %chk_jt8'
		'take_sjt:'
		'  %k8 = and i8 %nb, 7'
		'  %k64 = zext i8 %k8 to i64'
		'  %off_sjt = add i64 %k64, 3'
		'  %ip4 = getelementptr inbounds i8, ptr %ip, i64 %off_sjt'
		'  %bc4 = load i8, ptr %ip4, align 1'
		'  %i4 = zext i8 %bc4 to i64'
		'  %s4 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i4'
		'  %f4 = load ptr, ptr %s4, align 8'
		'  %r4 = musttail call ghccc i64 %f4(ptr %vm, ptr %ip4, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r4'
		'chk_jt8:'
		'  %is_jt8 = icmp eq i8 %nb, -18'
		'  br i1 %is_jt8, label %take_jt8, label %push_true'
		'take_jt8:'
		'  %p2 = getelementptr inbounds i8, ptr %ip, i64 2'
		'  %d8 = load i8, ptr %p2, align 1'
		'  %d64 = zext i8 %d8 to i64'
		'  %off_jt8 = add i64 %d64, 3'
		'  %ip5 = getelementptr inbounds i8, ptr %ip, i64 %off_jt8'
		'  %bc5 = load i8, ptr %ip5, align 1'
		'  %i5 = zext i8 %bc5 to i64'
		'  %s5 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i5'
		'  %f5 = load ptr, ptr %s5, align 8'
		'  %r5 = musttail call ghccc i64 %f5(ptr %vm, ptr %ip5, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r5'
		'push_true:'
	).
	lines add: '  %pt = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offTrue printString.
	lines addAll: #(
		'  %tv = load i64, ptr %pt, align 8'
		'  %i1 = zext i8 %nb to i64'
		'  %s1 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %i1'
		'  %f1 = load ptr, ptr %s1, align 8'
		'  %r1 = musttail call ghccc i64 %f1(ptr %vm, ptr %p1, ptr %sp, ptr %fp, i64 %tv, i64 %method)'
		'  ret i64 %r1'
		'}'
		''
		'define internal ghccc i64 @llvmir_cmp_false(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		'  %p1 = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %nb = load i8, ptr %p1, align 1'
		'  %nbm = and i8 %nb, -8'
		'  %is_sjf = icmp eq i8 %nbm, -64'
		'  br i1 %is_sjf, label %take_sjf, label %chk_jf8, !prof !0'
		'take_sjf:'
		'  %k8 = and i8 %nb, 7'
		'  %k64 = zext i8 %k8 to i64'
		'  %off_sjf = add i64 %k64, 3'
		'  %ip2 = getelementptr inbounds i8, ptr %ip, i64 %off_sjf'
		'  %bc2 = load i8, ptr %ip2, align 1'
		'  %i2 = zext i8 %bc2 to i64'
		'  %s2 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i2'
		'  %f2 = load ptr, ptr %s2, align 8'
		'  %r2 = musttail call ghccc i64 %f2(ptr %vm, ptr %ip2, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r2'
		'chk_jf8:'
		'  %is_jf8 = icmp eq i8 %nb, -17'
		'  br i1 %is_jf8, label %take_jf8, label %chk_sjt'
		'take_jf8:'
		'  %p2 = getelementptr inbounds i8, ptr %ip, i64 2'
		'  %d8 = load i8, ptr %p2, align 1'
		'  %d64 = zext i8 %d8 to i64'
		'  %off_jf8 = add i64 %d64, 3'
		'  %ip3 = getelementptr inbounds i8, ptr %ip, i64 %off_jf8'
		'  %bc3 = load i8, ptr %ip3, align 1'
		'  %i3 = zext i8 %bc3 to i64'
		'  %s3 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i3'
		'  %f3 = load ptr, ptr %s3, align 8'
		'  %r3 = musttail call ghccc i64 %f3(ptr %vm, ptr %ip3, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r3'
		'chk_sjt:'
		'  %is_sjt = icmp eq i8 %nbm, -72'
		'  br i1 %is_sjt, label %skip2, label %chk_jt8'
		'skip2:'
		'  %ip4 = getelementptr inbounds i8, ptr %ip, i64 2'
		'  %bc4 = load i8, ptr %ip4, align 1'
		'  %i4 = zext i8 %bc4 to i64'
		'  %s4 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i4'
		'  %f4 = load ptr, ptr %s4, align 8'
		'  %r4 = musttail call ghccc i64 %f4(ptr %vm, ptr %ip4, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r4'
		'chk_jt8:'
		'  %is_jt8 = icmp eq i8 %nb, -18'
		'  br i1 %is_jt8, label %skip3, label %push_false'
		'skip3:'
		'  %ip5 = getelementptr inbounds i8, ptr %ip, i64 3'
		'  %bc5 = load i8, ptr %ip5, align 1'
		'  %i5 = zext i8 %bc5 to i64'
		'  %s5 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %i5'
		'  %f5 = load ptr, ptr %s5, align 8'
		'  %r5 = musttail call ghccc i64 %f5(ptr %vm, ptr %ip5, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %r5'
		'push_false:'
	).
	lines add: '  %pf = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offFalse printString.
	lines addAll: #(
		'  %fv = load i64, ptr %pf, align 8'
		'  %i1 = zext i8 %nb to i64'
		'  %s1 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %i1'
		'  %f1 = load ptr, ptr %s1, align 8'
		'  %r1 = musttail call ghccc i64 %f1(ptr %vm, ptr %p1, ptr %sp, ptr %fp, i64 %fv, i64 %method)'
		'  ret i64 %r1'
		'}'
	)
]

{ #category : 'private - thunk helpers' }
LLVMPass1SharedRuntimeEmitter class >> emitDispatchOutState0TailInto: lines [

	self emitLoadOutRegsInto: lines.
	lines addAll: #(
		'  %bc = load i8, ptr %nip, align 1'
		'  %idx = zext i8 %bc to i64'
		'  %slot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %idx'
		'  %fn = load ptr, ptr %slot, align 8'
		'  %r = musttail call ghccc i64 %fn(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)'
		'  ret i64 %r'
		'}'
	)
]

{ #category : 'private - thunk helpers' }
LLVMPass1SharedRuntimeEmitter class >> emitDispatchOutState1TailInto: lines [

	self emitLoadOutRegsInto: lines.
	lines add: '  %p_t = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString.
	lines addAll: #(
		'  %ntos = load i64, ptr %p_t, align 8'
		'  %bc = load i8, ptr %nip, align 1'
		'  %idx = zext i8 %bc to i64'
		'  %slot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %idx'
		'  %fn = load ptr, ptr %slot, align 8'
		'  %r = musttail call ghccc i64 %fn(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %ntos, i64 %nm)'
		'  ret i64 %r'
		'}'
	)
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitExternalRuntimeDeclarationsInto: lines [

	lines addAll: #(
		'; ========================================================================='
		'; External C runtime helpers (defined in runtime_bridge.inc)'
		'; ========================================================================='
		'declare void @llvmir_rt_generic(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
		'declare void @llvmir_rt_send_miss(ptr, ptr, ptr, ptr, i64, i64, i32, i32) cold noinline nounwind'
		'declare void @llvmir_rt_exec_method(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline nounwind'
		'declare void @llvmir_rt_call_prim(ptr, ptr, ptr, ptr, i64, ptr, i32) cold noinline nounwind'
		'declare void @llvmir_rt_overflow(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
		'declare void @llvmir_rt_events(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
		'declare void @llvmir_rt_return(ptr, ptr, ptr, ptr, i64, i64, i32) cold noinline nounwind'
		'declare i32  @llvmir_rt_arith_mixed(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
		'declare void @llvmir_rt_float_box(ptr, ptr, ptr, ptr, i64, double) cold noinline nounwind'
		'declare void @llvmir_rt_marry_this_context(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'
		'declare void @llvmir_rt_marry_for_closure(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
		'declare void @llvmir_rt_context_ivar(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
	)
]

{ #category : 'private - thunk helpers' }
LLVMPass1SharedRuntimeEmitter class >> emitLoadOutRegsInto: lines [

	lines
		add: '  %p_ip = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutIp printString;
		add: '  %nip = load ptr, ptr %p_ip, align 8';
		add: '  %p_sp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutSp printString;
		add: '  %nsp = load ptr, ptr %p_sp, align 8';
		add: '  %p_fp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutFp printString;
		add: '  %nfp = load ptr, ptr %p_fp, align 8';
		add: '  %p_m = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutMethod printString;
		add: '  %nm = load i64, ptr %p_m, align 8'
]

{ #category : 'private - send helpers' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHelperActivateAndDispatchJit: jitBoolean aot: aotBoolean into: out [

	out addAll: #(
		'hit:'
		'  %entry = phi ptr [ %e0, %probe ], [ %e1, %probe1 ], [ %e2, %probe2 ]'
		'  %p_pf = getelementptr inbounds i8, ptr %entry, i64 32'
		'  %pf = load i64, ptr %p_pf, align 8'
		'  %is_pure = icmp eq i64 %pf, 0'
		'  br i1 %is_pure, label %activate_method, label %check_quick, !prof !0'
		'activate_method:'
		'  %p_nn = getelementptr inbounds i8, ptr %entry, i64 44'
		'  %nn = load i32, ptr %p_nn, align 4'
		'  %is_special_m = icmp eq i32 %nn, 255'
		'  br i1 %is_special_m, label %to_call_prim, label %push_frame, !prof !1'
		'push_frame:'
		'  %p_nm = getelementptr inbounds i8, ptr %entry, i64 24'
		'  %nm = load i64, ptr %p_nm, align 8'
		'  %p_ipo = getelementptr inbounds i8, ptr %entry, i64 40'
		'  %ipo32 = load i32, ptr %p_ipo, align 4'
		'  %p_fl = getelementptr inbounds i8, ptr %entry, i64 48'
		'  %fl32 = load i32, ptr %p_fl, align 4'
	).
	out add: '  %p_nil = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNil printString.
	out addAll: #(
		'  %nil = load i64, ptr %p_nil, align 8'
		'  %sp1 = getelementptr inbounds i8, ptr %sp, i64 -48'
		'  %f40 = getelementptr inbounds i8, ptr %sp1, i64 40'
		'  store ptr %ip, ptr %f40, align 8'
		'  %f32 = getelementptr inbounds i8, ptr %sp1, i64 32'
		'  store ptr %fp, ptr %f32, align 8'
		'  %f24 = getelementptr inbounds i8, ptr %sp1, i64 24'
		'  store i64 %nm, ptr %f24, align 8'
		'  %f16 = getelementptr inbounds i8, ptr %sp1, i64 16'
		'  store i64 %nil, ptr %f16, align 8'
		'  %fl64 = zext i32 %fl32 to i64'
		'  %f8 = getelementptr inbounds i8, ptr %sp1, i64 8'
		'  store i64 %fl64, ptr %f8, align 8'
		'  store i64 %rcvr, ptr %sp1, align 8'
		'  %has_nils = icmp ne i32 %nn, 0'
		'  br i1 %has_nils, label %nil_loop, label %after_nils, !prof !1'
		'nil_loop:'
		'  %ni = phi i32 [ %nn, %push_frame ], [ %ni_dec, %nil_loop ]'
		'  %sp_l = phi ptr [ %sp1, %push_frame ], [ %sp_l1, %nil_loop ]'
		'  %sp_l1 = getelementptr inbounds i64, ptr %sp_l, i64 -1'
		'  store i64 %nil, ptr %sp_l1, align 8'
		'  %ni_dec = add i32 %ni, -1'
		'  %n_more = icmp ne i32 %ni_dec, 0'
		'  br i1 %n_more, label %nil_loop, label %after_nils, !llvm.loop !2'
		'after_nils:'
		'  %sp2 = phi ptr [ %sp1, %push_frame ], [ %sp_l1, %nil_loop ]'
		'  %nm_ptr = inttoptr i64 %nm to ptr'
		'  %ipo64 = zext i32 %ipo32 to i64'
		'  %new_ip = getelementptr inbounds i8, ptr %nm_ptr, i64 %ipo64'
	).
	out add: '  %p_limp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offStackLimP printString.
	out addAll: #(
		'  %limp = load ptr, ptr %p_limp, align 8'
		'  %lim = load volatile ptr, ptr %limp, align 8'
		'  %ovf = icmp ult ptr %sp2, %lim'
		'  br i1 %ovf, label %do_ovf, label %do_disp, !prof !1'
		'do_ovf:'
		'  %ro = musttail call ghccc i64 @llvmir_thunk_overflow(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %nm)'
		'  ret i64 %ro'
		'do_disp:'
	).
	jitBoolean
		ifTrue: [
			out addAll: #(
				'  %p_je = getelementptr inbounds i8, ptr %entry, i64 56'
				'  %je = load ptr, ptr %p_je, align 8'
				'  %has_je = icmp ne ptr %je, null'
			).
			aotBoolean
				ifTrue: [
					out addAll: #(
						'  br i1 %has_je, label %go_jit_chk, label %chk_tierup, !prof !0'
						'go_jit_chk:'
						'  %p_ahc = getelementptr inbounds i8, ptr %entry, i64 52'
						'  %ahc = load i32, ptr %p_ahc, align 4'
						'  %is_aot_cnt = icmp slt i32 %ahc, -1'
						'  br i1 %is_aot_cnt, label %aot_tick, label %go_jit, !prof !1'
						'aot_tick:'
						'  %acnt = and i32 %ahc, 2130706432'
						'  %has_acnt = icmp ne i32 %acnt, 0'
						'  br i1 %has_acnt, label %aot_dec, label %go_jit, !prof !1'
						'aot_dec:'
						'  %ahc_new = sub i32 %ahc, 16777216'
						'  store i32 %ahc_new, ptr %p_ahc, align 4'
						'  %acnt_new = and i32 %ahc_new, 2130706432'
						'  %aot_promote = icmp eq i32 %acnt_new, 0'
						'  br i1 %aot_promote, label %go_compile, label %go_jit, !prof !1'
					) ]
				ifFalse: [
					out add: '  br i1 %has_je, label %go_jit, label %chk_tierup, !prof !0' ].
			out addAll: #(
				'go_jit:'
				'  %rj = musttail call ghccc i64 %je(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %nm)'
				'  ret i64 %rj'
				'chk_tierup:'
				'  %p_hc = getelementptr inbounds i8, ptr %entry, i64 52'
				'  %hc = load i32, ptr %p_hc, align 4'
				'  %hc_dec = add i32 %hc, -1'
				'  store i32 %hc_dec, ptr %p_hc, align 4'
				'  %do_comp = icmp eq i32 %hc_dec, 0'
				'  br i1 %do_comp, label %go_compile, label %go_p1, !prof !1'
				'go_compile:'
				'  %mc_ic = ptrtoint ptr %entry to i64'
				'  %rc_ = musttail call ghccc i64 @llvmir_jit_thunk_compile(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 %mc_ic, i64 %nm)'
				'  ret i64 %rc_'
				'go_p1:'
			) ]
		ifFalse: [
			aotBoolean ifTrue: [
				out addAll: #(
					'  %p_ae = getelementptr inbounds i8, ptr %entry, i64 56'
					'  %ae = load ptr, ptr %p_ae, align 8'
					'  %has_ae = icmp ne ptr %ae, null'
					'  br i1 %has_ae, label %go_aot, label %go_p1, !prof !1'
					'go_aot:'
					'  %ra = musttail call ghccc i64 @llvmir_aot_exec_e0(ptr %vm, ptr %ae, ptr %sp2, ptr %f32, i64 0, i64 %nm)'
					'  ret i64 %ra'
					'go_p1:'
				) ] ].
	out addAll: #(
		'  %bc = load i8, ptr %new_ip, align 1'
		'  %bidx = zext i8 %bc to i64'
		'  %dslot = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s0, i64 0, i64 %bidx'
		'  %dfn = load ptr, ptr %dslot, align 8'
		'  %rd = musttail call ghccc i64 %dfn(ptr %vm, ptr %new_ip, ptr %sp2, ptr %f32, i64 0, i64 %nm)'
		'  ret i64 %rd'
	)
]

{ #category : 'emitting' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHelperNamed: nameString fixedNargs: fixedNargsOrNil isSuper: isSuperBoolean jit: jitBoolean aot: aotBoolean [
	"Emit a specialized 3-probe methodCache send helper (`llvmir_send_0`,
	 `llvmir_send_1`, `llvmir_send_2`, `llvmir_send_dyn`, or `llvmir_send_super`),
	 matching `emit_send_helper(name, fixed_nargs, is_super=..., jit=..., aot=...)`
	 in the former Python tool `lower_pass1.py`."

	| linkage out |
	linkage := jitBoolean
		           ifTrue: [ 'dso_local' ]
		           ifFalse: [ 'internal' ].
	out := OrderedCollection new: 260.
	out add:
		'define ' , linkage , ' ghccc i64 @' , nameString
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method) nounwind {'.
	self
		emitSendHelperProbesFixedNargs: fixedNargsOrNil
		isSuper: isSuperBoolean
		into: out.
	self
		emitSendHelperActivateAndDispatchJit: jitBoolean
		aot: aotBoolean
		into: out.
	self
		emitSendHelperQuickAndPrimTailsFixedNargs: fixedNargsOrNil
		jit: jitBoolean
		into: out.
	out add: '}'.
	^ String lf join: out
]

{ #category : 'private - send helpers' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHelperProbesFixedNargs: fixedNargsOrNil isSuper: isSuperBoolean into: out [

	fixedNargsOrNil
		ifNotNil: [
			fixedNargsOrNil = 0
				ifTrue: [ out add: '  %rcvr = load i64, ptr %sp, align 8' ]
				ifFalse: [
					out
						add: '  %p_rcvr = getelementptr inbounds i64, ptr %sp, i64 ' , fixedNargsOrNil printString;
						add: '  %rcvr = load i64, ptr %p_rcvr, align 8' ] ]
		ifNil: [
			out
				add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString;
				add: '  %acp = load ptr, ptr %p_acp, align 8';
				add: '  %nargs = load i64, ptr %acp, align 8';
				add: '  %p_rcvr = getelementptr inbounds i64, ptr %sp, i64 %nargs';
				add: '  %rcvr = load i64, ptr %p_rcvr, align 8' ].

	isSuperBoolean
		ifTrue: [
			out
				add: '  %p_st = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString;
				add: '  %ctag = load i64, ptr %p_st, align 8';
				add: '  br label %probe' ]
		ifFalse: [
			out addAll: #(
				'  %tag0 = and i64 %rcvr, 7'
				'  %is_imm = icmp ne i64 %tag0, 0'
				'  br i1 %is_imm, label %probe, label %load_cls'
				'load_cls:'
				'  %rptr = inttoptr i64 %rcvr to ptr'
				'  %rh = load i32, ptr %rptr, align 4'
				'  %rci = and i32 %rh, 4194303'
				'  %rci64 = zext i32 %rci to i64'
				'  br label %probe'
			) ].

	out add: 'probe:'.
	isSuperBoolean ifFalse: [
		out add: '  %ctag = phi i64 [ %tag0, %0 ], [ %rci64, %load_cls ]' ].
	out addAll: #(
		'  %sel32 = trunc i64 %sel to i32'
		'  %ct32 = trunc i64 %ctag to i32'
		'  %ctsh = shl i32 %ct32, 3'
		'  %h = xor i32 %sel32, %ctsh'
	).
	out
		add: '  %p_mc = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offMc printString;
		add: '  %mc_base = load ptr, ptr %p_mc, align 8'.

	0 to: 2 do: [ :pIdx |
		| pStr hVar nxt prof |
		pStr := pIdx printString.
		pIdx = 0
			ifTrue: [ hVar := '%h' ]
			ifFalse: [
				hVar := '%h' , pStr.
				out add: '  ' , hVar , ' = lshr i32 %h, ' , pStr ].
		out
			add: '  %m' , pStr , ' = and i32 ' , hVar , ', 32760';
			add: '  %m64_' , pStr , ' = zext i32 %m' , pStr , ' to i64';
			add: '  %bo' , pStr , ' = shl i64 %m64_' , pStr , ', 3';
			add: '  %e' , pStr , ' = getelementptr inbounds i8, ptr %mc_base, i64 %bo' , pStr;
			add: '  %es' , pStr , '_p = getelementptr inbounds i8, ptr %e' , pStr , ', i64 8';
			add: '  %es' , pStr , ' = load i64, ptr %es' , pStr , '_p, align 8';
			add: '  %ec' , pStr , '_p = getelementptr inbounds i8, ptr %e' , pStr , ', i64 16';
			add: '  %ec' , pStr , ' = load i64, ptr %ec' , pStr , '_p, align 8';
			add: '  %ms' , pStr , ' = icmp eq i64 %es' , pStr , ', %sel';
			add: '  %mc' , pStr , ' = icmp eq i64 %ec' , pStr , ', %ctag';
			add: '  %hit' , pStr , ' = and i1 %ms' , pStr , ', %mc' , pStr.
		nxt := pIdx < 2
			       ifTrue: [ 'probe' , (pIdx + 1) printString ]
			       ifFalse: [ 'miss' ].
		prof := pIdx = 0
			        ifTrue: [ ', !prof !0' ]
			        ifFalse: [ '' ].
		out add: '  br i1 %hit' , pStr , ', label %hit, label %' , nxt , prof.
		pIdx < 2 ifTrue: [ out add: 'probe' , (pIdx + 1) printString , ':' ] ].

	out add: 'miss:'.
	fixedNargsOrNil ifNotNil: [
		out
			add: '  %p_acpm = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString;
			add: '  %acpm = load ptr, ptr %p_acpm, align 8';
			add: '  store i64 ' , fixedNargsOrNil printString , ', ptr %acpm, align 8' ].
	out
		add: '  %p_ctm = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOutTos printString;
		add: '  store i64 %ctag, ptr %p_ctm, align 8';
		add: '  %rmiss = musttail call ghccc i64 @llvmir_thunk_send_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method)';
		add: '  ret i64 %rmiss'
]

{ #category : 'private - send helpers' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHelperQuickAndPrimTailsFixedNargs: fixedNargsOrNil jit: jitBoolean into: out [

	out addAll: #(
		'check_quick:'
		'  %is_quick = icmp ule i64 %pf, 519'
		'  br i1 %is_quick, label %do_quick, label %to_hot_prim'
		'do_quick:'
		'  %is_ivar = icmp uge i64 %pf, 264'
		'  br i1 %is_ivar, label %quick_ivar, label %quick_const, !prof !0'
		'quick_ivar:'
		'  %iv_i = sub i64 %pf, 264'
		'  %iv_8 = shl i64 %iv_i, 3'
		'  %iv_off = add i64 %iv_8, 8'
		'  %qrp = inttoptr i64 %rcvr to ptr'
		'  %qivp = getelementptr inbounds i8, ptr %qrp, i64 %iv_off'
		'  %qiv = load i64, ptr %qivp, align 8'
		'  br label %quick_ret'
		'quick_const:'
		'  %is_self = icmp eq i64 %pf, 256'
		'  br i1 %is_self, label %quick_ret, label %qc_t'
		'qc_t:'
		'  %is_t = icmp eq i64 %pf, 257'
	).
	out add: '  %p_qt = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offTrue printString.
	out addAll: #(
		'  %qt = load i64, ptr %p_qt, align 8'
		'  br i1 %is_t, label %quick_ret, label %qc_f'
		'qc_f:'
		'  %is_f = icmp eq i64 %pf, 258'
	).
	out add: '  %p_qf = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offFalse printString.
	out addAll: #(
		'  %qf = load i64, ptr %p_qf, align 8'
		'  br i1 %is_f, label %quick_ret, label %qc_n'
		'qc_n:'
		'  %is_n = icmp eq i64 %pf, 259'
	).
	out add: '  %p_qn = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNil printString.
	out addAll: #(
		'  %qn = load i64, ptr %p_qn, align 8'
		'  br i1 %is_n, label %quick_ret, label %qc_smi'
		'qc_smi:'
		'  %qs0 = sub i64 %pf, 261'
		'  %qs1 = shl i64 %qs0, 3'
		'  %qs = or i64 %qs1, 1'
		'  br label %quick_ret'
		'quick_ret:'
		'  %qval = phi i64 [ %qiv, %quick_ivar ], [ %rcvr, %quick_const ], [ %qt, %qc_t ], [ %qf, %qc_f ], [ %qn, %qc_n ], [ %qs, %qc_smi ]'
		'  %sp_q = getelementptr inbounds i64, ptr %sp, i64 1'
		'  %ip_q = getelementptr inbounds i8, ptr %ip, i64 1'
	).
	jitBoolean
		ifTrue: [
			out addAll: #(
				'  %rq = musttail call ghccc i64 @llvmir_jit_resume_s1(ptr %vm, ptr %ip_q, ptr %sp_q, ptr %fp, i64 %qval, i64 %method)'
				'  ret i64 %rq'
			) ]
		ifFalse: [
			out addAll: #(
				'  %bc_q = load i8, ptr %ip_q, align 1'
				'  %bi_q = zext i8 %bc_q to i64'
				'  %sl_q = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_q'
				'  %fn_q = load ptr, ptr %sl_q, align 8'
				'  %rq = musttail call ghccc i64 %fn_q(ptr %vm, ptr %ip_q, ptr %sp_q, ptr %fp, i64 %qval, i64 %method)'
				'  ret i64 %rq'
			) ].

	out add: 'to_hot_prim:'.
	fixedNargsOrNil ifNotNil: [
		out
			add: '  %p_acph = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString;
			add: '  %acph = load ptr, ptr %p_acph, align 8';
			add: '  store i64 ' , fixedNargsOrNil printString , ', ptr %acph, align 8' ].
	out addAll: #(
		'  %mc_i1 = ptrtoint ptr %entry to i64'
		'  %rhp = musttail call ghccc i64 @llvmir_send_hot_prim(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_i1, i64 %method)'
		'  ret i64 %rhp'
		'to_call_prim:'
	).
	fixedNargsOrNil ifNotNil: [
		out
			add: '  %p_acpc = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString;
			add: '  %acpc = load ptr, ptr %p_acpc, align 8';
			add: '  store i64 ' , fixedNargsOrNil printString , ', ptr %acpc, align 8' ].
	out addAll: #(
		'  %mc_i2 = ptrtoint ptr %entry to i64'
		'  %rcp = musttail call ghccc i64 @llvmir_thunk_call_prim(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_i2, i64 %method)'
		'  ret i64 %rcp'
	)
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHotPrimAtInto: lines [

	lines addAll: #(
		''
		'chk_at:'
		'  ; 5. primitiveAt / primitiveStringAt (1 arg, installs atCache on opcode 112)'
	).
	lines
		add: '  %p_at = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimAt printString;
		add: '  %at_fn = load i64, ptr %p_at, align 8';
		add: '  %p_sat = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimSat printString;
		add: '  %sat_fn = load i64, ptr %p_sat, align 8'.
	lines addAll: #(
		'  %is_at = icmp eq i64 %pf, %at_fn'
		'  %is_sat = icmp eq i64 %pf, %sat_fn'
		'  %is_any_at = or i1 %is_at, %is_sat'
		'  %at_ok0 = and i1 %is_any_at, %is_ac1'
		'  %at_ok1 = and i1 %at_ok0, %r_is_ptr'
		'  br i1 %at_ok1, label %try_at, label %chk_atput'
		'try_at:'
		'  %at_ix = load i64, ptr %sp, align 8'
		'  %at_ixt = and i64 %at_ix, 7'
		'  %at_smi = icmp eq i64 %at_ixt, 1'
		'  br i1 %at_smi, label %try_at2, label %call_prim, !prof !0'
		'try_at2:'
		'  %arp = inttoptr i64 %rcvr to ptr'
		'  %ahdr = load i32, ptr %arp, align 4'
		'  %afmt0 = lshr i32 %ahdr, 24'
		'  %afmt = and i32 %afmt0, 31'
		'  %ans_p = getelementptr inbounds i8, ptr %arp, i64 7'
		'  %ans8 = load i8, ptr %ans_p, align 1'
		'  %ans_ovf = icmp eq i8 %ans8, -1'
		'  br i1 %ans_ovf, label %at_ovf_ns, label %at_sm_ns, !prof !1'
		'at_ovf_ns:'
		'  %ans_p2 = getelementptr inbounds i8, ptr %arp, i64 -8'
		'  %ans_raw = load i64, ptr %ans_p2, align 8'
		'  %ans_big = and i64 %ans_raw, 72057594037927935'
		'  br label %at_have_ns'
		'at_sm_ns:'
		'  %ans_sm = zext i8 %ans8 to i64'
		'  br label %at_have_ns'
		'at_have_ns:'
		'  %ans = phi i64 [ %ans_big, %at_ovf_ns ], [ %ans_sm, %at_sm_ns ]'
		'  %ai0 = ashr i64 %at_ix, 3'
		'  %ai = sub i64 %ai0, 1'
		'  %is_arr = icmp eq i32 %afmt, 2'
		'  %is_arr_at = and i1 %is_arr, %is_at'
		'  %arr_inb = icmp ult i64 %ai, %ans'
		'  %arr_go = and i1 %is_arr_at, %arr_inb'
		'  br i1 %arr_go, label %do_at_arr, label %try_at_byte'
		'do_at_arr:'
		'  ; Install atCache if opcode == 112 (cannot collide with 2-byte bc_send_ext/super_ext'
		'  ; because 112 & 7 == 0 whereas ac == 1 here requires b & 7 == 1).'
		'  ; Pass 2 shared send thunks rely on this invariant too: %ip is always the exact'
		'  ; address of the send bytecode''s last byte (stored as frame caller_ip & RetMap key).'
		'  %cur_op1 = load i8, ptr %ip, align 1'
		'  %is112_a = icmp eq i8 %cur_op1, 112'
		'  br i1 %is112_a, label %inst_at_arr, label %ld_at_arr'
		'inst_at_arr:'
	).
	lines add: '  %p_ac1 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offAc printString.
	lines addAll: #(
		'  %ac1 = load ptr, ptr %p_ac1, align 8'
		'  %sh1 = lshr i64 %rcvr, 1'
		'  %ix1 = and i64 %sh1, 252'
		'  %bo1 = shl i64 %ix1, 3'
		'  %ce1 = getelementptr inbounds i8, ptr %ac1, i64 %bo1'
		'  %ce1_1 = getelementptr inbounds i8, ptr %ce1, i64 8'
		'  store i64 %rcvr, ptr %ce1_1, align 8'
		'  %ce1_2 = getelementptr inbounds i8, ptr %ce1, i64 16'
		'  store i64 %ans, ptr %ce1_2, align 8'
		'  %ce1_3 = getelementptr inbounds i8, ptr %ce1, i64 24'
		'  store i64 2, ptr %ce1_3, align 8'
		'  %ce1_4 = getelementptr inbounds i8, ptr %ce1, i64 32'
		'  store i64 0, ptr %ce1_4, align 8'
		'  br label %ld_at_arr'
		'ld_at_arr:'
		'  %ai8 = shl i64 %ai, 3'
		'  %aoff = add i64 %ai8, 8'
		'  %aelp = getelementptr inbounds i8, ptr %arp, i64 %aoff'
		'  %av = load i64, ptr %aelp, align 8'
		'  %sp_a = getelementptr inbounds i64, ptr %sp, i64 2'
		'  %ip_a = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %bc_a = load i8, ptr %ip_a, align 1'
		'  %bi_a = zext i8 %bc_a to i64'
		'  %sl_a = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_a'
		'  %fn_a = load ptr, ptr %sl_a, align 8'
		'  %ra = musttail call ghccc i64 %fn_a(ptr %vm, ptr %ip_a, ptr %sp_a, ptr %fp, i64 %av, i64 %method)'
		'  ret i64 %ra'
		''
		'try_at_byte:'
		'  %afmt_hi = and i32 %afmt, -8'
		'  %is_bfmt = icmp eq i32 %afmt_hi, 16'
		'  br i1 %is_bfmt, label %chk_at_b_inb, label %at_fallback'
		'chk_at_b_inb:'
		'  %ans8x = shl i64 %ans, 3'
		'  %afmt_lo = and i32 %afmt, 7'
		'  %afmt_lo64 = zext i32 %afmt_lo to i64'
		'  %blen = sub i64 %ans8x, %afmt_lo64'
		'  %b_inb = icmp ult i64 %ai, %blen'
		'  br i1 %b_inb, label %do_at_byte, label %at_fallback'
		'do_at_byte:'
		'  %cur_op2 = load i8, ptr %ip, align 1'
		'  %is112_b = icmp eq i8 %cur_op2, 112'
		'  br i1 %is112_b, label %inst_at_b, label %ld_at_b'
		'inst_at_b:'
	).
	lines add: '  %p_ac2 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offAc printString.
	lines addAll: #(
		'  %ac2 = load ptr, ptr %p_ac2, align 8'
		'  %sh2 = lshr i64 %rcvr, 1'
		'  %ix2 = and i64 %sh2, 252'
		'  %bo2 = shl i64 %ix2, 3'
		'  %ce2 = getelementptr inbounds i8, ptr %ac2, i64 %bo2'
		'  %ce2_1 = getelementptr inbounds i8, ptr %ce2, i64 8'
		'  store i64 %rcvr, ptr %ce2_1, align 8'
		'  %ce2_2 = getelementptr inbounds i8, ptr %ce2, i64 16'
		'  store i64 %blen, ptr %ce2_2, align 8'
		'  %afmt64 = zext i32 %afmt to i64'
		'  %afmt_c = add i64 %afmt64, 32'
		'  %cfmt = select i1 %is_at, i64 %afmt64, i64 %afmt_c'
		'  %ce2_3 = getelementptr inbounds i8, ptr %ce2, i64 24'
		'  store i64 %cfmt, ptr %ce2_3, align 8'
		'  %ce2_4 = getelementptr inbounds i8, ptr %ce2, i64 32'
		'  store i64 0, ptr %ce2_4, align 8'
		'  br label %ld_at_b'
		'ld_at_b:'
		'  %boff = add i64 %ai, 8'
		'  %belp = getelementptr inbounds i8, ptr %arp, i64 %boff'
		'  %b8 = load i8, ptr %belp, align 1'
		'  %b64 = zext i8 %b8 to i64'
		'  %bsh = shl i64 %b64, 3'
		'  %btag = select i1 %is_at, i64 1, i64 2'
		'  %bv2 = or i64 %bsh, %btag'
		'  %sp_b = getelementptr inbounds i64, ptr %sp, i64 2'
		'  %ip_b = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %bc_b = load i8, ptr %ip_b, align 1'
		'  %bi_b = zext i8 %bc_b to i64'
		'  %sl_b = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_b'
		'  %fn_b = load ptr, ptr %sl_b, align 8'
		'  %rb = musttail call ghccc i64 %fn_b(ptr %vm, ptr %ip_b, ptr %sp_b, ptr %fp, i64 %bv2, i64 %method)'
		'  ret i64 %rb'
		'at_fallback:'
		'  %cur_op3 = load i8, ptr %ip, align 1'
		'  %is112_f = icmp eq i8 %cur_op3, 112'
		'  br i1 %is112_f, label %to_gen, label %call_prim'
	)
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHotPrimAtPutAndTailInto: lines [

	lines addAll: #(
		''
		'chk_atput:'
		'  ; 6. primitiveAtPut / primitiveStringAtPut (2 args, installs atCache on opcode 113)'
	).
	lines
		add: '  %p_ap = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimAtput printString;
		add: '  %ap_fn = load i64, ptr %p_ap, align 8';
		add: '  %p_sap = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimSatput printString;
		add: '  %sap_fn = load i64, ptr %p_sap, align 8'.
	lines addAll: #(
		'  %is_ap = icmp eq i64 %pf, %ap_fn'
		'  %is_sap = icmp eq i64 %pf, %sap_fn'
		'  %is_any_ap = or i1 %is_ap, %is_sap'
		'  %is_ac2 = icmp eq i64 %ac, 2'
		'  %ap_ok0 = and i1 %is_any_ap, %is_ac2'
		'  %ap_ok1 = and i1 %ap_ok0, %r_is_ptr'
		'  br i1 %ap_ok1, label %try_ap, label %call_prim'
		'try_ap:'
		'  %ap_ix_p = getelementptr inbounds i64, ptr %sp, i64 1'
		'  %ap_ix = load i64, ptr %ap_ix_p, align 8'
		'  %ap_v = load i64, ptr %sp, align 8'
		'  %ap_ixt = and i64 %ap_ix, 7'
		'  %ap_smi = icmp eq i64 %ap_ixt, 1'
		'  %prp = inttoptr i64 %rcvr to ptr'
		'  %phdr = load i32, ptr %prp, align 4'
		'  %pimm = and i32 %phdr, 8388608'
		'  %p_mut = icmp eq i32 %pimm, 0'
		'  %ap_ok2 = and i1 %ap_smi, %p_mut'
		'  br i1 %ap_ok2, label %try_ap2, label %call_prim, !prof !0'
		'try_ap2:'
		'  %pfmt0 = lshr i32 %phdr, 24'
		'  %pfmt = and i32 %pfmt0, 31'
		'  %pns_p = getelementptr inbounds i8, ptr %prp, i64 7'
		'  %pns8 = load i8, ptr %pns_p, align 1'
		'  %pns_ovf = icmp eq i8 %pns8, -1'
		'  br i1 %pns_ovf, label %ap_ovf_ns, label %ap_sm_ns, !prof !1'
		'ap_ovf_ns:'
		'  %pns_p2 = getelementptr inbounds i8, ptr %prp, i64 -8'
		'  %pns_raw = load i64, ptr %pns_p2, align 8'
		'  %pns_big = and i64 %pns_raw, 72057594037927935'
		'  br label %ap_have_ns'
		'ap_sm_ns:'
		'  %pns_sm = zext i8 %pns8 to i64'
		'  br label %ap_have_ns'
		'ap_have_ns:'
		'  %pns = phi i64 [ %pns_big, %ap_ovf_ns ], [ %pns_sm, %ap_sm_ns ]'
		'  %pi0 = ashr i64 %ap_ix, 3'
		'  %pi = sub i64 %pi0, 1'
		'  %p_is_arr = icmp eq i32 %pfmt, 2'
		'  %p_arr_ap = and i1 %p_is_arr, %is_ap'
		'  %p_inb = icmp ult i64 %pi, %pns'
		'  %p_arr_go = and i1 %p_arr_ap, %p_inb'
		'  br i1 %p_arr_go, label %ap_arr_wb, label %try_ap_byte'
		'ap_arr_wb:'
		'  ; Write barrier check before storing ap_v into rcvr'
		'  %vtag_ap = and i64 %ap_v, 7'
		'  %v_is_ptr = icmp eq i64 %vtag_ap, 0'
		'  br i1 %v_is_ptr, label %ap_wb_chk, label %do_ap_arr'
		'ap_wb_chk:'
	).
	lines add: '  %p_ps = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPermStart printString.
	lines addAll: #(
		'  %ps_v = load i64, ptr %p_ps, align 8'
		'  %is_pm = icmp uge i64 %rcvr, %ps_v'
		'  br i1 %is_pm, label %ap_fallback, label %ap_wb_chk2, !prof !1'
		'ap_wb_chk2:'
	).
	lines
		add: '  %p_sm = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offSpaceMask printString;
		add: '  %sm_v = load i64, ptr %p_sm, align 8';
		add: '  %p_om = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offOldMask printString;
		add: '  %om_v = load i64, ptr %p_om, align 8';
		add: '  %p_nm = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNewMask printString;
		add: '  %nm_v = load i64, ptr %p_nm, align 8';
		add: '  %p_ns_s = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNewStart printString;
		add: '  %ns_sv = load i64, ptr %p_ns_s, align 8'.
	lines addAll: #(
		'  %rm_ap = and i64 %rcvr, %sm_v'
		'  %vm_ap = and i64 %ap_v, %sm_v'
		'  %c1 = icmp eq i64 %rm_ap, %om_v'
		'  %c2 = icmp eq i64 %vm_ap, %nm_v'
		'  %c3 = icmp uge i64 %ap_v, %ns_sv'
		'  %hr_ap = and i32 %phdr, 536870912'
		'  %c4 = icmp eq i32 %hr_ap, 0'
		'  %ca = and i1 %c1, %c2'
		'  %cb_ = and i1 %c3, %c4'
		'  %need_wb = and i1 %ca, %cb_'
		'  br i1 %need_wb, label %ap_fallback, label %do_ap_arr, !prof !1'
		'do_ap_arr:'
		'  %cur_op4 = load i8, ptr %ip, align 1'
		'  %is113_a = icmp eq i8 %cur_op4, 113'
		'  br i1 %is113_a, label %inst_ap_arr, label %st_ap_arr'
		'inst_ap_arr:'
	).
	lines add: '  %p_ac3 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offAc printString.
	lines addAll: #(
		'  %ac3 = load ptr, ptr %p_ac3, align 8'
		'  %sh3 = lshr i64 %rcvr, 1'
		'  %ix3 = and i64 %sh3, 252'
		'  %bo3 = shl i64 %ix3, 3'
		'  %bo3p = add i64 %bo3, 2048'
		'  %ce3 = getelementptr inbounds i8, ptr %ac3, i64 %bo3p'
		'  %ce3_1 = getelementptr inbounds i8, ptr %ce3, i64 8'
		'  store i64 %rcvr, ptr %ce3_1, align 8'
		'  %ce3_2 = getelementptr inbounds i8, ptr %ce3, i64 16'
		'  store i64 %pns, ptr %ce3_2, align 8'
		'  %ce3_3 = getelementptr inbounds i8, ptr %ce3, i64 24'
		'  store i64 2, ptr %ce3_3, align 8'
		'  %ce3_4 = getelementptr inbounds i8, ptr %ce3, i64 32'
		'  store i64 0, ptr %ce3_4, align 8'
		'  br label %st_ap_arr'
		'st_ap_arr:'
		'  %pi8 = shl i64 %pi, 3'
		'  %poff = add i64 %pi8, 8'
		'  %pelp = getelementptr inbounds i8, ptr %prp, i64 %poff'
		'  store i64 %ap_v, ptr %pelp, align 8'
		'  %sp_p1 = getelementptr inbounds i64, ptr %sp, i64 3'
		'  %ip_p1 = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %bc_p1 = load i8, ptr %ip_p1, align 1'
		'  %bi_p1 = zext i8 %bc_p1 to i64'
		'  %sl_p1 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_p1'
		'  %fn_p1 = load ptr, ptr %sl_p1, align 8'
		'  %rp1_r = musttail call ghccc i64 %fn_p1(ptr %vm, ptr %ip_p1, ptr %sp_p1, ptr %fp, i64 %ap_v, i64 %method)'
		'  ret i64 %rp1_r'
		''
		'try_ap_byte:'
		'  %pfmt_hi = and i32 %pfmt, -8'
		'  %p_bfmt = icmp eq i32 %pfmt_hi, 16'
		'  br i1 %p_bfmt, label %chk_ap_b, label %ap_fallback'
		'chk_ap_b:'
		'  %pns8x = shl i64 %pns, 3'
		'  %pfmt_lo = and i32 %pfmt, 7'
		'  %pfmt_lo64 = zext i32 %pfmt_lo to i64'
		'  %pblen = sub i64 %pns8x, %pfmt_lo64'
		'  %pb_inb = icmp ult i64 %pi, %pblen'
		'  %want_vt = select i1 %is_ap, i64 1, i64 2'
		'  %vt_ap = and i64 %ap_v, 7'
		'  %vt_ok = icmp eq i64 %vt_ap, %want_vt'
		'  %bv_val = lshr i64 %ap_v, 3'
		'  %bv_ok = icmp ult i64 %bv_val, 256'
		'  %pb_ok0 = and i1 %pb_inb, %vt_ok'
		'  %pb_ok = and i1 %pb_ok0, %bv_ok'
		'  br i1 %pb_ok, label %do_ap_byte, label %ap_fallback'
		'do_ap_byte:'
		'  %cur_op5 = load i8, ptr %ip, align 1'
		'  %is113_b = icmp eq i8 %cur_op5, 113'
		'  br i1 %is113_b, label %inst_ap_b, label %st_ap_b'
		'inst_ap_b:'
	).
	lines add: '  %p_ac4 = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offAc printString.
	lines addAll: #(
		'  %ac4 = load ptr, ptr %p_ac4, align 8'
		'  %sh4 = lshr i64 %rcvr, 1'
		'  %ix4 = and i64 %sh4, 252'
		'  %bo4 = shl i64 %ix4, 3'
		'  %bo4p = add i64 %bo4, 2048'
		'  %ce4 = getelementptr inbounds i8, ptr %ac4, i64 %bo4p'
		'  %ce4_1 = getelementptr inbounds i8, ptr %ce4, i64 8'
		'  store i64 %rcvr, ptr %ce4_1, align 8'
		'  %ce4_2 = getelementptr inbounds i8, ptr %ce4, i64 16'
		'  store i64 %pblen, ptr %ce4_2, align 8'
		'  %pfmt64 = zext i32 %pfmt to i64'
		'  %pfmt_c = add i64 %pfmt64, 32'
		'  %pcfmt = select i1 %is_ap, i64 %pfmt64, i64 %pfmt_c'
		'  %ce4_3 = getelementptr inbounds i8, ptr %ce4, i64 24'
		'  store i64 %pcfmt, ptr %ce4_3, align 8'
		'  %ce4_4 = getelementptr inbounds i8, ptr %ce4, i64 32'
		'  store i64 0, ptr %ce4_4, align 8'
		'  br label %st_ap_b'
		'st_ap_b:'
		'  %pboff = add i64 %pi, 8'
		'  %pbelp = getelementptr inbounds i8, ptr %prp, i64 %pboff'
		'  %pb8 = trunc i64 %bv_val to i8'
		'  store i8 %pb8, ptr %pbelp, align 1'
		'  %sp_p2 = getelementptr inbounds i64, ptr %sp, i64 3'
		'  %ip_p2 = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %bc_p2 = load i8, ptr %ip_p2, align 1'
		'  %bi_p2 = zext i8 %bc_p2 to i64'
		'  %sl_p2 = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_p2'
		'  %fn_p2 = load ptr, ptr %sl_p2, align 8'
		'  %rp2_r = musttail call ghccc i64 %fn_p2(ptr %vm, ptr %ip_p2, ptr %sp_p2, ptr %fp, i64 %ap_v, i64 %method)'
		'  ret i64 %rp2_r'
		''
		'ap_fallback:'
		'  %cur_op6 = load i8, ptr %ip, align 1'
		'  %is113_f = icmp eq i8 %cur_op6, 113'
		'  br i1 %is113_f, label %to_gen, label %call_prim'
		''
		'to_gen:'
		'  %rg = musttail call ghccc i64 @llvmir_thunk_generic_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)'
		'  ret i64 %rg'
		''
		'call_prim:'
		'  %rcp = musttail call ghccc i64 @llvmir_thunk_call_prim(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method)'
		'  ret i64 %rcp'
		'}'
	)
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHotPrimHeaderFclClassIdentInto: lines [

	lines addAll: #(
		''
		'; ========================================================================='
		'; Hot Inlined Primitive Dispatch (reached when methodCache hit has pf > 519)'
		'; Expects: %tos = mc_entry_int, *argumentCountPtr = nargs'
		'; ========================================================================='
		'define internal ghccc i64 @llvmir_send_hot_prim(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method) nounwind {'
		'  %mc = inttoptr i64 %mc_int to ptr'
		'  %p_pf = getelementptr inbounds i8, ptr %mc, i64 32'
		'  %pf = load i64, ptr %p_pf, align 8'
	).
	lines add: '  %p_acp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offArgcP printString.
	lines addAll: #(
		'  %acp = load ptr, ptr %p_acp, align 8'
		'  %ac = load i64, ptr %acp, align 8'
		'  %p_rcvr = getelementptr inbounds i64, ptr %sp, i64 %ac'
		'  %rcvr = load i64, ptr %p_rcvr, align 8'
		''
		'  ; Receiver''s actual class tag (important for super sends)'
		'  %rtag0 = and i64 %rcvr, 7'
		'  %rtag_imm = icmp ne i64 %rtag0, 0'
		'  br i1 %rtag_imm, label %have_rtag, label %load_rtag'
		'load_rtag:'
		'  %rptr = inttoptr i64 %rcvr to ptr'
		'  %rh = load i32, ptr %rptr, align 4'
		'  %rci = and i32 %rh, 4194303'
		'  %rci64 = zext i32 %rci to i64'
		'  br label %have_rtag'
		'have_rtag:'
		'  %rtag = phi i64 [ %rtag0, %0 ], [ %rci64, %load_rtag ]'
		''
		'  ; 1. primitiveFullClosureValue'
	).
	lines
		add: '  %p_fcl = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimFcl printString;
		add: '  %fcl = load i64, ptr %p_fcl, align 8';
		add: '  %is_fcl_p = icmp eq i64 %pf, %fcl';
		add: '  %is_fcl_c0 = icmp eq i64 %rtag, 38';
		add: '  %p_ccl = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offCleanClCi printString.
	lines addAll: #(
		'  %ccl32 = load i32, ptr %p_ccl, align 4'
		'  %ccl64 = zext i32 %ccl32 to i64'
		'  %is_ccl_c = icmp eq i64 %rtag, %ccl64'
		'  %is_fcl_c = or i1 %is_fcl_c0, %is_ccl_c'
		'  %is_fcl = and i1 %is_fcl_p, %is_fcl_c'
		'  br i1 %is_fcl, label %do_fcl, label %chk_class'
		'do_fcl:'
		'  %rf = musttail call ghccc i64 @llvmir_activate_closure(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %mc_int, i64 %method)'
		'  ret i64 %rf'
		''
		'chk_class:'
		'  ; 2. primitiveClass (0 args)'
	).
	lines add: '  %p_cls = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimClass printString.
	lines addAll: #(
		'  %cls_fn = load i64, ptr %p_cls, align 8'
		'  %is_cls0 = icmp eq i64 %pf, %cls_fn'
		'  %is_ac0 = icmp eq i64 %ac, 0'
		'  %is_cls = and i1 %is_cls0, %is_ac0'
		'  br i1 %is_cls, label %do_class, label %chk_ident'
		'do_class:'
	).
	lines add: '  %p_hr = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offHiddenRoots printString.
	lines addAll: #(
		'  %hr = load i64, ptr %p_hr, align 8'
		'  %hrp = inttoptr i64 %hr to ptr'
		'  %maj = lshr i64 %rtag, 10'
		'  %maj8 = shl i64 %maj, 3'
		'  %majoff = add i64 %maj8, 8'
		'  %pagep = getelementptr inbounds i8, ptr %hrp, i64 %majoff'
		'  %page = load i64, ptr %pagep, align 8'
		'  %pageptr = inttoptr i64 %page to ptr'
		'  %min = and i64 %rtag, 1023'
		'  %min8 = shl i64 %min, 3'
		'  %minoff = add i64 %min8, 8'
		'  %clsp = getelementptr inbounds i8, ptr %pageptr, i64 %minoff'
		'  %clso = load i64, ptr %clsp, align 8'
		'  %sp_c = getelementptr inbounds i64, ptr %sp, i64 1'
		'  %ip_c = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %bc_c = load i8, ptr %ip_c, align 1'
		'  %bi_c = zext i8 %bc_c to i64'
		'  %sl_c = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_c'
		'  %fn_c = load ptr, ptr %sl_c, align 8'
		'  %rc = musttail call ghccc i64 %fn_c(ptr %vm, ptr %ip_c, ptr %sp_c, ptr %fp, i64 %clso, i64 %method)'
		'  ret i64 %rc'
		''
		'chk_ident:'
		'  ; 3. primitiveIdentical (1 arg)'
	).
	lines add: '  %p_id = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimIdent printString.
	lines addAll: #(
		'  %id_fn = load i64, ptr %p_id, align 8'
		'  %is_id0 = icmp eq i64 %pf, %id_fn'
		'  %is_ac1 = icmp eq i64 %ac, 1'
		'  %is_id = and i1 %is_id0, %is_ac1'
		'  br i1 %is_id, label %do_ident, label %chk_new'
		'do_ident:'
		'  %arg0 = load i64, ptr %sp, align 8'
		'  %atag = and i64 %arg0, 7'
		'  %a_ptr = icmp eq i64 %atag, 0'
		'  br i1 %a_ptr, label %id_chk_fwd, label %id_ok'
		'id_chk_fwd:'
		'  %aptr = inttoptr i64 %arg0 to ptr'
		'  %ah = load i32, ptr %aptr, align 4'
		'  %af = and i32 %ah, 4194295'
		'  %afwd = icmp eq i32 %af, 0'
		'  br i1 %afwd, label %call_prim, label %id_ok, !prof !1'
		'id_ok:'
		'  %eq = icmp eq i64 %arg0, %rcvr'
	).
	lines
		add: '  %p_tv = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offTrue printString;
		add: '  %tv = load i64, ptr %p_tv, align 8';
		add: '  %p_fv = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offFalse printString;
		add: '  %fv = load i64, ptr %p_fv, align 8'.
	lines addAll: #(
		'  %bv = select i1 %eq, i64 %tv, i64 %fv'
		'  %sp_i = getelementptr inbounds i64, ptr %sp, i64 2'
		'  %ip_i = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %bc_i = load i8, ptr %ip_i, align 1'
		'  %bi_i = zext i8 %bc_i to i64'
		'  %sl_i = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_i'
		'  %fn_i = load ptr, ptr %sl_i, align 8'
		'  %ri = musttail call ghccc i64 %fn_i(ptr %vm, ptr %ip_i, ptr %sp_i, ptr %fp, i64 %bv, i64 %method)'
		'  ret i64 %ri'
	)
]

{ #category : 'private - shared runtime sections' }
LLVMPass1SharedRuntimeEmitter class >> emitSendHotPrimNewInto: lines [

	lines addAll: #(
		''
		'chk_new:'
		'  ; 4. primitiveNew (0 args, fixed-size pointer object in eden)'
	).
	lines add: '  %p_new = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offPrimNew printString.
	lines addAll: #(
		'  %new_fn = load i64, ptr %p_new, align 8'
		'  %is_new0 = icmp eq i64 %pf, %new_fn'
		'  %is_new1 = and i1 %is_new0, %is_ac0'
		'  %r_is_ptr = icmp eq i64 %rtag0, 0'
		'  %is_new = and i1 %is_new1, %r_is_ptr'
		'  br i1 %is_new, label %try_new, label %chk_at'
		'try_new:'
		'  %nrp = inttoptr i64 %rcvr to ptr'
		'  %nr_hdr = load i32, ptr %nrp, align 4'
		'  %nr_fmt0 = lshr i32 %nr_hdr, 24'
		'  %nr_fmt = and i32 %nr_fmt0, 31'
		'  %nr_is_ptr = icmp ule i32 %nr_fmt, 5'
		'  %n_ns_p = getelementptr inbounds i8, ptr %nrp, i64 7'
		'  %n_ns = load i8, ptr %n_ns_p, align 1'
		'  %n_ns_ok0 = icmp ugt i8 %n_ns, 2'
		'  %n_ns_ok = and i1 %nr_is_ptr, %n_ns_ok0'
		'  br i1 %n_ns_ok, label %try_new2, label %call_prim, !prof !0'
		'try_new2:'
		'  %p_spec = getelementptr inbounds i8, ptr %nrp, i64 24'
		'  %spec = load i64, ptr %p_spec, align 8'
		'  %spec_t = and i64 %spec, 7'
		'  %spec_smi = icmp eq i64 %spec_t, 1'
		'  %p_ci = getelementptr inbounds i8, ptr %nrp, i64 4'
		'  %ci_raw = load i32, ptr %p_ci, align 4'
		'  %ci_new = and i32 %ci_raw, 4194303'
		'  %ci_nz = icmp ne i32 %ci_new, 0'
		'  %sp_fmt0 = lshr i64 %spec, 19'
		'  %sp_fmt = and i64 %sp_fmt0, 31'
		'  %sp_ok = icmp ule i64 %sp_fmt, 1'
		'  %n_f0 = lshr i64 %spec, 3'
		'  %n_f = and i64 %n_f0, 65535'
		'  %n_small = icmp ult i64 %n_f, 64'
		'  %ok1 = and i1 %spec_smi, %ci_nz'
		'  %ok2 = and i1 %sp_ok, %n_small'
		'  %ok_all = and i1 %ok1, %ok2'
		'  br i1 %ok_all, label %try_new_cls, label %call_prim, !prof !0'
		'try_new_cls:'
		'  ; Verify rcvr is actually registered in Spur classTable at ci_new'
	).
	lines add: '  %p_hrn = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offHiddenRoots printString.
	lines addAll: #(
		'  %hrn = load i64, ptr %p_hrn, align 8'
		'  %hrnp = inttoptr i64 %hrn to ptr'
		'  %ci64 = zext i32 %ci_new to i64'
		'  %nmaj = lshr i64 %ci64, 10'
		'  %nmaj8 = shl i64 %nmaj, 3'
		'  %nmajoff = add i64 %nmaj8, 8'
		'  %npagep = getelementptr inbounds i8, ptr %hrnp, i64 %nmajoff'
		'  %npage = load i64, ptr %npagep, align 8'
	).
	lines add: '  %p_nilc = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNil printString.
	lines addAll: #(
		'  %nilc = load i64, ptr %p_nilc, align 8'
		'  %npage_ok = icmp ne i64 %npage, %nilc'
		'  br i1 %npage_ok, label %try_new_cls2, label %call_prim, !prof !0'
		'try_new_cls2:'
		'  %npageptr = inttoptr i64 %npage to ptr'
		'  %nmin = and i64 %ci64, 1023'
		'  %nmin8 = shl i64 %nmin, 3'
		'  %nminoff = add i64 %nmin8, 8'
		'  %nclsp = getelementptr inbounds i8, ptr %npageptr, i64 %nminoff'
		'  %ncls = load i64, ptr %nclsp, align 8'
		'  %cls_match = icmp eq i64 %ncls, %rcvr'
		'  br i1 %cls_match, label %try_new3, label %call_prim, !prof !0'
		'try_new3:'
		'  %n_nz = icmp ne i64 %n_f, 0'
		'  %n_alloc = select i1 %n_nz, i64 %n_f, i64 1'
		'  %by0 = shl i64 %n_alloc, 3'
		'  %by = add i64 %by0, 8'
	).
	lines
		add: '  %p_fsp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offFreeStartP printString;
		add: '  %fsp = load ptr, ptr %p_fsp, align 8';
		add: '  %fs = load i64, ptr %fsp, align 8';
		add: '  %p_stp = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offScavThrP printString.
	lines addAll: #(
		'  %stp = load ptr, ptr %p_stp, align 8'
		'  %st = load i64, ptr %stp, align 8'
		'  %nfs = add i64 %fs, %by'
		'  %fits = icmp ule i64 %nfs, %st'
		'  br i1 %fits, label %do_new, label %call_prim, !prof !0'
		'do_new:'
		'  store i64 %nfs, ptr %fsp, align 8'
		'  %objp = inttoptr i64 %fs to ptr'
		'  %h_ns = shl i64 %n_f, 56'
		'  %h_fmt = shl i64 %sp_fmt, 24'
		'  %h_ci = zext i32 %ci_new to i64'
		'  %h0 = or i64 %h_ns, %h_fmt'
		'  %h1 = or i64 %h0, %h_ci'
		'  store i64 %h1, ptr %objp, align 8'
		'  %has_f = icmp ne i64 %n_f, 0'
		'  br i1 %has_f, label %new_loop_pre, label %new_done'
		'new_loop_pre:'
	).
	lines add: '  %p_niln = getelementptr inbounds i8, ptr %vm, i64 ' , LLVMHotStateOffsets offNil printString.
	lines addAll: #(
		'  %niln = load i64, ptr %p_niln, align 8'
		'  br label %new_loop'
		'new_loop:'
		'  %nli = phi i64 [ 0, %new_loop_pre ], [ %nli_next, %new_loop ]'
		'  %nli8 = shl i64 %nli, 3'
		'  %nloff = add i64 %nli8, 8'
		'  %nlp = getelementptr inbounds i8, ptr %objp, i64 %nloff'
		'  store i64 %niln, ptr %nlp, align 8'
		'  %nli_next = add nuw nsw i64 %nli, 1'
		'  %nl_done = icmp eq i64 %nli_next, %n_f'
		'  br i1 %nl_done, label %new_done, label %new_loop'
		'new_done:'
		'  %sp_n = getelementptr inbounds i64, ptr %sp, i64 1'
		'  %ip_n = getelementptr inbounds i8, ptr %ip, i64 1'
		'  %bc_n = load i8, ptr %ip_n, align 1'
		'  %bi_n = zext i8 %bc_n to i64'
		'  %sl_n = getelementptr inbounds [256 x ptr], ptr @vm_dispatch_s1, i64 0, i64 %bi_n'
		'  %fn_n = load ptr, ptr %sl_n, align 8'
		'  %rn = musttail call ghccc i64 %fn_n(ptr %vm, ptr %ip_n, ptr %sp_n, ptr %fp, i64 %fs, i64 %method)'
		'  ret i64 %rn'
	)
]

{ #category : 'accessing' }
LLVMPass1SharedRuntimeEmitter class >> jitExportedSharedFunctionNames [
	"Answer `JIT_EXPORTED_SHARED_FNS` as an Array of String in exact order."

	^ LLVMPass1JitBridgeRuntimeEmitter jitExportedSharedFunctionNames
]

{ #category : 'emitting' }
LLVMPass1SharedRuntimeEmitter class >> sharedRuntimeIr [
	"Answer the exact `SHARED_RUNTIME_IR` string from the former Python tool `lower_pass1.py`."

	| lines |
	lines := OrderedCollection new: 1220.
	lines add: ''.
	self
		emitExternalRuntimeDeclarationsInto: lines;
		emitColdGenericOverflowEventsReturnThunksInto: lines;
		emitColdArithFloatMarryContextThunksInto: lines;
		emitColdSendPrimExecThunksInto: lines;
		emitCompareAndBranchHelpersInto: lines;
		emitActivateClosureInto: lines;
		emitClosureValueHelpersInto: lines;
		emitSendHotPrimHeaderFclClassIdentInto: lines;
		emitSendHotPrimNewInto: lines;
		emitSendHotPrimAtInto: lines;
		emitSendHotPrimAtPutAndTailInto: lines.
	lines add: ''.
	^ String lf join: lines
]

{ #category : 'emitting' }
LLVMPass1SharedRuntimeEmitter class >> sharedRuntimeIrWithJIT: jitBoolean [
	"Answer `SHARED_RUNTIME_IR` (when jitBoolean is false) or
	 `transform_shared_runtime_for_jit(SHARED_RUNTIME_IR)` (when jitBoolean is true)."

	^ jitBoolean
		  ifTrue: [ self transformSharedRuntimeForJIT: self sharedRuntimeIr ]
		  ifFalse: [ self sharedRuntimeIr ]
]

{ #category : 'transforming' }
LLVMPass1SharedRuntimeEmitter class >> transformSharedRuntimeForJIT: irString [
	"Pure-Smalltalk port of `transform_shared_runtime_for_jit(ir)` from the former lower_pass1.py."

	^ LLVMPass1JitBridgeRuntimeEmitter transformSharedRuntimeForJIT: irString
]

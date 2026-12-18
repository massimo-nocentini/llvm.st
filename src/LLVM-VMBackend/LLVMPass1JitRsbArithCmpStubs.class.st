"
Modular helper emitting Pass 1 direct hardware-RSB PIC numeric, bitwise,
float/character conversion, ordered comparison, and object-identity primitive
stubs (`@llvmir_jit_prim_*`) across `x86_64` (`ghccc`) and `aarch64`
(`preserve_nonecc`).
"
Class {
	#name : 'LLVMPass1JitRsbArithCmpStubs',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'emitting - arithmetic' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimAddSubNamed: pname intrinsic: intr callingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_prim_' , pname
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %rcvr, %arg';
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %do_op, label %slow, !prof !0';
		add: 'do_op:';
		add: '  %a0 = add i64 %arg, -1';
		add: '  %ov = call { i64, i1 } ' , intr , '(i64 %rcvr, i64 %a0)';
		add: '  %res = extractvalue { i64, i1 } %ov, 0';
		add: '  %ovf = extractvalue { i64, i1 } %ov, 1';
		add: '  br i1 %ovf, label %slow, label %done, !prof !1';
		add: 'done:';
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

{ #category : 'emitting - conversion' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimAsCharCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_as_char(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %at = and i64 %arg, 1';
		add: '  %a_smi = icmp ne i64 %at, 0';
		add: '  br i1 %a_smi, label %chk_rng, label %slow, !prof !0';
		add: 'chk_rng:';
		add: '  %code = ashr i64 %arg, 3';
		add: '  %ok = icmp ule i64 %code, 1073741823';
		add: '  br i1 %ok, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %res = xor i64 %arg, 3';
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

{ #category : 'emitting - conversion' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimAsFloatCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_as_float(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %is_smi = and i64 %rcvr, 1';
		add: '  %ok = icmp ne i64 %is_smi, 0';
		add: '  br i1 %ok, label %conv, label %slow, !prof !0';
		add: 'conv:';
		add: '  %iv = ashr i64 %rcvr, 3';
		add: '  %dv = sitofp i64 %iv to double';
		add: '  %bits = bitcast double %dv to i64';
		add: '  %lo = shl i64 %bits, 1';
		add: '  %hi = lshr i64 %bits, 63';
		add: '  %rot = or i64 %lo, %hi';
		add: '  %is_zero = icmp ule i64 %rot, 1';
		add: '  br i1 %is_zero, label %ret_z, label %non_zero, !prof !1';
		add: 'ret_z:';
		add: '  %rz0 = shl i64 %rot, 3';
		add: '  %rz = or i64 %rz0, 4'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%sp'
		res: '%rz'
		tag: '_z'
		retAsm: retAsm
		to: lines.
	lines
		add: 'non_zero:';
		add: '  %rot2 = sub i64 %rot, 8070450532247928832';
		add: '  %chk = add i64 %rot2, -2';
		add: '  %fits = icmp ult i64 %chk, 2305843009213693950';
		add: '  br i1 %fits, label %ret_f, label %slow, !prof !0';
		add: 'ret_f:';
		add: '  %rf0 = shl i64 %rot2, 3';
		add: '  %rf = or i64 %rf0, 4'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%sp'
		res: '%rf'
		tag: '_f'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 0
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - bitwise' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimBitShiftCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_bitshift(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %rcvr, %arg';
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %chk_dir, label %slow, !prof !0';
		add: 'chk_dir:';
		add: '  %n = ashr i64 %arg, 3';
		add: '  %v = ashr i64 %rcvr, 3';
		add: '  %is_neg = icmp slt i64 %n, 0';
		add: '  br i1 %is_neg, label %shr_path, label %shl_path';
		add: 'shr_path:';
		add: '  %neg_ok = icmp sge i64 %n, -61';
		add: '  br i1 %neg_ok, label %do_shr, label %slow, !prof !0';
		add: 'do_shr:';
		add: '  %nn = sub i64 0, %n';
		add: '  %rv = ashr i64 %v, %nn';
		add: '  %rsh = shl i64 %rv, 3';
		add: '  %res_r = or i64 %rsh, 1';
		add: '  %nsp_r = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_r'
		res: '%res_r'
		tag: '_r'
		retAsm: retAsm
		to: lines.
	lines
		add: 'shl_path:';
		add: '  %pos_ok = icmp sle i64 %n, 60';
		add: '  br i1 %pos_ok, label %do_shl, label %slow, !prof !0';
		add: 'do_shl:';
		add: '  %sv = shl i64 %v, %n';
		add: '  %back = ashr i64 %sv, %n';
		add: '  %no_ov1 = icmp eq i64 %back, %v';
		add: '  %top = lshr i64 %sv, 60';
		add: '  %top1 = add i64 %top, 1';
		add: '  %topm = and i64 %top1, 15';
		add: '  %no_ov2 = icmp ule i64 %topm, 1';
		add: '  %no_ov = and i1 %no_ov1, %no_ov2';
		add: '  br i1 %no_ov, label %ret_shl, label %slow, !prof !0';
		add: 'ret_shl:';
		add: '  %ssh = shl i64 %sv, 3';
		add: '  %res_l = or i64 %ssh, 1';
		add: '  %nsp_l = getelementptr inbounds i64, ptr %sp, i64 2'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%nsp_l'
		res: '%res_l'
		tag: '_l'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 1
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - bitwise' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimBitXorCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_bitxor(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %rcvr, %arg';
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %xr = xor i64 %rcvr, %arg';
		add: '  %res = or i64 %xr, 1';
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

{ #category : 'emitting - bitwise' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimBitwiseNamed: pname op: op callingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_prim_' , pname
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %rcvr, %arg';
		add: '  %smi = and i64 %both, 1';
		add: '  %ok_smi = icmp ne i64 %smi, 0';
		add: '  %comb = or i64 %rcvr, %arg';
		add: '  %nonneg = icmp sge i64 %comb, 0';
		add: '  %ok = and i1 %ok_smi, %nonneg';
		add: '  br i1 %ok, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %res = ' , op , ' i64 %rcvr, %arg';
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

{ #category : 'emitting - comparison' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimCompareNamed: pname predicate: pred callingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_prim_' , pname
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %rcvr, %arg';
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %c = icmp ' , pred , ' i64 %rcvr, %arg';
		add: '  %p_t = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offTrue printString;
		add: '  %tv = load i64, ptr %p_t, align 8';
		add: '  %p_f = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offFalse printString;
		add: '  %fv = load i64, ptr %p_f, align 8';
		add: '  %res = select i1 %c, i64 %tv, i64 %fv';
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

{ #category : 'emitting - arithmetic' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimDivModNamed: pname divOp: divOp callingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_prim_' , pname
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %rcvr, %arg';
		add: '  %smi = and i64 %both, 1';
		add: '  %ok_s = icmp ne i64 %smi, 0';
		add: '  %ok_a = icmp sgt i64 %arg, 1';
		add: '  %ok_r = icmp sgt i64 %rcvr, 0';
		add: '  %ok1 = and i1 %ok_s, %ok_a';
		add: '  %ok = and i1 %ok1, %ok_r';
		add: '  br i1 %ok, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %rv = lshr i64 %rcvr, 3';
		add: '  %av = lshr i64 %arg, 3';
		add: '  %q = ' , divOp , ' i64 %rv, %av';
		add: '  %qsh = shl i64 %q, 3';
		add: '  %res = or i64 %qsh, 1';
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

{ #category : 'emitting - arithmetic' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimHashMultiplyCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_hash_multiply(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %is_smi = and i64 %rcvr, 1';
		add: '  %ok = icmp ne i64 %is_smi, 0';
		add: '  br i1 %ok, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %v = ashr i64 %rcvr, 3';
		add: '  %m = mul i64 %v, 1664525';
		add: '  %m28 = and i64 %m, 268435455';
		add: '  %sh = shl i64 %m28, 3';
		add: '  %res = or i64 %sh, 1'.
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

{ #category : 'emitting - comparison' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimIdentityNamed: pname predicate: pred callingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc , ' i64 @llvmir_jit_prim_' , pname
			, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %at = and i64 %arg, 7';
		add: '  %a_ptr = icmp eq i64 %at, 0';
		add: '  br i1 %a_ptr, label %chk_fwd, label %fast';
		add: 'chk_fwd:';
		add: '  %ap = inttoptr i64 %arg to ptr';
		add: '  %ah = load i32, ptr %ap, align 4';
		add: '  %af = and i32 %ah, 4194295';
		add: '  %afwd = icmp eq i32 %af, 0';
		add: '  br i1 %afwd, label %slow, label %fast, !prof !1';
		add: 'fast:';
		add: '  %c = icmp ' , pred , ' i64 %rcvr, %arg';
		add: '  %p_t = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offTrue printString;
		add: '  %tv = load i64, ptr %p_t, align 8';
		add: '  %p_f = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offFalse printString;
		add: '  %fv = load i64, ptr %p_f, align 8';
		add: '  %res = select i1 %c, i64 %tv, i64 %fv';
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

{ #category : 'emitting - conversion' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimImmAsIntCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_imm_as_int(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %t = and i64 %rcvr, 7';
		add: '  %is_ch = icmp eq i64 %t, 2';
		add: '  br i1 %is_ch, label %do_ch, label %chk_smi, !prof !0';
		add: 'do_ch:';
		add: '  %res_ch = xor i64 %rcvr, 3'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%sp'
		res: '%res_ch'
		tag: '_ch'
		retAsm: retAsm
		to: lines.
	lines
		add: 'chk_smi:';
		add: '  %is_smi = icmp eq i64 %t, 1';
		add: '  br i1 %is_smi, label %do_smi, label %slow, !prof !0';
		add: 'do_smi:'.
	LLVMPass1JitRsbStubsEmitter
		appendRsbRetSp: '%sp'
		res: '%rcvr'
		tag: '_smi'
		retAsm: retAsm
		to: lines.
	lines add: 'slow:'.
	LLVMPass1JitRsbStubsEmitter
		appendTailFallbackNargs: 0
		callingConvention: cc
		to: lines.
	lines add: '}'
]

{ #category : 'emitting - arithmetic' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimMulCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_mul(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %arg = load i64, ptr %sp, align 8';
		add: '  %both = and i64 %rcvr, %arg';
		add: '  %smi = and i64 %both, 1';
		add: '  %ok = icmp ne i64 %smi, 0';
		add: '  br i1 %ok, label %do_mul, label %slow, !prof !0';
		add: 'do_mul:';
		add: '  %rv = ashr i64 %rcvr, 3';
		add: '  %av = ashr i64 %arg, 3';
		add: '  %rv32 = trunc i64 %rv to i32';
		add: '  %rv_e = sext i32 %rv32 to i64';
		add: '  %av32 = trunc i64 %av to i32';
		add: '  %av_e = sext i32 %av32 to i64';
		add: '  %c1 = icmp eq i64 %rv, %rv_e';
		add: '  %c2 = icmp eq i64 %av, %av_e';
		add: '  %c12 = and i1 %c1, %c2';
		add: '  br i1 %c12, label %mul_chk, label %slow, !prof !0';
		add: 'mul_chk:';
		add: '  %prod = mul nsw i64 %rv, %av';
		add: '  %top = lshr i64 %prod, 60';
		add: '  %top1 = add i64 %top, 1';
		add: '  %topm = and i64 %top1, 15';
		add: '  %fits = icmp ule i64 %topm, 1';
		add: '  br i1 %fits, label %done, label %slow, !prof !0';
		add: 'done:';
		add: '  %psh = shl i64 %prod, 3';
		add: '  %res = or i64 %psh, 1';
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

{ #category : 'emitting - conversion' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimSmiAsCharCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_smi_as_char(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %rt = and i64 %rcvr, 1';
		add: '  %r_smi = icmp ne i64 %rt, 0';
		add: '  br i1 %r_smi, label %chk_rng, label %slow, !prof !0';
		add: 'chk_rng:';
		add: '  %code = ashr i64 %rcvr, 3';
		add: '  %ok = icmp ule i64 %code, 1073741823';
		add: '  br i1 %ok, label %fast, label %slow, !prof !0';
		add: 'fast:';
		add: '  %res = xor i64 %rcvr, 3'.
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

{ #category : 'emitting - conversion' }
LLVMPass1JitRsbArithCmpStubs class >> emitPrimTruncatedCallingConvention: cc retAsm: retAsm into: lines [

	lines
		add: '';
		add: 'define dso_local ' , cc
			, ' i64 @llvmir_jit_prim_truncated(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %rcvr, i64 %callee_m) nounwind "no-builtins" {';
		add: '  %tag = and i64 %rcvr, 7';
		add: '  %is_sf = icmp eq i64 %tag, 4';
		add: '  br i1 %is_sf, label %decode, label %slow, !prof !0';
		add: 'decode:';
		add: '  %rot0 = lshr i64 %rcvr, 3';
		add: '  %nz = icmp ugt i64 %rot0, 1';
		add: '  %adj = add i64 %rot0, 8070450532247928832';
		add: '  %rot1 = select i1 %nz, i64 %adj, i64 %rot0';
		add: '  %lo = lshr i64 %rot1, 1';
		add: '  %hi = shl i64 %rot1, 63';
		add: '  %bits = or i64 %lo, %hi';
		add: '  %d = bitcast i64 %bits to double';
		add: '  %ge_min = fcmp oge double %d, -1.152921504606846976e+18';
		add: '  %le_max = fcmp olt double %d, 1.152921504606846976e+18';
		add: '  %in_rng = and i1 %ge_min, %le_max';
		add: '  br i1 %in_rng, label %done, label %slow, !prof !0';
		add: 'done:';
		add: '  %iv = fptosi double %d to i64';
		add: '  %s0 = shl i64 %iv, 3';
		add: '  %res = or i64 %s0, 1'.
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

"
I emit the shared Pass-3 module-internal closure execution and leaf-block evaluation helpers onto an `LLVMModule`:
- `@llvmir_aot_exec_closure`: compact SistaV1 `FullBlockClosure` / `CleanBlockClosure` runner (`0..2` args, `<= 28`-byte blocks) pushing a real `StackInterpreter` `StackPage` frame, dispatching sends via `@orc_send_probe`, and unwinding cleanly via `@llvmir_rt_generic` (returning `7` on post-push bailout or `15` on pre-push decline);
- `@llvmir_aot_scan_leaf`: verifies pure/atomic-store forward leaf closures (`<= 44` bytes, `<= 4` temps, rejecting `(253, 94)`);
- `@llvmir_aot_eval_leaf`: zero-frame leaf block evaluator with Pattern-1 (`acc + x`) and Pattern-2 (`s := s + i/v`) fast paths.

All three helpers satisfy `pharo-vm/src/llvmir/tools/verify_ir.py --mode pass3-aot` (including `--mutate-real`), support `hasJit` / non-JIT / `wasm64` (`address32` true/false), and emit zero `nounwind` attributes on WebAssembly.
"
Class {
	#name : 'LLVMAOTSharedClosureHelpers',
	#superclass : 'Object',
	#instVars : [
		'module',
		'layout',
		'function',
		'currentBlock',
		'tempCounter',
		'likelyId',
		'unlikelyId'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'constants' }
LLVMAOTSharedClosureHelpers class >> aotDeclineSentinel [

	^ 15
]

{ #category : 'public' }
LLVMAOTSharedClosureHelpers class >> emitEvalLeafOn: anLLVMModule layout: aTargetLayout [

	(self findFunctionNamed: 'llvmir_aot_eval_leaf' in: anLLVMModule) ifNotNil: [ :fn |
		^ fn ].
	^ (self onModule: anLLVMModule layout: aTargetLayout) emitEvalLeafFunction
]

{ #category : 'public' }
LLVMAOTSharedClosureHelpers class >> emitExecClosureOn: anLLVMModule layout: aTargetLayout [

	(self findFunctionNamed: 'llvmir_aot_exec_closure' in: anLLVMModule) ifNotNil: [ :fn |
		^ fn ].
	^ (self onModule: anLLVMModule layout: aTargetLayout) emitExecClosureFunction
]

{ #category : 'public' }
LLVMAOTSharedClosureHelpers class >> emitScanLeafOn: anLLVMModule layout: aTargetLayout [

	(self findFunctionNamed: 'llvmir_aot_scan_leaf' in: anLLVMModule) ifNotNil: [ :fn |
		^ fn ].
	^ (self onModule: anLLVMModule layout: aTargetLayout) emitScanLeafFunction
]

{ #category : 'public' }
LLVMAOTSharedClosureHelpers class >> emitSharedHelpersOn: anLLVMModule layout: aTargetLayout [
	"Idempotently emit `@llvmir_aot_exec_closure`, `@llvmir_aot_scan_leaf`, and `@llvmir_aot_eval_leaf` onto `anLLVMModule`."

	| emitter |
	emitter := self onModule: anLLVMModule layout: aTargetLayout.
	(self findFunctionNamed: 'llvmir_aot_exec_closure' in: anLLVMModule) ifNil: [
		emitter emitExecClosureFunction ].
	(self findFunctionNamed: 'llvmir_aot_scan_leaf' in: anLLVMModule) ifNil: [
		emitter emitScanLeafFunction ].
	(self findFunctionNamed: 'llvmir_aot_eval_leaf' in: anLLVMModule) ifNil: [
		emitter emitEvalLeafFunction ].
	^ anLLVMModule
]

{ #category : 'private' }
LLVMAOTSharedClosureHelpers class >> findFunctionNamed: aNameString in: anLLVMModule [

	^ anLLVMModule functions
		  detect: [ :f | f name = aNameString ]
		  ifNone: [ nil ]
]

{ #category : 'instance creation' }
LLVMAOTSharedClosureHelpers class >> onModule: anLLVMModule layout: aTargetLayout [

	^ self new
		  initializeModule: anLLVMModule
		  layout: (aTargetLayout ifNil: [ LLVMTargetLayout defaultOffline ]);
		  yourself
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> beginBlock: aLabelString [

	currentBlock := function appendBlock: aLabelString.
	^ currentBlock
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> coldAttributes [

	^ self isWasm
		  ifTrue: [ 'cold noinline' ]
		  ifFalse: [ 'cold noinline nounwind' ]
]

{ #category : 'private - declarations' }
LLVMAOTSharedClosureHelpers >> declareOverflowIntrinsics [

	| ovType |
	ovType := LLVMType struct: {
			          LLVMType i64.
			          LLVMType i1 }.
	#( 'llvm.sadd.with.overflow.i64' 'llvm.ssub.with.overflow.i64' 'llvm.smul.with.overflow.i64' )
		do: [ :intrName |
			module
				declareFunction: intrName
				returnType: ovType
				paramTypes: {
						LLVMType i64.
						LLVMType i64 } ]
]

{ #category : 'private - declarations' }
LLVMAOTSharedClosureHelpers >> declareRuntimeDependenciesForExecClosure [

	self declareOverflowIntrinsics.
	module
		declareFunction: 'llvmir_rt_generic'
		returnType: LLVMType void
		paramTypes: {
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType ptr.
				LLVMType i64 }
		attributes: self coldAttributes.
	self isWasm ifTrue: [
		module
			declareExternalGlobal: 'ioHeartbeatPollCountdown'
			type: LLVMType i32
			align: 4 ].
	LLVMAOTArithmeticAndSendEmitter ensureSendProbeOn: module layout: layout
]

{ #category : 'private - eval leaf' }
LLVMAOTSharedClosureHelpers >> emitEvalLeafBinaryOps [

	self beginBlock: 'g_add'.
	self ins: '%ga_d1 = add nsw i32 %d, -1'.
	self ins: '%ga_d2 = add nsw i32 %d, -2'.
	self ins: '%ga_p1 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %ga_d1'.
	self ins: '%ga_p2 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %ga_d2'.
	self ins: '%ga_r = load i64, ptr %ga_p1, align 8'.
	self ins: '%ga_l = load i64, ptr %ga_p2, align 8'.
	self ins: '%ga_b = and i64 %ga_l, %ga_r'.
	self ins: '%ga_s = and i64 %ga_b, 1'.
	self ins: '%ga_ok = icmp ne i64 %ga_s, 0'.
	self term: 'br i1 %ga_ok, label %g_add_do, label %decline' , self likelySuffix.
	self beginBlock: 'g_add_do'.
	self ins: '%ga_r0 = add i64 %ga_r, -1'.
	self ins: '%ga_ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %ga_l, i64 %ga_r0)'.
	self ins: '%ga_res = extractvalue { i64, i1 } %ga_ov, 0'.
	self ins: '%ga_fl = extractvalue { i64, i1 } %ga_ov, 1'.
	self term: 'br i1 %ga_fl, label %decline, label %g_bin' , self unlikelySuffix.

	self beginBlock: 'g_sub'.
	self ins: '%gs_d1 = add nsw i32 %d, -1'.
	self ins: '%gs_d2 = add nsw i32 %d, -2'.
	self ins: '%gs_p1 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gs_d1'.
	self ins: '%gs_p2 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gs_d2'.
	self ins: '%gs_r = load i64, ptr %gs_p1, align 8'.
	self ins: '%gs_l = load i64, ptr %gs_p2, align 8'.
	self ins: '%gs_b = and i64 %gs_l, %gs_r'.
	self ins: '%gs_s = and i64 %gs_b, 1'.
	self ins: '%gs_ok = icmp ne i64 %gs_s, 0'.
	self term: 'br i1 %gs_ok, label %g_sub_do, label %decline' , self likelySuffix.
	self beginBlock: 'g_sub_do'.
	self ins: '%gs_r0 = add i64 %gs_r, -1'.
	self ins: '%gs_ov = call { i64, i1 } @llvm.ssub.with.overflow.i64(i64 %gs_l, i64 %gs_r0)'.
	self ins: '%gs_res = extractvalue { i64, i1 } %gs_ov, 0'.
	self ins: '%gs_fl = extractvalue { i64, i1 } %gs_ov, 1'.
	self term: 'br i1 %gs_fl, label %decline, label %g_bin' , self unlikelySuffix.

	self beginBlock: 'g_mul'.
	self ins: '%gm_d1 = add nsw i32 %d, -1'.
	self ins: '%gm_d2 = add nsw i32 %d, -2'.
	self ins: '%gm_p1 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gm_d1'.
	self ins: '%gm_p2 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gm_d2'.
	self ins: '%gm_r = load i64, ptr %gm_p1, align 8'.
	self ins: '%gm_l = load i64, ptr %gm_p2, align 8'.
	self ins: '%gm_b = and i64 %gm_l, %gm_r'.
	self ins: '%gm_s = and i64 %gm_b, 1'.
	self ins: '%gm_ok = icmp ne i64 %gm_s, 0'.
	self term: 'br i1 %gm_ok, label %g_mul_do, label %decline' , self likelySuffix.
	self beginBlock: 'g_mul_do'.
	self ins: '%gm_lv = ashr i64 %gm_l, 3'.
	self ins: '%gm_rv = ashr i64 %gm_r, 3'.
	self ins: '%gm_ov = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %gm_lv, i64 %gm_rv)'.
	self ins: '%gm_p = extractvalue { i64, i1 } %gm_ov, 0'.
	self ins: '%gm_f0 = extractvalue { i64, i1 } %gm_ov, 1'.
	self ins: '%gm_hi = ashr i64 %gm_p, 60'.
	self ins: '%gm_hi1 = add i64 %gm_hi, 1'.
	self ins: '%gm_f1 = icmp ugt i64 %gm_hi1, 1'.
	self ins: '%gm_fl = or i1 %gm_f0, %gm_f1'.
	self ins: '%gm_sh = shl i64 %gm_p, 3'.
	self ins: '%gm_res = or i64 %gm_sh, 1'.
	self term: 'br i1 %gm_fl, label %decline, label %g_bin' , self unlikelySuffix.

	self emitEvalLeafBitwiseCmpAndIdentOps
]

{ #category : 'private - eval leaf' }
LLVMAOTSharedClosureHelpers >> emitEvalLeafBitwiseCmpAndIdentOps [

	| gidlA gidlH gidrA gidrH |
	self beginBlock: 'g_band'.
	self ins: '%gba_d1 = add nsw i32 %d, -1'.
	self ins: '%gba_d2 = add nsw i32 %d, -2'.
	self ins: '%gba_p1 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gba_d1'.
	self ins: '%gba_p2 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gba_d2'.
	self ins: '%gba_r = load i64, ptr %gba_p1, align 8'.
	self ins: '%gba_l = load i64, ptr %gba_p2, align 8'.
	self ins: '%gba_res = and i64 %gba_l, %gba_r'.
	self ins: '%gba_s = and i64 %gba_res, 1'.
	self ins: '%gba_ok = icmp ne i64 %gba_s, 0'.
	self term: 'br i1 %gba_ok, label %g_bin, label %decline' , self likelySuffix.

	self beginBlock: 'g_bor'.
	self ins: '%gbo_d1 = add nsw i32 %d, -1'.
	self ins: '%gbo_d2 = add nsw i32 %d, -2'.
	self ins: '%gbo_p1 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gbo_d1'.
	self ins: '%gbo_p2 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gbo_d2'.
	self ins: '%gbo_r = load i64, ptr %gbo_p1, align 8'.
	self ins: '%gbo_l = load i64, ptr %gbo_p2, align 8'.
	self ins: '%gbo_b = and i64 %gbo_l, %gbo_r'.
	self ins: '%gbo_s = and i64 %gbo_b, 1'.
	self ins: '%gbo_ok = icmp ne i64 %gbo_s, 0'.
	self ins: '%gbo_res = or i64 %gbo_l, %gbo_r'.
	self term: 'br i1 %gbo_ok, label %g_bin, label %decline' , self likelySuffix.

	self beginBlock: 'g_cmp'.
	self ins: '%gc_d1 = add nsw i32 %d, -1'.
	self ins: '%gc_d2 = add nsw i32 %d, -2'.
	self ins: '%gc_p1 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gc_d1'.
	self ins: '%gc_p2 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gc_d2'.
	self ins: '%gc_r = load i64, ptr %gc_p1, align 8'.
	self ins: '%gc_l = load i64, ptr %gc_p2, align 8'.
	self ins: '%gc_b = and i64 %gc_l, %gc_r'.
	self ins: '%gc_s = and i64 %gc_b, 1'.
	self ins: '%gc_ok = icmp ne i64 %gc_s, 0'.
	self term: 'br i1 %gc_ok, label %g_cmp_do, label %decline' , self likelySuffix.
	self beginBlock: 'g_cmp_do'.
	self ins: '%gc_lt = icmp slt i64 %gc_l, %gc_r'.
	self ins: '%gc_gt = icmp sgt i64 %gc_l, %gc_r'.
	self ins: '%gc_le = icmp sle i64 %gc_l, %gc_r'.
	self ins: '%gc_ge = icmp sge i64 %gc_l, %gc_r'.
	self ins: '%gc_eq = icmp eq i64 %gc_l, %gc_r'.
	self ins: '%gc_ne = icmp ne i64 %gc_l, %gc_r'.
	self ins: '%g98 = icmp eq i32 %gop, 98'.
	self ins: '%g99 = icmp eq i32 %gop, 99'.
	self ins: '%g100 = icmp eq i32 %gop, 100'.
	self ins: '%g101 = icmp eq i32 %gop, 101'.
	self ins: '%g102 = icmp eq i32 %gop, 102'.
	self ins: '%gcb4 = select i1 %g102, i1 %gc_eq, i1 %gc_ne'.
	self ins: '%gcb3 = select i1 %g101, i1 %gc_ge, i1 %gcb4'.
	self ins: '%gcb2 = select i1 %g100, i1 %gc_le, i1 %gcb3'.
	self ins: '%gcb1 = select i1 %g99, i1 %gc_gt, i1 %gcb2'.
	self ins: '%gcb0 = select i1 %g98, i1 %gc_lt, i1 %gcb1'.
	self ins: '%gc_res = select i1 %gcb0, i64 %g_true, i64 %g_false'.
	self term: 'br label %g_bin'.

	self beginBlock: 'g_id'.
	self ins: '%gid_d1 = add nsw i32 %d, -1'.
	self ins: '%gid_d2 = add nsw i32 %d, -2'.
	self ins: '%gid_p1 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gid_d1'.
	self ins: '%gid_p2 = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gid_d2'.
	self ins: '%gid_r = load i64, ptr %gid_p1, align 8'.
	self ins: '%gid_l = load i64, ptr %gid_p2, align 8'.
	self ins: '%gid_lt = and i64 %gid_l, 7'.
	self ins: '%gid_lp = icmp eq i64 %gid_lt, 0'.
	self term: 'br i1 %gid_lp, label %g_id_lf, label %g_id_cr'.
	self beginBlock: 'g_id_lf'.
	gidlA := self oopToPtr: '%gid_l'.
	gidlH := self load: 'i32' from: gidlA offset: 0 align: 4.
	self ins: '%gidl_fm = and i32 ' , gidlH , ', 4194295'.
	self ins: '%gidl_is = icmp eq i32 %gidl_fm, 0'.
	self term: 'br i1 %gidl_is, label %decline, label %g_id_cr' , self unlikelySuffix.
	self beginBlock: 'g_id_cr'.
	self ins: '%gid_rt = and i64 %gid_r, 7'.
	self ins: '%gid_rp = icmp eq i64 %gid_rt, 0'.
	self term: 'br i1 %gid_rp, label %g_id_rf, label %g_id_ev'.
	self beginBlock: 'g_id_rf'.
	gidrA := self oopToPtr: '%gid_r'.
	gidrH := self load: 'i32' from: gidrA offset: 0 align: 4.
	self ins: '%gidr_fm = and i32 ' , gidrH , ', 4194295'.
	self ins: '%gidr_is = icmp eq i32 %gidr_fm, 0'.
	self term: 'br i1 %gidr_is, label %decline, label %g_id_ev' , self unlikelySuffix.
	self beginBlock: 'g_id_ev'.
	self ins: '%gid_eq = icmp eq i64 %gid_l, %gid_r'.
	self ins: '%gid_ne = icmp eq i32 %gop, 120'.
	self ins: '%gid_b = xor i1 %gid_eq, %gid_ne'.
	self ins: '%gid_res = select i1 %gid_b, i64 %g_true, i64 %g_false'.
	self term: 'br label %g_bin'.

	self beginBlock: 'g_bin'.
	self ins:
		'%gb_v = phi i64 [ %ga_res, %g_add_do ], [ %gs_res, %g_sub_do ], [ %gm_res, %g_mul_do ], [ %gba_res, %g_band ], [ %gbo_res, %g_bor ], [ %gc_res, %g_cmp_do ], [ %gid_res, %g_id_ev ]'.
	self ins: '%gb_i = add nsw i32 %d, -2'.
	self ins: '%gb_p = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gb_i'.
	self ins: 'store i64 %gb_v, ptr %gb_p, align 8'.
	self ins: '%d_gb = add nsw i32 %d, -1'.
	self ins: '%pc_gb = add nuw nsw i32 %pc, 1'.
	self term: 'br label %g_next'
]

{ #category : 'private - eval leaf' }
LLVMAOTSharedClosureHelpers >> emitEvalLeafFastPatternsWithCbPtr: cb2A [

	| bc0A w0 p2Cbh p2Cbns p2B4 p2B5 p2B6 p2B7 p2B8 p2Tva p2TvH p2Ps p2Ep p2Cur p2Nil |
	bc0A := self gepI8: cb2A offsetI32Zext: '%bcs'.
	w0 := self load: 'i32' from: bc0A offset: 0 align: 1.
	self ins: '%is_p1 = icmp eq i32 ' , w0 , ', 1583366464'.
	self term: 'br i1 %is_p1, label %pat_add, label %chk_p2' , self likelySuffix.

	self beginBlock: 'pat_add'.
	self ins: '%p1_b = and i64 %t0_in, %t1_in'.
	self ins: '%p1_s = and i64 %p1_b, 1'.
	self ins: '%p1_ok = icmp ne i64 %p1_s, 0'.
	self term: 'br i1 %p1_ok, label %pat_add_do, label %decline' , self likelySuffix.
	self beginBlock: 'pat_add_do'.
	self ins: '%p1_r0 = add i64 %t1_in, -1'.
	self ins: '%p1_ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %t0_in, i64 %p1_r0)'.
	self ins: '%p1_res = extractvalue { i64, i1 } %p1_ov, 0'.
	self ins: '%p1_fl = extractvalue { i64, i1 } %p1_ov, 1'.
	self term: 'br i1 %p1_fl, label %decline, label %pat_add_ret' , self unlikelySuffix.
	self beginBlock: 'pat_add_ret'.
	self term: 'ret i64 %p1_res'.

	self beginBlock: 'chk_p2'.
	self ins: '%b0 = and i32 ' , w0 , ', 255'.
	self ins: '%is_251 = icmp eq i32 %b0, 251'.
	self term: 'br i1 %is_251, label %chk_p2_len, label %gen_init' , self likelySuffix.

	self beginBlock: 'chk_p2_len'.
	p2Cbh := self load: 'i32' from: cb2A offset: 0 align: 4.
	p2Cbns := self load: 'i8' from: cb2A offset: 7 align: 1.
	self ins: '%p2_ns32 = zext i8 ' , p2Cbns , ' to i32'.
	self ins: '%p2_b0len = shl nuw nsw i32 %p2_ns32, 3'.
	self ins: '%p2_b1len = add nuw nsw i32 %p2_b0len, 8'.
	self ins: '%p2_f0 = lshr i32 ' , p2Cbh , ', 24'.
	self ins: '%p2_pad = and i32 %p2_f0, 7'.
	self ins: '%p2_cblen = sub nsw i32 %p2_b1len, %p2_pad'.
	self ins: '%p2_end = add nuw nsw i32 %bcs, 9'.
	self ins: '%p2_lenok = icmp ule i32 %p2_end, %p2_cblen'.
	self term: 'br i1 %p2_lenok, label %chk_p2b, label %gen_init' , self likelySuffix.

	self beginBlock: 'chk_p2b'.
	p2B4 := self load: 'i8' from: bc0A offset: 4 align: 1.
	p2B5 := self load: 'i8' from: bc0A offset: 5 align: 1.
	p2B6 := self load: 'i8' from: bc0A offset: 6 align: 1.
	p2B7 := self load: 'i8' from: bc0A offset: 7 align: 1.
	p2B8 := self load: 'i8' from: bc0A offset: 8 align: 1.
	self ins: '%p2_ri = lshr i32 ' , w0 , ', 8'.
	self ins: '%p2_ri8 = and i32 %p2_ri, 255'.
	self ins: '%p2_ti = lshr i32 ' , w0 , ', 16'.
	self ins: '%p2_ti8 = and i32 %p2_ti, 255'.
	self ins: '%p2_arg = lshr i32 ' , w0 , ', 24'.
	self ins: '%p2_b4z = zext i8 ' , p2B4 , ' to i32'.
	self ins: '%p2_b5z = zext i8 ' , p2B5 , ' to i32'.
	self ins: '%p2_b6z = zext i8 ' , p2B6 , ' to i32'.
	self ins: '%p2_b7z = zext i8 ' , p2B7 , ' to i32'.
	self ins: '%p2_b8z = zext i8 ' , p2B8 , ' to i32'.
	self ins: '%p2_c1 = icmp eq i32 %p2_b4z, 96'.
	self ins: '%p2_c2a = icmp eq i32 %p2_b5z, 252'.
	self ins: '%p2_c2b = icmp eq i32 %p2_b5z, 253'.
	self ins: '%p2_c2 = or i1 %p2_c2a, %p2_c2b'.
	self ins: '%p2_c3 = icmp eq i32 %p2_b6z, %p2_ri8'.
	self ins: '%p2_c4 = icmp eq i32 %p2_b7z, %p2_ti8'.
	self ins: '%p2_c5a = icmp eq i32 %p2_b8z, 94'.
	self ins: '%p2_c5b = icmp eq i32 %p2_b8z, 93'.
	self ins: '%p2_c5 = or i1 %p2_c5a, %p2_c5b'.
	self ins: '%p2_c6a = icmp eq i32 %p2_arg, 64'.
	self ins: '%p2_c6b = icmp eq i32 %p2_arg, 65'.
	self ins: '%p2_c6 = or i1 %p2_c6a, %p2_c6b'.
	self ins: '%p2_c7a = icmp eq i32 %p2_ti8, 1'.
	self ins: '%p2_c7b = icmp eq i32 %p2_ti8, 2'.
	self ins: '%p2_c7 = or i1 %p2_c7a, %p2_c7b'.
	self ins: '%p2_m1 = and i1 %p2_c1, %p2_c2'.
	self ins: '%p2_m2 = and i1 %p2_c3, %p2_c4'.
	self ins: '%p2_m3 = and i1 %p2_c5, %p2_c6'.
	self ins: '%p2_m12 = and i1 %p2_m1, %p2_m2'.
	self ins: '%p2_m37 = and i1 %p2_m3, %p2_c7'.
	self ins: '%p2_ok = and i1 %p2_m12, %p2_m37'.
	self term: 'br i1 %p2_ok, label %pat_accum, label %gen_init' , self likelySuffix.

	self beginBlock: 'pat_accum'.
	self ins: '%p2_tv = select i1 %p2_c7a, i64 %t1_in, i64 %t2_in'.
	self ins: '%p2_av = select i1 %p2_c6a, i64 %t0_in, i64 %t1_in'.
	self ins: '%p2_tvt = and i64 %p2_tv, 7'.
	self ins: '%p2_tvp = icmp eq i64 %p2_tvt, 0'.
	self term: 'br i1 %p2_tvp, label %pat_accum_tv, label %decline' , self likelySuffix.

	self beginBlock: 'pat_accum_tv'.
	p2Tva := self oopToPtr: '%p2_tv'.
	p2TvH := self load: 'i32' from: p2Tva offset: 0 align: 4.
	p2Ps := self loadVm: 'i64' offset: layout offPermSpaceStart align: 8.
	self ins: '%p2_tvfm = and i32 ' , p2TvH , ', 4194295'.
	self ins: '%p2_tvnf = icmp ne i32 %p2_tvfm, 0'.
	self ins: '%p2_tvim = and i32 ' , p2TvH , ', 8388608'.
	self ins: '%p2_tvmut = icmp eq i32 %p2_tvim, 0'.
	self ins: '%p2_tvnp = icmp ult i64 %p2_tv, ' , p2Ps.
	self ins: '%p2_tvok0 = and i1 %p2_tvnf, %p2_tvmut'.
	self ins: '%p2_tvok = and i1 %p2_tvok0, %p2_tvnp'.
	self term: 'br i1 %p2_tvok, label %pat_accum_ld, label %decline' , self likelySuffix.

	self beginBlock: 'pat_accum_ld'.
	self ins: '%p2_ri64 = zext i32 %p2_ri8 to i64'.
	self ins: '%p2_so0 = shl nuw nsw i64 %p2_ri64, 3'.
	self ins: '%p2_so = add nuw nsw i64 %p2_so0, 8'.
	p2Ep := self gepI8: p2Tva offset: '%p2_so'.
	p2Cur := self load: 'i64' from: p2Ep offset: 0 align: 8.
	self ins: '%p2_both = and i64 ' , p2Cur , ', %p2_av'.
	self ins: '%p2_smi = and i64 %p2_both, 1'.
	self ins: '%p2_sok = icmp ne i64 %p2_smi, 0'.
	self term: 'br i1 %p2_sok, label %pat_accum_add, label %decline' , self likelySuffix.

	self beginBlock: 'pat_accum_add'.
	self ins: '%p2_a0 = add i64 %p2_av, -1'.
	self ins: '%p2_ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 ' , p2Cur , ', i64 %p2_a0)'.
	self ins: '%p2_sum = extractvalue { i64, i1 } %p2_ov, 0'.
	self ins: '%p2_fl = extractvalue { i64, i1 } %p2_ov, 1'.
	self term: 'br i1 %p2_fl, label %decline, label %pat_accum_st' , self unlikelySuffix.

	self beginBlock: 'pat_accum_st'.
	self store: '%p2_sum' type: 'i64' to: p2Ep offset: 0 align: 8.
	p2Nil := self loadVm: 'i64' offset: layout offNilObj align: 8.
	self ins: '%p2_rv = select i1 %p2_c5b, i64 ' , p2Nil , ', i64 %p2_sum'.
	self term: 'ret i64 %p2_rv'
]

{ #category : 'private - eval leaf' }
LLVMAOTSharedClosureHelpers >> emitEvalLeafFunction [

	| cb2A gbcA gop8 swLines |
	self declareOverflowIntrinsics.
	(self class findFunctionNamed: 'llvmir_aot_eval_leaf' in: module) ifNotNil: [ :fn |
		^ fn ].
	tempCounter := 0.
	function := module
		            defineFunction: 'llvmir_aot_eval_leaf'
		            returnType: LLVMType i64
		            paramTypes: {
				            LLVMType ptr.
				            LLVMType i64.
				            LLVMType i64.
				            LLVMType i64.
				            LLVMType i64.
				            LLVMType i64.
				            LLVMType i64.
				            LLVMType i32 }
		            paramNames: #( 'vm' 'cb' 'br' 't0_in' 't1_in' 't2_in' 't3_in' 'bcs' )
		            attributes: self helperAttributes.
	function linkage: 'internal'.

	self beginBlock: 'entry'.
	cb2A := self oopToPtr: '%cb'.
	self emitEvalLeafFastPatternsWithCbPtr: cb2A.

	self beginBlock: 'gen_init'.
	self ins: '%estk = alloca [8 x i64], align 8'.
	self ins: '%ltmp = alloca [4 x i64], align 8'.
	0 to: 3 do: [ :i |
		self ins: '%lt' , i asString , ' = getelementptr inbounds [4 x i64], ptr %ltmp, i64 0, i64 ' , i asString.
		self ins: 'store i64 %t' , i asString , '_in, ptr %lt' , i asString , ', align 8' ].
	self loadVm: 'i64' offset: layout offNilObj align: 8 into: '%g_nil'.
	self loadVm: 'i64' offset: layout offTrueObj align: 8 into: '%g_true'.
	self loadVm: 'i64' offset: layout offFalseObj align: 8 into: '%g_false'.
	self term: 'br label %g_disp'.

	self beginBlock: 'g_disp'.
	self ins: '%pc = phi i32 [ %bcs, %gen_init ], [ %pc_n, %g_next ]'.
	self ins: '%d = phi i32 [ 0, %gen_init ], [ %d_n, %g_next ]'.
	gbcA := self gepI8: cb2A offsetI32Zext: '%pc'.
	gop8 := self load: 'i8' from: gbcA offset: 0 align: 1.
	self ins: '%gop = zext i8 ' , gop8 , ' to i32'.

	swLines := OrderedCollection new.
	0 to: 15 do: [ :k | swLines add: '    i32 ' , k asString , ', label %g_ivar' ].
	32 to: 63 do: [ :k | swLines add: '    i32 ' , k asString , ', label %g_lit' ].
	64 to: 67 do: [ :k | swLines add: '    i32 ' , k asString , ', label %g_tmp' ].
	176 to: 183 do: [ :k | swLines add: '    i32 ' , k asString , ', label %g_sju' ].
	184 to: 199 do: [ :k | swLines add: '    i32 ' , k asString , ', label %g_sjc' ].
	208 to: 211 do: [ :k | swLines add: '    i32 ' , k asString , ', label %g_stmp' ].
	#(
		#( 76 'g_rcvr' ) #( 77 'g_true_op' ) #( 78 'g_false_op' ) #( 79 'g_nil_op' )
		#( 80 'g_zero' ) #( 81 'g_one' ) #( 83 'g_dup' )
		#( 93 'g_retnil' ) #( 94 'g_rettop' ) #( 95 'g_nop' )
		#( 96 'g_add' ) #( 97 'g_sub' )
		#( 98 'g_cmp' ) #( 99 'g_cmp' ) #( 100 'g_cmp' ) #( 101 'g_cmp' ) #( 102 'g_cmp' ) #( 103 'g_cmp' )
		#( 104 'g_mul' ) #( 110 'g_band' ) #( 111 'g_bor' )
		#( 118 'g_id' ) #( 120 'g_id' ) #( 126 'g_pxy' ) #( 127 'g_pxy' )
		#( 216 'g_pop' ) #( 228 'g_lit_u8' ) #( 229 'g_tmp_u8' )
		#( 232 'g_int_u8' ) #( 233 'g_chr_u8' )
		#( 237 'g_ju8' ) #( 238 'g_jcu8' ) #( 239 'g_jcu8' )
		#( 242 'g_stmp_u8' ) #( 245 'g_stmp_u8' )
		#( 251 'g_rt_ld' ) #( 252 'g_rt_st' ) #( 253 'g_rt_st' )
	) do: [ :pair |
		swLines add: '    i32 ' , pair first asString , ', label %' , pair second ].
	self emitSwitchOn: '%gop' defaultLabel: 'decline' caseLines: swLines.

	self emitEvalLeafPushesAndReturnsWithCbPtr: cb2A bcPtr: gbcA.
	self emitEvalLeafBinaryOps.
	self emitEvalLeafJumpsAndStoresWithBcPtr: gbcA.
	^ function
]

{ #category : 'private - eval leaf' }
LLVMAOTSharedClosureHelpers >> emitEvalLeafJumpsAndStoresWithBcPtr: gbcA [

	| gpxHdr gpxA gpxH gpxEp gpxV gjuB1 gjcB1 gstB1 grtRi grtTi grtA grtEp gsrtRi gsrtTi gsrtSm gsrtOm gsrtPs gsrtA gsrtH gsrtEp |
	self beginBlock: 'g_pxy'.
	self ins: '%gpx_i = add nsw i32 %d, -1'.
	self ins: '%gpx_p = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gpx_i'.
	self ins: '%gpx_r = load i64, ptr %gpx_p, align 8'.
	self ins: '%gpx_rt = and i64 %gpx_r, 7'.
	self ins: '%gpx_rp = icmp eq i64 %gpx_rt, 0'.
	gpxHdr := self loadVm: 'i64' offset: layout offPointHeader align: 8.
	self ins: '%gpx_hok = icmp ne i64 ' , gpxHdr , ', 0'.
	self ins: '%gpx_ok0 = and i1 %gpx_rp, %gpx_hok'.
	self term: 'br i1 %gpx_ok0, label %g_pxy_chk, label %decline' , self likelySuffix.
	self beginBlock: 'g_pxy_chk'.
	gpxA := self oopToPtr: '%gpx_r'.
	gpxH := self load: 'i32' from: gpxA offset: 0 align: 4.
	self ins: '%gpx_rci = and i32 ' , gpxH , ', 4194303'.
	self ins: '%gpx_h32 = trunc i64 ' , gpxHdr , ' to i32'.
	self ins: '%gpx_pci = and i32 %gpx_h32, 4194303'.
	self ins: '%gpx_m = icmp eq i32 %gpx_rci, %gpx_pci'.
	self term: 'br i1 %gpx_m, label %g_pxy_ld, label %decline' , self likelySuffix.
	self beginBlock: 'g_pxy_ld'.
	self ins: '%gpx_isy = icmp eq i32 %gop, 127'.
	self ins: '%gpx_off = select i1 %gpx_isy, i64 16, i64 8'.
	gpxEp := self gepI8: gpxA offset: '%gpx_off'.
	gpxV := self load: 'i64' from: gpxEp offset: 0 align: 8.
	self ins: 'store i64 ' , gpxV , ', ptr %gpx_p, align 8'.
	self ins: '%pc_gpx = add nuw nsw i32 %pc, 1'.
	self term: 'br label %g_next'.

	self beginBlock: 'g_pop'.
	self ins: '%d_gpop = add nsw i32 %d, -1'.
	self ins: '%pc_gpop = add nuw nsw i32 %pc, 1'.
	self term: 'br label %g_next'.

	self beginBlock: 'g_sju'.
	self ins: '%gsju_o0 = and i32 %gop, 7'.
	self ins: '%gsju_o = add nuw nsw i32 %gsju_o0, 2'.
	self ins: '%pc_gsju = add nuw nsw i32 %pc, %gsju_o'.
	self term: 'br label %g_next'.

	self beginBlock: 'g_ju8'.
	gjuB1 := self load: 'i8' from: gbcA offset: 1 align: 1.
	self ins: '%gju_o = zext i8 ' , gjuB1 , ' to i32'.
	self ins: '%gju_p2 = add nuw nsw i32 %pc, 2'.
	self ins: '%pc_gju = add nuw nsw i32 %gju_p2, %gju_o'.
	self term: 'br label %g_next'.

	self beginBlock: 'g_sjc'.
	self ins: '%gsjc_o0 = and i32 %gop, 7'.
	self ins: '%gsjc_o = add nuw nsw i32 %gsjc_o0, 1'.
	self ins: '%gsjc_f = icmp uge i32 %gop, 192'.
	self term: 'br label %g_jcond'.

	self beginBlock: 'g_jcu8'.
	gjcB1 := self load: 'i8' from: gbcA offset: 1 align: 1.
	self ins: '%gjc_o = zext i8 ' , gjcB1 , ' to i32'.
	self ins: '%gjc_f = icmp eq i32 %gop, 239'.
	self term: 'br label %g_jcond'.

	self beginBlock: 'g_jcond'.
	self ins: '%gj_o = phi i32 [ %gsjc_o, %g_sjc ], [ %gjc_o, %g_jcu8 ]'.
	self ins: '%gj_st = phi i32 [ 1, %g_sjc ], [ 2, %g_jcu8 ]'.
	self ins: '%gj_f = phi i1 [ %gsjc_f, %g_sjc ], [ %gjc_f, %g_jcu8 ]'.
	self ins: '%gj_d1 = add nsw i32 %d, -1'.
	self ins: '%gj_p = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gj_d1'.
	self ins: '%gj_v = load i64, ptr %gj_p, align 8'.
	self ins: '%gj_t = icmp eq i64 %gj_v, %g_true'.
	self ins: '%gj_fv = icmp eq i64 %gj_v, %g_false'.
	self ins: '%gj_b = or i1 %gj_t, %gj_fv'.
	self term: 'br i1 %gj_b, label %g_jcond_ok, label %decline' , self likelySuffix.
	self beginBlock: 'g_jcond_ok'.
	self ins: '%gj_take = select i1 %gj_f, i1 %gj_fv, i1 %gj_t'.
	self ins: '%gj_p0 = add nuw nsw i32 %pc, %gj_st'.
	self ins: '%gj_p1 = add nuw nsw i32 %gj_p0, %gj_o'.
	self ins: '%pc_gjc = select i1 %gj_take, i32 %gj_p1, i32 %gj_p0'.
	self term: 'br label %g_next'.

	self beginBlock: 'g_stmp'.
	self ins: '%gst0 = sub nsw i32 %gop, 208'.
	self term: 'br label %g_stmp_do'.

	self beginBlock: 'g_stmp_u8'.
	gstB1 := self load: 'i8' from: gbcA offset: 1 align: 1.
	self ins: '%gst_u = zext i8 ' , gstB1 , ' to i32'.
	self ins: '%gst_ok = icmp ult i32 %gst_u, 4'.
	self ins: '%gst_popu = icmp eq i32 %gop, 242'.
	self term: 'br i1 %gst_ok, label %g_stmp_do, label %decline'.

	self beginBlock: 'g_stmp_do'.
	self ins: '%gst_i = phi i32 [ %gst0, %g_stmp ], [ %gst_u, %g_stmp_u8 ]'.
	self ins: '%gst_st = phi i32 [ 1, %g_stmp ], [ 2, %g_stmp_u8 ]'.
	self ins: '%gst_pop = phi i1 [ true, %g_stmp ], [ %gst_popu, %g_stmp_u8 ]'.
	self ins: '%gst_d1 = add nsw i32 %d, -1'.
	self ins: '%gst_vp = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gst_d1'.
	self ins: '%gst_v = load i64, ptr %gst_vp, align 8'.
	self ins: '%gst_tp = getelementptr inbounds [4 x i64], ptr %ltmp, i64 0, i32 %gst_i'.
	self ins: 'store i64 %gst_v, ptr %gst_tp, align 8'.
	self ins: '%d_gst = select i1 %gst_pop, i32 %gst_d1, i32 %d'.
	self ins: '%pc_gst = add nuw nsw i32 %pc, %gst_st'.
	self term: 'br label %g_next'.

	self beginBlock: 'g_rt_ld'.
	grtRi := self load: 'i8' from: gbcA offset: 1 align: 1.
	grtTi := self load: 'i8' from: gbcA offset: 2 align: 1.
	self ins: '%grt_ti32 = zext i8 ' , grtTi , ' to i32'.
	self ins: '%grt_ok = icmp ult i32 %grt_ti32, 4'.
	self term: 'br i1 %grt_ok, label %g_rt_ld_ok, label %decline'.
	self beginBlock: 'g_rt_ld_ok'.
	self ins: '%grt_tp = getelementptr inbounds [4 x i64], ptr %ltmp, i64 0, i32 %grt_ti32'.
	self ins: '%grt_tv = load i64, ptr %grt_tp, align 8'.
	self ins: '%grt_ri64 = zext i8 ' , grtRi , ' to i64'.
	self ins: '%grt_so0 = shl nuw nsw i64 %grt_ri64, 3'.
	self ins: '%grt_so = add nuw nsw i64 %grt_so0, 8'.
	grtA := self oopToPtr: '%grt_tv'.
	grtEp := self gepI8: grtA offset: '%grt_so'.
	self load: 'i64' from: grtEp offset: 0 align: 8 into: '%grt_v'.
	self term: 'br label %g_push'.

	self beginBlock: 'g_rt_st'.
	gsrtRi := self load: 'i8' from: gbcA offset: 1 align: 1.
	gsrtTi := self load: 'i8' from: gbcA offset: 2 align: 1.
	self ins: '%gsrt_ti32 = zext i8 ' , gsrtTi , ' to i32'.
	self ins: '%gsrt_ok = icmp ult i32 %gsrt_ti32, 4'.
	self term: 'br i1 %gsrt_ok, label %g_rt_st_chk, label %decline'.
	self beginBlock: 'g_rt_st_chk'.
	self ins: '%gsrt_d1 = add nsw i32 %d, -1'.
	self ins: '%gsrt_vp = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gsrt_d1'.
	self ins: '%gsrt_val = load i64, ptr %gsrt_vp, align 8'.
	self ins: '%gsrt_tp = getelementptr inbounds [4 x i64], ptr %ltmp, i64 0, i32 %gsrt_ti32'.
	self ins: '%gsrt_tv = load i64, ptr %gsrt_tp, align 8'.
	self ins: '%gsrt_tvt = and i64 %gsrt_tv, 7'.
	self ins: '%gsrt_tvp = icmp eq i64 %gsrt_tvt, 0'.
	self term: 'br i1 %gsrt_tvp, label %g_rt_st_hdr, label %decline' , self likelySuffix.
	self beginBlock: 'g_rt_st_hdr'.
	gsrtA := self oopToPtr: '%gsrt_tv'.
	gsrtH := self load: 'i32' from: gsrtA offset: 0 align: 4.
	gsrtPs := self loadVm: 'i64' offset: layout offPermSpaceStart align: 8.
	self ins: '%gsrt_fm = and i32 ' , gsrtH , ', 4194295'.
	self ins: '%gsrt_nf = icmp ne i32 %gsrt_fm, 0'.
	self ins: '%gsrt_im = and i32 ' , gsrtH , ', 8388608'.
	self ins: '%gsrt_mut = icmp eq i32 %gsrt_im, 0'.
	self ins: '%gsrt_np = icmp ult i64 %gsrt_tv, ' , gsrtPs.
	self ins: '%gsrt_hok0 = and i1 %gsrt_nf, %gsrt_mut'.
	self ins: '%gsrt_hok = and i1 %gsrt_hok0, %gsrt_np'.
	self term: 'br i1 %gsrt_hok, label %g_rt_st_vchk, label %decline' , self likelySuffix.
	self beginBlock: 'g_rt_st_vchk'.
	self ins: '%gsrt_vt = and i64 %gsrt_val, 7'.
	self ins: '%gsrt_vptr = icmp eq i64 %gsrt_vt, 0'.
	self term: 'br i1 %gsrt_vptr, label %g_rt_st_wb, label %g_rt_st_do' , self unlikelySuffix.
	self beginBlock: 'g_rt_st_wb'.
	gsrtSm := self loadVm: 'i64' offset: layout offSpaceMaskToUse align: 8.
	gsrtOm := self loadVm: 'i64' offset: layout offOldSpaceMask align: 8.
	self ins: '%gsrt_rm = and i64 %gsrt_tv, ' , gsrtSm.
	self ins: '%gsrt_old = icmp eq i64 %gsrt_rm, ' , gsrtOm.
	self term: 'br i1 %gsrt_old, label %decline, label %g_rt_st_do' , self unlikelySuffix.
	self beginBlock: 'g_rt_st_do'.
	self ins: '%gsrt_ri64 = zext i8 ' , gsrtRi , ' to i64'.
	self ins: '%gsrt_so0 = shl nuw nsw i64 %gsrt_ri64, 3'.
	self ins: '%gsrt_so = add nuw nsw i64 %gsrt_so0, 8'.
	gsrtEp := self gepI8: gsrtA offset: '%gsrt_so'.
	self store: '%gsrt_val' type: 'i64' to: gsrtEp offset: 0 align: 8.
	self ins: '%gsrt_pop = icmp eq i32 %gop, 253'.
	self ins: '%d_gsrt = select i1 %gsrt_pop, i32 %gsrt_d1, i32 %d'.
	self ins: '%pc_gsrt = add nuw nsw i32 %pc, 3'.
	self term: 'br label %g_next'.

	self beginBlock: 'g_next'.
	self ins:
		'%pc_n = phi i32 [ %pc_gp, %g_push_ok ], [ %pc_gnop, %g_nop ], [ %pc_gb, %g_bin ], [ %pc_gpx, %g_pxy_ld ], [ %pc_gpop, %g_pop ], [ %pc_gsju, %g_sju ], [ %pc_gju, %g_ju8 ], [ %pc_gjc, %g_jcond_ok ], [ %pc_gst, %g_stmp_do ], [ %pc_gsrt, %g_rt_st_do ]'.
	self ins:
		'%d_n = phi i32 [ %d_gp, %g_push_ok ], [ %d, %g_nop ], [ %d_gb, %g_bin ], [ %d, %g_pxy_ld ], [ %d_gpop, %g_pop ], [ %d, %g_sju ], [ %d, %g_ju8 ], [ %gj_d1, %g_jcond_ok ], [ %d_gst, %g_stmp_do ], [ %d_gsrt, %g_rt_st_do ]'.
	self term: 'br label %g_disp'.

	self beginBlock: 'decline'.
	self term: 'ret i64 ' , self class aotDeclineSentinel asString
]

{ #category : 'private - eval leaf' }
LLVMAOTSharedClosureHelpers >> emitEvalLeafPushesAndReturnsWithCbPtr: cb2A bcPtr: gbcA [

	| gbrA gbrH gbrA2 givP glB1 glP gtB1 giB1 gcB1 |
	self beginBlock: 'g_push'.
	self ins:
		'%gpv = phi i64 [ %br, %g_rcvr ], [ %g_true, %g_true_op ], [ %g_false, %g_false_op ], [ %g_nil, %g_nil_op ], [ 1, %g_zero ], [ 9, %g_one ], [ %gdv, %g_dup ], [ %giv_v, %g_ivar_ok ], [ %glit_v, %g_lit_do ], [ %gt_v, %g_tmp_do ], [ %gint_v, %g_int_u8 ], [ %gchr_v, %g_chr_u8 ], [ %grt_v, %g_rt_ld_ok ]'.
	self ins:
		'%gpst = phi i32 [ 1, %g_rcvr ], [ 1, %g_true_op ], [ 1, %g_false_op ], [ 1, %g_nil_op ], [ 1, %g_zero ], [ 1, %g_one ], [ 1, %g_dup ], [ 1, %g_ivar_ok ], [ %glit_st, %g_lit_do ], [ %gt_st, %g_tmp_do ], [ 2, %g_int_u8 ], [ 2, %g_chr_u8 ], [ 3, %g_rt_ld_ok ]'.
	self ins: '%gd_ov = icmp uge i32 %d, 8'.
	self term: 'br i1 %gd_ov, label %decline, label %g_push_ok' , self unlikelySuffix.
	self beginBlock: 'g_push_ok'.
	self ins: '%gep = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %d'.
	self ins: 'store i64 %gpv, ptr %gep, align 8'.
	self ins: '%d_gp = add nuw nsw i32 %d, 1'.
	self ins: '%pc_gp = add nuw nsw i32 %pc, %gpst'.
	self term: 'br label %g_next'.

	#( 'g_rcvr' 'g_true_op' 'g_false_op' 'g_nil_op' 'g_zero' 'g_one' ) do: [ :blkName |
		self beginBlock: blkName.
		self term: 'br label %g_push' ].

	self beginBlock: 'g_dup'.
	self ins: '%gd_i = add nsw i32 %d, -1'.
	self ins: '%gd_p = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gd_i'.
	self ins: '%gdv = load i64, ptr %gd_p, align 8'.
	self term: 'br label %g_push'.

	self beginBlock: 'g_ivar'.
	self ins: '%giv_le2 = icmp ule i32 %gop, 2'.
	self term: 'br i1 %giv_le2, label %g_ivar_ctx, label %g_ivar_ok'.
	self beginBlock: 'g_ivar_ctx'.
	gbrA := self oopToPtr: '%br'.
	gbrH := self load: 'i32' from: gbrA offset: 0 align: 4.
	self ins: '%gbr_ci = and i32 ' , gbrH , ', 4194303'.
	self ins: '%gbr_ctx = icmp eq i32 %gbr_ci, 36'.
	self term: 'br i1 %gbr_ctx, label %decline, label %g_ivar_ok' , self unlikelySuffix.
	self beginBlock: 'g_ivar_ok'.
	self ins: '%giv_i64 = zext i32 %gop to i64'.
	self ins: '%giv_o0 = shl nuw nsw i64 %giv_i64, 3'.
	self ins: '%giv_o = add nuw nsw i64 %giv_o0, 8'.
	gbrA2 := self oopToPtr: '%br'.
	givP := self gepI8: gbrA2 offset: '%giv_o'.
	self load: 'i64' from: givP offset: 0 align: 8 into: '%giv_v'.
	self term: 'br label %g_push'.

	self beginBlock: 'g_lit'.
	self ins: '%gl0 = sub nsw i32 %gop, 32'.
	self term: 'br label %g_lit_do'.
	self beginBlock: 'g_lit_u8'.
	glB1 := self load: 'i8' from: gbcA offset: 1 align: 1.
	self ins: '%gl_u = zext i8 ' , glB1 , ' to i32'.
	self term: 'br label %g_lit_do'.
	self beginBlock: 'g_lit_do'.
	self ins: '%gl_i = phi i32 [ %gl0, %g_lit ], [ %gl_u, %g_lit_u8 ]'.
	self ins: '%glit_st = phi i32 [ 1, %g_lit ], [ 2, %g_lit_u8 ]'.
	self ins: '%gl_i64 = zext i32 %gl_i to i64'.
	self ins: '%gl_o0 = shl nuw nsw i64 %gl_i64, 3'.
	self ins: '%gl_o = add nuw nsw i64 %gl_o0, 16'.
	glP := self gepI8: cb2A offset: '%gl_o'.
	self load: 'i64' from: glP offset: 0 align: 8 into: '%glit_v'.
	self term: 'br label %g_push'.

	self beginBlock: 'g_tmp'.
	self ins: '%gt0_ = sub nsw i32 %gop, 64'.
	self term: 'br label %g_tmp_do'.
	self beginBlock: 'g_tmp_u8'.
	gtB1 := self load: 'i8' from: gbcA offset: 1 align: 1.
	self ins: '%gt_u = zext i8 ' , gtB1 , ' to i32'.
	self ins: '%gt_ok = icmp ult i32 %gt_u, 4'.
	self term: 'br i1 %gt_ok, label %g_tmp_do, label %decline'.
	self beginBlock: 'g_tmp_do'.
	self ins: '%gt_i = phi i32 [ %gt0_, %g_tmp ], [ %gt_u, %g_tmp_u8 ]'.
	self ins: '%gt_st = phi i32 [ 1, %g_tmp ], [ 2, %g_tmp_u8 ]'.
	self ins: '%gtp = getelementptr inbounds [4 x i64], ptr %ltmp, i64 0, i32 %gt_i'.
	self ins: '%gt_v = load i64, ptr %gtp, align 8'.
	self term: 'br label %g_push'.

	self beginBlock: 'g_int_u8'.
	giB1 := self load: 'i8' from: gbcA offset: 1 align: 1.
	self ins: '%gi_64 = zext i8 ' , giB1 , ' to i64'.
	self ins: '%gi_sh = shl nuw nsw i64 %gi_64, 3'.
	self ins: '%gint_v = or i64 %gi_sh, 1'.
	self term: 'br label %g_push'.

	self beginBlock: 'g_chr_u8'.
	gcB1 := self load: 'i8' from: gbcA offset: 1 align: 1.
	self ins: '%gc_64 = zext i8 ' , gcB1 , ' to i64'.
	self ins: '%gc_sh = shl nuw nsw i64 %gc_64, 3'.
	self ins: '%gchr_v = or i64 %gc_sh, 2'.
	self term: 'br label %g_push'.

	self beginBlock: 'g_retnil'.
	self term: 'ret i64 %g_nil'.

	self beginBlock: 'g_rettop'.
	self ins: '%gr_empty = icmp eq i32 %d, 0'.
	self term: 'br i1 %gr_empty, label %decline, label %g_rettop_ok' , self unlikelySuffix.
	self beginBlock: 'g_rettop_ok'.
	self ins: '%gr_i = add nsw i32 %d, -1'.
	self ins: '%gr_p = getelementptr inbounds [8 x i64], ptr %estk, i64 0, i32 %gr_i'.
	self ins: '%gr_v = load i64, ptr %gr_p, align 8'.
	self term: 'ret i64 %gr_v'.

	self beginBlock: 'g_nop'.
	self ins: '%pc_gnop = add nuw nsw i32 %pc, 1'.
	self term: 'br label %g_next'
]

{ #category : 'private - exec closure' }
LLVMAOTSharedClosureHelpers >> emitExecClosureBinaryAndIdentOps [

	| mpPhdr mpFsp mpStp mpOa idlA idlH idrA idrH pxPhdr pxRa pxRh pxEp pxV |
	self beginBlock: 'op_arith_add'.
	self ins: '%a_d1 = add nsw i32 %d, -1'.
	self ins: '%a_d2 = add nsw i32 %d, -2'.
	self ins: '%a_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %a_d1'.
	self ins: '%a_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %a_d2'.
	self ins: '%a_rhs = load i64, ptr %a_p1, align 8'.
	self ins: '%a_lhs = load i64, ptr %a_p2, align 8'.
	self ins: '%a_b = and i64 %a_lhs, %a_rhs'.
	self ins: '%a_smi = and i64 %a_b, 1'.
	self ins: '%a_ok = icmp ne i64 %a_smi, 0'.
	self term: 'br i1 %a_ok, label %add_smi, label %op_send_sp1' , self likelySuffix.
	self beginBlock: 'add_smi'.
	self ins: '%a_r0 = add i64 %a_rhs, -1'.
	self ins: '%a_ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %a_lhs, i64 %a_r0)'.
	self ins: '%a_res = extractvalue { i64, i1 } %a_ov, 0'.
	self ins: '%a_fl = extractvalue { i64, i1 } %a_ov, 1'.
	self term: 'br i1 %a_fl, label %op_send_sp1, label %bin_store' , self unlikelySuffix.

	self beginBlock: 'op_arith_sub'.
	self ins: '%s_d1 = add nsw i32 %d, -1'.
	self ins: '%s_d2 = add nsw i32 %d, -2'.
	self ins: '%s_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %s_d1'.
	self ins: '%s_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %s_d2'.
	self ins: '%s_rhs = load i64, ptr %s_p1, align 8'.
	self ins: '%s_lhs = load i64, ptr %s_p2, align 8'.
	self ins: '%s_b = and i64 %s_lhs, %s_rhs'.
	self ins: '%s_smi = and i64 %s_b, 1'.
	self ins: '%s_ok = icmp ne i64 %s_smi, 0'.
	self term: 'br i1 %s_ok, label %sub_smi, label %op_send_sp1' , self likelySuffix.
	self beginBlock: 'sub_smi'.
	self ins: '%s_r0 = add i64 %s_rhs, -1'.
	self ins: '%s_ov = call { i64, i1 } @llvm.ssub.with.overflow.i64(i64 %s_lhs, i64 %s_r0)'.
	self ins: '%s_res = extractvalue { i64, i1 } %s_ov, 0'.
	self ins: '%s_fl = extractvalue { i64, i1 } %s_ov, 1'.
	self term: 'br i1 %s_fl, label %op_send_sp1, label %bin_store' , self unlikelySuffix.

	self beginBlock: 'op_arith_mul'.
	self ins: '%m_d1 = add nsw i32 %d, -1'.
	self ins: '%m_d2 = add nsw i32 %d, -2'.
	self ins: '%m_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %m_d1'.
	self ins: '%m_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %m_d2'.
	self ins: '%m_rhs = load i64, ptr %m_p1, align 8'.
	self ins: '%m_lhs = load i64, ptr %m_p2, align 8'.
	self ins: '%m_b = and i64 %m_lhs, %m_rhs'.
	self ins: '%m_smi = and i64 %m_b, 1'.
	self ins: '%m_ok = icmp ne i64 %m_smi, 0'.
	self term: 'br i1 %m_ok, label %mul_smi, label %op_send_sp1' , self likelySuffix.
	self beginBlock: 'mul_smi'.
	self ins: '%m_lv = ashr i64 %m_lhs, 3'.
	self ins: '%m_rv = ashr i64 %m_rhs, 3'.
	self ins: '%m_ov = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %m_lv, i64 %m_rv)'.
	self ins: '%m_p = extractvalue { i64, i1 } %m_ov, 0'.
	self ins: '%m_fl0 = extractvalue { i64, i1 } %m_ov, 1'.
	self ins: '%m_hi = ashr i64 %m_p, 60'.
	self ins: '%m_hi1 = add i64 %m_hi, 1'.
	self ins: '%m_fl1 = icmp ugt i64 %m_hi1, 1'.
	self ins: '%m_fl = or i1 %m_fl0, %m_fl1'.
	self ins: '%m_sh = shl i64 %m_p, 3'.
	self ins: '%m_res = or i64 %m_sh, 1'.
	self term: 'br i1 %m_fl, label %op_send_sp1, label %bin_store' , self unlikelySuffix.

	self beginBlock: 'op_bitand'.
	self ins: '%ba_d1 = add nsw i32 %d, -1'.
	self ins: '%ba_d2 = add nsw i32 %d, -2'.
	self ins: '%ba_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %ba_d1'.
	self ins: '%ba_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %ba_d2'.
	self ins: '%ba_rhs = load i64, ptr %ba_p1, align 8'.
	self ins: '%ba_lhs = load i64, ptr %ba_p2, align 8'.
	self ins: '%ba_res = and i64 %ba_lhs, %ba_rhs'.
	self ins: '%ba_smi = and i64 %ba_res, 1'.
	self ins: '%ba_ok = icmp ne i64 %ba_smi, 0'.
	self term: 'br i1 %ba_ok, label %bin_store, label %op_send_sp1' , self likelySuffix.

	self beginBlock: 'op_bitor'.
	self ins: '%bo_d1 = add nsw i32 %d, -1'.
	self ins: '%bo_d2 = add nsw i32 %d, -2'.
	self ins: '%bo_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %bo_d1'.
	self ins: '%bo_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %bo_d2'.
	self ins: '%bo_rhs = load i64, ptr %bo_p1, align 8'.
	self ins: '%bo_lhs = load i64, ptr %bo_p2, align 8'.
	self ins: '%bo_b = and i64 %bo_lhs, %bo_rhs'.
	self ins: '%bo_smi = and i64 %bo_b, 1'.
	self ins: '%bo_ok = icmp ne i64 %bo_smi, 0'.
	self ins: '%bo_res = or i64 %bo_lhs, %bo_rhs'.
	self term: 'br i1 %bo_ok, label %bin_store, label %op_send_sp1' , self likelySuffix.

	self beginBlock: 'op_cmp'.
	self ins: '%c_d1 = add nsw i32 %d, -1'.
	self ins: '%c_d2 = add nsw i32 %d, -2'.
	self ins: '%c_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %c_d1'.
	self ins: '%c_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %c_d2'.
	self ins: '%c_rhs = load i64, ptr %c_p1, align 8'.
	self ins: '%c_lhs = load i64, ptr %c_p2, align 8'.
	self ins: '%c_b = and i64 %c_lhs, %c_rhs'.
	self ins: '%c_smi = and i64 %c_b, 1'.
	self ins: '%c_ok = icmp ne i64 %c_smi, 0'.
	self term: 'br i1 %c_ok, label %cmp_smi, label %op_send_sp1' , self likelySuffix.
	self beginBlock: 'cmp_smi'.
	self ins: '%c_lt = icmp slt i64 %c_lhs, %c_rhs'.
	self ins: '%c_gt = icmp sgt i64 %c_lhs, %c_rhs'.
	self ins: '%c_le = icmp sle i64 %c_lhs, %c_rhs'.
	self ins: '%c_ge = icmp sge i64 %c_lhs, %c_rhs'.
	self ins: '%c_eq = icmp eq i64 %c_lhs, %c_rhs'.
	self ins: '%c_ne = icmp ne i64 %c_lhs, %c_rhs'.
	self ins: '%c_o98 = icmp eq i32 %op, 98'.
	self ins: '%c_o99 = icmp eq i32 %op, 99'.
	self ins: '%c_o100 = icmp eq i32 %op, 100'.
	self ins: '%c_o101 = icmp eq i32 %op, 101'.
	self ins: '%c_o102 = icmp eq i32 %op, 102'.
	self ins: '%cb4 = select i1 %c_o102, i1 %c_eq, i1 %c_ne'.
	self ins: '%cb3 = select i1 %c_o101, i1 %c_ge, i1 %cb4'.
	self ins: '%cb2 = select i1 %c_o100, i1 %c_le, i1 %cb3'.
	self ins: '%cb1 = select i1 %c_o99, i1 %c_gt, i1 %cb2'.
	self ins: '%cb0_ = select i1 %c_o98, i1 %c_lt, i1 %cb1'.
	self ins: '%c_res = select i1 %cb0_, i64 %vm_true, i64 %vm_false'.
	self term: 'br label %bin_store'.

	self beginBlock: 'op_make_point'.
	self ins: '%mp_d1 = add nsw i32 %d, -1'.
	self ins: '%mp_d2 = add nsw i32 %d, -2'.
	self ins: '%mp_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %mp_d1'.
	self ins: '%mp_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %mp_d2'.
	self ins: '%mp_y = load i64, ptr %mp_p1, align 8'.
	self ins: '%mp_x = load i64, ptr %mp_p2, align 8'.
	self ins: '%mp_xt = and i64 %mp_x, 5'.
	self ins: '%mp_yt = and i64 %mp_y, 5'.
	self ins: '%mp_xok = icmp ne i64 %mp_xt, 0'.
	self ins: '%mp_yok = icmp ne i64 %mp_yt, 0'.
	mpPhdr := self loadVm: 'i64' offset: layout offPointHeader align: 8.
	mpFsp := self loadVm: 'ptr' offset: layout offFreeStartPtr align: 8.
	mpStp := self loadVm: 'ptr' offset: layout offScavengeThreshPtr align: 8.
	self ins: '%mp_hok = icmp ne i64 ' , mpPhdr , ', 0'.
	self ins: '%mp_ok1 = and i1 %mp_xok, %mp_yok'.
	self ins: '%mp_ok = and i1 %mp_ok1, %mp_hok'.
	self term: 'br i1 %mp_ok, label %mp_alloc, label %op_send_sp1' , self likelySuffix.
	self beginBlock: 'mp_alloc'.
	self ins: '%mp_fs = load i64, ptr ' , mpFsp , ', align 8'.
	self ins: '%mp_st = load i64, ptr ' , mpStp , ', align 8'.
	self ins: '%mp_nfs = add i64 %mp_fs, 24'.
	self ins: '%mp_fit = icmp ule i64 %mp_nfs, %mp_st'.
	self term: 'br i1 %mp_fit, label %mp_do, label %op_send_sp1' , self likelySuffix.
	self beginBlock: 'mp_do'.
	self ins: 'store i64 %mp_nfs, ptr ' , mpFsp , ', align 8'.
	mpOa := self oopToPtr: '%mp_fs'.
	self store: mpPhdr type: 'i64' to: mpOa offset: 0 align: 8.
	self store: '%mp_x' type: 'i64' to: mpOa offset: 8 align: 8.
	self store: '%mp_y' type: 'i64' to: mpOa offset: 16 align: 8.
	self term: 'br label %bin_store'.

	self beginBlock: 'op_ident'.
	self ins: '%id_d1 = add nsw i32 %d, -1'.
	self ins: '%id_d2 = add nsw i32 %d, -2'.
	self ins: '%id_p1 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %id_d1'.
	self ins: '%id_p2 = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %id_d2'.
	self ins: '%id_rhs = load i64, ptr %id_p1, align 8'.
	self ins: '%id_lhs = load i64, ptr %id_p2, align 8'.
	self ins: '%id_lt = and i64 %id_lhs, 7'.
	self ins: '%id_lp = icmp eq i64 %id_lt, 0'.
	self term: 'br i1 %id_lp, label %id_lfwd, label %id_chkr'.
	self beginBlock: 'id_lfwd'.
	idlA := self oopToPtr: '%id_lhs'.
	idlH := self load: 'i32' from: idlA offset: 0 align: 4.
	self ins: '%idl_fm = and i32 ' , idlH , ', 4194295'.
	self ins: '%idl_is = icmp eq i32 %idl_fm, 0'.
	self term: 'br i1 %idl_is, label %bail_generic, label %id_chkr' , self unlikelySuffix.
	self beginBlock: 'id_chkr'.
	self ins: '%id_rt = and i64 %id_rhs, 7'.
	self ins: '%id_rp = icmp eq i64 %id_rt, 0'.
	self term: 'br i1 %id_rp, label %id_rfwd, label %id_eval'.
	self beginBlock: 'id_rfwd'.
	idrA := self oopToPtr: '%id_rhs'.
	idrH := self load: 'i32' from: idrA offset: 0 align: 4.
	self ins: '%idr_fm = and i32 ' , idrH , ', 4194295'.
	self ins: '%idr_is = icmp eq i32 %idr_fm, 0'.
	self term: 'br i1 %idr_is, label %bail_generic, label %id_eval' , self unlikelySuffix.
	self beginBlock: 'id_eval'.
	self ins: '%id_eq = icmp eq i64 %id_lhs, %id_rhs'.
	self ins: '%id_is_ne = icmp eq i32 %op, 120'.
	self ins: '%id_b = xor i1 %id_eq, %id_is_ne'.
	self ins: '%id_res = select i1 %id_b, i64 %vm_true, i64 %vm_false'.
	self term: 'br label %bin_store'.

	self beginBlock: 'bin_store'.
	self ins:
		'%b_res = phi i64 [ %a_res, %add_smi ], [ %s_res, %sub_smi ], [ %m_res, %mul_smi ], [ %ba_res, %op_bitand ], [ %bo_res, %op_bitor ], [ %c_res, %cmp_smi ], [ %mp_fs, %mp_do ], [ %id_res, %id_eval ]'.
	self ins: '%b_dst = add nsw i32 %d, -2'.
	self ins: '%b_dp = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %b_dst'.
	self ins: 'store i64 %b_res, ptr %b_dp, align 8'.
	self ins: '%d_bin = add nsw i32 %d, -1'.
	self ins: '%pc_bin = add nuw nsw i32 %pc, 1'.
	self term: 'br label %next_op'.

	self beginBlock: 'op_point_xy'.
	self ins: '%px_i = add nsw i32 %d, -1'.
	self ins: '%px_p = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %px_i'.
	self ins: '%px_r = load i64, ptr %px_p, align 8'.
	self ins: '%px_rt = and i64 %px_r, 7'.
	self ins: '%px_rp = icmp eq i64 %px_rt, 0'.
	pxPhdr := self loadVm: 'i64' offset: layout offPointHeader align: 8.
	self ins: '%px_hok = icmp ne i64 ' , pxPhdr , ', 0'.
	self ins: '%px_ok0 = and i1 %px_rp, %px_hok'.
	self term: 'br i1 %px_ok0, label %px_chk, label %op_send_sp0' , self likelySuffix.
	self beginBlock: 'px_chk'.
	pxRa := self oopToPtr: '%px_r'.
	pxRh := self load: 'i32' from: pxRa offset: 0 align: 4.
	self ins: '%px_rci = and i32 ' , pxRh , ', 4194303'.
	self ins: '%px_ph32 = trunc i64 ' , pxPhdr , ' to i32'.
	self ins: '%px_pci = and i32 %px_ph32, 4194303'.
	self ins: '%px_m = icmp eq i32 %px_rci, %px_pci'.
	self term: 'br i1 %px_m, label %px_ld, label %op_send_sp0' , self likelySuffix.
	self beginBlock: 'px_ld'.
	self ins: '%px_isy = icmp eq i32 %op, 127'.
	self ins: '%px_off = select i1 %px_isy, i64 16, i64 8'.
	pxEp := self gepI8: pxRa offset: '%px_off'.
	pxV := self load: 'i64' from: pxEp offset: 0 align: 8.
	self ins: 'store i64 ' , pxV , ', ptr %px_p, align 8'.
	self ins: '%pc_px = add nuw nsw i32 %pc, 1'.
	self term: 'br label %next_op'
]

{ #category : 'private - exec closure' }
LLVMAOTSharedClosureHelpers >> emitExecClosureEntryAndFramePush [

	| clA cNa ns8 cb0 br0 cb0A cb0H cb0Ns8 cb0Hd br0A br0H limpV cpA cv |
	self beginBlock: 'entry'.
	self ins: '%estk = alloca [16 x i64], align 8'.
	self ins: '%na64 = zext i32 %nargs to i64'.
	self ins: '%exp_na0 = shl nuw nsw i64 %na64, 3'.
	self ins: '%exp_na = or i64 %exp_na0, 1'.

	clA := self oopToPtr: '%closure'.
	cNa := self load: 'i64' from: clA offset: 24 align: 8.
	ns8 := self load: 'i8' from: clA offset: 7 align: 1.
	cb0 := self load: 'i64' from: clA offset: 16 align: 8.
	br0 := self load: 'i64' from: clA offset: 32 align: 8.
	self ins: '%ok_na = icmp eq i64 ' , cNa , ', %exp_na'.
	self ins: '%ns_z = zext i8 ' , ns8 , ' to i32'.
	self ins: '%ok_ns0 = icmp uge i32 %ns_z, 4'.
	self ins: '%ok_ns1 = icmp ule i32 %ns_z, 12'.
	self ins: '%ok_ns = and i1 %ok_ns0, %ok_ns1'.
	self ins: '%cb_t = and i64 ' , cb0 , ', 7'.
	self ins: '%ok_cb0 = icmp eq i64 %cb_t, 0'.
	self ins: '%ok_01 = and i1 %ok_na, %ok_ns'.
	self ins: '%ok_02 = and i1 %ok_01, %ok_cb0'.
	self term: 'br i1 %ok_02, label %chk_cb, label %decline' , self likelySuffix.

	self beginBlock: 'chk_cb'.
	cb0A := self oopToPtr: cb0.
	cb0H := self load: 'i32' from: cb0A offset: 0 align: 4.
	cb0Ns8 := self load: 'i8' from: cb0A offset: 7 align: 1.
	cb0Hd := self load: 'i64' from: cb0A offset: 8 align: 8.
	self ins: '%cb_fm = and i32 ' , cb0H , ', 4194295'.
	self ins: '%ok_cbnf = icmp ne i32 %cb_fm, 0'.
	self ins: '%cb_f0 = lshr i32 ' , cb0H , ', 24'.
	self ins: '%cb_f = and i32 %cb_f0, 31'.
	self ins: '%ok_cbf0 = icmp uge i32 %cb_f, 24'.
	self ins: '%ok_cbf = and i1 %ok_cbnf, %ok_cbf0'.
	self ins: '%ok_sista = icmp slt i64 ' , cb0Hd , ', 0'.
	self ins: '%has_p = and i64 ' , cb0Hd , ', 524288'.
	self ins: '%no_p = icmp eq i64 %has_p, 0'.
	self ins: '%nt0 = lshr i64 ' , cb0Hd , ', 21'.
	self ins: '%nt64 = and i64 %nt0, 63'.
	self ins: '%nt = trunc i64 %nt64 to i32'.
	self ins: '%nc = sub nsw i32 %ns_z, 4'.
	self ins: '%na_nc = add nuw nsw i32 %nargs, %nc'.
	self ins: '%ok_nt0 = icmp ule i32 %na_nc, %nt'.
	self ins: '%ok_nt1 = icmp ule i32 %nt, 16'.
	self ins: '%cb_nsok = icmp ne i8 ' , cb0Ns8 , ', -1'.
	self ins: '%cb_ns32 = zext i8 ' , cb0Ns8 , ' to i32'.
	self ins: '%cb_b0 = shl nuw nsw i32 %cb_ns32, 3'.
	self ins: '%cb_b1 = add nuw nsw i32 %cb_b0, 8'.
	self ins: '%cb_pad = and i32 %cb_f, 7'.
	self ins: '%cb_tot = sub nsw i32 %cb_b1, %cb_pad'.
	self ins: '%cb_bcs64 = and i64 ' , cb0Hd , ', 262136'.
	self ins: '%cb_bcs0 = trunc i64 %cb_bcs64 to i32'.
	self ins: '%cb_bcs_chk = add nuw nsw i32 %cb_bcs0, 16'.
	self ins: '%cb_blen = sub nsw i32 %cb_tot, %cb_bcs_chk'.
	self ins: '%ok_blen = icmp ule i32 %cb_blen, 28'.
	self ins: '%ok_c1 = and i1 %ok_cbf, %ok_sista'.
	self ins: '%ok_c2 = and i1 %no_p, %ok_nt0'.
	self ins: '%ok_c3 = and i1 %ok_c1, %ok_c2'.
	self ins: '%ok_c4 = and i1 %ok_nt1, %cb_nsok'.
	self ins: '%ok_c5 = and i1 %ok_c4, %ok_blen'.
	self ins: '%ok_c = and i1 %ok_c3, %ok_c5'.
	self term: 'br i1 %ok_c, label %chk_br, label %decline' , self likelySuffix.

	self beginBlock: 'chk_br'.
	self ins: '%br_t = and i64 ' , br0 , ', 7'.
	self ins: '%br_isp = icmp eq i64 %br_t, 0'.
	self term: 'br i1 %br_isp, label %chk_brfwd, label %chk_lim'.
	self beginBlock: 'chk_brfwd'.
	br0A := self oopToPtr: br0.
	br0H := self load: 'i32' from: br0A offset: 0 align: 4.
	self ins: '%br_fm = and i32 ' , br0H , ', 4194295'.
	self ins: '%br_fwd = icmp eq i32 %br_fm, 0'.
	self term: 'br i1 %br_fwd, label %decline, label %chk_lim' , self unlikelySuffix.

	self beginBlock: 'chk_lim'.
	self ins: '%extra = sub nsw i32 %nt, %nargs'.
	self ins: '%extra64 = zext i32 %extra to i64'.
	self ins: '%extra_b = shl nuw nsw i64 %extra64, 3'.
	self ins: '%tot_b = add nuw nsw i64 %extra_b, 48'.
	self ins: '%neg_tot = sub nsw i64 0, %tot_b'.
	self ins: '%sp_base = getelementptr inbounds i8, ptr %caller_sp, i64 %neg_tot'.
	limpV := self loadVm: 'ptr' offset: layout offStackLimitPtr align: 8.
	self isWasm
		ifTrue: [
			self ins: '%hbc0 = load i32, ptr @ioHeartbeatPollCountdown, align 4'.
			self ins: '%hbd0 = sub i32 %hbc0, 1'.
			self ins: 'store i32 %hbd0, ptr @ioHeartbeatPollCountdown, align 4'.
			self ins: '%hbdue0 = icmp slt i32 %hbd0, 0'.
			self ins: '%lim0 = load ptr, ptr ' , limpV , ', align 8'.
			self ins: '%ovf0 = icmp ult ptr %sp_base, %lim0'.
			self ins: '%need_ovf0 = or i1 %hbdue0, %ovf0' ]
		ifFalse: [
			self ins: '%lim0 = load volatile ptr, ptr ' , limpV , ', align 8'.
			self ins: '%need_ovf0 = icmp ult ptr %sp_base, %lim0' ].
	self term: 'br i1 %need_ovf0, label %decline, label %push_frame' , self unlikelySuffix.

	self beginBlock: 'decline'.
	self term: 'ret i64 ' , self class aotDeclineSentinel asString.

	self beginBlock: 'push_frame'.
	self loadVm: 'i64' offset: layout offNilObj align: 8 into: '%vm_nil'.
	self loadVm: 'i64' offset: layout offTrueObj align: 8 into: '%vm_true'.
	self loadVm: 'i64' offset: layout offFalseObj align: 8 into: '%vm_false'.
	self ins: '%sp1 = getelementptr inbounds i8, ptr %caller_sp, i64 -48'.
	self ins: '%f40 = getelementptr inbounds i8, ptr %sp1, i64 40'.
	self ins: 'store ptr %caller_ip, ptr %f40, align 8'.
	self ins: '%bfp = getelementptr inbounds i8, ptr %sp1, i64 32'.
	self ins: 'store ptr %caller_fp, ptr %bfp, align 8'.
	self ins: '%f24 = getelementptr inbounds i8, ptr %sp1, i64 24'.
	self ins: 'store i64 ' , cb0 , ', ptr %f24, align 8'.
	self ins: '%f16 = getelementptr inbounds i8, ptr %sp1, i64 16'.
	self ins: 'store i64 %vm_nil, ptr %f16, align 8'.
	self ins: '%fl_na = shl nuw nsw i64 %na64, 8'.
	self ins: '%fl_v = or i64 %fl_na, 16777217'.
	self ins: '%f8 = getelementptr inbounds i8, ptr %sp1, i64 8'.
	self ins: 'store i64 %fl_v, ptr %f8, align 8'.
	self ins: 'store i64 ' , br0 , ', ptr %sp1, align 8'.
	self ins: '%has_nc = icmp ne i32 %nc, 0'.
	self term: 'br i1 %has_nc, label %copy_loop, label %after_copy'.

	self beginBlock: 'copy_loop'.
	self ins: '%ci = phi i32 [ 0, %push_frame ], [ %ci1, %copy_loop ]'.
	self ins: '%ci64 = zext i32 %ci to i64'.
	self ins: '%coff0 = shl nuw nsw i64 %ci64, 3'.
	self ins: '%coff = add nuw nsw i64 %coff0, 40'.
	cpA := self gepI8: clA offset: '%coff'.
	cv := self load: 'i64' from: cpA offset: 0 align: 8.
	self ins: '%ci_m1 = sub nsw i64 -1, %ci64'.
	self ins: '%sp_cp = getelementptr inbounds i64, ptr %sp1, i64 %ci_m1'.
	self ins: 'store i64 ' , cv , ', ptr %sp_cp, align 8'.
	self ins: '%ci1 = add nuw nsw i32 %ci, 1'.
	self ins: '%c_done = icmp eq i32 %ci1, %nc'.
	self term: 'br i1 %c_done, label %after_copy, label %copy_loop'.

	self beginBlock: 'after_copy'.
	self ins: '%nn = sub nsw i32 %nt, %na_nc'.
	self ins: '%has_nn = icmp ne i32 %nn, 0'.
	self term: 'br i1 %has_nn, label %nil_pre, label %loop_init'.

	self beginBlock: 'nil_pre'.
	self ins: '%nc64 = zext i32 %nc to i64'.
	self ins: '%neg_nc = sub nsw i64 0, %nc64'.
	self ins: '%sp_c_end = getelementptr inbounds i64, ptr %sp1, i64 %neg_nc'.
	self term: 'br label %nil_loop'.

	self beginBlock: 'nil_loop'.
	self ins: '%ni = phi i32 [ 0, %nil_pre ], [ %ni1, %nil_loop ]'.
	self ins: '%ni64 = zext i32 %ni to i64'.
	self ins: '%ni_m1 = sub nsw i64 -1, %ni64'.
	self ins: '%sp_np = getelementptr inbounds i64, ptr %sp_c_end, i64 %ni_m1'.
	self ins: 'store i64 %vm_nil, ptr %sp_np, align 8'.
	self ins: '%ni1 = add nuw nsw i32 %ni, 1'.
	self ins: '%n_done = icmp eq i32 %ni1, %nn'.
	self term: 'br i1 %n_done, label %loop_init, label %nil_loop'.

	self beginBlock: 'loop_init'.
	self ins: '%bcs64 = and i64 ' , cb0Hd , ', 262136'.
	self ins: '%bcs0 = trunc i64 %bcs64 to i32'.
	self ins: '%bcs = add nuw nsw i32 %bcs0, 16'.
	self term: 'br label %dispatch'.
	^ { cb0. br0. limpV }
]

{ #category : 'private - exec closure' }
LLVMAOTSharedClosureHelpers >> emitExecClosureFunction [

	| entryInfo cb0 br0 limpV cbA bcA op8 swLines |
	self declareRuntimeDependenciesForExecClosure.
	(self class findFunctionNamed: 'llvmir_aot_exec_closure' in: module) ifNotNil: [ :fn |
		^ fn ].
	tempCounter := 0.
	function := module
		            defineFunction: 'llvmir_aot_exec_closure'
		            returnType: LLVMType i64
		            paramTypes: {
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType ptr.
				            LLVMType i64.
				            LLVMType i32.
				            LLVMType i32 }
		            paramNames: #( 'vm' 'caller_ip' 'caller_sp' 'caller_fp' 'closure' 'nargs' 'depth' )
		            attributes: self helperAttributes.
	function linkage: 'internal'.

	entryInfo := self emitExecClosureEntryAndFramePush.
	cb0 := entryInfo first.
	br0 := entryInfo second.
	limpV := entryInfo third.

	self beginBlock: 'dispatch'.
	self ins: '%cb = phi i64 [ ' , cb0 , ', %loop_init ], [ %cb_next, %next_op ]'.
	self ins: '%br = phi i64 [ ' , br0 , ', %loop_init ], [ %br_next, %next_op ]'.
	self ins: '%pc = phi i32 [ %bcs, %loop_init ], [ %pc_next, %next_op ]'.
	self ins: '%d = phi i32 [ 0, %loop_init ], [ %d_next, %next_op ]'.
	self ins: '%ext_a = phi i32 [ 0, %loop_init ], [ %ext_a_next, %next_op ]'.
	self ins: '%ext_b = phi i64 [ 0, %loop_init ], [ %ext_b_next, %next_op ]'.
	self ins: '%has_ext = phi i32 [ 0, %loop_init ], [ %has_ext_next, %next_op ]'.
	self ins: '%op_start = phi i32 [ %bcs, %loop_init ], [ %op_start_next, %next_op ]'.
	cbA := self oopToPtr: '%cb'.
	bcA := self gepI8: cbA offsetI32Zext: '%pc'.
	op8 := self load: 'i8' from: bcA offset: 0 align: 1.
	self ins: '%op = zext i8 ' , op8 , ' to i32'.

	swLines := OrderedCollection new.
	0 to: 15 do: [ :k | swLines add: '    i32 ' , k asString , ', label %op_push_ivar' ].
	16 to: 31 do: [ :k | swLines add: '    i32 ' , k asString , ', label %op_push_litvar' ].
	32 to: 63 do: [ :k | swLines add: '    i32 ' , k asString , ', label %op_push_lit' ].
	64 to: 75 do: [ :k | swLines add: '    i32 ' , k asString , ', label %op_push_temp' ].
	128 to: 175 do: [ :k | swLines add: '    i32 ' , k asString , ', label %op_send_lit' ].
	176 to: 183 do: [ :k | swLines add: '    i32 ' , k asString , ', label %sj_uncond' ].
	184 to: 199 do: [ :k | swLines add: '    i32 ' , k asString , ', label %sj_cond' ].
	200 to: 207 do: [ :k | swLines add: '    i32 ' , k asString , ', label %siv_short' ].
	208 to: 215 do: [ :k | swLines add: '    i32 ' , k asString , ', label %stmp_short' ].
	#(
		#( 76 'op_push_rcvr' ) #( 77 'op_push_true' ) #( 78 'op_push_false' ) #( 79 'op_push_nil' )
		#( 80 'op_push_0' ) #( 81 'op_push_1' ) #( 83 'op_dup' )
		#( 93 'op_ret_nil' ) #( 94 'op_ret_top' ) #( 95 'op_nop' )
		#( 96 'op_arith_add' ) #( 97 'op_arith_sub' )
		#( 98 'op_cmp' ) #( 99 'op_cmp' ) #( 100 'op_cmp' ) #( 101 'op_cmp' ) #( 102 'op_cmp' ) #( 103 'op_cmp' )
		#( 104 'op_arith_mul' )
		#( 105 'op_send_sp1' ) #( 106 'op_send_sp1' ) #( 107 'op_make_point' )
		#( 108 'op_send_sp1' ) #( 109 'op_send_sp1' )
		#( 110 'op_bitand' ) #( 111 'op_bitor' )
		#( 112 'op_send_sp1' ) #( 113 'op_send_sp2' ) #( 114 'op_send_sp0' )
		#( 115 'op_send_sp0' ) #( 116 'op_send_sp1' ) #( 117 'op_send_sp0' )
		#( 118 'op_ident' ) #( 119 'op_send_sp0' ) #( 120 'op_ident' )
		#( 121 'op_send_sp0' ) #( 122 'op_send_sp1' ) #( 123 'op_send_sp1' )
		#( 124 'op_send_sp0' ) #( 125 'op_send_sp1' )
		#( 126 'op_point_xy' ) #( 127 'op_point_xy' )
		#( 216 'op_pop' )
		#( 224 'op_ext_a' ) #( 225 'op_ext_b' )
		#( 226 'op_push_ivar_u8' ) #( 227 'op_push_litvar_u8' )
		#( 228 'op_push_lit_u8' ) #( 229 'op_push_temp_u8' )
		#( 232 'op_push_int_u8' ) #( 233 'op_push_char_u8' )
		#( 234 'op_send_ext' ) #( 237 'op_jump_u8' )
		#( 238 'op_jcond_u8' ) #( 239 'op_jcond_u8' )
		#( 240 'op_st_ivar_u8' ) #( 242 'op_st_temp_u8' )
		#( 243 'op_st_ivar_u8' ) #( 245 'op_st_temp_u8' )
		#( 251 'op_push_rem_temp' ) #( 252 'op_st_rem_temp' ) #( 253 'op_st_rem_temp' )
	) do: [ :pair |
		swLines add: '    i32 ' , pair first asString , ', label %' , pair second ].
	self emitSwitchOn: '%op' defaultLabel: 'bail_generic' caseLines: swLines.

	self emitExecClosurePushesAndReturnsWithCbPtr: cbA bcPtr: bcA.
	self emitExecClosureBinaryAndIdentOps.
	self emitExecClosureJumpsStoresAndExtsWithBcPtr: bcA limPtr: limpV.
	self emitExecClosureSendsJoinAndBailWithCbPtr: cbA bcPtr: bcA.
	^ function
]

{ #category : 'private - exec closure' }
LLVMAOTSharedClosureHelpers >> emitExecClosureJumpsStoresAndExtsWithBcPtr: bcA limPtr: limpV [

	| juB1 jcB1 sivB1 sivRa sivH sivSm sivOm sivPs sivEp stmpB1 rtRi rtTi rtA rtEp srtRi srtTi srtSm srtOm srtPs srtA srtH srtEp eaB1 ebB1 |
	self beginBlock: 'op_pop'.
	self ins: '%d_pop = add nsw i32 %d, -1'.
	self ins: '%pc_pop = add nuw nsw i32 %pc, 1'.
	self term: 'br label %next_op'.

	self beginBlock: 'sj_uncond'.
	self ins: '%sj_off0 = and i32 %op, 7'.
	self ins: '%sj_off = add nuw nsw i32 %sj_off0, 2'.
	self ins: '%pc_sju = add nuw nsw i32 %pc, %sj_off'.
	self term: 'br label %next_op'.

	self beginBlock: 'sj_cond'.
	self ins: '%sjc_off0 = and i32 %op, 7'.
	self ins: '%sjc_off = add nuw nsw i32 %sjc_off0, 1'.
	self ins: '%sjc_isf = icmp uge i32 %op, 192'.
	self term: 'br label %do_jcond'.

	self beginBlock: 'siv_short'.
	self ins: '%siv_i0 = sub nsw i32 %op, 200'.
	self term: 'br label %siv_do'.

	self beginBlock: 'stmp_short'.
	self ins: '%stmp_i0 = sub nsw i32 %op, 208'.
	self term: 'br label %stmp_do'.

	self beginBlock: 'op_jump_u8'.
	self ins: '%ju_lo = icmp sge i64 %ext_b, -8388608'.
	self ins: '%ju_hi = icmp sle i64 %ext_b, 8388607'.
	self ins: '%ju_rng = and i1 %ju_lo, %ju_hi'.
	self term: 'br i1 %ju_rng, label %ju_do, label %bail_generic' , self likelySuffix.
	self beginBlock: 'ju_do'.
	juB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%ju_u = zext i8 ' , juB1 , ' to i32'.
	self ins: '%ju_eb32 = trunc i64 %ext_b to i32'.
	self ins: '%ju_eb = shl i32 %ju_eb32, 8'.
	self ins: '%ju_off = add i32 %ju_u, %ju_eb'.
	self ins: '%ju_isback = icmp slt i32 %ju_off, 0'.
	self ins: '%pc_ju_next = add i32 %pc, 2'.
	self ins: '%pc_ju_tgt = add i32 %pc_ju_next, %ju_off'.
	self term: 'br i1 %ju_isback, label %ju_back, label %next_op'.

	self beginBlock: 'ju_back'.
	self ins: '%jb_d64 = zext i32 %d to i64'.
	self ins: '%jb_db = shl nuw nsw i64 %jb_d64, 3'.
	self ins: '%jb_ndb = sub nsw i64 0, %jb_db'.
	self ins: '%jb_sp = getelementptr inbounds i8, ptr %sp_base, i64 %jb_ndb'.
	self isWasm
		ifTrue: [
			self ins: '%hbc_b = load i32, ptr @ioHeartbeatPollCountdown, align 4'.
			self ins: '%hbd_b = sub i32 %hbc_b, 1'.
			self ins: 'store i32 %hbd_b, ptr @ioHeartbeatPollCountdown, align 4'.
			self ins: '%hbdue_b = icmp slt i32 %hbd_b, 0'.
			self ins: '%lim_b = load ptr, ptr ' , limpV , ', align 8'.
			self ins: '%ovf_b = icmp ult ptr %jb_sp, %lim_b'.
			self ins: '%chk_b = or i1 %hbdue_b, %ovf_b' ]
		ifFalse: [
			self ins: '%lim_b = load volatile ptr, ptr ' , limpV , ', align 8'.
			self ins: '%chk_b = icmp ult ptr %jb_sp, %lim_b' ].
	self term: 'br i1 %chk_b, label %bail_generic, label %next_op' , self unlikelySuffix.

	self beginBlock: 'op_jcond_u8'.
	self ins: '%jc_lo = icmp sge i64 %ext_b, -8388608'.
	self ins: '%jc_hi = icmp sle i64 %ext_b, 8388607'.
	self ins: '%jc_rng = and i1 %jc_lo, %jc_hi'.
	self term: 'br i1 %jc_rng, label %jc_do, label %bail_generic' , self likelySuffix.
	self beginBlock: 'jc_do'.
	jcB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%jc_u = zext i8 ' , jcB1 , ' to i32'.
	self ins: '%jc_eb32 = trunc i64 %ext_b to i32'.
	self ins: '%jc_eb = shl i32 %jc_eb32, 8'.
	self ins: '%jc_off = add i32 %jc_u, %jc_eb'.
	self ins: '%jc_isf = icmp eq i32 %op, 239'.
	self term: 'br label %do_jcond'.

	self beginBlock: 'do_jcond'.
	self ins: '%j_off = phi i32 [ %sjc_off, %sj_cond ], [ %jc_off, %jc_do ]'.
	self ins: '%j_step = phi i32 [ 1, %sj_cond ], [ 2, %jc_do ]'.
	self ins: '%j_isf = phi i1 [ %sjc_isf, %sj_cond ], [ %jc_isf, %jc_do ]'.
	self ins: '%j_d1 = add nsw i32 %d, -1'.
	self ins: '%j_p = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %j_d1'.
	self ins: '%j_v = load i64, ptr %j_p, align 8'.
	self ins: '%j_ist = icmp eq i64 %j_v, %vm_true'.
	self ins: '%j_isfv = icmp eq i64 %j_v, %vm_false'.
	self ins: '%j_isb = or i1 %j_ist, %j_isfv'.
	self term: 'br i1 %j_isb, label %jcond_ok, label %bail_generic' , self likelySuffix.
	self beginBlock: 'jcond_ok'.
	self ins: '%j_take = select i1 %j_isf, i1 %j_isfv, i1 %j_ist'.
	self ins: '%j_pc0 = add nuw nsw i32 %pc, %j_step'.
	self ins: '%j_pc1 = add i32 %j_pc0, %j_off'.
	self ins: '%pc_jc = select i1 %j_take, i32 %j_pc1, i32 %j_pc0'.
	self term: 'br label %next_op'.

	self beginBlock: 'op_st_ivar_u8'.
	sivB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%siv_u = zext i8 ' , sivB1 , ' to i32'.
	self ins: '%siv_ea = shl i32 %ext_a, 8'.
	self ins: '%siv_ex = or i32 %siv_ea, %siv_u'.
	self ins: '%siv_ispop_u = icmp eq i32 %op, 240'.
	self term: 'br label %siv_do'.
	self beginBlock: 'siv_do'.
	self ins: '%siv_idx = phi i32 [ %siv_i0, %siv_short ], [ %siv_ex, %op_st_ivar_u8 ]'.
	self ins: '%siv_step = phi i32 [ 1, %siv_short ], [ 2, %op_st_ivar_u8 ]'.
	self ins: '%siv_pop = phi i1 [ true, %siv_short ], [ %siv_ispop_u, %op_st_ivar_u8 ]'.
	self ins: '%siv_d1 = add nsw i32 %d, -1'.
	self ins: '%siv_vp = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %siv_d1'.
	self ins: '%siv_val = load i64, ptr %siv_vp, align 8'.
	sivRa := self oopToPtr: '%br'.
	sivH := self load: 'i32' from: sivRa offset: 0 align: 4.
	sivSm := self loadVm: 'i64' offset: layout offSpaceMaskToUse align: 8.
	sivOm := self loadVm: 'i64' offset: layout offOldSpaceMask align: 8.
	sivPs := self loadVm: 'i64' offset: layout offPermSpaceStart align: 8.
	self ins: '%siv_imm = and i32 ' , sivH , ', 8388608'.
	self ins: '%siv_mut = icmp eq i32 %siv_imm, 0'.
	self ins: '%siv_ci = and i32 ' , sivH , ', 4194303'.
	self ins: '%siv_notctx = icmp ne i32 %siv_ci, 36'.
	self ins: '%siv_ok0 = and i1 %siv_mut, %siv_notctx'.
	self term: 'br i1 %siv_ok0, label %siv_wb, label %bail_generic' , self likelySuffix.
	self beginBlock: 'siv_wb'.
	self ins: '%siv_vt = and i64 %siv_val, 7'.
	self ins: '%siv_vimm = icmp ne i64 %siv_vt, 0'.
	self ins: '%siv_rm = and i64 %br, ' , sivSm.
	self ins: '%siv_old = icmp eq i64 %siv_rm, ' , sivOm.
	self ins: '%siv_perm = icmp uge i64 %br, ' , sivPs.
	self ins: '%siv_vptr = xor i1 %siv_vimm, true'.
	self ins: '%siv_oldptr = and i1 %siv_old, %siv_vptr'.
	self ins: '%siv_wb_chk = or i1 %siv_perm, %siv_oldptr'.
	self term: 'br i1 %siv_wb_chk, label %bail_generic, label %siv_st' , self unlikelySuffix.
	self beginBlock: 'siv_st'.
	self ins: '%siv_i64 = zext i32 %siv_idx to i64'.
	self ins: '%siv_o0 = shl nuw nsw i64 %siv_i64, 3'.
	self ins: '%siv_o = add nuw nsw i64 %siv_o0, 8'.
	sivEp := self gepI8: sivRa offset: '%siv_o'.
	self store: '%siv_val' type: 'i64' to: sivEp offset: 0 align: 8.
	self ins: '%d_siv = select i1 %siv_pop, i32 %siv_d1, i32 %d'.
	self ins: '%pc_siv = add nuw nsw i32 %pc, %siv_step'.
	self term: 'br label %next_op'.

	self beginBlock: 'op_st_temp_u8'.
	stmpB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%stmp_u = zext i8 ' , stmpB1 , ' to i32'.
	self ins: '%stmp_ispop_u = icmp eq i32 %op, 242'.
	self term: 'br label %stmp_do'.
	self beginBlock: 'stmp_do'.
	self ins: '%stmp_idx = phi i32 [ %stmp_i0, %stmp_short ], [ %stmp_u, %op_st_temp_u8 ]'.
	self ins: '%stmp_step = phi i32 [ 1, %stmp_short ], [ 2, %op_st_temp_u8 ]'.
	self ins: '%stmp_pop = phi i1 [ true, %stmp_short ], [ %stmp_ispop_u, %op_st_temp_u8 ]'.
	self ins: '%stmp_d1 = add nsw i32 %d, -1'.
	self ins: '%stmp_vp = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %stmp_d1'.
	self ins: '%stmp_val = load i64, ptr %stmp_vp, align 8'.
	self emitFrameTempPtrInto: '%stmp_p' indexI32: '%stmp_idx' prefix: 'stmp'.
	self ins: 'store i64 %stmp_val, ptr %stmp_p, align 8'.
	self ins: '%d_stmp = select i1 %stmp_pop, i32 %stmp_d1, i32 %d'.
	self ins: '%pc_stmp = add nuw nsw i32 %pc, %stmp_step'.
	self term: 'br label %next_op'.

	self beginBlock: 'op_push_rem_temp'.
	rtRi := self load: 'i8' from: bcA offset: 1 align: 1.
	rtTi := self load: 'i8' from: bcA offset: 2 align: 1.
	self ins: '%rt_ri64 = zext i8 ' , rtRi , ' to i64'.
	self ins: '%rt_ti32 = zext i8 ' , rtTi , ' to i32'.
	self emitFrameTempPtrInto: '%rt_tvp' indexI32: '%rt_ti32' prefix: 'rt'.
	self ins: '%rt_tv = load i64, ptr %rt_tvp, align 8'.
	self ins: '%rt_so0 = shl nuw nsw i64 %rt_ri64, 3'.
	self ins: '%rt_so = add nuw nsw i64 %rt_so0, 8'.
	rtA := self oopToPtr: '%rt_tv'.
	rtEp := self gepI8: rtA offset: '%rt_so'.
	self load: 'i64' from: rtEp offset: 0 align: 8 into: '%rt_val'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_st_rem_temp'.
	srtRi := self load: 'i8' from: bcA offset: 1 align: 1.
	srtTi := self load: 'i8' from: bcA offset: 2 align: 1.
	self ins: '%srt_ri64 = zext i8 ' , srtRi , ' to i64'.
	self ins: '%srt_ti32 = zext i8 ' , srtTi , ' to i32'.
	self ins: '%srt_d1 = add nsw i32 %d, -1'.
	self ins: '%srt_vp = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i32 %srt_d1'.
	self ins: '%srt_val = load i64, ptr %srt_vp, align 8'.
	self emitFrameTempPtrInto: '%srt_tvp' indexI32: '%srt_ti32' prefix: 'srt'.
	self ins: '%srt_tv = load i64, ptr %srt_tvp, align 8'.
	self ins: '%srt_tvt = and i64 %srt_tv, 7'.
	self ins: '%srt_tvp_ok = icmp eq i64 %srt_tvt, 0'.
	self term: 'br i1 %srt_tvp_ok, label %srt_tvhdr, label %bail_generic' , self likelySuffix.
	self beginBlock: 'srt_tvhdr'.
	srtA := self oopToPtr: '%srt_tv'.
	srtH := self load: 'i32' from: srtA offset: 0 align: 4.
	srtPs := self loadVm: 'i64' offset: layout offPermSpaceStart align: 8.
	self ins: '%srt_fm = and i32 ' , srtH , ', 4194295'.
	self ins: '%srt_nf = icmp ne i32 %srt_fm, 0'.
	self ins: '%srt_im = and i32 ' , srtH , ', 8388608'.
	self ins: '%srt_mut = icmp eq i32 %srt_im, 0'.
	self ins: '%srt_np = icmp ult i64 %srt_tv, ' , srtPs.
	self ins: '%srt_hok0 = and i1 %srt_nf, %srt_mut'.
	self ins: '%srt_hok = and i1 %srt_hok0, %srt_np'.
	self term: 'br i1 %srt_hok, label %srt_vchk, label %bail_generic' , self likelySuffix.
	self beginBlock: 'srt_vchk'.
	self ins: '%srt_vt = and i64 %srt_val, 7'.
	self ins: '%srt_vptr = icmp eq i64 %srt_vt, 0'.
	self term: 'br i1 %srt_vptr, label %srt_wb, label %srt_st' , self unlikelySuffix.
	self beginBlock: 'srt_wb'.
	srtSm := self loadVm: 'i64' offset: layout offSpaceMaskToUse align: 8.
	srtOm := self loadVm: 'i64' offset: layout offOldSpaceMask align: 8.
	self ins: '%srt_rm = and i64 %srt_tv, ' , srtSm.
	self ins: '%srt_old = icmp eq i64 %srt_rm, ' , srtOm.
	self term: 'br i1 %srt_old, label %bail_generic, label %srt_st' , self unlikelySuffix.
	self beginBlock: 'srt_st'.
	self ins: '%srt_so0 = shl nuw nsw i64 %srt_ri64, 3'.
	self ins: '%srt_so = add nuw nsw i64 %srt_so0, 8'.
	srtEp := self gepI8: srtA offset: '%srt_so'.
	self store: '%srt_val' type: 'i64' to: srtEp offset: 0 align: 8.
	self ins: '%srt_ispop = icmp eq i32 %op, 253'.
	self ins: '%d_srt = select i1 %srt_ispop, i32 %srt_d1, i32 %d'.
	self ins: '%pc_srt = add nuw nsw i32 %pc, 3'.
	self term: 'br label %next_op'.

	self beginBlock: 'op_ext_a'.
	eaB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%ea_u = zext i8 ' , eaB1 , ' to i32'.
	self ins: '%ea_sh = shl i32 %ext_a, 8'.
	self ins: '%ea_new = or i32 %ea_sh, %ea_u'.
	self ins: '%he_ea = or i32 %has_ext, 1'.
	self ins: '%pc_ea = add nuw nsw i32 %pc, 2'.
	self term: 'br label %next_op'.

	self beginBlock: 'op_ext_b'.
	ebB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%eb_u = zext i8 ' , ebB1 , ' to i64'.
	self ins: '%eb_s = sext i8 ' , ebB1 , ' to i64'.
	self ins: '%eb_has = and i32 %has_ext, 2'.
	self ins: '%eb_first = icmp eq i32 %eb_has, 0'.
	self ins: '%eb_b = select i1 %eb_first, i64 %eb_s, i64 %eb_u'.
	self ins: '%eb_sh = shl i64 %ext_b, 8'.
	self ins: '%eb_new = add i64 %eb_sh, %eb_b'.
	self ins: '%he_eb = or i32 %has_ext, 3'.
	self ins: '%pc_eb = add nuw nsw i32 %pc, 2'.
	self term: 'br label %next_op'
]

{ #category : 'private - exec closure' }
LLVMAOTSharedClosureHelpers >> emitExecClosurePushesAndReturnsWithCbPtr: cbA bcPtr: bcA [

	| ivB1 brA brH brA2 ivP lvB1 lvLp lvOop lvA lvH litB1 litP tmpB1 piB1 pcB1 |
	self beginBlock: 'do_push'.
	self ins:
		'%pv = phi i64 [ %br, %op_push_rcvr ], [ %vm_true, %op_push_true ], [ %vm_false, %op_push_false ], [ %vm_nil, %op_push_nil ], [ 1, %op_push_0 ], [ 9, %op_push_1 ], [ %dup_v, %op_dup ], [ %iv_val, %iv_ld ], [ %lv_val, %lv_ld ], [ %lit_val, %lit_do ], [ %tv_val, %tmp_do ], [ %int_smi, %op_push_int_u8 ], [ %ch_oop, %op_push_char_u8 ], [ %rt_val, %op_push_rem_temp ]'.
	self ins:
		'%pstep = phi i32 [ 1, %op_push_rcvr ], [ 1, %op_push_true ], [ 1, %op_push_false ], [ 1, %op_push_nil ], [ 1, %op_push_0 ], [ 1, %op_push_1 ], [ 1, %op_dup ], [ %iv_step, %iv_ld ], [ %lv_step, %lv_ld ], [ %lit_step, %lit_do ], [ %tmp_step, %tmp_do ], [ 2, %op_push_int_u8 ], [ 2, %op_push_char_u8 ], [ 3, %op_push_rem_temp ]'.
	self ins: '%d_ov = icmp uge i32 %d, 16'.
	self term: 'br i1 %d_ov, label %bail_generic, label %do_push_ok' , self unlikelySuffix.
	self beginBlock: 'do_push_ok'.
	self ins: '%d64_p = zext i32 %d to i64'.
	self ins: '%ep_p = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %d64_p'.
	self ins: 'store i64 %pv, ptr %ep_p, align 8'.
	self ins: '%d_p1 = add nuw nsw i32 %d, 1'.
	self ins: '%pc_p1 = add nuw nsw i32 %pc, %pstep'.
	self term: 'br label %next_op'.

	#( 'op_push_rcvr' 'op_push_true' 'op_push_false' 'op_push_nil' 'op_push_0' 'op_push_1' ) do: [ :blkName |
		self beginBlock: blkName.
		self term: 'br label %do_push' ].

	self beginBlock: 'op_dup'.
	self ins: '%dup_i = add nsw i32 %d, -1'.
	self ins: '%dup_i64 = zext i32 %dup_i to i64'.
	self ins: '%dup_p = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %dup_i64'.
	self ins: '%dup_v = load i64, ptr %dup_p, align 8'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_push_ivar'.
	self term: 'br label %iv_do'.
	self beginBlock: 'op_push_ivar_u8'.
	ivB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%iv_u = zext i8 ' , ivB1 , ' to i32'.
	self ins: '%iv_ea = shl i32 %ext_a, 8'.
	self ins: '%iv_ex = or i32 %iv_ea, %iv_u'.
	self term: 'br label %iv_do'.
	self beginBlock: 'iv_do'.
	self ins: '%iv_idx = phi i32 [ %op, %op_push_ivar ], [ %iv_ex, %op_push_ivar_u8 ]'.
	self ins: '%iv_step = phi i32 [ 1, %op_push_ivar ], [ 2, %op_push_ivar_u8 ]'.
	self ins: '%iv_le2 = icmp ule i32 %iv_idx, 2'.
	self term: 'br i1 %iv_le2, label %iv_chk_ctx, label %iv_ld'.
	self beginBlock: 'iv_chk_ctx'.
	brA := self oopToPtr: '%br'.
	brH := self load: 'i32' from: brA offset: 0 align: 4.
	self ins: '%br_ci = and i32 ' , brH , ', 4194303'.
	self ins: '%is_ctx = icmp eq i32 %br_ci, 36'.
	self term: 'br i1 %is_ctx, label %bail_generic, label %iv_ld' , self unlikelySuffix.
	self beginBlock: 'iv_ld'.
	self ins: '%iv_i64 = zext i32 %iv_idx to i64'.
	self ins: '%iv_o0 = shl nuw nsw i64 %iv_i64, 3'.
	self ins: '%iv_o = add nuw nsw i64 %iv_o0, 8'.
	brA2 := self oopToPtr: '%br'.
	ivP := self gepI8: brA2 offset: '%iv_o'.
	self load: 'i64' from: ivP offset: 0 align: 8 into: '%iv_val'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_push_litvar'.
	self ins: '%lv_i0 = sub nsw i32 %op, 16'.
	self term: 'br label %lv_do'.
	self beginBlock: 'op_push_litvar_u8'.
	lvB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%lv_u = zext i8 ' , lvB1 , ' to i32'.
	self ins: '%lv_ea = shl i32 %ext_a, 8'.
	self ins: '%lv_ex = or i32 %lv_ea, %lv_u'.
	self term: 'br label %lv_do'.
	self beginBlock: 'lv_do'.
	self ins: '%lv_idx = phi i32 [ %lv_i0, %op_push_litvar ], [ %lv_ex, %op_push_litvar_u8 ]'.
	self ins: '%lv_step = phi i32 [ 1, %op_push_litvar ], [ 2, %op_push_litvar_u8 ]'.
	self ins: '%lv_i64 = zext i32 %lv_idx to i64'.
	self ins: '%lv_o0 = shl nuw nsw i64 %lv_i64, 3'.
	self ins: '%lv_o = add nuw nsw i64 %lv_o0, 16'.
	lvLp := self gepI8: cbA offset: '%lv_o'.
	lvOop := self load: 'i64' from: lvLp offset: 0 align: 8.
	self ins: '%lv_t = and i64 ' , lvOop , ', 7'.
	self ins: '%lv_isp = icmp eq i64 %lv_t, 0'.
	self term: 'br i1 %lv_isp, label %lv_chk, label %bail_generic' , self likelySuffix.
	self beginBlock: 'lv_chk'.
	lvA := self oopToPtr: lvOop.
	lvH := self load: 'i32' from: lvA offset: 0 align: 4.
	self ins: '%lv_fm = and i32 ' , lvH , ', 4194295'.
	self ins: '%lv_fwd = icmp eq i32 %lv_fm, 0'.
	self term: 'br i1 %lv_fwd, label %bail_generic, label %lv_ld' , self unlikelySuffix.
	self beginBlock: 'lv_ld'.
	self load: 'i64' from: lvA offset: 16 align: 8 into: '%lv_val'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_push_lit'.
	self ins: '%lit_i0 = sub nsw i32 %op, 32'.
	self term: 'br label %lit_do'.
	self beginBlock: 'op_push_lit_u8'.
	litB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%lit_u = zext i8 ' , litB1 , ' to i32'.
	self ins: '%lit_ea = shl i32 %ext_a, 8'.
	self ins: '%lit_ex = or i32 %lit_ea, %lit_u'.
	self term: 'br label %lit_do'.
	self beginBlock: 'lit_do'.
	self ins: '%lit_idx = phi i32 [ %lit_i0, %op_push_lit ], [ %lit_ex, %op_push_lit_u8 ]'.
	self ins: '%lit_step = phi i32 [ 1, %op_push_lit ], [ 2, %op_push_lit_u8 ]'.
	self ins: '%lit_i64 = zext i32 %lit_idx to i64'.
	self ins: '%lit_o0 = shl nuw nsw i64 %lit_i64, 3'.
	self ins: '%lit_o = add nuw nsw i64 %lit_o0, 16'.
	litP := self gepI8: cbA offset: '%lit_o'.
	self load: 'i64' from: litP offset: 0 align: 8 into: '%lit_val'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_push_temp'.
	self ins: '%tmp_i0 = sub nsw i32 %op, 64'.
	self term: 'br label %tmp_do'.
	self beginBlock: 'op_push_temp_u8'.
	tmpB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%tmp_u = zext i8 ' , tmpB1 , ' to i32'.
	self term: 'br label %tmp_do'.
	self beginBlock: 'tmp_do'.
	self ins: '%tmp_idx = phi i32 [ %tmp_i0, %op_push_temp ], [ %tmp_u, %op_push_temp_u8 ]'.
	self ins: '%tmp_step = phi i32 [ 1, %op_push_temp ], [ 2, %op_push_temp_u8 ]'.
	self emitFrameTempPtrInto: '%tmp_p' indexI32: '%tmp_idx' prefix: 'tmp'.
	self ins: '%tv_val = load i64, ptr %tmp_p, align 8'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_push_int_u8'.
	piB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%pi_u = zext i8 ' , piB1 , ' to i64'.
	self ins: '%pi_eb = shl i64 %ext_b, 8'.
	self ins: '%pi_v64 = add i64 %pi_u, %pi_eb'.
	self ins: '%pi_sh = shl i64 %pi_v64, 3'.
	self ins: '%int_smi = or i64 %pi_sh, 1'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_push_char_u8'.
	pcB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%pch_u = zext i8 ' , pcB1 , ' to i32'.
	self ins: '%pch_ea = shl i32 %ext_a, 8'.
	self ins: '%pch_v32 = or i32 %pch_ea, %pch_u'.
	self ins: '%pch_v64 = zext i32 %pch_v32 to i64'.
	self ins: '%pch_sh = shl i64 %pch_v64, 3'.
	self ins: '%ch_oop = or i64 %pch_sh, 2'.
	self term: 'br label %do_push'.

	self beginBlock: 'op_ret_nil'.
	self term: 'br label %do_blk_ret'.

	"CRITICAL verify_ir.py + --mutate-real anchor: %rt_empty == 0 -> br label %bail_generic BEFORE any %estk GEP!"
	self beginBlock: 'op_ret_top'.
	self ins: '%rt_empty = icmp eq i32 %d, 0'.
	self term: 'br i1 %rt_empty, label %bail_generic, label %op_ret_top_ok' , self unlikelySuffix.
	self beginBlock: 'op_ret_top_ok'.
	self ins: '%rt_i = add nsw i32 %d, -1'.
	self ins: '%rt_i64 = zext i32 %rt_i to i64'.
	self ins: '%rt_p = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %rt_i64'.
	self ins: '%rt_v = load i64, ptr %rt_p, align 8'.
	self term: 'br label %do_blk_ret'.

	self beginBlock: 'do_blk_ret'.
	self ins: '%ret_v = phi i64 [ %vm_nil, %op_ret_nil ], [ %rt_v, %op_ret_top_ok ]'.
	self ins: '%fl_p_ret = getelementptr inbounds i8, ptr %bfp, i64 -24'.
	self ins: '%fl_ret = load i32, ptr %fl_p_ret, align 4'.
	self ins: '%has_ctx = and i32 %fl_ret, 65536'.
	self ins: '%unmarried = icmp eq i32 %has_ctx, 0'.
	self term: 'br i1 %unmarried, label %ret_fast, label %bail_generic' , self likelySuffix.
	self beginBlock: 'ret_fast'.
	self term: 'ret i64 %ret_v'.

	self beginBlock: 'op_nop'.
	self ins: '%pc_nop = add nuw nsw i32 %pc, 1'.
	self term: 'br label %next_op'
]

{ #category : 'private - exec closure' }
LLVMAOTSharedClosureHelpers >> emitExecClosureSendsJoinAndBailWithCbPtr: cbA bcPtr: bcA [

	| splOop splA splEp spSel slEp slSel seB1 seEp seSel sRa sRh cbPtrS cbPtrB |
	self beginBlock: 'op_send_sp0'.
	self term: 'br label %send_sp_do'.
	self beginBlock: 'op_send_sp1'.
	self term: 'br label %send_sp_do'.
	self beginBlock: 'op_send_sp2'.
	self term: 'br label %send_sp_do'.

	self beginBlock: 'send_sp_do'.
	self ins: '%sp_na = phi i32 [ 0, %op_send_sp0 ], [ 1, %op_send_sp1 ], [ 2, %op_send_sp2 ]'.
	self ins: '%sp_idx = sub nsw i32 %op, 96'.
	self ins: '%sp_i64 = zext i32 %sp_idx to i64'.
	self ins: '%sp_off0 = shl nuw nsw i64 %sp_i64, 4'.
	self ins: '%sp_off = add nuw nsw i64 %sp_off0, 8'.
	splOop := self loadVm: 'i64' offset: layout offSpecialSelectorsOop align: 8.
	splA := self oopToPtr: splOop.
	splEp := self gepI8: splA offset: '%sp_off'.
	spSel := self load: 'i64' from: splEp offset: 0 align: 8.
	self ins: '%sp_is_nil = icmp eq i64 ' , spSel , ', %vm_nil'.
	self term: 'br i1 %sp_is_nil, label %bail_generic, label %send_sp_ok' , self unlikelySuffix.

	self beginBlock: 'send_sp_ok'.
	self term: 'br label %do_send'.

	self beginBlock: 'op_send_lit'.
	self ins: '%sl_sub = sub nsw i32 %op, 128'.
	self ins: '%sl_na = lshr i32 %sl_sub, 4'.
	self ins: '%sl_li = and i32 %sl_sub, 15'.
	self ins: '%sl_li64 = zext i32 %sl_li to i64'.
	self ins: '%sl_off0 = shl nuw nsw i64 %sl_li64, 3'.
	self ins: '%sl_off = add nuw nsw i64 %sl_off0, 16'.
	slEp := self gepI8: cbA offset: '%sl_off'.
	slSel := self load: 'i64' from: slEp offset: 0 align: 8.
	self term: 'br label %do_send'.

	self beginBlock: 'op_send_ext'.
	self ins: '%se_eb_ok = icmp ule i64 %ext_b, 31'.
	self term: 'br i1 %se_eb_ok, label %se_do, label %bail_generic' , self likelySuffix.
	self beginBlock: 'se_do'.
	seB1 := self load: 'i8' from: bcA offset: 1 align: 1.
	self ins: '%se_u = zext i8 ' , seB1 , ' to i32'.
	self ins: '%se_li0 = lshr i32 %se_u, 3'.
	self ins: '%se_ea = shl i32 %ext_a, 5'.
	self ins: '%se_li = add i32 %se_li0, %se_ea'.
	self ins: '%se_na0 = and i32 %se_u, 7'.
	self ins: '%se_eb32 = trunc i64 %ext_b to i32'.
	self ins: '%se_eb = shl i32 %se_eb32, 3'.
	self ins: '%se_na = add i32 %se_na0, %se_eb'.
	self ins: '%se_li64 = zext i32 %se_li to i64'.
	self ins: '%se_off0 = shl nuw nsw i64 %se_li64, 3'.
	self ins: '%se_off = add nuw nsw i64 %se_off0, 16'.
	seEp := self gepI8: cbA offset: '%se_off'.
	seSel := self load: 'i64' from: seEp offset: 0 align: 8.
	self term: 'br label %do_send'.

	self beginBlock: 'do_send'.
	self ins: '%s_sel = phi i64 [ ' , spSel , ', %send_sp_ok ], [ ' , slSel , ', %op_send_lit ], [ ' , seSel , ', %se_do ]'.
	self ins: '%s_na = phi i32 [ %sp_na, %send_sp_ok ], [ %sl_na, %op_send_lit ], [ %se_na, %se_do ]'.
	self ins: '%s_step = phi i32 [ 1, %send_sp_ok ], [ 1, %op_send_lit ], [ 2, %se_do ]'.
	self ins: '%s_d_after = sub nsw i32 %d, %s_na'.
	self ins: '%s_surv = add nsw i32 %s_d_after, -1'.
	self ins: '%s_dok = icmp sge i32 %s_surv, 0'.
	self term: 'br i1 %s_dok, label %s_rcvr_chk, label %bail_generic' , self likelySuffix.

	self beginBlock: 's_rcvr_chk'.
	self ins: '%s_surv64_r = zext i32 %s_surv to i64'.
	self ins: '%s_rp = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %s_surv64_r'.
	self ins: '%s_rcvr = load i64, ptr %s_rp, align 8'.
	self ins: '%s_rt = and i64 %s_rcvr, 7'.
	self ins: '%s_r_isp = icmp eq i64 %s_rt, 0'.
	self term: 'br i1 %s_r_isp, label %s_rcvr_ptr, label %s_rcvr_imm'.

	self beginBlock: 's_rcvr_imm'.
	self ins: '%s_ctag_imm = trunc i64 %s_rt to i32'.
	self term: 'br label %s_have_tag'.

	self beginBlock: 's_rcvr_ptr'.
	sRa := self oopToPtr: '%s_rcvr'.
	sRh := self load: 'i32' from: sRa offset: 0 align: 4.
	self ins: '%s_rfm = and i32 ' , sRh , ', 4194295'.
	self ins: '%s_rfwd = icmp eq i32 %s_rfm, 0'.
	self ins: '%s_ctag_ptr = and i32 ' , sRh , ', 4194303'.
	self term: 'br i1 %s_rfwd, label %bail_generic, label %s_have_tag' , self unlikelySuffix.

	self beginBlock: 's_have_tag'.
	self ins: '%s_ctag = phi i32 [ %s_ctag_imm, %s_rcvr_imm ], [ %s_ctag_ptr, %s_rcvr_ptr ]'.
	self ins: '%s_has_d = icmp ne i32 %d, 0'.
	self term: 'br i1 %s_has_d, label %s_spill, label %s_call'.

	self beginBlock: 's_spill'.
	self ins: '%si = phi i32 [ 0, %s_have_tag ], [ %si1, %s_spill ]'.
	self ins: '%si64 = zext i32 %si to i64'.
	self ins: '%sep = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %si64'.
	self ins: '%sv = load i64, ptr %sep, align 8'.
	self ins: '%si_m1 = sub nsw i64 -1, %si64'.
	self ins: '%ssp = getelementptr inbounds i64, ptr %sp_base, i64 %si_m1'.
	self ins: 'store i64 %sv, ptr %ssp, align 8'.
	self ins: '%si1 = add nuw nsw i32 %si, 1'.
	self ins: '%s_sdone = icmp eq i32 %si1, %d'.
	self term: 'br i1 %s_sdone, label %s_call, label %s_spill'.

	self beginBlock: 's_call'.
	self ins: '%sd64 = zext i32 %d to i64'.
	self ins: '%s_negd = sub nsw i64 0, %sd64'.
	self ins: '%s_sp = getelementptr inbounds i64, ptr %sp_base, i64 %s_negd'.
	self ins: '%s_cip_off0 = add nuw nsw i32 %pc, %s_step'.
	self ins: '%s_cip_off = add nsw i32 %s_cip_off0, -1'.
	self ins: '%s_cip_off64 = zext i32 %s_cip_off to i64'.
	cbPtrS := self oopToPtr: '%cb'.
	self ins: '%s_cip = getelementptr inbounds i8, ptr ' , cbPtrS , ', i64 %s_cip_off64'.
	self ins: '%s_ndep = add nuw nsw i32 %depth, 1'.
	self ins:
		'%snd_res = call i64 @orc_send_probe(ptr %vm, ptr %s_cip, ptr %s_sp, ptr %bfp, i64 %cb, i64 %s_sel, i32 %s_ctag, i32 %s_na, i32 %s_ndep)'.
	self ins: '%s_bail = icmp eq i64 %snd_res, ' , layout aotBailoutSentinel asString.
	self term: 'br i1 %s_bail, label %ret_bail, label %s_reload' , self unlikelySuffix.

	self beginBlock: 's_reload'.
	self ins: '%cb_rl = load i64, ptr %f24, align 8'.
	self ins: '%br_rl = load i64, ptr %sp1, align 8'.
	self ins: '%s_has_surv = icmp sgt i32 %s_surv, 0'.
	self term: 'br i1 %s_has_surv, label %s_rloop, label %s_rdone'.

	self beginBlock: 's_rloop'.
	self ins: '%ri = phi i32 [ 0, %s_reload ], [ %ri1, %s_rloop ]'.
	self ins: '%ri64 = zext i32 %ri to i64'.
	self ins: '%ri_m1 = sub nsw i64 -1, %ri64'.
	self ins: '%rsp_p = getelementptr inbounds i64, ptr %sp_base, i64 %ri_m1'.
	self ins: '%rsv = load i64, ptr %rsp_p, align 8'.
	self ins: '%rep = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %ri64'.
	self ins: 'store i64 %rsv, ptr %rep, align 8'.
	self ins: '%ri1 = add nuw nsw i32 %ri, 1'.
	self ins: '%r_done = icmp eq i32 %ri1, %s_surv'.
	self term: 'br i1 %r_done, label %s_rdone, label %s_rloop'.

	self beginBlock: 's_rdone'.
	self ins: '%s_surv64 = zext i32 %s_surv to i64'.
	self ins: '%s_res_p = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %s_surv64'.
	self ins: 'store i64 %snd_res, ptr %s_res_p, align 8'.
	self ins: '%pc_s = add nuw nsw i32 %pc, %s_step'.
	self term: 'br label %next_op'.

	self beginBlock: 'next_op'.
	self ins:
		'%cb_next = phi i64 [ %cb, %do_push_ok ], [ %cb, %op_nop ], [ %cb, %bin_store ], [ %cb, %px_ld ], [ %cb, %op_pop ], [ %cb, %sj_uncond ], [ %cb, %ju_do ], [ %cb, %ju_back ], [ %cb, %jcond_ok ], [ %cb, %siv_st ], [ %cb, %stmp_do ], [ %cb, %srt_st ], [ %cb, %op_ext_a ], [ %cb, %op_ext_b ], [ %cb_rl, %s_rdone ]'.
	self ins:
		'%br_next = phi i64 [ %br, %do_push_ok ], [ %br, %op_nop ], [ %br, %bin_store ], [ %br, %px_ld ], [ %br, %op_pop ], [ %br, %sj_uncond ], [ %br, %ju_do ], [ %br, %ju_back ], [ %br, %jcond_ok ], [ %br, %siv_st ], [ %br, %stmp_do ], [ %br, %srt_st ], [ %br, %op_ext_a ], [ %br, %op_ext_b ], [ %br_rl, %s_rdone ]'.
	self ins:
		'%pc_next = phi i32 [ %pc_p1, %do_push_ok ], [ %pc_nop, %op_nop ], [ %pc_bin, %bin_store ], [ %pc_px, %px_ld ], [ %pc_pop, %op_pop ], [ %pc_sju, %sj_uncond ], [ %pc_ju_tgt, %ju_do ], [ %pc_ju_tgt, %ju_back ], [ %pc_jc, %jcond_ok ], [ %pc_siv, %siv_st ], [ %pc_stmp, %stmp_do ], [ %pc_srt, %srt_st ], [ %pc_ea, %op_ext_a ], [ %pc_eb, %op_ext_b ], [ %pc_s, %s_rdone ]'.
	self ins:
		'%d_next = phi i32 [ %d_p1, %do_push_ok ], [ %d, %op_nop ], [ %d_bin, %bin_store ], [ %d, %px_ld ], [ %d_pop, %op_pop ], [ %d, %sj_uncond ], [ %d, %ju_do ], [ %d, %ju_back ], [ %j_d1, %jcond_ok ], [ %d_siv, %siv_st ], [ %d_stmp, %stmp_do ], [ %d_srt, %srt_st ], [ %d, %op_ext_a ], [ %d, %op_ext_b ], [ %s_d_after, %s_rdone ]'.
	self ins:
		'%ext_a_next = phi i32 [ 0, %do_push_ok ], [ 0, %op_nop ], [ 0, %bin_store ], [ 0, %px_ld ], [ 0, %op_pop ], [ 0, %sj_uncond ], [ 0, %ju_do ], [ 0, %ju_back ], [ 0, %jcond_ok ], [ 0, %siv_st ], [ 0, %stmp_do ], [ 0, %srt_st ], [ %ea_new, %op_ext_a ], [ %ext_a, %op_ext_b ], [ 0, %s_rdone ]'.
	self ins:
		'%ext_b_next = phi i64 [ 0, %do_push_ok ], [ 0, %op_nop ], [ 0, %bin_store ], [ 0, %px_ld ], [ 0, %op_pop ], [ 0, %sj_uncond ], [ 0, %ju_do ], [ 0, %ju_back ], [ 0, %jcond_ok ], [ 0, %siv_st ], [ 0, %stmp_do ], [ 0, %srt_st ], [ %ext_b, %op_ext_a ], [ %eb_new, %op_ext_b ], [ 0, %s_rdone ]'.
	self ins:
		'%has_ext_next = phi i32 [ 0, %do_push_ok ], [ 0, %op_nop ], [ 0, %bin_store ], [ 0, %px_ld ], [ 0, %op_pop ], [ 0, %sj_uncond ], [ 0, %ju_do ], [ 0, %ju_back ], [ 0, %jcond_ok ], [ 0, %siv_st ], [ 0, %stmp_do ], [ 0, %srt_st ], [ %he_ea, %op_ext_a ], [ %he_eb, %op_ext_b ], [ 0, %s_rdone ]'.
	self ins:
		'%op_start_next = phi i32 [ %pc_p1, %do_push_ok ], [ %pc_nop, %op_nop ], [ %pc_bin, %bin_store ], [ %pc_px, %px_ld ], [ %pc_pop, %op_pop ], [ %pc_sju, %sj_uncond ], [ %pc_ju_tgt, %ju_do ], [ %pc_ju_tgt, %ju_back ], [ %pc_jc, %jcond_ok ], [ %pc_siv, %siv_st ], [ %pc_stmp, %stmp_do ], [ %pc_srt, %srt_st ], [ %op_start, %op_ext_a ], [ %op_start, %op_ext_b ], [ %pc_s, %s_rdone ]'.
	self term: 'br label %dispatch'.

	self beginBlock: 'bail_generic'.
	self ins: '%bg_has_d = icmp ne i32 %d, 0'.
	self term: 'br i1 %bg_has_d, label %bg_spill, label %bg_call'.

	self beginBlock: 'bg_spill'.
	self ins: '%bi = phi i32 [ 0, %bail_generic ], [ %bi1, %bg_spill ]'.
	self ins: '%bi64 = zext i32 %bi to i64'.
	self ins: '%bep = getelementptr inbounds [16 x i64], ptr %estk, i64 0, i64 %bi64'.
	self ins: '%bv = load i64, ptr %bep, align 8'.
	self ins: '%bi_m1 = sub nsw i64 -1, %bi64'.
	self ins: '%bsp = getelementptr inbounds i64, ptr %sp_base, i64 %bi_m1'.
	self ins: 'store i64 %bv, ptr %bsp, align 8'.
	self ins: '%bi1 = add nuw nsw i32 %bi, 1'.
	self ins: '%bg_done = icmp eq i32 %bi1, %d'.
	self term: 'br i1 %bg_done, label %bg_call, label %bg_spill'.

	self beginBlock: 'bg_call'.
	self ins: '%bg_d64 = zext i32 %d to i64'.
	self ins: '%bg_negd = sub nsw i64 0, %bg_d64'.
	self ins: '%bg_sp = getelementptr inbounds i64, ptr %sp_base, i64 %bg_negd'.
	self ins: '%bg_off64 = zext i32 %op_start to i64'.
	cbPtrB := self oopToPtr: '%cb'.
	self ins: '%bg_ip = getelementptr inbounds i8, ptr ' , cbPtrB , ', i64 %bg_off64'.
	self ins: 'call void @llvmir_rt_generic(ptr %vm, ptr %bg_ip, ptr %bg_sp, ptr %bfp, i64 %cb)'.
	self term: 'br label %ret_bail'.

	self beginBlock: 'ret_bail'.
	self term: 'ret i64 ' , layout aotBailoutSentinel asString
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> emitFrameTempPtrInto: dstPtrVar indexI32: idxVar prefix: pfx [

	self ins: '%' , pfx , '_isarg = icmp ult i32 ' , idxVar , ', %nargs'.
	self ins: '%' , pfx , '_da = sub nsw i32 %nargs, ' , idxVar.
	self ins: '%' , pfx , '_dt = sub nsw i32 ' , idxVar , ', %nargs'.
	self ins: '%' , pfx , '_oa0 = shl nsw i32 %' , pfx , '_da, 3'.
	self ins: '%' , pfx , '_oa = add nsw i32 %' , pfx , '_oa0, 8'.
	self ins: '%' , pfx , '_ot0 = shl nsw i32 %' , pfx , '_dt, 3'.
	self ins: '%' , pfx , '_ot = sub nsw i32 -40, %' , pfx , '_ot0'.
	self ins: '%' , pfx , '_off32 = select i1 %' , pfx , '_isarg, i32 %' , pfx , '_oa, i32 %' , pfx , '_ot'.
	self ins: '%' , pfx , '_off = sext i32 %' , pfx , '_off32 to i64'.
	self ins: dstPtrVar , ' = getelementptr inbounds i8, ptr %bfp, i64 %' , pfx , '_off'
]

{ #category : 'private - scan leaf' }
LLVMAOTSharedClosureHelpers >> emitScanLeafFunction [

	| clA clH cNa ns8 cb0 br0 slCcl slFf cbA cbH cbHd cbNs8 brA brH spA sop8 stNb j2B1 swLines |
	(self class findFunctionNamed: 'llvmir_aot_scan_leaf' in: module) ifNotNil: [ :fn |
		^ fn ].
	tempCounter := 0.
	function := module
		            defineFunction: 'llvmir_aot_scan_leaf'
		            returnType: LLVMType i32
		            paramTypes: {
				            LLVMType ptr.
				            LLVMType i64.
				            LLVMType i32.
				            LLVMType i32 }
		            paramNames: #( 'vm' 'closure' 'nargs' 'pure_only' )
		            attributes: self helperAttributes.
	function linkage: 'internal'.

	self beginBlock: 'entry'.
	self ins: '%ct = and i64 %closure, 7'.
	self ins: '%c_isp = icmp eq i64 %ct, 0'.
	self term: 'br i1 %c_isp, label %chk_hdr, label %fail' , self likelySuffix.

	self beginBlock: 'chk_hdr'.
	clA := self oopToPtr: '%closure'.
	clH := self load: 'i32' from: clA offset: 0 align: 4.
	cNa := self load: 'i64' from: clA offset: 24 align: 8.
	ns8 := self load: 'i8' from: clA offset: 7 align: 1.
	cb0 := self load: 'i64' from: clA offset: 16 align: 8.
	br0 := self load: 'i64' from: clA offset: 32 align: 8.
	self ins: '%ci = and i32 ' , clH , ', 4194303'.
	self ins: '%is_fcl0 = icmp eq i32 %ci, 38'.
	slCcl := self loadVm: 'i32' offset: layout offCleanClosureClassIdx align: 4.
	self ins: '%sl_cclnz = icmp ne i32 ' , slCcl , ', 0'.
	self ins: '%sl_isccl0 = icmp eq i32 %ci, ' , slCcl.
	self ins: '%sl_isccl = and i1 %sl_cclnz, %sl_isccl0'.
	self ins: '%sl_lt2 = icmp ult i32 %nargs, 2'.
	slFf := self loadVm: 'i32' offset: layout offAotFastFlagsPtr align: 4.
	self ins: '%sl_f38m = and i32 ' , slFf , ', 4'.
	self ins: '%sl_f38v2 = icmp ne i32 %sl_f38m, 0'.
	self ins: '%sl_f38na = or i1 %sl_lt2, %sl_f38v2'.
	self ins: '%sl_f38ok = and i1 %is_fcl0, %sl_f38na'.
	self ins: '%sl_v2m = and i32 ' , slFf , ', 128'.
	self ins: '%sl_v2ok = icmp ne i32 %sl_v2m, 0'.
	self ins: '%sl_naok = or i1 %sl_lt2, %sl_v2ok'.
	self ins: '%sl_cclok = and i1 %sl_isccl, %sl_naok'.
	self ins: '%is_fcl = or i1 %sl_f38ok, %sl_cclok'.
	self ins: '%na64 = zext i32 %nargs to i64'.
	self ins: '%exp_na0 = shl nuw nsw i64 %na64, 3'.
	self ins: '%exp_na = or i64 %exp_na0, 1'.
	self ins: '%ok_na = icmp eq i64 ' , cNa , ', %exp_na'.
	self ins: '%ns_z = zext i8 ' , ns8 , ' to i32'.
	self ins: '%ok_ns0 = icmp uge i32 %ns_z, 4'.
	self ins: '%ok_ns1 = icmp ule i32 %ns_z, 6'.
	self ins: '%cb_t = and i64 ' , cb0 , ', 7'.
	self ins: '%ok_cb0 = icmp eq i64 %cb_t, 0'.
	self ins: '%a1 = and i1 %is_fcl, %ok_na'.
	self ins: '%a2 = and i1 %ok_ns0, %ok_ns1'.
	self ins: '%a3 = and i1 %a1, %a2'.
	self ins: '%ok0 = and i1 %a3, %ok_cb0'.
	self term: 'br i1 %ok0, label %chk_cb, label %fail' , self likelySuffix.

	self beginBlock: 'chk_cb'.
	cbA := self oopToPtr: cb0.
	cbH := self load: 'i32' from: cbA offset: 0 align: 4.
	cbHd := self load: 'i64' from: cbA offset: 8 align: 8.
	cbNs8 := self load: 'i8' from: cbA offset: 7 align: 1.
	self ins: '%cb_fm = and i32 ' , cbH , ', 4194295'.
	self ins: '%ok_cbnf = icmp ne i32 %cb_fm, 0'.
	self ins: '%cbf0 = lshr i32 ' , cbH , ', 24'.
	self ins: '%cbf = and i32 %cbf0, 31'.
	self ins: '%ok_cbf0 = icmp uge i32 %cbf, 24'.
	self ins: '%ok_cbf = and i1 %ok_cbnf, %ok_cbf0'.
	self ins: '%ok_sista = icmp slt i64 ' , cbHd , ', 0'.
	self ins: '%has_p = and i64 ' , cbHd , ', 524288'.
	self ins: '%no_p = icmp eq i64 %has_p, 0'.
	self ins: '%nt0 = lshr i64 ' , cbHd , ', 21'.
	self ins: '%nt64 = and i64 %nt0, 63'.
	self ins: '%nt = trunc i64 %nt64 to i32'.
	self ins: '%nc = sub nsw i32 %ns_z, 4'.
	self ins: '%na_nc = add nuw nsw i32 %nargs, %nc'.
	self ins: '%ok_nt0 = icmp ule i32 %na_nc, %nt'.
	self ins: '%ok_nt1 = icmp ule i32 %nt, 4'.
	self ins: '%ok_cbns = icmp ne i8 ' , cbNs8 , ', -1'.
	self ins: '%b1 = and i1 %ok_cbf, %ok_sista'.
	self ins: '%b2 = and i1 %no_p, %ok_nt0'.
	self ins: '%b3 = and i1 %ok_nt1, %ok_cbns'.
	self ins: '%b12 = and i1 %b1, %b2'.
	self ins: '%ok1 = and i1 %b12, %b3'.
	self term: 'br i1 %ok1, label %chk_br, label %fail' , self likelySuffix.

	self beginBlock: 'chk_br'.
	self ins: '%br_t = and i64 ' , br0 , ', 7'.
	self ins: '%br_isp = icmp eq i64 %br_t, 0'.
	self term: 'br i1 %br_isp, label %chk_brf, label %scan_init'.
	self beginBlock: 'chk_brf'.
	brA := self oopToPtr: br0.
	brH := self load: 'i32' from: brA offset: 0 align: 4.
	self ins: '%br_fm = and i32 ' , brH , ', 4194295'.
	self ins: '%br_fwd = icmp eq i32 %br_fm, 0'.
	self term: 'br i1 %br_fwd, label %fail, label %scan_init' , self unlikelySuffix.

	self beginBlock: 'scan_init'.
	self ins: '%cb_ns32 = zext i8 ' , cbNs8 , ' to i32'.
	self ins: '%cb_b0 = shl nuw nsw i32 %cb_ns32, 3'.
	self ins: '%cb_b1 = add nuw nsw i32 %cb_b0, 8'.
	self ins: '%cb_pad = and i32 %cbf, 7'.
	self ins: '%cb_len = sub nsw i32 %cb_b1, %cb_pad'.
	self ins: '%bcs64 = and i64 ' , cbHd , ', 262136'.
	self ins: '%bcs0 = trunc i64 %bcs64 to i32'.
	self ins: '%bcs = add nuw nsw i32 %bcs0, 16'.
	self ins: '%lim0 = add nuw nsw i32 %bcs, 44'.
	self ins: '%lim_lt = icmp ult i32 %lim0, %cb_len'.
	self ins: '%scan_lim = select i1 %lim_lt, i32 %lim0, i32 %cb_len'.
	self term: 'br label %scan_loop'.

	self beginBlock: 'scan_loop'.
	self ins: '%sp = phi i32 [ %bcs, %scan_init ], [ %sp_next, %scan_cont ]'.
	self ins: '%maxt = phi i32 [ %bcs, %scan_init ], [ %maxt_next, %scan_cont ]'.
	self ins: '%inb = icmp ult i32 %sp, %scan_lim'.
	self term: 'br i1 %inb, label %scan_ld, label %fail'.

	self beginBlock: 'scan_ld'.
	spA := self gepI8: cbA offsetI32Zext: '%sp'.
	sop8 := self load: 'i8' from: spA offset: 0 align: 1.
	self ins: '%sop = zext i8 ' , sop8 , ' to i32'.
	swLines := OrderedCollection new.
	((0 to: 15) asArray , (32 to: 81) asArray , #( 83 95 ) , (96 to: 104) asArray
		 , #( 110 111 118 120 126 127 ) , (208 to: 216) asArray) do: [ :k |
		swLines add: '    i32 ' , k asString , ', label %ok_1' ].
	176 to: 199 do: [ :k | swLines add: '    i32 ' , k asString , ', label %ok_sj' ].
	#( 228 229 232 233 242 245 ) do: [ :k | swLines add: '    i32 ' , k asString , ', label %ok_2' ].
	#( 237 238 239 ) do: [ :k | swLines add: '    i32 ' , k asString , ', label %ok_j2' ].
	swLines add: '    i32 251, label %ok_3'.
	swLines add: '    i32 252, label %ok_3_st'.
	swLines add: '    i32 253, label %ok_3_st'.
	swLines add: '    i32 93, label %ok_ret'.
	swLines add: '    i32 94, label %ok_ret'.
	self emitSwitchOn: '%sop' defaultLabel: 'fail' caseLines: swLines.

	self beginBlock: 'ok_1'.
	self ins: '%sp_1 = add nuw nsw i32 %sp, 1'.
	self term: 'br label %scan_cont'.

	self beginBlock: 'ok_2'.
	self ins: '%sp_2 = add nuw nsw i32 %sp, 2'.
	self term: 'br label %scan_cont'.

	self beginBlock: 'ok_3_st'.
	self ins: '%allow_st = icmp eq i32 %pure_only, 0'.
	self ins: '%st_nxt_pc = add nuw nsw i32 %sp, 3'.
	self ins: '%st_inb = icmp ult i32 %st_nxt_pc, %scan_lim'.
	self ins: '%st_ok0 = and i1 %allow_st, %st_inb'.
	self term: 'br i1 %st_ok0, label %ok_3_st_chk, label %fail'.

	"CRITICAL verify_ir.py + --mutate-real anchor: reject (253, 94)!"
	self beginBlock: 'ok_3_st_chk'.
	stNb := self load: 'i8' from: spA offset: 3 align: 1.
	self ins: '%st_nbz = zext i8 ' , stNb , ' to i32'.
	self ins: '%st_r93 = icmp eq i32 %st_nbz, 93'.
	self ins: '%st_r94 = icmp eq i32 %st_nbz, 94'.
	self ins: '%st_is252 = icmp eq i32 %sop, 252'.
	self ins: '%st_252_94 = and i1 %st_is252, %st_r94'.
	self ins: '%st_ret = or i1 %st_r93, %st_252_94'.
	self term: 'br i1 %st_ret, label %ok_3, label %fail'.

	self beginBlock: 'ok_3'.
	self ins: '%sp_3 = add nuw nsw i32 %sp, 3'.
	self term: 'br label %scan_cont'.

	self beginBlock: 'ok_sj'.
	self ins: '%sj_o0 = and i32 %sop, 7'.
	self ins: '%sj_o = add nuw nsw i32 %sj_o0, 2'.
	self ins: '%sj_t = add nuw nsw i32 %sp, %sj_o'.
	self ins: '%sp_sj = add nuw nsw i32 %sp, 1'.
	self ins: '%sj_gt = icmp ugt i32 %sj_t, %maxt'.
	self ins: '%mt_sj = select i1 %sj_gt, i32 %sj_t, i32 %maxt'.
	self term: 'br label %scan_cont'.

	self beginBlock: 'ok_j2'.
	self ins: '%sp_j2 = add nuw nsw i32 %sp, 2'.
	self ins: '%j2_inb = icmp ult i32 %sp_j2, %scan_lim'.
	self term: 'br i1 %j2_inb, label %ok_j2_ld, label %fail'.
	self beginBlock: 'ok_j2_ld'.
	j2B1 := self load: 'i8' from: spA offset: 1 align: 1.
	self ins: '%j2_o = zext i8 ' , j2B1 , ' to i32'.
	self ins: '%j2_t = add nuw nsw i32 %sp_j2, %j2_o'.
	self ins: '%j2_gt = icmp ugt i32 %j2_t, %maxt'.
	self ins: '%mt_j2 = select i1 %j2_gt, i32 %j2_t, i32 %maxt'.
	self term: 'br label %scan_cont'.

	self beginBlock: 'ok_ret'.
	self ins: '%done_r = icmp uge i32 %sp, %maxt'.
	self term: 'br i1 %done_r, label %pass, label %ok_1'.

	self beginBlock: 'scan_cont'.
	self ins:
		'%sp_next = phi i32 [ %sp_1, %ok_1 ], [ %sp_2, %ok_2 ], [ %sp_3, %ok_3 ], [ %sp_sj, %ok_sj ], [ %sp_j2, %ok_j2_ld ]'.
	self ins:
		'%maxt_next = phi i32 [ %maxt, %ok_1 ], [ %maxt, %ok_2 ], [ %maxt, %ok_3 ], [ %mt_sj, %ok_sj ], [ %mt_j2, %ok_j2_ld ]'.
	self term: 'br label %scan_loop'.

	self beginBlock: 'pass'.
	self term: 'ret i32 %bcs'.

	self beginBlock: 'fail'.
	self term: 'ret i32 0'.
	^ function
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> emitSwitchOn: valI32Str defaultLabel: defaultLabelStr caseLines: caseLinesCollection [

	| termLine |
	termLine := String streamContents: [ :s |
		            s
			            nextPutAll: 'switch i32 ';
			            nextPutAll: valI32Str;
			            nextPutAll: ', label %';
			            nextPutAll: defaultLabelStr;
			            nextPutAll: ' [';
			            lf.
		            caseLinesCollection do: [ :ln |
			            s
				            nextPutAll: ln;
				            lf ].
		            s nextPutAll: '  ]' ].
	self term: termLine
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> ensureLikelyId [

	^ likelyId ifNil: [
		  likelyId := module addBranchWeightsLikely: 2000 unlikely: 1 ]
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> ensureUnlikelyId [

	^ unlikelyId ifNil: [
		  unlikelyId := module addBranchWeightsLikely: 1 unlikely: 2000 ]
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> gepI8: basePtrStr offset: offStrOrInt [

	| p offStr |
	offStrOrInt = 0 ifTrue: [ ^ basePtrStr ].
	p := self nextTemp: 'gp'.
	offStr := offStrOrInt isInteger
		          ifTrue: [ offStrOrInt asString ]
		          ifFalse: [ offStrOrInt ].
	self ins: p , ' = getelementptr inbounds i8, ptr ' , basePtrStr , ', i64 ' , offStr.
	^ p
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> gepI8: basePtrStr offsetI32Zext: i32VarStr [

	| z |
	z := self nextTemp: 'z64_'.
	self ins: z , ' = zext i32 ' , i32VarStr , ' to i64'.
	^ self gepI8: basePtrStr offset: z
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> helperAttributes [

	^ self isWasm
		  ifTrue: [ 'noinline' ]
		  ifFalse: [ 'noinline nounwind' ]
]

{ #category : 'initialization' }
LLVMAOTSharedClosureHelpers >> initializeModule: anLLVMModule layout: aTargetLayout [

	module := anLLVMModule.
	layout := aTargetLayout.
	tempCounter := 0.
	likelyId := nil.
	unlikelyId := nil
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> ins: anIRInstructionString [

	currentBlock addInstruction: anIRInstructionString
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> isWasm [

	^ layout isWasm or: [ LLVMAOTRuntimeABI isWasmModule: module ]
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> likelySuffix [

	^ ', !prof !' , self ensureLikelyId asString
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> load: tyStr from: basePtrStr offset: offInt align: alignInt [

	^ self
		  load: tyStr
		  from: basePtrStr
		  offset: offInt
		  align: alignInt
		  into: nil
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> load: tyStr from: basePtrStr offset: offInt align: alignInt into: dstVarOrNil [

	| p r |
	p := self gepI8: basePtrStr offset: offInt.
	r := dstVarOrNil ifNil: [ self nextTemp: 'ld' ].
	self ins: r , ' = load ' , tyStr , ', ptr ' , p , ', align ' , alignInt asString.
	^ r
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> loadVm: tyStr offset: offInt align: alignInt [

	^ self
		  load: tyStr
		  from: '%vm'
		  offset: offInt
		  align: alignInt
		  into: nil
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> loadVm: tyStr offset: offInt align: alignInt into: dstVarOrNil [

	^ self
		  load: tyStr
		  from: '%vm'
		  offset: offInt
		  align: alignInt
		  into: dstVarOrNil
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> nextTemp: aPrefixString [

	| idx |
	idx := tempCounter.
	tempCounter := tempCounter + 1.
	^ '%' , aPrefixString , '_' , idx asString
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> oopToPtr: oopVarStr [

	| a32 z64 p |
	layout address32 ifTrue: [
		a32 := self nextTemp: 'oa'.
		z64 := self nextTemp: 'z64_'.
		p := self nextTemp: 'op'.
		self ins: a32 , ' = trunc i64 ' , oopVarStr , ' to i32'.
		self ins: z64 , ' = zext i32 ' , a32 , ' to i64'.
		self ins: p , ' = inttoptr i64 ' , z64 , ' to ptr'.
		^ p ].
	p := self nextTemp: 'op'.
	self ins: p , ' = inttoptr i64 ' , oopVarStr , ' to ptr'.
	^ p
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> store: valStr type: tyStr to: basePtrStr offset: offInt align: alignInt [

	| p |
	p := self gepI8: basePtrStr offset: offInt.
	self ins: 'store ' , tyStr , ' ' , valStr , ', ptr ' , p , ', align ' , alignInt asString
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> term: anIRTerminatorString [

	currentBlock addTerminator: anIRTerminatorString
]

{ #category : 'private - ir helpers' }
LLVMAOTSharedClosureHelpers >> unlikelySuffix [

	^ ', !prof !' , self ensureUnlikelyId asString
]

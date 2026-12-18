"
SUnit test suite for `LLVMPass1NativeCompiler` and `LLVMPass1HandlerLowerer`:

- Self-contained mini-`canonical.ll` lowering across `s0`/`s1` TOS register states,
  all `@vm_*` returning/void/terminating intrinsics, CFG reachability, automatic
  `%sp`/`%tos` `phi` insertion, and `wbchk`/`allocok` split-block exit-label `phi`
  remapping;
- `(x86_64 | aarch64) x (linux | darwin)` target datalayout/triple resolution and
  `canonical.ll` header adoption, `@llvmir_enter_s0` & `@llvmir_trampoline_run`
  trampolines, and `module asm` wrappers (`_` symbol prefix, `@PLT`, `L`/`.L` local
  labels, `__DATA,__const` vs `.data.rel.ro`, `prim_fallback_0..4`, `thunk_pic_miss`,
  and quick primitive stubs `0..31`);
- Portable word-boundary `ghccc` -> `preserve_nonecc` and `@<fn>` -> `@<fn>_impl`
  identifier/symbol rewriters;
- Pass 3 AOT `emitAotExecHelperWithJIT:` (`jitOutEntry` clearing at entry and `bail_jit`)
  and `transformSharedRuntimeForAot:withJIT:` (`send_miss` 1st-call and `events` OSR hooks);
- Incremental UTF-8 LF file emission (`compileCanonicalFile:arch:os:withJIT:withAOT:to:`);
- Full `canonical.ll` compilation when `PHARO_VM_REPO_ROOT` (or relative repo discovery)
  locates a `pharo-vm` checkout containing `canonical.ll`.
"
Class {
	#name : 'LLVMPass1NativeCompilerTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers - repo discovery' }
LLVMPass1NativeCompilerTest >> canonicalLlFileOrNil [

	| repoRoot candidates |
	repoRoot := self pharoVmRepoRootOrNil.
	repoRoot ifNil: [ ^ nil ].
	candidates := {
		              (repoRoot / 'build' / 'stack-llvm-jit-aot' / 'llvmir' / 'canonical.ll').
		              (repoRoot / 'build' / 'stack-llvm' / 'llvmir' / 'canonical.ll').
		              (repoRoot / 'build' / 'llvmir' / 'canonical.ll') }.
	candidates do: [ :ref | ref exists ifTrue: [ ^ ref ] ].
	^ nil
]

{ #category : 'running' }
LLVMPass1NativeCompilerTest >> defaultTimeLimit [

	^ 120 seconds
]

{ #category : 'helpers - extraction' }
LLVMPass1NativeCompilerTest >> extractFunctionNamed: fnName from: irText [

	| lines needle startIdx endIdx |
	lines := irText lines.
	needle := '@' , fnName , '('.
	startIdx := (1 to: lines size)
		            detect: [ :idx |
			            | ln |
			            ln := lines at: idx.
			            (ln beginsWith: 'define ') and: [ ln includesSubstring: needle ] ]
		            ifNone: [
			            self fail: 'Missing function @' , fnName.
			            0 ].
	endIdx := (startIdx + 1 to: lines size)
		          detect: [ :idx | (lines at: idx) = '}' ]
		          ifNone: [
			          self fail: 'Unterminated function @' , fnName.
			          0 ].
	^ String lf join: (lines copyFrom: startIdx to: endIdx)
]

{ #category : 'fixtures - canonical IR' }
LLVMPass1NativeCompilerTest >> miniCanonicalIr [
	"Self-contained mini-canonical.ll defining representative multi-block handlers and minimal stubs for all SistaV1 opcodeTable functions."

	| explicitNames allBcNames out |
	explicitNames := #(
		                 'bc_push_ivar'
		                 'bc_push_temp'
		                 'bc_return_top'
		                 'bc_return_top_block'
		                 'bc_extb_jump'
		                 'bc_jump_true_u8'
		                 'bc_send_ext'
		                 'bc_send_super_ext'
		                 'bc_send_value_0'
		                 'bc_send_eq'
		                 'bc_pop_store_ivar'
		                 'bc_push_full_closure'
	                 ) asSet.
	out := OrderedCollection new.
	out add: 'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)'.
	out add: ''.
	out add: 'define dso_local i64 @bc_push_ivar() {'.
	out add: '  %1 = tail call i32 @vm_imm_slot()'.
	out add: '  %2 = tail call i64 @vm_get_receiver()'.
	out add: '  %3 = zext i32 %1 to i64'.
	out add: '  %4 = shl nuw nsw i64 %3, 3'.
	out add: '  %5 = add nuw nsw i64 %4, 8'.
	out add: '  %6 = tail call i64 @vm_mem_ldq(i64 %2, i64 %5) #2, !tbaa !10'.
	out add: '  tail call void @vm_stack_push(i64 %6)'.
	out add: '  %7 = tail call i64 @vm_dispatch_next(i32 1)'.
	out add: '  ret i64 %7'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_push_temp() {'.
	out add: '  %1 = tail call i32 @vm_imm_slot()'.
	out add: '  %2 = tail call i64 @vm_get_temp(i32 %1)'.
	out add: '  tail call void @vm_stack_push(i64 %2)'.
	out add: '  %3 = tail call i64 @vm_dispatch_next(i32 1)'.
	out add: '  ret i64 %3'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_return_top() {'.
	out add: '  %1 = tail call i64 @vm_stack_pop()'.
	out add: '  %2 = tail call i64 @vm_return_method(i64 %1)'.
	out add: '  ret i64 %2'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_return_top_block() {'.
	out add: '  %1 = tail call i64 @vm_stack_pop()'.
	out add: '  %2 = tail call i64 @vm_return_block(i64 %1)'.
	out add: '  ret i64 %2'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_extb_jump() {'.
	out add: '  %1 = tail call i32 @vm_imm_i8(i64 1)'.
	out add: '  %2 = icmp slt i32 %1, 0'.
	out add: '  br i1 %2, label %3, label %5, !prof !21'.
	out add: '3:'.
	out add: '  %4 = tail call i64 @vm_branch_back_rel(i32 %1, i64 2)'.
	out add: '  ret i64 %4'.
	out add: '5:'.
	out add: '  %6 = tail call i64 @vm_branch_rel(i32 %1, i64 2)'.
	out add: '  ret i64 %6'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_jump_true_u8() {'.
	out add: '  %1 = tail call i32 @vm_imm_u8(i64 1)'.
	out add: '  %2 = tail call i64 @vm_stack_peek(i32 0)'.
	out add: '  %3 = tail call i64 @vm_branch_if_true(i64 %2, i32 %1, i64 2)'.
	out add: '  ret i64 %3'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_send_ext() {'.
	out add: '  %1 = tail call i32 @vm_imm_u8(i64 1)'.
	out add: '  %2 = tail call i64 @vm_read_literal(i32 %1)'.
	out add: '  %3 = tail call i64 @vm_send_selector(i64 %2, i32 0, i32 2)'.
	out add: '  ret i64 %3'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_send_super_ext() {'.
	out add: '  %1 = tail call i32 @vm_imm_u8(i64 1)'.
	out add: '  %2 = tail call i64 @vm_read_literal(i32 %1)'.
	out add: '  %3 = tail call i64 @vm_send_super(i64 %2, i32 0, i32 1, i32 2)'.
	out add: '  ret i64 %3'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_send_value_0() {'.
	out add: '  %1 = tail call i64 @vm_send_closure_value(i32 0)'.
	out add: '  ret i64 %1'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_send_eq() {'.
	out add: '  %1 = tail call i64 @vm_stack_pop()'.
	out add: '  %2 = tail call i64 @vm_stack_pop()'.
	out add: '  %3 = icmp eq i64 %2, %1'.
	out add: '  %4 = zext i1 %3 to i32'.
	out add: '  %5 = tail call i64 @vm_cmp_branch_or_push(i32 %4, i32 1)'.
	out add: '  ret i64 %5'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_pop_store_ivar() {'.
	out add: '  %1 = tail call i32 @vm_imm_slot()'.
	out add: '  %2 = tail call i64 @vm_get_receiver()'.
	out add: '  %3 = tail call i64 @vm_stack_pop()'.
	out add: '  %4 = tail call i32 @vm_mem_ldw(i64 %2, i64 4)'.
	out add: '  %5 = tail call i32 @vm_needs_write_barrier(i64 %2, i32 %4, i64 %3)'.
	out add: '  %6 = icmp eq i32 %5, 0'.
	out add: '  br i1 %6, label %7, label %9, !prof !20'.
	out add: '7:'.
	out add: '  tail call void @vm_mem_stq(i64 %2, i64 8, i64 %3)'.
	out add: '  %8 = tail call i64 @vm_dispatch_next(i32 1)'.
	out add: '  ret i64 %8'.
	out add: '9:'.
	out add: '  %10 = tail call i64 @vm_cold_generic()'.
	out add: '  ret i64 %10'.
	out add: '}'.
	out add: ''.
	out add: 'define dso_local i64 @bc_push_full_closure() {'.
	out add: '  %1 = tail call i32 @vm_imm_u8(i64 1)'.
	out add: '  %2 = tail call i64 @vm_cold_marry_for_closure(i32 %1)'.
	out add: '  ret i64 %2'.
	out add: '}'.
	out add: ''.

	allBcNames := ((LLVMHotStateOffsets opcodeTable values collect: [ :pair | pair first ]) asSet
		               reject: [ :nm | explicitNames includes: nm ]) asSortedCollection.
	allBcNames do: [ :nm |
		out add: 'define dso_local i64 @' , nm , '() {'.
		out add: '  %1 = tail call i64 @vm_dispatch_next(i32 1)'.
		out add: '  ret i64 %1'.
		out add: '}'.
		out add: '' ].

	out add: '!20 = !{!"branch_weights", i32 2000, i32 1}'.
	out add: '!21 = !{!"branch_weights", i32 1, i32 2000}'.
	^ String lf join: out
]

{ #category : 'helpers - repo discovery' }
LLVMPass1NativeCompilerTest >> pharoVmRepoRootForEnvValue: envVal workingDirectory: wdRef [

	(envVal notNil and: [ envVal isNotEmpty ]) ifTrue: [
		| ref |
		ref := envVal asFileReference.
		(ref / 'src' / 'llvmir' / 'src' / 'runtime_bridge.inc') exists ifFalse: [
			self fail:
				'PHARO_VM_REPO_ROOT does not contain src/llvmir/src/runtime_bridge.inc: ' , envVal ].
		^ ref ].
	#( '.' '..' '../../..' '../pharo-vm' '../../pharo-vm' ) do: [ :rel |
		| cand |
		cand := wdRef resolve: rel.
		(cand / 'src' / 'llvmir' / 'src' / 'runtime_bridge.inc') exists ifTrue: [ ^ cand ] ].
	^ nil
]

{ #category : 'helpers - repo discovery' }
LLVMPass1NativeCompilerTest >> pharoVmRepoRootOrNil [

	^ self
		  pharoVmRepoRootForEnvValue: (OSEnvironment current at: 'PHARO_VM_REPO_ROOT' ifAbsent: [ nil ])
		  workingDirectory: FileLocator workingDirectory asFileReference
]

{ #category : 'tests - intrinsics' }
LLVMPass1NativeCompilerTest >> testAllHandlerIntrinsicsAndTerminators [

	| irText mod fnAll s0 s1 fnTerms |
	irText := 'define dso_local i64 @bc_all_intrinsics() {
  %h = tail call i32 @vm_has_tos()
  %f1 = tail call i32 @vm_try_fuse_push_one_add()
  %f2 = tail call i32 @vm_peek_next_op()
  %m = tail call i64 @vm_get_method()
  %mh = tail call i64 @vm_read_method_header()
  %hc = tail call i32 @vm_frame_has_context()
  %ctx = tail call i64 @vm_frame_context()
  %nilv = tail call i64 @vm_nil()
  %truev = tail call i64 @vm_true()
  %falsev = tail call i64 @vm_false()
  %hr = tail call i64 @vm_hidden_roots()
  %ph = tail call i64 @vm_point_header()
  %tc = tail call i64 @vm_get_temp(i32 2)
  %td = tail call i64 @vm_get_temp_dyn(i32 %hc)
  tail call void @vm_set_temp(i32 1, i64 %tc)
  tail call void @vm_set_temp_dyn(i32 %hc, i64 %td)
  %ss = tail call i64 @vm_special_selector(i32 3)
  %sn = tail call i32 @vm_special_nargs(i32 3)
  %ac0 = tail call ptr @vm_at_cache_entry(i64 %nilv, i32 0)
  %ac1 = tail call ptr @vm_at_cache_entry(i64 %truev, i32 1)
  %w = tail call i32 @vm_mem_ldw(i64 %m, i64 0)
  %b = tail call i32 @vm_mem_ldbu(i64 %m, i64 4)
  tail call void @vm_mem_stq(i64 %m, i64 8, i64 %ph)
  tail call void @vm_mem_stb(i64 %m, i64 16, i32 %b)
  tail call void @vm_stack_replace_top(i64 %tc)
  tail call void @vm_stack_push(i64 %ss)
  %pk0 = tail call i64 @vm_stack_peek(i32 0)
  %pk1 = tail call i64 @vm_stack_peek(i32 1)
  tail call void @vm_stack_drop(i32 1)
  tail call void @vm_stack_flush()
  %pkd = tail call i64 @vm_stack_peek_dyn(i32 %sn)
  tail call void @vm_stack_drop_dyn(i32 %sn)
  %r = tail call i64 @vm_dispatch_next(i32 %f2)
  ret i64 %r
}

define dso_local i64 @bc_more_terminators(i32 %sel, double %dv) {
  switch i32 %sel, label %dflt [
    i32 0, label %b_jf
    i32 1, label %b_cmp2
    i32 2, label %b_sdyn
    i32 3, label %b_arith
    i32 4, label %b_fbox
    i32 5, label %b_mctx
    i32 6, label %b_civar
  ]
b_jf:
  %c = tail call i64 @vm_nil()
  %r0 = tail call i64 @vm_branch_if_false(i64 %c, i32 4, i64 2)
  ret i64 %r0
b_cmp2:
  tail call void @vm_stack_flush()
  %r1 = tail call i64 @vm_cmp_branch_or_push(i32 %sel, i32 2)
  ret i64 %r1
b_sdyn:
  %s = tail call i64 @vm_nil()
  %r2 = tail call i64 @vm_send_selector(i64 %s, i32 4, i32 3)
  ret i64 %r2
b_arith:
  %r3 = tail call i64 @vm_cold_arith_mixed()
  ret i64 %r3
b_fbox:
  tail call void @vm_stack_flush()
  %r4 = tail call i64 @vm_cold_float_box(double %dv)
  ret i64 %r4
b_mctx:
  %r5 = tail call i64 @vm_cold_marry_this_context()
  ret i64 %r5
b_civar:
  %r6 = tail call i64 @vm_cold_context_ivar(i32 3)
  ret i64 %r6
dflt:
  %r7 = tail call i64 @vm_cold_generic()
  ret i64 %r7
}'.
	mod := LLVMCanonicalModule fromString: irText.
	fnAll := mod functionNamed: 'bc_all_intrinsics'.
	s0 := LLVMPass1HandlerLowerer
		      lowerHandlerNamed: 'vm_h_200_bc_all_intrinsics_s0'
		      function: fnAll
		      profMap: mod profMap
		      inTos: 0
		      immVal: 0
		      opcode: 200
		      jit: false.
	s1 := LLVMPass1HandlerLowerer
		      lowerHandlerNamed: 'vm_h_200_bc_all_intrinsics_s1'
		      function: fnAll
		      profMap: mod profMap
		      inTos: 1
		      immVal: 0
		      opcode: 200
		      jit: false.

	self assert: (s0 includesSubstring: '= add i32 0, 0').
	self deny: (s0 includesSubstring: 'icmp eq i8 ').
	self assert: (s1 includesSubstring: 'icmp eq i8 ').
	self assert: (s1 includesSubstring: ', 96').
	self assert: (s1 includesSubstring: ', 97').
	self assert: (s0 includesSubstring: '= add i64 %h_200_s0_acbo').
	self assert: (s0 includesSubstring: ', 2048').
	self assert: (s0 includesSubstring: '= zext i32 %h_200_s0_f2 to i64').

	fnTerms := mod functionNamed: 'bc_more_terminators'.
	#( 0 1 ) do: [ :state |
		| lowered |
		lowered := LLVMPass1HandlerLowerer
			           lowerHandlerNamed: 'vm_h_201_bc_more_terminators_s' , state printString
			           function: fnTerms
			           profMap: mod profMap
			           inTos: state
			           immVal: 0
			           opcode: 201
			           jit: false.
		self assert: (lowered includesSubstring: '@llvmir_cmp_true').
		self assert: (lowered includesSubstring: '@llvmir_cmp_false').
		self assert: (lowered includesSubstring: '@llvmir_send_dyn').
		self assert: (lowered includesSubstring: '@llvmir_thunk_arith_mixed_s' , state printString).
		self assert: (lowered includesSubstring: '@llvmir_thunk_float_box').
		self assert: (lowered includesSubstring: '@llvmir_thunk_marry_this_context').
		self assert: (lowered includesSubstring: '@llvmir_thunk_context_ivar') ]
]

{ #category : 'tests - aot' }
LLVMPass1NativeCompilerTest >> testAotExecHelperJitOutEntryClearingAndSharedRuntimeHooks [

	| aotNoJit aotJit baseNoJit transformedNoJit baseJit transformedJit fullJitAot |
	aotNoJit := LLVMPass1NativeCompiler emitAotExecHelperWithJIT: false.
	self assert: (aotNoJit includesSubstring: 'define dso_local ghccc i64 @llvmir_aot_exec_e0(').
	self deny: (aotNoJit includesSubstring: 'i64 328').
	self deny: (aotNoJit includesSubstring: '@llvmir_jit_resume_s1').
	self assert: (aotNoJit includesSubstring: '@vm_dispatch_s1').

	aotJit := LLVMPass1NativeCompiler emitAotExecHelperWithJIT: true.
	"Entry must clear vm->jitOutEntry (offset 328) before invoking @aot_fn, and bail_jit must clear it again."
	self assert: (aotJit includesSubstring: 'entry:' , String lf
		 , '  %p_cje = getelementptr inbounds i8, ptr %vm, i64 328' , String lf
		 , '  store ptr null, ptr %p_cje, align 8').
	self assert: (aotJit includesSubstring: 'bail_jit:' , String lf
		 , '  store ptr null, ptr %p_je, align 8').
	self assert: (aotJit includesSubstring: '@llvmir_jit_resume_s1').

	baseNoJit := LLVMPass1NativeCompiler standaloneFallbackSharedRuntimeIrWithJIT: false.
	transformedNoJit := LLVMPass1NativeCompiler
		                    transformSharedRuntimeForAot: baseNoJit
		                    withJIT: false.
	self assert: (transformedNoJit includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 296').
	self assert: (transformedNoJit includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 312').
	self assert: (transformedNoJit includesSubstring: 'sm_go_aot:').
	self assert: (transformedNoJit includesSubstring: 'ev_go_aot:').

	baseJit := LLVMPass1NativeCompiler standaloneFallbackSharedRuntimeIrWithJIT: true.
	transformedJit := LLVMPass1NativeCompiler
		                  transformSharedRuntimeForAot: baseJit
		                  withJIT: true.
	self assert: (transformedJit includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 416').
	self assert: (transformedJit includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 432').

	fullJitAot := LLVMPass1NativeCompiler
		              compileCanonicalString: self miniCanonicalIr
		              arch: 'x86_64'
		              os: 'linux'
		              withJIT: true
		              withAOT: true.
	self assert: (fullJitAot includesSubstring: 'define dso_local ghccc i64 @llvmir_aot_exec_e0_impl(').
	self assert: (fullJitAot includesSubstring: 'module asm ".globl llvmir_aot_exec_e0"').
	self assert: (fullJitAot includesSubstring: 'module asm "  jmp llvmir_aot_exec_e0_impl"')
]

{ #category : 'tests - cfg & phi' }
LLVMPass1NativeCompilerTest >> testDiamondCfgPhiInsertionAndSplitBlockLabelRemapping [

	| irText mod fn s0 s1 badIr badFn |
	irText := 'define dso_local i64 @bc_diamond(i1 %cond, i64 %obj, i32 %hdr, i64 %val) {
entry:
  br i1 %cond, label %left, label %right
left:
  %wb = tail call i32 @vm_needs_write_barrier(i64 %obj, i32 %hdr, i64 %val)
  tail call void @vm_stack_push(i64 11)
  br label %join
right:
  %al = tail call i64 @vm_alloc_eden_try(i64 32, i64 16)
  %al0 = tail call i64 @vm_alloc_eden_try(i64 16, i64 0)
  tail call void @vm_stack_push(i64 22)
  br label %join
dead_unreachable:
  %dead = tail call i64 @vm_cold_generic()
  ret i64 %dead
join:
  %m = phi i64 [ 111, %left ], [ 222, %right ]
  tail call void @vm_stack_push(i64 %m)
  %r = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %r
}'.
	mod := LLVMCanonicalModule fromString: irText.
	fn := mod functionNamed: 'bc_diamond'.

	s0 := LLVMPass1HandlerLowerer
		      lowerHandlerNamed: 'vm_h_10_bc_diamond_s0'
		      function: fn
		      profMap: mod profMap
		      inTos: 0
		      immVal: 0
		      opcode: 10
		      jit: false.
	self deny: (s0 includesSubstring: 'dead_unreachable').
	self assert: (s0 includesSubstring: ' = phi ptr ').
	self assert: (s0 includesSubstring: ' = phi i64 ').
	"Canonical phi incoming labels must remap to wbdone and second allocdone exit labels."
	self assert: (s0 includesSubstring: '[ 111, %h_10_s0_wbdone').
	self assert: (s0 includesSubstring: '[ 222, %h_10_s0_allocdone').
	"Internal write-barrier phi must preserve its own entry label %h_10_s0_left."
	self assert: (s0 includesSubstring: '[ 0, %h_10_s0_left ]').

	s1 := LLVMPass1HandlerLowerer
		      lowerHandlerNamed: 'vm_h_10_bc_diamond_s1'
		      function: fn
		      profMap: mod profMap
		      inTos: 1
		      immVal: 0
		      opcode: 10
		      jit: false.
	self assert: (s1 includesSubstring: 'store i64 %tos').
	self assert: (s1 includesSubstring: 'spphi').
	self assert: (s1 includesSubstring: 'tosphi').

	badIr := 'define dso_local i64 @bc_bad_tos(i1 %c) {
entry:
  br i1 %c, label %a, label %b
a:
  tail call void @vm_stack_push(i64 1)
  br label %join
b:
  br label %join
join:
  %r = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %r
}'.
	badFn := (LLVMCanonicalModule fromString: badIr) functionNamed: 'bc_bad_tos'.
	self
		should: [
			LLVMPass1HandlerLowerer
				lowerHandlerNamed: 'vm_h_11_bc_bad_tos_s0'
				function: badFn
				profMap: Dictionary new
				inTos: 0
				immVal: 0
				opcode: 11
				jit: false ]
		raise: Error
]

{ #category : 'tests - full canonical.ll' }
LLVMPass1NativeCompilerTest >> testFullCanonicalLlCompilationWhenAvailable [

	| canRef |
	canRef := self canonicalLlFileOrNil.
	canRef ifNil: [ ^ self ].

	#( 'x86_64' 'aarch64' ) do: [ :arch |
		#( 'linux' 'darwin' ) do: [ :os |
			| ir cc |
			cc := LLVMPass1NativeCompiler callingConventionForArch: arch.
			ir := LLVMPass1NativeCompiler
				      compileCanonicalFile: canRef
				      arch: arch
				      os: os
				      withJIT: true
				      withAOT: true.
			self assert: (ir includesSubstring: '@vm_dispatch_s0 = internal constant [256 x ptr]').
			self assert: (ir includesSubstring: '@vm_dispatch_s1 = internal constant [256 x ptr]').
			self assert: (ir includesSubstring: 'define internal ' , cc , ' i64 @vm_h_0_bc_push_ivar_s0(').
			self assert: (ir includesSubstring: 'define internal ' , cc , ' i64 @vm_h_253_bc_pop_store_remote_temp_s1(').
			self assert: (ir includesSubstring: 'define dso_local ' , cc , ' i64 @llvmir_aot_exec_e0_impl(').
			self assert: (ir includesSubstring: 'define dso_local i64 @llvmir_trampoline_run(').
			self assert: (ir includesSubstring: 'module asm ".text"').
			arch = 'aarch64' ifTrue: [
				self deny: (ir includesSubstring: ' ghccc ') ] ] ]
]

{ #category : 'tests - handler lowering' }
LLVMPass1NativeCompilerTest >> testHandlerLoweringS0AndS1AndJitReturnResume [

	| irNoJit irJit pushIvarS0 pushIvarS1 retS0NoJit retS1Jit extbS1 |
	irNoJit := LLVMPass1NativeCompiler
		           compileCanonicalString: self miniCanonicalIr
		           arch: 'x86_64'
		           os: 'linux'
		           withJIT: false
		           withAOT: false.
	irJit := LLVMPass1NativeCompiler
		         compileCanonicalString: self miniCanonicalIr
		         arch: 'x86_64'
		         os: 'linux'
		         withJIT: true
		         withAOT: false.

	self assert: (irNoJit includesSubstring: '@vm_dispatch_s0 = internal constant [256 x ptr]').
	self assert: (irNoJit includesSubstring: '@vm_dispatch_s1 = internal constant [256 x ptr]').
	self assert: (irNoJit includesSubstring: 'ptr @vm_h_0_bc_push_ivar_s0').
	self assert: (irNoJit includesSubstring: 'ptr @vm_h_15_bc_push_ivar_s1').
	"Unmapped opcode 84 routes to @llvmir_thunk_generic_s{0,1} (or _impl under JIT)."
	self assert: (irNoJit includesSubstring: 'ptr @llvmir_thunk_generic_s0').
	self assert: (irJit includesSubstring: 'ptr @llvmir_thunk_generic_s0_impl').

	pushIvarS0 := self extractFunctionNamed: 'vm_h_5_bc_push_ivar_s0' from: irNoJit.
	self assert: (pushIvarS0 includesSubstring: '= add i32 5, 0').
	self deny: (pushIvarS0 includesSubstring: 'store i64 %tos').
	self assert: (pushIvarS0 includesSubstring: '@vm_dispatch_s1').

	pushIvarS1 := self extractFunctionNamed: 'vm_h_5_bc_push_ivar_s1' from: irNoJit.
	self assert: (pushIvarS1 includesSubstring: 'getelementptr inbounds i64, ptr %sp, i64 -1').
	self assert: (pushIvarS1 includesSubstring: 'store i64 %tos').
	self assert: (pushIvarS1 includesSubstring: '@vm_dispatch_s1').

	retS0NoJit := self extractFunctionNamed: 'vm_h_92_bc_return_top_s0' from: irNoJit.
	self assert: (retS0NoJit includesSubstring: '@vm_dispatch_s1').
	self deny: (retS0NoJit includesSubstring: '@llvmir_jit_resume_s1').

	retS1Jit := self extractFunctionNamed: 'vm_h_92_bc_return_top_s1' from: irJit.
	self assert: (retS1Jit includesSubstring: '@llvmir_jit_resume_s1(').

	extbS1 := self extractFunctionNamed: 'vm_h_225_bc_extb_jump_s1' from: irJit.
	self assert: (extbS1 includesSubstring: 'load volatile ptr').
	self assert: (extbS1 includesSubstring: '@llvmir_thunk_events_impl(')
]

{ #category : 'tests - file io' }
LLVMPass1NativeCompilerTest >> testIncrementalUtf8LfFileOutputAndMissingFunctionError [

	| tmpDir outFile ir1 bytes1 mtime1 ir2 |
	tmpDir := FileLocator temp / ('llvm_pass1_test_' , UUID new asString36).
	[
		outFile := tmpDir / 'nested' / 'interp_pass1.ll'.
		ir1 := LLVMPass1NativeCompiler
			       compileCanonicalString: self miniCanonicalIr
			       arch: 'x86_64'
			       os: 'linux'
			       withJIT: false
			       withAOT: false.
		(tmpDir / 'canonical.ll')
			ensureCreateFile;
			writeStreamEncoded: 'utf8' do: [ :ws | ws nextPutAll: self miniCanonicalIr ].

		LLVMPass1NativeCompiler
			compileCanonicalFile: tmpDir / 'canonical.ll'
			arch: 'x86_64'
			os: 'linux'
			withJIT: false
			withAOT: false
			to: outFile.
		self assert: outFile exists.
		bytes1 := outFile binaryReadStreamDo: [ :bs | bs contents ].
		self deny: (bytes1 includes: 13).
		self assert: (outFile readStreamEncoded: 'utf8' do: [ :rs | rs contents ]) equals: ir1.

		mtime1 := outFile modificationTime.
		ir2 := LLVMPass1NativeCompiler
			       compileCanonicalFile: tmpDir / 'canonical.ll'
			       arch: 'x86_64'
			       os: 'linux'
			       withJIT: false
			       withAOT: false
			       to: outFile.
		self assert: ir2 equals: ir1.
		self assert: outFile modificationTime equals: mtime1 ]
		ensure: [ tmpDir exists ifTrue: [ tmpDir ensureDeleteAll ] ].

	self
		should: [
			LLVMPass1NativeCompiler
				compileCanonicalString: 'define dso_local i64 @bc_push_ivar() { ret i64 0 }'
				arch: 'x86_64'
				os: 'linux'
				withJIT: false
				withAOT: false ]
		raise: Error
]

{ #category : 'tests - trampolines & module asm' }
LLVMPass1NativeCompilerTest >> testPlatformTrampolinesAndModuleAsmAcrossArchAndOs [

	| x64LinuxNoJit x64LinuxJit x64DarwinJit a64LinuxJit a64DarwinJit |
	x64LinuxNoJit := LLVMPass1NativeCompiler
		                 compileCanonicalString: self miniCanonicalIr
		                 arch: 'x86_64'
		                 os: 'linux'
		                 withJIT: false
		                 withAOT: false.
	self assert: (x64LinuxNoJit includesSubstring:
			 'define internal ghccc i64 @llvmir_enter_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {').
	self deny: (x64LinuxNoJit includesSubstring: 'module asm ').

	x64LinuxJit := LLVMPass1NativeCompiler
		               compileCanonicalString: self miniCanonicalIr
		               arch: 'x86_64'
		               os: 'linux'
		               withJIT: true
		               withAOT: false.
	self assert: (x64LinuxJit includesSubstring: 'movq %rsp, $0').
	self assert: (x64LinuxJit includesSubstring: 'i64 344').
	self assert: (x64LinuxJit includesSubstring: 'module asm ".type llvmir_send_0,@function"').
	self assert: (x64LinuxJit includesSubstring: 'module asm "  call llvmir_rt_jit_prim_fallback@PLT"').
	self assert: (x64LinuxJit includesSubstring: 'module asm "  jne .Lfb_slow_0"').
	self assert: (x64LinuxJit includesSubstring: 'module asm "  jne .Lfb_slow_4"').
	self assert: (x64LinuxJit includesSubstring: 'module asm "  jne .Lpm_slow"').
	self assert: (x64LinuxJit includesSubstring: 'module asm ".section .data.rel.ro,\22aw\22,@progbits"').
	self assert: (x64LinuxJit includesSubstring: 'module asm ".type llvmir_jit_quick_stubs,@object"').
	self assert: (x64LinuxJit includesSubstring: 'module asm "  movq 8(%r14), %r14"').
	self assert: (x64LinuxJit includesSubstring: 'module asm "  movq 256(%r14), %r14"').

	x64DarwinJit := LLVMPass1NativeCompiler
		                compileCanonicalString: self miniCanonicalIr
		                arch: 'x86_64'
		                os: 'darwin'
		                withJIT: true
		                withAOT: false.
	self assert: (x64DarwinJit includesSubstring: 'module asm ".globl _llvmir_send_0"').
	self deny: (x64DarwinJit includesSubstring: '@PLT').
	self deny: (x64DarwinJit includesSubstring: ',@function').
	self assert: (x64DarwinJit includesSubstring: 'module asm "  jne Lfb_slow_0"').
	self assert: (x64DarwinJit includesSubstring: 'module asm "  jne Lpm_slow"').
	self assert: (x64DarwinJit includesSubstring: 'module asm ".section __DATA,__const"').
	self assert: (x64DarwinJit includesSubstring: 'module asm "_llvmir_jit_quick_stubs:"').

	a64LinuxJit := LLVMPass1NativeCompiler
		               compileCanonicalString: self miniCanonicalIr
		               arch: 'aarch64'
		               os: 'linux'
		               withJIT: true
		               withAOT: false.
	self deny: (a64LinuxJit includesSubstring: ' ghccc ').
	self assert: (a64LinuxJit includesSubstring: 'preserve_nonecc').
	self assert: (a64LinuxJit includesSubstring: 'mov $0, sp').
	self assert: (a64LinuxJit includesSubstring: 'mov $0, x30').
	self assert: (a64LinuxJit includesSubstring: 'i64 352').
	self assert: (a64LinuxJit includesSubstring: 'module asm "  ldp x16, x30, [x20, #344]"').
	self assert: (a64LinuxJit includesSubstring: 'module asm "  b.ne .Lfb_slow_0"').
	self assert: (a64LinuxJit includesSubstring: 'module asm "  b.ne .Lpm_slow"').
	self assert: (a64LinuxJit includesSubstring: 'module asm "  ldr x24, [x24, #8]"').
	self assert: (a64LinuxJit includesSubstring: 'module asm "  ldr x24, [x24, #256]"').

	a64DarwinJit := LLVMPass1NativeCompiler
		                compileCanonicalString: self miniCanonicalIr
		                arch: 'aarch64'
		                os: 'darwin'
		                withJIT: true
		                withAOT: false.
	self assert: (a64DarwinJit includesSubstring: 'module asm ".globl _llvmir_jit_thunk_pic_miss"').
	self assert: (a64DarwinJit includesSubstring: 'module asm "  bl _llvmir_rt_jit_pic_miss"').
	self assert: (a64DarwinJit includesSubstring: 'module asm "  b.ne Lpm_slow"').
	self assert: (a64DarwinJit includesSubstring: 'module asm ".section __DATA,__const"').

	self
		assert: (LLVMPass1NativeCompiler escapeModuleAsmLine: '  .ascii "a\b"')
		equals: 'module asm "  .ascii \22a\5Cb\22"'
]

{ #category : 'tests - handler lowering' }
LLVMPass1NativeCompilerTest >> testReturnMethodVsReturnBlockLowering [

	| ir mRetS1 bRetS1 |
	ir := LLVMPass1NativeCompiler
		      compileCanonicalString: self miniCanonicalIr
		      arch: 'x86_64'
		      os: 'linux'
		      withJIT: false
		      withAOT: false.
	mRetS1 := self extractFunctionNamed: 'vm_h_92_bc_return_top_s1' from: ir.
	bRetS1 := self extractFunctionNamed: 'vm_h_94_bc_return_top_block_s1' from: ir.

	"Method return checks block-frame flag (>= 16777216 -> @llvmir_thunk_return) AND base-frame null caller FP."
	self assert: (mRetS1 includesSubstring: '16777216').
	self assert: (mRetS1 includesSubstring: '@llvmir_thunk_return').
	self assert: (mRetS1 includesSubstring: '@llvmir_thunk_caller_return').

	"Block local return skips 16777216 block-NLR check and only checks base-frame null caller FP."
	self deny: (bRetS1 includesSubstring: '16777216').
	self deny: (bRetS1 includesSubstring: '@llvmir_thunk_return(').
	self assert: (bRetS1 includesSubstring: '@llvmir_thunk_caller_return')
]

{ #category : 'tests - targets' }
LLVMPass1NativeCompilerTest >> testTargetDatalayoutAndTripleAdoption [

	| customArmDarwin adopted mismatch |
	customArmDarwin := 'target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx14.0.0"

define dso_local i64 @bc_push_ivar() {
  ret i64 0
}'.
	adopted := LLVMPass1NativeCompiler
		           resolveTargetForCanonicalIr: customArmDarwin
		           arch: 'aarch64'
		           os: 'darwin'.
	self assert: adopted second equals: 'arm64-apple-macosx14.0.0'.

	"Mismatched arch/os falls back to PASS1_TARGETS default."
	mismatch := LLVMPass1NativeCompiler
		            resolveTargetForCanonicalIr: customArmDarwin
		            arch: 'x86_64'
		            os: 'linux'.
	self assert: mismatch second equals: 'x86_64-pc-linux-gnu'
]

{ #category : 'tests - word boundary rewriting' }
LLVMPass1NativeCompilerTest >> testWordBoundaryIdentifierAndGlobalSymbolRenaming [

	| sample renamedCc symSample renamedSym |
	sample := 'define internal ghccc i64 @my_ghccc_fn(i64 %ghccc1, i64 %a.ghccc, i64 %ghccc) {'
	          , String lf , '  %r = musttail call ghccc i64 @ghccc_helper()' , String lf
	          , '  ; ghccc' , String lf , '}'.
	renamedCc := LLVMPass1NativeCompiler
		             replaceIrIdentifier: 'ghccc'
		             with: 'preserve_nonecc'
		             in: sample.
	self assert: (renamedCc includesSubstring: 'define internal preserve_nonecc i64 @my_ghccc_fn(').
	self assert: (renamedCc includesSubstring: '%ghccc1').
	self assert: (renamedCc includesSubstring: '%a.ghccc').
	self assert: (renamedCc includesSubstring: '%ghccc)').
	self assert: (renamedCc includesSubstring: 'musttail call preserve_nonecc i64 @ghccc_helper()').
	self assert: (renamedCc includesSubstring: '; preserve_nonecc').

	symSample := 'call ghccc i64 @llvmir_send_0(ptr %vm) ; not @llvmir_send_0_something or @llvmir_send_0.cold or @llvmir_send_01'
	             , String lf , '[ ptr @llvmir_send_0, ptr @llvmir_send_0_fast ]'.
	renamedSym := LLVMPass1NativeCompiler
		              replaceGlobalSymbolNamed: 'llvmir_send_0'
		              with: 'llvmir_send_0_impl'
		              in: symSample.
	self assert: (renamedSym includesSubstring: '@llvmir_send_0_impl(ptr %vm)').
	self assert: (renamedSym includesSubstring: '@llvmir_send_0_something').
	self assert: (renamedSym includesSubstring: '@llvmir_send_0.cold').
	self assert: (renamedSym includesSubstring: '@llvmir_send_01').
	self assert: (renamedSym includesSubstring: '[ ptr @llvmir_send_0_impl, ptr @llvmir_send_0_fast ]')
]

"
SUnit test suite for `LLVMPass2StencilCompiler` and `LLVMPass2CanonicalLowerer`:

- Self-contained mini-`canonical.ll` tests for `x86_64` (`ghccc`, inline `@__vm_imm_*` holes, RSB `callq`/`retq`) and `aarch64` (`preserve_nonecc`, `@__vm_hole_*` RW pool loads, RSB `blr`/`ret`);
- Multi-block CFG reachability, TOS `s0`/`s1` abstract stack simulation, automatic `%sp`/`%tos` `phi` insertion, and internal `wbchk`/`allocok` exit-label `phi` remapping;
- `fixed_slot` (zero, positive, negative), `fixed_fp_off`, `fixed_nargs`, `flush_on_branch`, `split_cold_generic`, and `optsize` specialization modes;
- All returning, void, and terminating `@vm_*` canonical intrinsics;
- Strict Copy-and-Patch W^X and stack invariants (zero raw heap oops and zero non-RSB C ABI calls inside every `@stencil_*` function);
- Incremental UTF-8 LF file emission (`compileCanonicalFile:target:to:`);
- Full `canonical.ll` compilation across all 403 canonical stencil specs for both `x86_64` and `aarch64` when `LLVMVMBuildFiles` finds a `canonical.ll`.
"
Class {
	#name : 'LLVMPass2StencilCompilerTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers - verification' }
LLVMPass2StencilCompilerTest >> assertZeroRawHeapOopsAndZeroNonRsbCCallsIn: irText target: targetString [

	| cc inFn stencilCount |
	cc := targetString = 'x86_64'
		      ifTrue: [ 'ghccc' ]
		      ifFalse: [ 'preserve_nonecc' ].
	inFn := false.
	stencilCount := 0.
	irText lines do: [ :raw |
		(raw beginsWith: 'define ')
			ifTrue: [
				self
					assert: (raw includesSubstring: 'define dso_local ' , cc , ' i64 @stencil_')
					description: 'Unexpected function header: ' , raw.
				inFn := true.
				stencilCount := stencilCount + 1 ]
			ifFalse: [
				(inFn and: [ raw = '}' ])
					ifTrue: [ inFn := false ]
					ifFalse: [
						inFn ifTrue: [
							| s |
							s := raw trimBoth.
							"1. Zero non-RSB C ABI calls: every call inside a stencil must be musttail cc, @llvm.* intrinsic, or inline asm."
							(s includesSubstring: 'call ') ifTrue: [
								| validCall |
								validCall := (s includesSubstring: 'musttail call ' , cc , ' ')
									             or: [ (s includesSubstring: '@llvm.')
									             or: [ s includesSubstring: ' asm ' ] ].
								self
									assert: validCall
									description: 'Non-RSB C ABI call inside Pass-2 stencil (' , targetString , '): ' , s ].

							"2. Zero raw Spur64 heap oops via constant inttoptr."
							(s includesSubstring: 'inttoptr i64 ') ifTrue: [
								| pos argTok |
								pos := (s findString: 'inttoptr i64 ') + 'inttoptr i64 ' size.
								argTok := (s copyFrom: pos to: s size) substrings first.
								self
									assert: (argTok beginsWith: '%')
									description: 'Raw constant heap pointer in inttoptr (' , targetString , '): ' , s ].

							"3. Every @symbol inside a stencil body must be @__vm_hole_*, @__vm_imm_*, or @llvm.*."
							(self extractAtSymbolsFrom: s) do: [ :sym |
								| validSym |
								validSym := (sym beginsWith: '__vm_hole_')
									            or: [ (sym beginsWith: '__vm_imm_')
									            or: [
										            (sym beginsWith: 'llvm.') and: [
											            targetString = 'x86_64' or: [ (sym beginsWith: '__vm_imm_') not ] ] ] ].
								targetString = 'aarch64' ifTrue: [
									self
										deny: (sym beginsWith: '__vm_imm_')
										description: 'x86_64-only @__vm_imm_ symbol emitted on aarch64: ' , s ].
								self
									assert: validSym
									description: 'Unexpected global/C symbol @' , sym , ' inside stencil: ' , s ] ] ] ] ].
	self assert: stencilCount > 0
]

{ #category : 'running' }
LLVMPass2StencilCompilerTest >> defaultTimeLimit [

	^ 120 seconds
]

{ #category : 'helpers - verification' }
LLVMPass2StencilCompilerTest >> extractAtSymbolsFrom: aLine [
	"Extract all `@<ident>` symbol names outside double-quoted inline-asm strings."

	| syms inQuotes i n |
	syms := OrderedCollection new.
	inQuotes := false.
	i := 1.
	n := aLine size.
	[ i <= n ] whileTrue: [
		| ch |
		ch := aLine at: i.
		ch == $"
			ifTrue: [
				inQuotes := inQuotes not.
				i := i + 1 ]
			ifFalse: [
				(inQuotes not and: [
					 ch == $@ and: [ i < n and: [ LLVMCanonicalModule isIrIdentChar: (aLine at: i + 1) ] ] ])
					ifTrue: [
						| end |
						end := i + 1.
						[ end <= n and: [ LLVMCanonicalModule isIrIdentChar: (aLine at: end) ] ]
							whileTrue: [ end := end + 1 ].
						syms add: (aLine copyFrom: i + 1 to: end - 1).
						i := end ]
					ifFalse: [ i := i + 1 ] ] ].
	^ syms
]

{ #category : 'helpers - verification' }
LLVMPass2StencilCompilerTest >> extractStencilNamed: stencilName from: irText [

	| header lines startIdx endIdx |
	lines := irText lines.
	header := '@stencil_' , stencilName , '('.
	startIdx := (1 to: lines size)
		            detect: [ :idx |
			            | ln |
			            ln := lines at: idx.
			            (ln beginsWith: 'define ') and: [ ln includesSubstring: header ] ]
		            ifNone: [
			            self fail: 'Missing stencil @stencil_' , stencilName.
			            0 ].
	endIdx := (startIdx + 1 to: lines size)
		          detect: [ :idx | (lines at: idx) = '}' ]
		          ifNone: [
			          self fail: 'Unterminated stencil @stencil_' , stencilName.
			          0 ].
	^ String lf join: (lines copyFrom: startIdx to: endIdx)
]

{ #category : 'fixtures - canonical IR' }
LLVMPass2StencilCompilerTest >> miniCanonicalIr [
	"Self-contained mini-canonical.ll exercising pushes, FP temps, literals, returns, jumps, PIC sends, fused ops, and cold paths."

	^ 'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)

define dso_local i64 @bc_push_ivar() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_get_receiver()
  %3 = zext i32 %1 to i64
  %4 = shl nuw nsw i64 %3, 3
  %5 = add nuw nsw i64 %4, 8
  %6 = tail call i64 @vm_mem_ldq(i64 %2, i64 %5) #2, !tbaa !10
  tail call void @vm_stack_push(i64 %6)
  %7 = tail call i64 @vm_dispatch_next()
  ret i64 %7
}

define dso_local i64 @bc_push_lit_var() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_read_literal(i32 %1)
  %3 = and i64 %2, 7
  %4 = icmp eq i64 %3, 0
  br i1 %4, label %5, label %8, !prof !20

5:
  %6 = tail call i64 @vm_mem_ldq(i64 %2, i64 16)
  tail call void @vm_stack_push(i64 %6)
  %7 = tail call i64 @vm_dispatch_next()
  ret i64 %7

8:
  %9 = tail call i64 @vm_cold_generic()
  ret i64 %9
}

define dso_local i64 @bc_push_lit() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_read_literal(i32 %1)
  tail call void @vm_stack_push(i64 %2)
  %3 = tail call i64 @vm_dispatch_next()
  ret i64 %3
}

define dso_local i64 @bc_jit_push_temp_fp() {
  %1 = tail call i64 @vm_imm_i32()
  %2 = tail call i64 @vm_get_temp_fp_off(i64 %1)
  tail call void @vm_stack_push(i64 %2)
  %3 = tail call i64 @vm_dispatch_next()
  ret i64 %3
}

define dso_local i64 @bc_jit_pop_store_temp_fp() {
  %1 = tail call i64 @vm_imm_i32()
  %2 = tail call i64 @vm_stack_pop()
  tail call void @vm_set_temp_fp_off(i64 %1, i64 %2)
  %3 = tail call i64 @vm_dispatch_next()
  ret i64 %3
}

define dso_local i64 @bc_jit_store_temp_fp() {
  %1 = tail call i64 @vm_imm_i32()
  %2 = tail call i64 @vm_stack_peek(i32 0)
  tail call void @vm_set_temp_fp_off(i64 %1, i64 %2)
  %3 = tail call i64 @vm_dispatch_next()
  ret i64 %3
}

define dso_local i64 @bc_return_rcvr() {
  %1 = tail call i64 @vm_get_receiver()
  %2 = tail call i64 @vm_return_method(i64 %1)
  ret i64 %2
}

define dso_local i64 @bc_return_top() {
  %1 = tail call i64 @vm_stack_pop()
  %2 = tail call i64 @vm_return_method(i64 %1)
  ret i64 %2
}

define dso_local i64 @bc_jit_jump_fwd() {
  %1 = tail call i64 @vm_branch_rel()
  ret i64 %1
}

define dso_local i64 @bc_jit_jump_back() {
  %1 = tail call i64 @vm_branch_back_rel()
  ret i64 %1
}

define dso_local i64 @bc_jit_send_pic_0() {
  %1 = tail call i64 @vm_send_pic(i32 0)
  ret i64 %1
}

define dso_local i64 @bc_jit_send_pic_1() {
  %1 = tail call i64 @vm_send_pic(i32 1)
  ret i64 %1
}

define dso_local i64 @bc_jit_send_pic_n() {
  %1 = tail call i32 @vm_imm_u8(i32 2)
  %2 = tail call i64 @vm_send_pic(i32 %1)
  ret i64 %2
}

define dso_local i64 @bc_fused_add_imm() {
  %1 = tail call i64 @vm_imm_i32()
  %2 = tail call i64 @vm_stack_peek(i32 0)
  %3 = and i64 %2, 7
  %4 = icmp eq i64 %3, 1
  br i1 %4, label %5, label %12, !prof !20

5:
  %6 = add i64 %2, -1
  %7 = tail call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %6, i64 %1)
  %8 = extractvalue { i64, i1 } %7, 1
  br i1 %8, label %12, label %9, !prof !21

9:
  %10 = extractvalue { i64, i1 } %7, 0
  %11 = or i64 %10, 1
  tail call void @vm_stack_replace_top(i64 %11)
  %13 = tail call i64 @vm_dispatch_next()
  ret i64 %13

12:
  %14 = tail call i64 @vm_cold_generic()
  ret i64 %14
}

define dso_local i64 @bc_fused_add_temps_store() {
  %1 = tail call i64 @vm_imm_i32()
  %2 = tail call i64 @vm_imm_i32_1()
  %3 = tail call i64 @vm_get_temp_fp_off(i64 %1)
  %4 = tail call i64 @vm_get_temp_fp_off(i64 %2)
  %5 = add i64 %3, %4
  tail call void @vm_set_temp_fp_off(i64 %1, i64 %5)
  %6 = tail call i64 @vm_dispatch_next()
  ret i64 %6
}

define dso_local i64 @bc_push_full_closure() {
  %1 = tail call i32 @vm_imm_u8(i32 1)
  %2 = tail call i64 @vm_cold_marry_for_closure(i32 %1)
  ret i64 %2
}

!20 = !{!"branch_weights", i32 2000, i32 1}
!21 = !{!"branch_weights", i32 1, i32 2000}
'
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testAArch64CallingConventionAndPoolHoles [

	| ir pushTempAny addTemps sendPic0 retTop |
	ir := LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'aarch64'.

	self assert: (ir includesSubstring: 'target triple = "aarch64-unknown-linux-gnu"').
	self assert: (ir includesSubstring: 'declare preserve_nonecc i64 @__vm_hole_fallthrough(').
	self assert: (ir includesSubstring: 'declare preserve_nonecc i64 @__vm_hole_target(').
	self assert: (ir includesSubstring: 'declare preserve_nonecc i64 @__vm_hole_cold(').
	self deny: (ir includesSubstring: '@__vm_imm_imm0').

	pushTempAny := self extractStencilNamed: 'push_temp_fp_any_s0' from: ir.
	self assert: (pushTempAny includesSubstring: 'define dso_local preserve_nonecc i64 @stencil_push_temp_fp_any_s0(').
	self assert: (pushTempAny includesSubstring: '= load i32, ptr @__vm_hole_imm0, align 4').
	self assert: (pushTempAny includesSubstring: '= sext i32 ').

	addTemps := self extractStencilNamed: 'fused_add_temps_store_s0' from: ir.
	self assert: (addTemps includesSubstring: '= load i32, ptr @__vm_hole_imm1, align 4').

	sendPic0 := self extractStencilNamed: 'send_pic_0_s1' from: ir.
	self assert: (sendPic0 includesSubstring: '= load i32, ptr @__vm_hole_caller_ip_off, align 4').
	self assert: (sendPic0 includesSubstring: '= zext i32 ').
	self assert: (sendPic0 includesSubstring: 'str x30, [sp, #-16]!\0A\09blr $6\0A\09ldr x30, [sp], #16').

	retTop := self extractStencilNamed: 'return_top_na0_s1' from: ir.
	self assert: (retTop includesSubstring: 'call i64 asm "mov $0, sp", "=r"()').
	self assert: (retTop includesSubstring: 'call void asm sideeffect "ret", "{x20},{x22},{x23},{x24},{x25},~{memory}"')
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testAllIntrinsicCategoriesAndOptsizeAttribute [

	| customIr mod prof x64 a64 closureFn |
	customIr := 'define dso_local i64 @bc_all_intrinsics() {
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
  %td = tail call i64 @vm_get_temp_dyn(i32 %hc)
  %ss = tail call i64 @vm_special_selector(i32 3)
  %sn = tail call i32 @vm_special_nargs(i32 3)
  %ac0 = tail call ptr @vm_at_cache_entry(i64 %nilv, i32 0)
  %ac1 = tail call ptr @vm_at_cache_entry(i64 %truev, i32 1)
  %w = tail call i32 @vm_mem_ldw(i64 %m, i64 0)
  %b = tail call i32 @vm_mem_ldbu(i64 %m, i64 4)
  tail call void @vm_mem_stq(i64 %m, i64 8, i64 %ph)
  tail call void @vm_mem_stb(i64 %m, i64 16, i32 %b)
  tail call void @vm_stack_push(i64 %td)
  tail call void @vm_stack_push(i64 %ss)
  tail call void @vm_stack_drop(i32 1)
  tail call void @vm_stack_flush()
  %pkd = tail call i64 @vm_stack_peek_dyn(i32 %sn)
  tail call void @vm_stack_drop_dyn(i32 %sn)
  %r = tail call i64 @vm_cmp_branch_or_push(i32 %w)
  ret i64 %r
}

define dso_local i64 @bc_terminators(i32 %sel) {
  switch i32 %sel, label %dflt [
    i32 0, label %b_true
    i32 1, label %b_false
    i32 2, label %b_cond
    i32 3, label %b_sendsel0
    i32 4, label %b_sendseldyn
    i32 5, label %b_sendsup
    i32 6, label %b_clval
    i32 7, label %b_arith
    i32 8, label %b_fbox
    i32 9, label %b_mctx
    i32 10, label %b_civar
    i32 11, label %b_picsp
  ]

b_true:
  %t1 = tail call i64 @vm_nil()
  %r1 = tail call i64 @vm_branch_if_true(i64 %t1)
  ret i64 %r1

b_false:
  %t2 = tail call i64 @vm_nil()
  %r2 = tail call i64 @vm_branch_if_false(i64 %t2)
  ret i64 %r2

b_cond:
  %r3 = tail call i64 @vm_branch_cond_i1(i32 1)
  ret i64 %r3

b_sendsel0:
  %s0 = tail call i64 @vm_nil()
  %r4 = tail call i64 @vm_send_selector(i64 %s0, i32 0)
  ret i64 %r4

b_sendseldyn:
  %sd = tail call i64 @vm_nil()
  %r5 = tail call i64 @vm_send_selector(i64 %sd, i32 4)
  ret i64 %r5

b_sendsup:
  %ss = tail call i64 @vm_nil()
  %r6 = tail call i64 @vm_send_super(i64 %ss, i32 2, i32 1)
  ret i64 %r6

b_clval:
  %r7 = tail call i64 @vm_send_closure_value(i32 1)
  ret i64 %r7

b_arith:
  %r8 = tail call i64 @vm_cold_arith_mixed()
  ret i64 %r8

b_fbox:
  tail call void @vm_stack_flush()
  %r9 = tail call i64 @vm_cold_float_box(double 1.500000e+00)
  ret i64 %r9

b_mctx:
  %r10 = tail call i64 @vm_cold_marry_this_context()
  ret i64 %r10

b_civar:
  %r11 = tail call i64 @vm_cold_context_ivar(i32 2)
  ret i64 %r11

b_picsp:
  %r12 = tail call i64 @vm_send_pic_special(i32 1)
  ret i64 %r12

dflt:
  %rd = tail call i64 @vm_cold_generic()
  ret i64 %rd
}
'.
	mod := LLVMCanonicalModule fromString: customIr.
	prof := mod profMap.

	x64 := (LLVMPass2StencilCompiler
		        lowerStencilNamed: 'all_intrinsics_s1'
		        function: (mod functionNamed: 'bc_all_intrinsics')
		        profMap: prof
		        inTos: 1
		        callingConvention: 'ghccc '
		        target: 'x86_64'
		        fixedSlot: nil
		        fixedFpOff: nil
		        fixedNargs: nil
		        flushOnBranch: false
		        splitColdGeneric: false) , String lf
	       , (LLVMPass2StencilCompiler
			        lowerStencilNamed: 'terminators_s0'
			        function: (mod functionNamed: 'bc_terminators')
			        profMap: prof
			        inTos: 0
			        callingConvention: 'ghccc '
			        target: 'x86_64'
			        fixedSlot: nil
			        fixedFpOff: nil
			        fixedNargs: nil
			        flushOnBranch: false
			        splitColdGeneric: false).

	self assert: (x64 includesSubstring: '= add i32 1, 0').
	self assert: (x64 includesSubstring: 'getelementptr inbounds i8, ptr %fp, i64 -23').
	self assert: (x64 includesSubstring: 'add i64 %st_all_intrinsics_s1_acbo').
	self assert: (x64 includesSubstring: ', 2048').
	self assert: (x64 includesSubstring: '@__vm_hole_send_0').
	self assert: (x64 includesSubstring: '@__vm_hole_send_dyn').
	self assert: (x64 includesSubstring: '@__vm_hole_send_super').
	self assert: (x64 includesSubstring: '@__vm_hole_closure_1').
	self assert: (x64 includesSubstring: '@__vm_hole_thunk_arith_mixed_s0').
	self assert: (x64 includesSubstring: '@__vm_hole_thunk_float_box').
	self assert: (x64 includesSubstring: '@__vm_hole_thunk_marry_this_context').
	self assert: (x64 includesSubstring: '@__vm_hole_thunk_context_ivar').
	self assertZeroRawHeapOopsAndZeroNonRsbCCallsIn: x64 target: 'x86_64'.

	a64 := LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'aarch64'.
	closureFn := self extractStencilNamed: 'push_full_closure_s1' from: a64.
	self assert: (closureFn includesSubstring: ') nounwind optsize {').
	self assert: (closureFn includesSubstring: '@__vm_hole_thunk_marry_fcl_s1').
	self deny: ((self extractStencilNamed: 'push_ivar_0_s0' from: a64) includesSubstring: 'optsize')
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testBuildStencilSpecsCountAndStructure [

	| specs names byName |
	specs := LLVMPass2StencilCompiler buildStencilSpecs.
	self assert: specs size equals: 403.

	names := specs collect: [ :sp | sp at: #name ].
	self assert: names asSet size equals: 403.

	byName := Dictionary new: 403.
	specs do: [ :sp | byName at: (sp at: #name) put: sp ].

	"Resume points of a fused compare+jump take the Boolean in State 1 only"
	#( 'jump_true_cold_s1' 'jump_false_cold_s1' ) do: [ :name | self assert: (byName includesKey: name) ].
	#( 'jump_true_cold_s0' 'jump_false_cold_s0' 'send_lt_s1' 'fused_lt_jfalse_cold_s1' ) do: [ :name |
		self deny: (byName includesKey: name) ].

	self assert: ((byName at: 'push_ivar_0_s0') at: #fixedSlot) equals: 0.
	self assert: ((byName at: 'push_ivar_15_s1') at: #fixedSlot) equals: 15.
	self assert: ((byName at: 'push_temp_fp_p16_s0') at: #fixedFpOff) equals: 16.
	self assert: ((byName at: 'push_temp_fp_m96_s1') at: #fixedFpOff) equals: -96.
	self assert: ((byName at: 'return_top_na2_s1') at: #fixedNargs) equals: 2.
	self assert: ((byName at: 'return_top_nan_s0') at: #fixedNargs) isNil.
	self assert: ((byName at: 'jump_fwd_flush_s1') at: #flushOnBranch).
	self deny: ((byName at: 'jump_fwd_s1') at: #flushOnBranch).
	self assert: ((byName at: 'fused_add_one_s1') at: #fixedSlot) equals: 8.
	self assert: ((byName at: 'fused_sub_one_s1') at: #fixedSlot) equals: -8.
	self assert: ((byName at: 'fused_sub_two_s0') at: #fixedSlot) equals: -16.
	self assert: ((byName at: 'fused_sub_two_s0') at: #splitColdGeneric)
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testCompileCanonicalFileToWritesOnlyWhenChangedAndUtf8Lf [

	| tmpDir canonRef outRef ir1 rawBytes ir2 |
	tmpDir := FileLocator temp / ('llvm_pass2_test_' , UUID new asString).
	tmpDir ensureCreateDirectory.
	[
		canonRef := tmpDir / 'mini_canonical.ll'.
		outRef := tmpDir / 'sub' / 'stencils_x86_64.ll'.
		canonRef writeStreamEncoded: 'utf8' do: [ :ws | ws nextPutAll: self miniCanonicalIr ].

		ir1 := LLVMPass2StencilCompiler
			       compileCanonicalFile: canonRef
			       target: 'x86_64'
			       to: outRef.
		self assert: outRef exists.
		rawBytes := outRef binaryReadStreamDo: [ :bs | bs contents ].
		self deny: (rawBytes includes: 13) description: 'Output file must use LF line endings, not CRLF'.
		self assert: (outRef readStreamEncoded: 'utf8' do: [ :rs | rs contents ]) equals: ir1.

		"Calling again with unchanged input preserves identical contents."
		ir2 := LLVMPass2StencilCompiler
			       compileCanonicalFile: canonRef
			       target: 'x86_64'
			       to: outRef.
		self assert: ir2 equals: ir1.

		"Pre-populating with longer stale text truncates cleanly on overwrite."
		outRef writeStreamEncoded: 'utf8' do: [ :ws |
			ws
				nextPutAll: ir1;
				nextPutAll: String lf , '; STALE TRAILING CONTENT THAT MUST BE TRUNCATED' , String lf ].
		LLVMPass2StencilCompiler
			compileCanonicalFile: canonRef
			target: 'x86_64'
			to: outRef.
		self assert: (outRef readStreamEncoded: 'utf8' do: [ :rs | rs contents ]) equals: ir1 ]
		ensure: [ tmpDir ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testFastComparesDropTheirOperandsOnlyWhenTheyFinish [
	"A fast compare that finishes takes both operands off the stack; its cold exit must find them where they were."

	#( 0 1 ) do: [ :inTos |
		#( 'push' 'jfalse' 'jtrue' ) do: [ :mode |
			| stencils |
			stencils := OrderedCollection with: (LLVMPass2CmpAndReturnStencils
					             emitFastEqStencilNamed: 'c'
					             callingConvention: 'ghccc '
					             inTos: inTos
					             mode: mode
					             negate: false).
			stencils add: (mode = 'push'
					 ifTrue: [
						 LLVMPass2CmpAndReturnStencils
							 emitFastOrdPushStencilNamed: 'c'
							 callingConvention: 'ghccc '
							 inTos: inTos
							 icmpPred: 'slt' ]
					 ifFalse: [
						 LLVMPass2CmpAndReturnStencils
							 emitFastOrdCmpStencilNamed: 'c'
							 callingConvention: 'ghccc '
							 inTos: inTos
							 icmpPred: 'slt' ]).
			stencils do: [ :ir |
				| exits cold |
				exits := ir lines select: [ :line | line includesSubstring: 'musttail call ' ].
				cold := exits select: [ :line | line includesSubstring: '@__vm_hole_cold(' ].
				self assert: cold size equals: 1.
				self assert: (cold first includesSubstring: '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 '
						 , (inTos = 1
								  ifTrue: [ '%tos' ]
								  ifFalse: [ 'poison' ]) , ',').
				self assert: exits size equals: (mode = 'push'
						 ifTrue: [ 2 ]
						 ifFalse: [ 3 ]).
				(exits copyWithout: cold first) do: [ :line |
					self assert: (line includesSubstring: '(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, ') ].
				self assert: (ir includesSubstring:
						 '  %nsp = getelementptr inbounds i64, ptr %sp, i64 ' , (2 - inTos) printString , String lf) ] ] ]
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testFixedSlotFixedFpOffFixedNargsOptions [

	| ir ivar0 ivar15 fpP16 fpM48 fpAny addOne subOne subTwo retNa0 retNa2 retNan retRcvrS1 |
	ir := LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'x86_64'.

	ivar0 := self extractStencilNamed: 'push_ivar_0_s0' from: ir.
	self assert: (ivar0 includesSubstring: '= add i32 0, 0').
	self deny: (ivar0 includesSubstring: '@__vm_imm_imm0').

	ivar15 := self extractStencilNamed: 'push_ivar_15_s0' from: ir.
	self assert: (ivar15 includesSubstring: '= add i32 15, 0').

	fpP16 := self extractStencilNamed: 'push_temp_fp_p16_s0' from: ir.
	self assert: (fpP16 includesSubstring: '= add i64 16, 0').
	self deny: (fpP16 includesSubstring: '@__vm_imm_imm0').

	fpM48 := self extractStencilNamed: 'pop_store_temp_fp_m48_s1' from: ir.
	self assert: (fpM48 includesSubstring: '= add i64 -48, 0').

	fpAny := self extractStencilNamed: 'store_temp_fp_any_s1' from: ir.
	self assert: (fpAny includesSubstring: '= ptrtoint ptr @__vm_imm_imm0 to i64').

	addOne := self extractStencilNamed: 'fused_add_one_s1' from: ir.
	self assert: (addOne includesSubstring: '= add i64 8, 0').
	subOne := self extractStencilNamed: 'fused_sub_one_s1' from: ir.
	self assert: (subOne includesSubstring: '= add i64 -8, 0').
	subTwo := self extractStencilNamed: 'fused_sub_two_s0' from: ir.
	self assert: (subTwo includesSubstring: '= add i64 -16, 0').

	retNa0 := self extractStencilNamed: 'return_top_na0_s1' from: ir.
	self assert: (retNa0 includesSubstring: 'getelementptr inbounds i8, ptr %fp, i64 24').
	self deny: (retNa0 includesSubstring: 'i64 -24').
	self deny: (retNa0 includesSubstring: 'spfl').

	retNa2 := self extractStencilNamed: 'return_top_na2_s1' from: ir.
	self assert: (retNa2 includesSubstring: 'getelementptr inbounds i8, ptr %fp, i64 40').

	retNan := self extractStencilNamed: 'return_top_nan_s0' from: ir.
	self assert: (retNan includesSubstring: 'getelementptr inbounds i8, ptr %fp, i64 -24').

	retRcvrS1 := self extractStencilNamed: 'return_rcvr_na1_s1' from: ir.
	self assert: (retRcvrS1 includesSubstring: 'getelementptr inbounds i8, ptr %fp, i64 32').
	self assert: (retRcvrS1 includesSubstring: 'spfl')
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testFlushOnBranchAndSplitColdGenericOptions [

	| ir jFwdS1 jFwdFlS1 jBackS0 jBackFlS1 litVarSplit mod badSplitFn |
	ir := LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'x86_64'.

	jFwdS1 := self extractStencilNamed: 'jump_fwd_s1' from: ir.
	self deny: (jFwdS1 includesSubstring: 'store i64 %tos').
	self assert: (jFwdS1 includesSubstring: '@__vm_hole_target(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)').

	jFwdFlS1 := self extractStencilNamed: 'jump_fwd_flush_s1' from: ir.
	self assert: (jFwdFlS1 includesSubstring: 'store i64 %tos').
	self assert: (jFwdFlS1 includesSubstring: ', i64 poison, i64 %method)').

	jBackS0 := self extractStencilNamed: 'jump_back_s0' from: ir.
	self assert: (jBackS0 includesSubstring: '@__vm_hole_thunk_events').
	self assert: (jBackS0 includesSubstring: '@__vm_imm_target_ip_off').

	jBackFlS1 := self extractStencilNamed: 'jump_back_flush_s1' from: ir.
	self assert: (jBackFlS1 includesSubstring: 'store i64 %tos').
	self assert: (jBackFlS1 includesSubstring: ', i64 poison, i64 %method)').

	litVarSplit := self extractStencilNamed: 'push_lit_var_0_s1' from: ir.
	self assert: (litVarSplit includesSubstring: '@__vm_hole_cold(ptr %vm, ptr poison, ptr %sp, ptr %fp, i64 %tos, i64 %method)').
	self deny: (litVarSplit includesSubstring: '@__vm_hole_thunk_generic_s1').

	"If split_cold_generic is false, vm_cold_generic routes to @__vm_hole_thunk_generic_s{0,1}."
	mod := LLVMCanonicalModule fromString: self miniCanonicalIr.
	self
		assert: ((LLVMPass2StencilCompiler
				  lowerStencilNamed: 'push_lit_var_nosplit_s1'
				  function: (mod functionNamed: 'bc_push_lit_var')
				  profMap: mod profMap
				  inTos: 1
				  callingConvention: 'ghccc '
				  target: 'x86_64'
				  fixedSlot: 0
				  fixedFpOff: nil
				  fixedNargs: nil
				  flushOnBranch: false
				  splitColdGeneric: false) includesSubstring: '@__vm_hole_thunk_generic_s1').

	"split_cold_generic must reject handlers that mutated TOS state before calling vm_cold_generic."
	badSplitFn := (LLVMCanonicalModule fromString: 'define dso_local i64 @bc_bad_split() {
  tail call void @vm_stack_push(i64 1)
  %1 = tail call i64 @vm_cold_generic()
  ret i64 %1
}') functionNamed: 'bc_bad_split'.
	self
		should: [
			LLVMPass2StencilCompiler
				lowerStencilNamed: 'bad_split_s0'
				function: badSplitFn
				profMap: Dictionary new
				inTos: 0
				callingConvention: 'ghccc '
				target: 'x86_64'
				fixedSlot: nil
				fixedFpOff: nil
				fixedNargs: nil
				flushOnBranch: false
				splitColdGeneric: true ]
		raise: Error
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testFullCanonicalLlCompilationWhenPharoVmRepoPresent [

	| canonRef mod specs x64Ir a64Ir x64Defs a64Defs |
	canonRef := LLVMVMBuildFiles canonicalLl ifNil: [ self skip: 'No canonical.ll of a VM build' ].

	mod := LLVMCanonicalModule fromFile: canonRef.
	specs := LLVMPass2StencilCompiler buildStencilSpecs.
	specs do: [ :sp |
		self
			assert: (mod functions includesKey: (sp at: #bcFn))
			description: 'Missing canonical function in canonical.ll: ' , (sp at: #bcFn) ].

	x64Ir := LLVMPass2StencilCompiler compileCanonicalModule: mod target: 'x86_64'.
	a64Ir := LLVMPass2StencilCompiler compileCanonicalModule: mod target: 'aarch64'.

	x64Defs := x64Ir lines count: [ :ln | ln beginsWith: 'define dso_local ghccc i64 @stencil_' ].
	a64Defs := a64Ir lines count: [ :ln |
		           ln beginsWith: 'define dso_local preserve_nonecc i64 @stencil_' ].
	self assert: x64Defs >= 403.
	self assert: a64Defs >= 403.
	self assert: x64Defs equals: a64Defs.

	self assertZeroRawHeapOopsAndZeroNonRsbCCallsIn: x64Ir target: 'x86_64'.
	self assertZeroRawHeapOopsAndZeroNonRsbCCallsIn: a64Ir target: 'aarch64'
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testGeneralFormsSplitTheirColdPartLikeTheSpecialForms [
	"A stencil for any slot or constant is used where the stencils for the first ones end. It must be as short as they are."

	| splitOf |
	splitOf := Dictionary new.
	LLVMPass2StencilCompiler buildStencilSpecs do: [ :each |
		splitOf at: (each at: #name) put: (each at: #splitColdGeneric) ].
	#( #( 'pop_store_ivar_u8' 'pop_store_ivar_0' ) #( 'push_lit_var_u8' 'push_lit_var_0' ) #( 'fused_add_imm' 'fused_add_one' ) )
		do: [ :pair |
			#( '_s0' '_s1' ) do: [ :state |
				self
					assert: pair first -> (splitOf at: pair first , state)
					equals: pair first -> (splitOf at: pair second , state) ] ]
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testInvalidTargetSignalsError [

	self
		should: [ LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'mips64' ]
		raise: Error
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testStencilNamesAreUnique [
	"The specs and the specialized stencils share one namespace: a name given twice does not compile."

	| names duplicates |
	names := Bag withAll: (LLVMPass2StencilCompiler buildStencilSpecs collect: [ :spec | spec at: #name ]).
	(LLVMPass2SpecializedStencils emitAllForTarget: 'x86_64') do: [ :chunk |
		chunk linesDo: [ :line |
			(line beginsWith: 'define ') ifTrue: [
				names add: ((line copyAfter: $@) copyUpTo: $() ] ] ].
	names := names collect: [ :each | each withoutPrefix: 'stencil_' ].
	self assert: names size > 500.
	duplicates := names asSet select: [ :each | (names occurrencesOf: each) > 1 ].
	self assertEmpty: duplicates
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testTosS0AndS1PhiMergingAndSubBlockExitLabelRemapping [

	| diamondIr mod fn loweredS0 loweredS1 badIr badFn |
	diamondIr := 'define dso_local i64 @bc_diamond_wb_alloc(i1 %c, i64 %rcvr, i32 %hdr, i64 %val) {
entry:
  br i1 %c, label %left, label %right

left:
  %wb = tail call i32 @vm_needs_write_barrier(i64 %rcvr, i32 %hdr, i64 %val)
  %wb64 = zext i32 %wb to i64
  tail call void @vm_stack_push(i64 %wb64)
  br label %merge

right:
  %p = tail call i64 @vm_alloc_eden_try(i64 32, i64 16)
  tail call void @vm_stack_push(i64 %p)
  br label %merge

merge:
  %tag = phi i64 [ 11, %left ], [ 22, %right ]
  %top = tail call i64 @vm_stack_pop()
  %sum = add i64 %top, %tag
  tail call void @vm_stack_push(i64 %sum)
  %r = tail call i64 @vm_dispatch_next()
  ret i64 %r
}
'.
	mod := LLVMCanonicalModule fromString: diamondIr.
	fn := mod functionNamed: 'bc_diamond_wb_alloc'.

	loweredS0 := LLVMPass2StencilCompiler
		             lowerStencilNamed: 'diamond_s0'
		             function: fn
		             profMap: mod profMap
		             inTos: 0
		             callingConvention: 'ghccc '
		             target: 'x86_64'
		             fixedSlot: nil
		             fixedFpOff: nil
		             fixedNargs: nil
		             flushOnBranch: false
		             splitColdGeneric: false.
	"Both left and right push 1 value onto s0 -> merge enters with has_tos=true, requiring both spphi and tosphi, and remapping %left -> %...wbdone... and %right -> %...allocdone..."
	self assert: (loweredS0 includesSubstring: 'spphi').
	self assert: (loweredS0 includesSubstring: ' = phi ptr ').
	self assert: (loweredS0 includesSubstring: 'tosphi').
	self assert: (loweredS0 includesSubstring: ' = phi i64 ').
	self assert: (loweredS0 includesSubstring: '[ 11, %st_diamond_s0_wbdone').
	self assert: (loweredS0 includesSubstring: '[ 22, %st_diamond_s0_allocdone').
	"Internal write-barrier phi must preserve its own entry predecessor (%st_diamond_s0_left), not remap to wbdone."
	self assert: (loweredS0 includesSubstring: '[ 0, %st_diamond_s0_left ]').

	loweredS1 := LLVMPass2StencilCompiler
		             lowerStencilNamed: 'diamond_s1'
		             function: fn
		             profMap: mod profMap
		             inTos: 1
		             callingConvention: 'preserve_nonecc '
		             target: 'aarch64'
		             fixedSlot: nil
		             fixedFpOff: nil
		             fixedNargs: nil
		             flushOnBranch: false
		             splitColdGeneric: false.
	self assert: (loweredS1 includesSubstring: 'store i64 %tos').
	self assert: (loweredS1 includesSubstring: 'spphi').
	self assert: (loweredS1 includesSubstring: 'tosphi').

	"Inconsistent TOS depth across CFG predecessors must signal an Error."
	badIr := 'define dso_local i64 @bc_bad_tos(i1 %c) {
entry:
  br i1 %c, label %a, label %b
a:
  tail call void @vm_stack_push(i64 1)
  br label %join
b:
  br label %join
join:
  %r = tail call i64 @vm_dispatch_next()
  ret i64 %r
}'.
	badFn := (LLVMCanonicalModule fromString: badIr) functionNamed: 'bc_bad_tos'.
	self
		should: [
			LLVMPass2StencilCompiler
				lowerStencilNamed: 'bad_tos_s0'
				function: badFn
				profMap: Dictionary new
				inTos: 0
				callingConvention: 'ghccc '
				target: 'x86_64'
				fixedSlot: nil
				fixedFpOff: nil
				fixedNargs: nil
				flushOnBranch: false
				splitColdGeneric: false ]
		raise: Error
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testX8664CallingConventionAndInlineImmHoles [

	| ir pushTempAny addTemps sendPic0 retTop |
	ir := LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'x86_64'.

	self assert: (ir includesSubstring: 'target triple = "x86_64-unknown-linux-gnu"').
	self assert: (ir includesSubstring: '@__vm_imm_imm0                       = external dso_local global i8, !absolute_symbol !4').
	self assert: (ir includesSubstring: '@__vm_imm_cur_ip_off                 = external dso_local global i8, !absolute_symbol !5').
	self assert: (ir includesSubstring: 'declare ghccc i64 @__vm_hole_fallthrough(').
	self assert: (ir includesSubstring: '!4 = !{i64 -2147483648, i64 2147483647}').
	self assert: (ir includesSubstring: '!5 = !{i64 0, i64 2147483647}').

	pushTempAny := self extractStencilNamed: 'push_temp_fp_any_s0' from: ir.
	self assert: (pushTempAny includesSubstring: 'define dso_local ghccc i64 @stencil_push_temp_fp_any_s0(').
	self assert: (pushTempAny includesSubstring: '= ptrtoint ptr @__vm_imm_imm0 to i64').

	addTemps := self extractStencilNamed: 'fused_add_temps_store_s0' from: ir.
	self assert: (addTemps includesSubstring: '= ptrtoint ptr @__vm_imm_imm1 to i64').

	sendPic0 := self extractStencilNamed: 'send_pic_0_s1' from: ir.
	self assert: (sendPic0 includesSubstring: '= ptrtoint ptr @__vm_imm_caller_ip_off to i64').
	self assert: (sendPic0 includesSubstring: 'asm sideeffect "callq *$5"').

	retTop := self extractStencilNamed: 'return_top_na0_s1' from: ir.
	self assert: (retTop includesSubstring: 'call i64 asm "movq %rsp, $0", "=r"()').
	self assert: (retTop includesSubstring: 'call void asm sideeffect "retq", "{r13},{r12},{rbx},{r14},{rsi},~{memory}"')
]

{ #category : 'tests' }
LLVMPass2StencilCompilerTest >> testZeroRawHeapOopsAndZeroNonRsbCCallsOnMiniModule [

	| x64 a64 |
	x64 := LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'x86_64'.
	a64 := LLVMPass2StencilCompiler compileCanonicalString: self miniCanonicalIr target: 'aarch64'.

	self assertZeroRawHeapOopsAndZeroNonRsbCCallsIn: x64 target: 'x86_64'.
	self assertZeroRawHeapOopsAndZeroNonRsbCCallsIn: a64 target: 'aarch64'
]

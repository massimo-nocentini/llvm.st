"
Built-in positive & negative invariant self-tests (`--self-test`, 92 cases
including all 86 from `verify_ir.py` plus `@orc_send_probe` epoch guard and
pure-Smalltalk ELF64 `.o` SIMD verification) and real-artifact in-memory
mutation testing (`--mutate-real` across all 5 verification modes) for
`LLVMIRVerifier`.
"
Class {
	#name : 'LLVMIRVerifierSelfTests',
	#superclass : 'Object',
	#instVars : [
		'passed',
		'failed',
		'errStream'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> buildMutationsForMode: mode options: opts irText: text [

	| mutations |
	mutations := OrderedCollection new.
	mode = 'pass1-native' ifTrue: [
		| cc |
		cc := (opts at: #arch) = 'x86_64'
			      ifTrue: [ 'ghccc' ]
			      ifFalse: [ 'preserve_nonecc' ].
		mutations
			add: {
					'drop_musttail'.
					'll'.
					(self
						 replaceFirst: 'musttail call ' , cc
						 with: 'tail call ' , cc
						 in: text).
					'must be `musttail`' };
			add: {
					'corrupt_handler_cc'.
					'll'.
					(self
						 replaceFirst: 'define internal ' , cc , ' i64 @vm_h_'
						 with: 'define internal ccc i64 @vm_h_'
						 in: text).
					('expected `' , cc , '`') };
			add: {
					'drop_indirect_cc'.
					'll'.
					(self
						 replaceFirst: 'musttail call ' , cc , ' i64 %'
						 with: 'call i64 %'
						 in: text).
					'not allowlisted' };
			add: {
					'corrupt_dispatch_null'.
					'll'.
					(self
						 replaceFirst: 'ptr @vm_h_0_'
						 with: 'ptr null ; @vm_h_0_'
						 in: text).
					'is null' };
			add: {
					'inject_alloca'.
					'll'.
					(self
						 injectAfterFirstVmHandlerLabel: '  %bad_alloca = alloca i64' , String lf
						 in: text).
					'forbidden `alloca`' };
			add: {
					'inject_hb_nsw'.
					'll'.
					(self
						 injectAfterFirstVmHandlerLabel:
							 '  %hb = load i32, ptr @ioHeartbeatPollCountdown, align 4' , String lf
							 , '  %hd = sub nsw i32 %hb, 1' , String lf
							 , '  store i32 %hd, ptr @ioHeartbeatPollCountdown, align 4' , String lf
						 in: text).
					'forbidden `nsw`' };
			add: {
					'inject_op224_handler'.
					'll'.
					(self injectOp224HandlerIn: text).
					'forbidden inline Pass 1 handler @vm_h_224_' }.
		"Each only where the module has something to change"
		{
			{ 'swap_hot_state_field'. '%p_sp = getelementptr inbounds i8, ptr %vm, i64 200'.
			'%p_sp = getelementptr inbounds i8, ptr %vm, i64 208'. 'which belongs to argument 4' }.
			{ 'nonvolatile_stack_limit'. 'load volatile ptr, ptr %limp'. 'load ptr, ptr %limp'.
			'load of stackLimit is not `volatile`' }.
			{ 'drop_x64_stack_reset'. 'module asm "  movq 344(%r13), %rsp"'. 'module asm "  nop"'.
			'does not reset the stack pointer' }.
			{ 'drop_a64_stack_reset'. 'module asm "  mov sp, x16"'. 'module asm "  nop"'.
			'does not reset the stack pointer' } } do: [ :each |
			(text includesSubstring: each second) ifTrue: [
				mutations add: {
						each first.
						'll'.
						(self replaceFirst: each second with: each third in: text).
						each fourth } ] ].
		(text includesSubstring: 'i64 @vm_h_200_bc_pop_store_ivar_s0(') ifTrue: [
			{
				{ 'drop_write_barrier'. 'ptr %vm, i64 120' , String lf. 'ptr %vm, i64 112' , String lf.
				'store without a write barrier' }.
				{ 'drop_immutability_test'. ', 8388608'. ', 0'.
				'store without a test for an immutable receiver' }.
				{ 'constant_branch'. 'br i1 %h_200_s0_6,'. 'br i1 true,'.
				'branch with a constant condition' } } do: [ :each |
				mutations add: {
						each first.
						'll'.
						(self
							 replaceFirst: each second
							 with: each third
							 in: text
							 after: 'i64 @vm_h_200_bc_pop_store_ivar_s0(').
						each fourth } ] ].
		(text includesSubstring: 'store ptr null, ptr %p_cje') ifTrue: [
			mutations add: {
					'drop_aot_e0_jit_out_clear'.
					'll'.
					(self
						 replaceFirst: 'store ptr null, ptr %p_cje'
						 with: 'store ptr %aot_fn, ptr %p_cje'
						 in: text).
					'entry block must clear st->jitOutEntry' } ].
		(text includesSubstring: 'store ptr null, ptr %p_je') ifTrue: [
			mutations add: {
					'drop_jit_thunk_out_clear'.
					'll'.
					(self
						 replaceFirst: 'store ptr null, ptr %p_je,'
						 with: '; dropped clear'
						 in: text).
					'without clearing `store ptr null`' } ].
		^ mutations ].

	mode = 'pass1-wasm' ifTrue: [
		| hasCanon |
		hasCanon := (opts at: #canonicalPath ifAbsent: [ nil ]) notNil and: [
			            (opts at: #canonicalPath) isNotEmpty ].
		mutations
			add: {
					'inject_nounwind_fn'.
					'll'.
					(self replaceFirst: ') {' with: ') nounwind {' in: text).
					'forbidden `nounwind`' };
			add: {
					'inject_nounwind_grp'.
					'll'.
					(text , String lf , 'attributes #99 = { nounwind }' , String lf).
					'attribute group #99' };
			add: {
					'inject_hb_sub_nsw'.
					'll'.
					(self replaceFirstHbSubWithNswIn: text).
					'forbidden `nsw`' };
			add: {
					'corrupt_switch_tos'.
					'll'.
					(self
						 replaceFirst: 'i32 256, label %h_op0_s1_0'
						 with: 'i32 256, label %h_op0_s0_0'
						 in: text).
					'without expected `_s1`' };
			add: {
					'drop_switch_case'.
					'll'.
					(self dropFirstWasmSwitchCaseIn: text).
					(hasCanon
						 ifTrue: [ 'must cover all 468' ]
						 ifFalse: [ 'opcode sets differ' ]) }.
		^ mutations ].

	mode = 'pass2-stencils' ifTrue: [
		| arch hdrPath jitPath |
		arch := opts at: #arch.
		arch = 'x86_64'
			ifTrue: [
				mutations add: {
						'drop_rbp_clobber'.
						'll'.
						(self replaceFirst: ',={rbp}' with: '' in: text).
						'={rbp}' } ]
			ifFalse: [
				mutations add: {
						'drop_x21_clobber'.
						'll'.
						(self replaceFirst: ',={x21}' with: '' in: text).
						'={x21}' } ].
		hdrPath := opts at: #headerPath ifAbsent: [ nil ].
		(hdrPath notNil and: [ hdrPath isNotEmpty ]) ifTrue: [
			| htxt |
			htxt := hdrPath asFileReference readStreamEncoded: 'utf8' do: [ :rs | rs contents ].
			mutations add: {
					'drop_cold_companion'.
					'hdr'.
					(self dropFirstColdCompanionInHeader: htxt).
					'cold_companion == 0xFFFFU' }.
			arch = 'aarch64' ifTrue: [
				mutations add: {
						'inject_tstbr14_cold'.
						'hdr'.
						(self
							 replaceFirst: 'RELOC_A64_CONDBR19, HOLE_COLD'
							 with: 'RELOC_A64_TSTBR14, HOLE_COLD'
							 in: htxt).
						'RELOC_A64_TSTBR14 targeting HOLE_COLD' } ].
			jitPath := opts at: #jitIncPath ifAbsent: [ nil ].
			(jitPath notNil and: [ jitPath isNotEmpty ]) ifTrue: [
				| jtxt |
				jtxt := jitPath asFileReference readStreamEncoded: 'utf8' do: [ :rs | rs contents ].
				mutations add: {
						'drop_pic_miss_out_entry_clear'.
						'jit'.
						(self dropPicMissOutEntryClearIn: jtxt).
						"(any complaint about this function: that the clear is missing or, where another one follows as in jit_pass2.inc, that something precedes it)"
						'jit_pass2.inc `llvmir_rt_jit_pic_miss`' } ] ].
		^ mutations ].

	mode = 'pass3-aot' ifTrue: [
		mutations
			add: {
					'trunc_ext_b'.
					'll'.
					(self
						 replaceFirst: '%ext_b = phi i64'
						 with: '%ext_b = phi i32'
						 in: text).
					'`%ext_b` must be `i64`' };
			add: {
					'drop_ret_top_guard'.
					'll'.
					(self
						 replaceFirst:
							 '%rt_empty = icmp eq i32 %d, 0' , String lf
							 , '  br i1 %rt_empty, label %bail_generic,'
						 with:
							 '%rt_empty = icmp eq i32 %d, 99' , String lf
							 , '  br i1 %rt_empty, label %bail_generic,'
						 in: text).
					'`op_ret_top:` missing' };
			add: {
					'allow_253_94'.
					'll'.
					(self
						 replaceFirst: '%st_ret = or i1 %st_r93, %st_252_94'
						 with: '%st_ret = or i1 %st_r93, %st_r94'
						 in: text).
					'reject (253, 94)' };
			add: {
					'drop_epoch_cmp'.
					'll'.
					(self
						 replaceFirst: '%same_ep = icmp eq i64 %ep0, %ep1'
						 with: '%same_ep = icmp eq i64 %ep0, %ep0'
						 in: text).
					'missing g_aot_epoch' }.
		(opts at: #target) = 'wasm64'
			ifTrue: [
				mutations
					add: {
							'inject_wasm_nounwind'.
							'll'.
							(text , String lf , 'attributes #99 = { nounwind }' , String lf).
							'attribute group #99' };
					add: {
							'inject_wasm_hb_nsw'.
							'll'.
							(self replaceFirstHbSubWithNswIn: text).
							'forbidden `nsw`' } ]
			ifFalse: [
				mutations add: {
						'drop_volatile_limp'.
						'll'.
						(self
							 replaceFirst: 'load volatile ptr, ptr %vm_limp'
							 with: 'load ptr, ptr %vm_limp'
							 in: text).
						'non-volatile load of %vm_limp' } ].
		^ mutations ].

	mode = 'simd-prims' ifTrue: [
		mutations
			add: {
					'drop_export'.
					'll'.
					(self
						 replaceFirst: '@llvmir_simd_f32_hash('
						 with: '@llvmir_simd_f32_hash_renamed('
						 in: text).
					'Missing required SIMD kernel export' };
			add: {
					'inject_vm_cb'.
					'll'.
					(text , String lf , 'declare void @llvmir_rt_generic(ptr)' , String lf).
					'forbidden VM callback' };
			add: {
					'inject_setjmp'.
					'll'.
					(text , String lf , 'declare i32 @setjmp(ptr)' , String lf).
					'forbidden `setjmp`' }.
		^ mutations ].

	^ mutations
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> dropFirstColdCompanionInHeader: htxt [
	"Replace first `(ST_[A-Z0-9_]+_COLD(?:_S[01])?)\s*\},` with `0xFFFFU },`."

	| pos n hit |
	n := htxt size.
	pos := 1.
	[
		hit := htxt findString: 'ST_' startingAt: pos.
		hit > 0 ] whileTrue: [
		| j sym afterSym |
		j := hit.
		[
			j <= n and: [
				| c |
				c := htxt at: j.
				c isUppercase or: [ c isDigit or: [ c == $_ ] ] ] ]
			whileTrue: [ j := j + 1 ].
		sym := htxt copyFrom: hit to: j - 1.
		(((sym endsWith: '_COLD') or: [
			  (sym endsWith: '_COLD_S0') or: [ sym endsWith: '_COLD_S1' ] ])
			 and: [
				 afterSym := LLVMIRVerifier skipSeparatorsIn: htxt startingAt: j.
				 afterSym + 1 <= n and: [
					 (htxt at: afterSym) == $} and: [
						 (htxt at: afterSym + 1) == $, ] ] ]) ifTrue: [
			^ (htxt copyFrom: 1 to: hit - 1) , '0xFFFFU },'
			  , (htxt copyFrom: afterSym + 2 to: n) ].
		pos := j ].
	^ htxt
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> dropFirstWasmSwitchCaseIn: text [
	"Remove first line matching `^\s*i32 \d+, label %[A-Za-z0-9_.$]+\r?\n`."

	| pos n |
	n := text size.
	pos := 1.
	[ pos <= n ] whileTrue: [
		| lfIdx nextPos lineEnd line s |
		lfIdx := text indexOf: Character lf startingAt: pos.
		nextPos := lfIdx = 0
			           ifTrue: [ n + 1 ]
			           ifFalse: [ lfIdx + 1 ].
		lineEnd := lfIdx = 0
			           ifTrue: [ n ]
			           ifFalse: [
				           (lfIdx > pos and: [
					            (text at: lfIdx - 1) == Character cr ])
					           ifTrue: [ lfIdx - 2 ]
					           ifFalse: [ lfIdx - 1 ] ].
		line := lineEnd >= pos
			        ifTrue: [ text copyFrom: pos to: lineEnd ]
			        ifFalse: [ '' ].
		s := line trimBoth.
		(LLVMIRVerifierPass1And2 matchSwitchCaseIn: s) ifNotNil: [
			^ (text copyFrom: 1 to: pos - 1)
			  , (text copyFrom: nextPos to: n) ].
		pos := nextPos ].
	^ text
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> dropPicMissOutEntryClearIn: jtxt [
	"Inside `llvmir_rt_jit_pic_miss\s*\([^)]*\)\s*\{ ... }`, replace first `st->jitOutEntry = NULL;` with `/* dropped */`."

	| pos n hit |
	n := jtxt size.
	pos := 1.
	[
		hit := jtxt findString: 'llvmir_rt_jit_pic_miss' startingAt: pos.
		hit > 0 ] whileTrue: [
		| p rparen bracePos |
		p := LLVMIRVerifier skipSeparatorsIn: jtxt startingAt: hit + 22.
		(p <= n and: [ (jtxt at: p) == $( ]) ifTrue: [
			rparen := jtxt indexOf: $) startingAt: p + 1.
			rparen > 0 ifTrue: [
				bracePos := LLVMIRVerifier
					            skipSeparatorsIn: jtxt
					            startingAt: rparen + 1.
				(bracePos <= n and: [ (jtxt at: bracePos) == ${ ]) ifTrue: [
					| clrHit endSemi |
					clrHit := jtxt
						          findString: 'st->jitOutEntry'
						          startingAt: bracePos + 1.
					clrHit > 0 ifTrue: [
						endSemi := jtxt indexOf: $; startingAt: clrHit + 15.
						endSemi > 0 ifTrue: [
							^ (jtxt copyFrom: 1 to: clrHit - 1) , '/* dropped */'
							  , (jtxt copyFrom: endSemi + 1 to: n) ] ] ] ] ].
		pos := hit + 22 ].
	^ jtxt
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> injectAfterFirstVmHandlerLabel: snippet in: text [
	"Insert `snippet` immediately after `define internal ... @vm_h_... {\n<label>:\n`."

	| pos n |
	n := text size.
	pos := 1.
	[ pos <= n ] whileTrue: [
		| lf1 line1 |
		lf1 := text indexOf: Character lf startingAt: pos.
		lf1 = 0 ifTrue: [ ^ text ].
		line1 := text copyFrom: pos to: lf1 - 1.
		((line1 beginsWith: 'define internal ') and: [
			 (line1 includesSubstring: '@vm_h_') and: [
				 line1 trimRight endsWith: '{' ] ]) ifTrue: [
			| lf2 |
			lf2 := text indexOf: Character lf startingAt: lf1 + 1.
			lf2 > 0 ifTrue: [
				^ (text copyFrom: 1 to: lf2) , snippet
				  , (text copyFrom: lf2 + 1 to: n) ] ].
		pos := lf1 + 1 ].
	^ text
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> injectOp224HandlerIn: text [
	"Replace every `@vm_h_0_<name_s0>` with `@vm_h_224_<name_s0>`."

	| pos n needle step |
	needle := '@vm_h_0_'.
	(text includesSubstring: needle) ifFalse: [ ^ text ].
	n := text size.
	pos := 1.
	step := needle size.
	^ String new: n + 32 streamContents: [ :out |
		  | hit |
		  [
			  hit := text findString: needle startingAt: pos.
			  hit > 0 ] whileTrue: [
			  | j suffix |
			  out nextPutAll: (text copyFrom: pos to: hit - 1).
			  j := hit + step.
			  [ j <= n and: [ LLVMIRVerifier isWordChar: (text at: j) ] ]
				  whileTrue: [ j := j + 1 ].
			  suffix := text copyFrom: hit + step to: j - 1.
			  (suffix endsWith: '_s0')
				  ifTrue: [
					  out
						  nextPutAll: '@vm_h_224_';
						  nextPutAll: suffix ]
				  ifFalse: [
					  out
						  nextPutAll: needle;
						  nextPutAll: suffix ].
			  pos := j ].
		  out nextPutAll: (text copyFrom: pos to: n) ]
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> joinLines: lineArray [

	^ String lf join: lineArray
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalJitInc [

	^ self joinLines: #(
		  '    switch (hole) { case HOLE_COLD: break; }'
		  '    int32_t llvmir_rt_jit_compile(LLVMIRHotState *st) {'
		  '        if (ok) { st->jitOutEntry = code; return 1; }'
		  '        st->jitOutEntry = NULL;'
		  '        return 0;'
		  '    }'
		  '    int32_t llvmir_rt_jit_compile_block(LLVMIRHotState *st) {'
		  '        if (ok) { st->jitOutEntry = code; return 1; }'
		  '        st->jitOutEntry = NULL;'
		  '        return 0;'
		  '    }'
		  '    static void llvmir_jit_try_osr(LLVMIRHotState *st, int allow) {'
		  '        st->jitOutEntry = NULL;'
		  '        if (!allow) return;'
		  '        st->jitOutEntry = code;'
		  '    }'
		  '    static void llvmir_jit_try_retmap_after_prim(LLVMIRHotState *st, char *cip) {'
		  '        st->jitOutEntry = NULL;'
		  '        if (!cip) return;'
		  '        st->jitOutEntry = rpc;'
		  '    }'
		  '    int32_t llvmir_rt_jit_prim_fallback(LLVMIRHotState *st) {'
		  '        st->jitOutEntry = NULL;'
		  '        pf();'
		  '        interpretGeneric(0, 0);'
		  '        return 0;'
		  '    }'
		  '    int32_t llvmir_rt_jit_pic_miss(LLVMIRHotState *st) {'
		  '        st->jitOutEntry = NULL;'
		  '        llvmir_rt_call_prim(st);'
		  '        interpretGeneric(0, 0);'
		  '        st->jitOutEntry = aot_e0;'
		  '        return 2;'
		  '    }' )
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalPass1HybridForArch: arch [

	| base cc asmClear |
	base := self makeMinimalPass1NativeForArch: arch.
	cc := arch = 'x86_64'
		      ifTrue: [ 'ghccc' ]
		      ifFalse: [ 'preserve_nonecc' ].
	asmClear := arch = 'x86_64'
		            ifTrue: [ 'module asm "  movq $0, 328(%r13)"' ]
		            ifFalse: [ 'module asm "  str xzr, [x20, #328]"' ].
	^ String streamContents: [ :out |
		  out
			  nextPutAll: base;
			  lf.
		  LLVMIRVerifierPass1And2 requiredJitOutEntryThunks do: [ :tname |
			  out
				  nextPutAll: 'define internal ' , cc , ' i64 @' , tname
					  , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {';
				  lf;
				  nextPutAll: 'entry:';
				  lf;
				  nextPutAll: '  %p_je = getelementptr inbounds i8, ptr %vm, i64 328';
				  lf;
				  nextPutAll: '  %je = load ptr, ptr %p_je, align 8';
				  lf;
				  nextPutAll: '  store ptr null, ptr %p_je, align 8';
				  lf;
				  nextPutAll: '  %r = musttail call ' , cc
					  , ' i64 %je(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)';
				  lf;
				  nextPutAll: '  ret i64 %r';
				  lf;
				  nextPutAll: '}';
				  lf ].
		  out
			  nextPutAll: asmClear;
			  lf;
			  nextPutAll: 'declare i64 @aot_dummy(ptr, ptr, ptr, i64, i32) nounwind';
			  lf;
			  nextPutAll: 'define dso_local ' , cc
				  , ' i64 @llvmir_aot_exec_e0_impl(ptr %vm, ptr %aot_fn, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {';
			  lf;
			  nextPutAll: 'entry:';
			  lf;
			  nextPutAll: '  %p_cje = getelementptr inbounds i8, ptr %vm, i64 328';
			  lf;
			  nextPutAll: '  store ptr null, ptr %p_cje, align 8';
			  lf;
			  nextPutAll: '  %ares = call i64 %aot_fn(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 0)';
			  lf;
			  nextPutAll: '  %r = musttail call ' , cc
				  , ' i64 @vm_h_0_nop_s0(ptr %vm, ptr null, ptr %sp, ptr %fp, i64 %ares, i64 %method)';
			  lf;
			  nextPutAll: '  ret i64 %r';
			  lf;
			  nextPutAll: '}';
			  lf ]
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalPass1NativeForArch: arch [

	| cc tr entriesS0 entriesS1 |
	cc := arch = 'x86_64'
		      ifTrue: [ 'ghccc' ]
		      ifFalse: [ 'preserve_nonecc' ].
	tr := arch = 'x86_64'
		      ifTrue: [ 'x86_64-pc-linux-gnu' ]
		      ifFalse: [ 'aarch64-unknown-linux-gnu' ].
	entriesS0 := ', ' join:
		             ({ 'ptr @vm_h_0_nop_s0' }
		              , ((1 to: 255) collect: [ :i | 'ptr @llvmir_thunk_generic_s0' ])).
	entriesS1 := ', ' join:
		             ({ 'ptr @vm_h_0_nop_s1' }
		              , ((1 to: 255) collect: [ :i | 'ptr @llvmir_thunk_generic_s1' ])).
	^ self joinLines: {
			  'target datalayout = "e-m:e-i64:64-n8:16:32:64-S128"'.
			  ('target triple = "' , tr , '"').
			  'declare void @llvmir_rt_generic(ptr, ptr, ptr, ptr, i64) cold noinline nounwind'.
			  ('@vm_dispatch_s0 = internal constant [256 x ptr] [ ' , entriesS0 , ' ]').
			  ('@vm_dispatch_s1 = internal constant [256 x ptr] [ ' , entriesS1 , ' ]').
			  ('define internal ' , cc , ' i64 @llvmir_thunk_generic_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {').
			  'entry:'.
			  '  call void @llvmir_rt_generic(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'.
			  ('  %r = musttail call ' , cc , ' i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)').
			  '  ret i64 %r'.
			  '}'.
			  ('define internal ' , cc , ' i64 @llvmir_thunk_generic_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) cold noinline nounwind {').
			  'entry:'.
			  ('  %r = musttail call ' , cc , ' i64 @llvmir_thunk_generic_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 0, i64 %method)').
			  '  ret i64 %r'.
			  '}'.
			  ('define internal ' , cc , ' i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {').
			  'entry:'.
			  ('  %r = musttail call ' , cc , ' i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)').
			  '  ret i64 %r'.
			  '}'.
			  ('define internal ' , cc , ' i64 @vm_h_0_nop_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {').
			  'entry:'.
			  ('  %r = musttail call ' , cc , ' i64 @vm_h_0_nop_s1(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)').
			  '  ret i64 %r'.
			  '}'.
			  ('define internal ' , cc , ' i64 @llvmir_enter_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) noinline nounwind {').
			  'entry:'.
			  ('  %r = musttail call ' , cc , ' i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)').
			  '  ret i64 %r'.
			  '}'.
			  'define dso_local i64 @llvmir_trampoline_run(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
			  'entry:'.
			  ('  %r = call ' , cc , ' i64 @llvmir_enter_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)').
			  '  ret i64 %r'.
			  '}' }
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalPass1Wasm [

	^ self joinLines: #(
		  '; Comment mentioning nounwind is ignored!'
		  'target datalayout = "e-m:e-p:64:64-i64:64-n32:64-S128"'
		  'target triple = "wasm64-unknown-emscripten"'
		  '@ioHeartbeatPollCountdown = external global i32, align 4'
		  'declare void @llvmir_rt_events(ptr, ptr, ptr, ptr, i64) cold noinline'
		  'define dso_local i64 @llvmir_trampoline_run(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) {'
		  'entry:'
		  '  %bc0_k = call i32 asm "", "=r,0"(i32 0)'
		  '  br label %dispatch'
		  'dispatch:'
		  '  %bc = phi i32 [ %bc0_k, %entry ]'
		  '  switch i32 %bc, label %dispatch_default ['
		  '    i32 0, label %h_op0_s0_0'
		  '    i32 256, label %h_op0_s1_0'
		  '  ]'
		  'h_op0_s0_0:'
		  '  br label %h_op225_s0_9'
		  'h_op225_s0_9:'
		  '  %hbc = load i32, ptr @ioHeartbeatPollCountdown, align 4'
		  '  %hbd = sub i32 %hbc, 1'
		  '  store i32 %hbd, ptr @ioHeartbeatPollCountdown, align 4'
		  '  %due = icmp slt i32 %hbd, 0'
		  '  br i1 %due, label %ev, label %dispatch'
		  'h_op0_s1_0:'
		  '  br label %h_op225_s1_9'
		  'h_op225_s1_9:'
		  '  %hbc2 = load i32, ptr @ioHeartbeatPollCountdown, align 4'
		  '  %hbd2 = sub i32 %hbc2, 1'
		  '  store i32 %hbd2, ptr @ioHeartbeatPollCountdown, align 4'
		  '  %due2 = icmp slt i32 %hbd2, 0'
		  '  br i1 %due2, label %ev, label %dispatch'
		  'ev:'
		  '  call void @llvmir_rt_events(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'
		  '  br label %dispatch'
		  'dispatch_default:'
		  '  ret i64 0'
		  '}' )
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalPass2HeaderForArch: arch [

	| aUpper rel |
	aUpper := arch asUppercase.
	rel := arch = 'x86_64'
		       ifTrue: [ '{ 4, RELOC_X64_REL32, HOLE_COLD, -4 }' ]
		       ifFalse: [ '{ 4, RELOC_A64_CONDBR19, HOLE_COLD, 0 }' ].
	^ self joinLines: {
			  ('static const uint8_t llvmir_' , arch , '_stencil_fast_s0_code[] = { 0, 0, 0, 0, 0, 0, 0, 0 };').
			  ('static const LLVMIRStencilReloc llvmir_' , arch , '_stencil_fast_s0_relocs[] = { ' , rel , ' };').
			  ('static const uint8_t llvmir_' , arch , '_stencil_fast_cold_s0_code[] = { 0, 0, 0, 0 };').
			  ('enum LLVMIRStencilId_' , arch , ' {').
			  ('    ST_' , aUpper , '_STENCIL_FAST_S0 = 0,').
			  ('    ST_' , aUpper , '_STENCIL_FAST_COLD_S0 = 1,').
			  ('    ST_' , aUpper , '_COUNT = 2').
			  '};'.
			  ('static const LLVMIRStencilDesc llvmir_' , arch , '_stencils[2] = {').
			  ('    { "stencil_fast_s0", llvmir_' , arch , '_stencil_fast_s0_code, 8, 1, llvmir_' , arch , '_stencil_fast_s0_relocs, 0x00000000U, ST_' , aUpper , '_STENCIL_FAST_COLD_S0 },').
			  ('    { "stencil_fast_cold_s0", llvmir_' , arch , '_stencil_fast_cold_s0_code, 4, 0, NULL, 0x00000000U, 0xFFFFU },').
			  '};' }
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalPass2LlForArch: arch [

	arch = 'x86_64' ifTrue: [
		^ self joinLines: #(
			  'target datalayout = "e-m:e-i64:64-n8:16:32:64-S128"'
			  'target triple = "x86_64-unknown-linux-gnu"'
			  'define ghccc i64 @stencil_send_pic_0_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %m) {'
			  'entry:'
			  '  %res = call { ptr, ptr, i64, i64, ptr } asm sideeffect "callq *$5", "={r12},={rbx},={r14},={rsi},={rbp},*m,{r13},{rbp},{r12},{rbx},{r14},{rsi},~{memory}"(ptr elementtype(ptr) null, ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %m)'
			  '  ret i64 0'
			  '}' ) ].
	^ self joinLines: #(
		  'target datalayout = "e-m:e-i8:8:32-i64:64-S128"'
		  'target triple = "aarch64-unknown-linux-gnu"'
		  'define preserve_nonecc i64 @stencil_send_pic_0_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %m) {'
		  'entry:'
		  '  %res = call { ptr, ptr, i64, i64, ptr, ptr } asm sideeffect "str x30, [sp, #-16]!\0A\09blr $6\0A\09ldr x30, [sp], #16", "={x22},={x23},={x24},={x25},={x16},={x21},{x16},{x20},{x21},{x22},{x23},{x24},{x25},~{memory}"(ptr null, ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %m)'
		  '  ret i64 0'
		  '}' )
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalPass3AotForTarget: target [

	| isWasm nw tr hbDecl hbCode |
	isWasm := target = 'wasm64'.
	nw := isWasm
		      ifTrue: [ '' ]
		      ifFalse: [ ' nounwind' ].
	tr := target = 'x86_64'
		      ifTrue: [ 'x86_64-unknown-linux-gnu' ]
		      ifFalse: [
			      target = 'aarch64'
				      ifTrue: [ 'aarch64-unknown-linux-gnu' ]
				      ifFalse: [ 'wasm64-unknown-emscripten' ] ].
	hbDecl := isWasm
		          ifTrue: [ '@ioHeartbeatPollCountdown = external global i32, align 4' , String lf ]
		          ifFalse: [ '' ].
	hbCode := isWasm
		          ifTrue: [
			          self joinLines: #(
				          '  %hbc = load i32, ptr @ioHeartbeatPollCountdown, align 4'
				          '  %hbd = sub i32 %hbc, 1'
				          '  store i32 %hbd, ptr @ioHeartbeatPollCountdown, align 4'
				          '  %hbdue = icmp slt i32 %hbd, 0'
				          '  %lim = load ptr, ptr %vm_limp, align 8'
				          '  %spdue = icmp ult ptr %sp_in, %lim'
				          '  %ev = or i1 %hbdue, %spdue' ) ]
		          ifFalse: [
			          self joinLines: #(
				          '  %lim = load volatile ptr, ptr %vm_limp, align 8'
				          '  %ev = icmp ult ptr %sp_in, %lim' ) ].
	^ self joinLines: {
			  'target datalayout = "e-m:e-i64:64-n32:64-S128"'.
			  ('target triple = "' , tr , '"').
			  '%struct.LLVMIRAotEntry = type { i64, i64, i32, i32, ptr, ptr, ptr }'.
			  (hbDecl , 'declare i32 @llvmir_rt_arith_mixed(ptr, ptr, ptr, ptr, i64) cold noinline' , nw).
			  ('declare void @llvmir_rt_float_box(ptr, ptr, ptr, ptr, i64, double) cold noinline' , nw).
			  ('declare i32 @llvmir_rt_aot_events(ptr, ptr, ptr, ptr, i64, i32) cold noinline' , nw).
			  ('define internal i64 @llvmir_aot_arith_mixed(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method) cold noinline' , nw , ' {').
			  'entry:'.
			  '  %p_ep = getelementptr inbounds i8, ptr %vm, i64 304'.
			  '  %ep = load ptr, ptr %p_ep, align 8'.
			  '  %ep0 = load i64, ptr %ep, align 8'.
			  '  %rc = call i32 @llvmir_rt_arith_mixed(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)'.
			  '  %ep1 = load i64, ptr %ep, align 8'.
			  '  %same_ep = icmp eq i64 %ep0, %ep1'.
			  '  ret i64 0'.
			  '}'.
			  ('define internal i64 @llvmir_aot_float_box(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, double %val) cold noinline' , nw , ' {').
			  'entry:'.
			  '  %p_ep = getelementptr inbounds i8, ptr %vm, i64 304'.
			  '  %ep = load ptr, ptr %p_ep, align 8'.
			  '  %ep0 = load i64, ptr %ep, align 8'.
			  '  call void @llvmir_rt_float_box(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method, double %val)'.
			  '  %ep1 = load i64, ptr %ep, align 8'.
			  '  %same_ep = icmp eq i64 %ep0, %ep1'.
			  '  ret i64 0'.
			  '}'.
			  ('define internal i64 @llvmir_aot_exec_closure(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %cl, i32 %na, i32 %depth) noinline' , nw , ' {').
			  'loop_init:'.
			  '  %estk = alloca [16 x i64], align 8'.
			  '  br label %loop'.
			  'loop:'.
			  '  %d = phi i32 [ 0, %loop_init ], [ %d, %next_op ]'.
			  '  %ext_b = phi i64 [ 0, %loop_init ], [ %ext_b_next, %next_op ]'.
			  '  br label %op_ret_top'.
			  'op_ret_top:'.
			  '  %rt_empty = icmp eq i32 %d, 0'.
			  '  br i1 %rt_empty, label %bail_generic, label %op_ret_top_ok'.
			  'op_ret_top_ok:'.
			  '  %p = getelementptr inbounds i64, ptr %estk, i32 0'.
			  '  %v = load i64, ptr %p, align 8'.
			  '  ret i64 %v'.
			  'next_op:'.
			  '  %ext_b_next = phi i64 [ %ext_b, %loop ]'.
			  '  br label %loop'.
			  'bail_generic:'.
			  '  ret i64 7'.
			  '}'.
			  ('define internal i32 @llvmir_aot_scan_leaf(i64 %closure, i32 %nargs, i32 %pure_only) noinline' , nw , ' {').
			  'entry:'.
			  '  %sop = add i32 %nargs, 0'.
			  '  br label %ok_3_st_chk'.
			  'ok_3_st_chk:'.
			  '  %st_nbz = add i32 %nargs, 0'.
			  '  %st_r93 = icmp eq i32 %st_nbz, 93'.
			  '  %st_r94 = icmp eq i32 %st_nbz, 94'.
			  '  %st_is252 = icmp eq i32 %sop, 252'.
			  '  %st_252_94 = and i1 %st_is252, %st_r94'.
			  '  %st_ret = or i1 %st_r93, %st_252_94'.
			  '  br i1 %st_ret, label %pass, label %fail'.
			  'pass:'.
			  '  ret i32 1'.
			  'fail:'.
			  '  ret i32 0'.
			  '}'.
			  ('define dso_local i64 @llvmir_aot_fn_m000_test(ptr %vm, ptr %sp_in, ptr %fp_in, i64 %m, i32 %d) noinline' , nw , ' {').
			  'entry:'.
			  '  %vm_limp = getelementptr inbounds i8, ptr %vm, i64 80'.
			  '  br label %pc_0_entry'.
			  'pc_0_entry:'.
			  hbCode.
			  '  br i1 %ev, label %ev_chk, label %pc_0_entry'.
			  'ev_chk:'.
			  '  %evr = call i32 @llvmir_rt_aot_events(ptr %vm, ptr null, ptr %sp_in, ptr %fp_in, i64 %m, i32 0)'.
			  '  %evok = icmp ne i32 %evr, 0'.
			  '  br i1 %evok, label %pc_0_entry, label %bail'.
			  'bail:'.
			  '  ret i64 7'.
			  '}'.
			  '@llvmir_aot_table = dso_local constant [1 x %struct.LLVMIRAotEntry] zeroinitializer'.
			  '@llvmir_aot_count = dso_local constant i32 1' }
]

{ #category : 'private - fixtures' }
LLVMIRVerifierSelfTests class >> makeMinimalSimdGoodLl [

	| vecStmt reqs |
	vecStmt := Dictionary new
		           at: 'i8' put: '  %v = load <16 x i8>, ptr %a, align 1' , String lf;
		           at: 'f32' put: '  %v = load <4 x float>, ptr %a, align 4' , String lf;
		           at: 'f64' put: '  %v = load <2 x double>, ptr %a, align 8' , String lf;
		           at: 'i32' put: '  %v = load <4 x i32>, ptr %a, align 4' , String lf;
		           yourself.
	reqs := LLVMIRVerifierPass3AndSimd simdPerFnVecReq.
	^ String streamContents: [ :out |
		  out
			  nextPutAll: 'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"';
			  lf;
			  nextPutAll: 'target triple = "x86_64-unknown-linux-gnu"';
			  lf.
		  LLVMIRVerifierPass3AndSimd simdExpectedExports do: [ :fn |
			  out
				  nextPutAll: 'define dso_local i64 @' , fn , '(ptr %a) {';
				  lf;
				  nextPutAll: 'entry:';
				  lf;
				  nextPutAll: (vecStmt at: (reqs at: fn ifAbsent: [ '' ]) ifAbsent: [ '' ]);
				  nextPutAll: '  ret i64 0';
				  lf;
				  nextPutAll: '}';
				  lf ] ]
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> replaceFirst: oldSub with: newSub in: text [

	| hit |
	hit := text findString: oldSub startingAt: 1.
	hit = 0 ifTrue: [ ^ text ].
	^ (text copyFrom: 1 to: hit - 1) , newSub
	  , (text copyFrom: hit + oldSub size to: text size)
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> replaceFirstHbSubWithNswIn: text [
	"Replace first `sub i32 %<var>, 1` with `sub nsw i32 %<var>, 1`."

	| pos n hit |
	n := text size.
	pos := 1.
	[
		hit := text findString: 'sub i32 %' startingAt: pos.
		hit > 0 ] whileTrue: [
		| varPair |
		varPair := LLVMIRVerifier extractIrVarFrom: text startingAt: hit + 8.
		(varPair notNil and: [
			 (text
				  copyFrom: varPair second
				  to: ((varPair second + 2) min: n)) = ', 1' ]) ifTrue: [
			^ (text copyFrom: 1 to: hit - 1) , 'sub nsw i32 '
			  , (text copyFrom: hit + 8 to: n) ].
		pos := hit + 8 ].
	^ text
]

{ #category : 'mutate-real' }
LLVMIRVerifierSelfTests class >> runMutateRealForMode: modeString options: optionsDict [

	^ self
		  runMutateRealForMode: modeString
		  options: optionsDict
		  stdout: Stdio stdout
		  stderr: Stdio stderr
]

{ #category : 'mutate-real' }
LLVMIRVerifierSelfTests class >> runMutateRealForMode: modeString options: optionsDict stdout: outStream stderr: errStream [

	| text hdrPath jitPath origHdr origJit mutations caught missed |
	text := optionsDict
		        at: #irText
		        ifAbsent: [
			        (optionsDict at: #inputPath) asFileReference
				        readStreamEncoded: 'utf8'
				        do: [ :rs | rs contents ] ].
	hdrPath := optionsDict at: #headerPath ifAbsent: [ nil ].
	origHdr := (hdrPath notNil and: [ hdrPath isNotEmpty ])
		           ifTrue: [
			           hdrPath asFileReference
				           readStreamEncoded: 'utf8'
				           do: [ :rs | rs contents ] ]
		           ifFalse: [ nil ].
	jitPath := optionsDict at: #jitIncPath ifAbsent: [ nil ].
	origJit := (jitPath notNil and: [ jitPath isNotEmpty ])
		           ifTrue: [
			           jitPath asFileReference
				           readStreamEncoded: 'utf8'
				           do: [ :rs | rs contents ] ]
		           ifFalse: [ nil ].

	mutations := self
		             buildMutationsForMode: modeString
		             options: optionsDict
		             irText: text.
	caught := 0.
	missed := 0.

	mutations do: [ :mut |
		| mname kind mtxt expectedSub orig errs |
		mname := mut first.
		kind := mut second.
		mtxt := mut third.
		expectedSub := mut fourth.
		orig := kind = 'hdr'
			        ifTrue: [ origHdr ]
			        ifFalse: [
				        kind = 'jit'
					        ifTrue: [ origJit ]
					        ifFalse: [ text ] ].
		mtxt = orig
			ifTrue: [
				missed := missed + 1.
				errStream
					nextPutAll: 'MUTATE-REAL FAIL (mutation ''' , mname
						, ''' did not modify file!)';
					lf ]
			ifFalse: [
				errs := self
					        verifyMutationKind: kind
					        text: mtxt
					        cleanHeader: origHdr
					        mode: modeString
					        options: optionsDict
					        stderr: errStream.
				(errs anySatisfy: [ :e | e includesSubstring: expectedSub ])
					ifTrue: [ caught := caught + 1 ]
					ifFalse: [
						missed := missed + 1.
						errStream
							nextPutAll: 'MUTATE-REAL FAIL (' , mname
								, '): expected ''' , expectedSub , ''', got '
								, errs printString;
							lf ] ] ].

	outStream
		nextPutAll: 'verify_ir --mutate-real [' , modeString , ']: '
			, caught printString , ' caught, ' , missed printString , ' missed';
		lf;
		flush.
	errStream flush.
	^ { caught. missed }
]

{ #category : 'self-test' }
LLVMIRVerifierSelfTests class >> runSelfTest [

	^ self runSelfTestOnStdout: Stdio stdout stderr: Stdio stderr
]

{ #category : 'self-test' }
LLVMIRVerifierSelfTests class >> runSelfTestOnStdout: outStream stderr: errStream [

	^ self new
		  errStream: errStream;
		  runAllOnStdout: outStream
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> verifyMutationKind: kind text: mtxt cleanHeader: origHdr mode: mode options: opts stderr: errStream [

	| mod arch target canon |
	arch := opts at: #arch ifAbsent: [ nil ].
	target := opts at: #target ifAbsent: [ nil ].
	canon := opts at: #canonicalPath ifAbsent: [ nil ].
	kind = 'hdr' ifTrue: [
		^ (LLVMIRVerifierPass1And2
			   verifyPass2StencilsHeader: mtxt
			   arch: arch
			   jitIncText: nil) first ].
	kind = 'jit' ifTrue: [
		^ (LLVMIRVerifierPass1And2
			   verifyPass2StencilsHeader: origHdr
			   arch: arch
			   jitIncText: mtxt) first ].
	mod := LLVMIRVerifier parseIrText: mtxt.
	mode = 'pass1-native' ifTrue: [
		^ (LLVMIRVerifierPass1And2
			   verifyPass1NativeOn: mod
			   arch: arch
			   canonicalPath: canon
			   repoRoot: (opts at: #repoRoot ifAbsent: [ nil ])
			   warningStream: errStream) first ].
	mode = 'pass1-wasm' ifTrue: [
		^ (LLVMIRVerifierPass1And2
			   verifyPass1WasmOn: mod
			   canonicalPath: canon
			   strictHeartbeatSites: true
			   repoRoot: (opts at: #repoRoot ifAbsent: [ nil ])
			   warningStream: errStream) first ].
	mode = 'pass2-stencils' ifTrue: [
		^ (LLVMIRVerifierPass1And2 verifyPass2StencilsLlOn: mod arch: arch) first ].
	mode = 'simd-prims' ifTrue: [
		^ (LLVMIRVerifierPass3AndSimd
			   verifySimdPrimsLlOn: mod
			   target: target
			   expectSimd: (opts at: #noSimd ifAbsent: [ false ]) not) first ].
	^ (LLVMIRVerifierPass3AndSimd
		   verifyPass3AotOn: mod
		   target: target
		   canonicalPath: canon) first
]

{ #category : 'accessing' }
LLVMIRVerifierSelfTests >> errStream: aStream [

	errStream := aStream
]

{ #category : 'assertions' }
LLVMIRVerifierSelfTests >> expectFail: testName errors: errs substring: substr [

	(errs isNotEmpty and: [
		 errs anySatisfy: [ :e | e includesSubstring: substr ] ])
		ifTrue: [ passed := passed + 1 ]
		ifFalse: [
			failed := failed + 1.
			errStream
				nextPutAll: 'SELF-TEST FAIL (expected FAIL containing ''' , substr
					, '''): ' , testName;
				lf;
				nextPutAll: '  got errors: ' , errs printString;
				lf ]
]

{ #category : 'assertions' }
LLVMIRVerifierSelfTests >> expectPass: testName errors: errs [

	errs isEmpty
		ifTrue: [ passed := passed + 1 ]
		ifFalse: [
			failed := failed + 1.
			errStream
				nextPutAll: 'SELF-TEST FAIL (expected PASS): ' , testName;
				lf;
				nextPutAll: '  errors: ' , errs printString;
				lf ]
]

{ #category : 'initialization' }
LLVMIRVerifierSelfTests >> initialize [

	super initialize.
	passed := 0.
	failed := 0.
	errStream := Stdio stderr
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runAllOnStdout: outStream [

	self
		runPass1NativeTests;
		runPass1PrepAndHybridTests;
		runPass1WasmTests;
		runPass2StencilsTests;
		runPass3AotTests;
		runPass3StripMinedAndProbeTests;
		runSimdPrimsTests.
	outStream
		nextPutAll: 'verify_ir --self-test: ' , passed printString
			, ' passed, ' , failed printString , ' failed';
		lf;
		flush.
	errStream flush.
	^ { passed. failed }
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runPass1NativeTests [

	| cls p1X64 p1A64 oldRow badRow p1Bad224 |
	cls := self class.
	p1X64 := cls makeMinimalPass1NativeForArch: 'x86_64'.
	p1A64 := cls makeMinimalPass1NativeForArch: 'aarch64'.

	self
		expectPass: 'p1_x64_clean'
		errors: (LLVMIRVerifier verifyPass1NativeIr: p1X64 arch: 'x86_64' canonicalPath: nil) first;
		expectPass: 'p1_a64_clean'
		errors: (LLVMIRVerifier verifyPass1NativeIr: p1A64 arch: 'aarch64' canonicalPath: nil) first;
		expectFail: 'p1_x64_wrong_cc'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: 'define internal ghccc i64 @vm_h_0_nop_s0'
						  with: 'define internal ccc i64 @vm_h_0_nop_s0'
						  in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'expected `ghccc`';
		expectFail: 'p1_a64_wrong_cc'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: 'define internal preserve_nonecc i64 @vm_h_0_nop_s0'
						  with: 'define internal ghccc i64 @vm_h_0_nop_s0'
						  in: p1A64)
				 arch: 'aarch64'
				 canonicalPath: nil) first
		substring: 'expected `preserve_nonecc`';
		expectFail: 'p1_non_musttail_tail_call'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: 'musttail call ghccc'
						  with: 'tail call ghccc'
						  in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'must be `musttail`';
		expectFail: 'p1_indirect_call_missing_cc'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: '%r = musttail call ghccc i64 @vm_h_0_nop_s0('
						  with: '%r = call i64 %fn('
						  in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'not allowlisted';
		expectFail: 'p1_direct_call_cc_mismatch'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: 'call void @llvmir_rt_generic('
						  with: 'call ghccc void @llvmir_rt_generic('
						  in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'mismatches callee';
		expectFail: 'p1_alloca_in_handler'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: 'entry:' , String lf , '  %r = musttail'
						  with: 'entry:' , String lf , '  %bad = alloca i64' , String lf , '  %r = musttail'
						  in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'forbidden `alloca`';
		expectFail: 'p1_noreturn_rt'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (p1X64
						  copyReplaceAll: 'cold noinline nounwind'
						  with: 'cold noinline noreturn nounwind')
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'forbidden `noreturn`';
		expectFail: 'p1_setjmp_in_ir'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: p1X64 , String lf , 'declare i32 @siglongjmp(ptr, i32)' , String lf
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'siglongjmp';
		expectFail: 'p1_dispatch_null_entry'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls replaceFirst: 'ptr @vm_h_0_nop_s0' with: 'ptr null' in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'is null';
		expectFail: 'p1_dispatch_wrong_tos_suffix'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls replaceFirst: 'ptr @vm_h_0_nop_s0' with: 'ptr @vm_h_0_nop_s1' in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'wrong TOS suffix';
		expectFail: 'p1_native_hb_sub_nsw'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: 'entry:' , String lf , '  %r = musttail'
						  with:
							  'entry:' , String lf
							  , '  %hb = load i32, ptr @ioHeartbeatPollCountdown, align 4' , String lf
							  , '  %hd = sub nsw i32 %hb, 1' , String lf
							  , '  store i32 %hd, ptr @ioHeartbeatPollCountdown, align 4' , String lf
							  , '  %r = musttail'
						  in: p1X64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'forbidden `nsw`'.

	"Small modules with the parts that these checks look at, good and bad"
	{
		{ 'hot_state_field'. '  %p_sp = getelementptr inbounds i8, ptr %vm, i64 200
  %nsp = load ptr, ptr %p_sp, align 8
  %r = musttail call ghccc i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %nsp, ptr %fp, i64 %tos, i64 %method)'.
		'i64 200'. 'i64 208'. 'which belongs to argument 4' }.
		{ 'stack_limit'. '  %p_limp = getelementptr inbounds i8, ptr %vm, i64 40
  %limp = load ptr, ptr %p_limp, align 8
  %lim = load volatile ptr, ptr %limp, align 8
  %r = musttail call ghccc i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'.
		'load volatile'. 'load'. 'not `volatile`' }.
		{ 'barrier'. '  %h = and i32 %i, 8388608
  %p = getelementptr inbounds i8, ptr %vm, i64 120
  %r = musttail call ghccc i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'.
		'i64 120'. 'i64 112'. 'without a write barrier' }.
		{ 'immutable'. '  %h = and i32 %i, 8388608
  %p = getelementptr inbounds i8, ptr %vm, i64 120
  %r = musttail call ghccc i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)'.
		', 8388608'. ', 0'. 'immutable receiver' } } do: [ :each |
		| good |
		good := p1X64 , String lf
		        , 'define internal ghccc i64 @vm_h_200_bc_pop_store_ivar_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'
		        , String lf , 'entry:' , String lf.
		good := good , ((each first = 'hot_state_field' or: [ each first = 'stack_limit' ])
			         ifTrue: [
				         '  %h = and i32 %i, 8388608' , String lf
				         , '  %p = getelementptr inbounds i8, ptr %vm, i64 120' , String lf ]
			         ifFalse: [ '' ]) , (each second withLineEndings: String lf) , String lf , '  ret i64 %r' , String lf , '}' , String lf.
		self
			expectPass: 'p1_' , each first , '_clean'
			errors: (LLVMIRVerifier verifyPass1NativeIr: good arch: 'x86_64' canonicalPath: nil) first;
			expectFail: 'p1_' , each first , '_bad'
			errors: (LLVMIRVerifier
					 verifyPass1NativeIr: (cls replaceFirst: each third with: each fourth in: good)
					 arch: 'x86_64'
					 canonicalPath: nil) first
			substring: each last ].
	{
		{ 'x86_64'. p1X64. #( '  movq 344(%r13), %rsp' '  jmp llvmir_x_impl' ) }.
		{ 'aarch64'. p1A64. #( '  ldp x16, x30, [x20, #344]' '  mov sp, x16' '  b llvmir_x_impl' ) } } do: [ :each |
		| good |
		good := each second , String lf , (String lf join:
			         (#( 'llvmir_x:' ) , each third collect: [ :line | 'module asm "' , line , '"' ])) , String lf.
		self
			expectPass: 'p1_stack_reset_' , each first
			errors: (LLVMIRVerifier verifyPass1NativeIr: good arch: each first canonicalPath: nil) first;
			expectFail: 'p1_no_stack_reset_' , each first
			errors: (LLVMIRVerifier
					 verifyPass1NativeIr: (cls replaceFirst: (each third at: each third size - 1) with: '  nop' in: good)
					 arch: each first
					 canonicalPath: nil) first
			substring: 'does not reset the stack pointer' ].

	oldRow := ', ' join:
		          ({ 'ptr @vm_h_0_nop_s0' }
		           , ((1 to: 255) collect: [ :i | 'ptr @llvmir_thunk_generic_s0' ])).
	badRow := ', ' join:
		          ({ 'ptr @vm_h_0_nop_s0' }
		           , ((1 to: 223) collect: [ :i | 'ptr @llvmir_thunk_generic_s0' ])
		           , { 'ptr @vm_h_224_exta_s0' }
		           , ((1 to: 31) collect: [ :i | 'ptr @llvmir_thunk_generic_s0' ])).
	p1Bad224 := (cls replaceFirst: oldRow with: badRow in: p1X64) , String lf
	            , 'define internal ghccc i64 @vm_h_224_exta_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {' , String lf
	            , 'entry:' , String lf
	            , '  %r = musttail call ghccc i64 @vm_h_0_nop_s0(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method)' , String lf
	            , '  ret i64 %r' , String lf , '}' , String lf.
	self
		expectFail: 'p1_c4_op224_inline_handler_rejected'
		errors: (LLVMIRVerifier verifyPass1NativeIr: p1Bad224 arch: 'x86_64' canonicalPath: nil) first
		substring: 'never enters op 249 (bc_push_full_closure) with extA != 0'
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runPass1PrepAndHybridTests [

	| cls prepGood prepErrs prepBadErrs prepGotoErrs td hybX64 hybA64 |
	cls := self class.
	prepGood := 'llvmirGenericExt:' , String lf
	            , 'for lab, nxt in (("extABytecode", "case 225:"), ("extBBytecode", "case 226:")):' , String lf
	            , '    goto llvmirGenericExt;' , String lf.
	prepErrs := OrderedCollection new.
	LLVMIRVerifierPass1And2 verifyPrepareInterpExta: prepGood errors: prepErrs.
	self expectPass: 'p1_c4_prepare_interp_exta_clean' errors: prepErrs.

	prepBadErrs := OrderedCollection new.
	LLVMIRVerifierPass1And2
		verifyPrepareInterpExta:
			'for lab, nxt in (("extBBytecode", "case 226:")):' , String lf
			, '    goto llvmirGenericExt;' , String lf
		errors: prepBadErrs.
	self
		expectFail: 'p1_c4_prepare_interp_missing_exta'
		errors: prepBadErrs
		substring: 'extABytecode'.

	prepGotoErrs := OrderedCollection new.
	LLVMIRVerifierPass1And2
		verifyPrepareInterpExta:
			'for lab, nxt in (("extABytecode", "case 225:")):' , String lf
			, '    break;' , String lf
		errors: prepGotoErrs.
	self
		expectFail: 'p1_c4_prepare_interp_missing_goto'
		errors: prepGotoErrs
		substring: 'llvmirGenericExt'.

	td := FileLocator temp / ('verify_ir_prep_' , UUID new asString36).
	td ensureCreateDirectory.
	[
		| fakeRepo fakeCanon oldEnv clearEnv warnBuf resErrs sibPrep sibErrs envSt envPrep envErrs |
		clearEnv := [ :key |
			| osEnv |
			osEnv := OSEnvironment current.
			(osEnv respondsTo: #removeKey:)
				ifTrue: [ [ osEnv removeKey: key ] on: Error do: [ ] ]
				ifFalse: [
					(osEnv respondsTo: #unsetEnv:)
						ifTrue: [ osEnv perform: #unsetEnv: with: key ]
						ifFalse: [ osEnv at: key put: '' ] ] ].
		fakeRepo := td / 'sub' / 'pharo-vm'.
		fakeRepo ensureCreateDirectory.
		fakeCanon := fakeRepo / 'canonical.ll'.
		fakeCanon binaryWriteStreamDo: [ :ws |
			ws nextPutAll: ('define dso_local i64 @bc_push_full_closure() {' , String lf
				 , '  ret i64 0' , String lf , '}' , String lf) utf8Encoded ].
		oldEnv := OSEnvironment current at: 'LLVMIR_LLVM_ST_DIR' ifAbsent: [ nil ].
		[
			clearEnv value: 'LLVMIR_LLVM_ST_DIR'.
			warnBuf := WriteStream on: String new.
			resErrs := OrderedCollection new.
			LLVMIRVerifierPass1And2
				checkPrepareInterpFileIfPresentForCanonical: fakeCanon pathString
				errors: resErrs
				repoRoot: fakeRepo pathString
				warningStream: warnBuf.
			(warnBuf contents includesSubstring:
				 'WARNING: LLVMInterpPreparer.class.st not found') ifFalse: [
				resErrs add: 'missing expected warning on stderr' ].
			self expectPass: 'p1_m2_prepare_interp_missing_warns_not_fails' errors: resErrs.

			sibPrep := td / 'sub' / 'llvm.st' / 'src' / 'LLVM-VMBackend'
			           / 'LLVMInterpPreparer.class.st'.
			sibPrep parent ensureCreateDirectory.
			sibPrep binaryWriteStreamDo: [ :ws |
				ws nextPutAll: ('broken preparer' , String lf) utf8Encoded ].
			sibErrs := OrderedCollection new.
			LLVMIRVerifierPass1And2
				checkPrepareInterpFileIfPresentForCanonical: fakeCanon pathString
				errors: sibErrs
				repoRoot: fakeRepo pathString
				warningStream: (WriteStream on: String new).
			self
				expectFail: 'p1_m2_prepare_interp_sibling_fallback'
				errors: sibErrs
				substring: 'extABytecode'.

			envSt := td / 'custom_llvm_st'.
			envPrep := envSt / 'src' / 'LLVM-VMBackend' / 'LLVMInterpPreparer.class.st'.
			envPrep parent ensureCreateDirectory.
			envPrep binaryWriteStreamDo: [ :ws | ws nextPutAll: prepGood utf8Encoded ].
			OSEnvironment current at: 'LLVMIR_LLVM_ST_DIR' put: envSt pathString.
			envErrs := OrderedCollection new.
			LLVMIRVerifierPass1And2
				checkPrepareInterpFileIfPresentForCanonical: fakeCanon pathString
				errors: envErrs
				repoRoot: fakeRepo pathString
				warningStream: (WriteStream on: String new).
			self expectPass: 'p1_m2_prepare_interp_env_override' errors: envErrs ]
			ensure: [
				oldEnv
					ifNil: [ clearEnv value: 'LLVMIR_LLVM_ST_DIR' ]
					ifNotNil: [ OSEnvironment current at: 'LLVMIR_LLVM_ST_DIR' put: oldEnv ] ] ]
		ensure: [ td ensureDeleteAll ].

	hybX64 := cls makeMinimalPass1HybridForArch: 'x86_64'.
	hybA64 := cls makeMinimalPass1HybridForArch: 'aarch64'.
	self
		expectPass: 'p1_c4_hybrid_x64_clean'
		errors: (LLVMIRVerifier verifyPass1NativeIr: hybX64 arch: 'x86_64' canonicalPath: nil) first;
		expectPass: 'p1_c4_hybrid_a64_clean'
		errors: (LLVMIRVerifier verifyPass1NativeIr: hybA64 arch: 'aarch64' canonicalPath: nil) first;
		expectFail: 'p1_c4_hybrid_aot_e0_missing_entry_clear'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: '  store ptr null, ptr %p_cje, align 8' , String lf
						  with: ''
						  in: hybX64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'entry block must clear st->jitOutEntry';
		expectFail: 'p1_c4_hybrid_thunk_missing_clear'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (cls
						  replaceFirst: '  store ptr null, ptr %p_je, align 8' , String lf
						  with: ''
						  in: hybX64)
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'without clearing `store ptr null`';
		expectFail: 'p1_c4_hybrid_x64_missing_asm_clear'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (hybX64 copyReplaceAll: 'movq $0, 328(%r13)' with: 'nop')
				 arch: 'x86_64'
				 canonicalPath: nil) first
		substring: 'missing mode-5 st->jitOutEntry clear';
		expectFail: 'p1_c4_hybrid_a64_missing_asm_clear'
		errors: (LLVMIRVerifier
				 verifyPass1NativeIr: (hybA64 copyReplaceAll: 'str xzr, [x20, #328]' with: 'nop')
				 arch: 'aarch64'
				 canonicalPath: nil) first
		substring: 'missing mode-5 st->jitOutEntry clear'
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runPass1WasmTests [

	| cls p1W swStart swEnd p1NoSw wtd |
	cls := self class.
	p1W := cls makeMinimalPass1Wasm.
	swStart := p1W findString: 'switch i32' startingAt: 1.
	swEnd := p1W indexOf: $] startingAt: swStart.
	p1NoSw := (p1W copyFrom: 1 to: swStart - 1) , 'br label %dispatch_default'
	          , (p1W copyFrom: swEnd + 1 to: p1W size).

	self
		expectPass: 'p1_wasm_clean'
		errors: (LLVMIRVerifier verifyPass1WasmIr: p1W canonicalPath: nil) first;
		expectFail: 'p1_wasm_nounwind_fn'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: (p1W copyReplaceAll: 'i64 %method) {' with: 'i64 %method) nounwind {')
				 canonicalPath: nil) first
		substring: 'forbidden `nounwind`';
		expectFail: 'p1_wasm_nounwind_attr_group'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: p1W , String lf , 'attributes #0 = { noinline nounwind }' , String lf
				 canonicalPath: nil) first
		substring: 'attribute group #0';
		expectFail: 'p1_wasm_hb_sub_nsw'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: (p1W copyReplaceAll: 'sub i32 %hbc, 1' with: 'sub nsw i32 %hbc, 1')
				 canonicalPath: nil) first
		substring: 'forbidden `nsw`';
		expectFail: 'p1_wasm_hb_add_neg1'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: (p1W copyReplaceAll: 'sub i32 %hbc, 1' with: 'add nsw i32 %hbc, -1')
				 canonicalPath: nil) first
		substring: 'add ... -1';
		expectFail: 'p1_wasm_hb_stray_store'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: (p1W
						  copyReplaceAll: 'br label %h_op225_s0_9'
						  with: 'store i32 0, ptr @ioHeartbeatPollCountdown, align 4' , String lf , '  br label %h_op225_s0_9')
				 canonicalPath: nil) first
		substring: 'unclassified @ioHeartbeatPollCountdown';
		expectFail: 'p1_wasm_missing_switch'
		errors: (LLVMIRVerifier verifyPass1WasmIr: p1NoSw canonicalPath: nil) first
		substring: 'Missing `switch`';
		expectFail: 'p1_wasm_switch_wrong_tos_label'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: (p1W copyReplaceAll: 'i32 256, label %h_op0_s1_0' with: 'i32 256, label %h_op0_s0_0')
				 canonicalPath: nil) first
		substring: 'without expected `_s1`';
		expectFail: 'p1_wasm_missing_keep_barrier'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: (p1W copyReplaceAll: 'call i32 asm "", "=r,0"(i32 0)' with: 'add i32 0, 0')
				 canonicalPath: nil) first
		substring: 'KEEP(bc)';
		expectFail: 'p1_wasm_c4_op224_mapped_rejected'
		errors: (LLVMIRVerifier
				 verifyPass1WasmIr: (p1W
						  copyReplaceAll: '    i32 256, label %h_op0_s1_0'
						  with: '    i32 224, label %h_op0_s0_0' , String lf
							  , '    i32 256, label %h_op0_s1_0' , String lf
							  , '    i32 480, label %h_op0_s1_0')
				 canonicalPath: nil) first
		substring: 'must not map opcode 224 (extA)'.

	wtd := FileLocator temp / ('verify_ir_wasm_' , UUID new asString36).
	wtd ensureCreateDirectory.
	[
		| wCanon ops234 cases468 p1W468 p1W466 silent |
		wCanon := wtd / 'canonical_wasm.ll'.
		wCanon binaryWriteStreamDo: [ :ws |
			ws nextPutAll: ('target datalayout = "e-m:e-p:64:64-i64:64-n32:64-S128"' , String lf
				 , 'target triple = "wasm64-unknown-emscripten"' , String lf
				 , 'define dso_local i64 @bc_push_full_closure() {' , String lf
				 , '  ret i64 0' , String lf , '}' , String lf) utf8Encoded ].
		ops234 := (0 to: 234) reject: [ :op | op = 224 ].
		cases468 := String lf join:
			            ((ops234 collect: [ :op |
				              '    i32 ' , op printString , ', label %h_op0_s0_0' ])
			             , (ops234 collect: [ :op |
					              '    i32 ' , (op + 256) printString , ', label %h_op0_s1_0' ])).
		p1W468 := p1W
			          copyReplaceAll: '    i32 0, label %h_op0_s0_0' , String lf , '    i32 256, label %h_op0_s1_0'
			          with: cases468.
		p1W466 := (p1W468 copyReplaceAll: '    i32 76, label %h_op0_s0_0' , String lf with: '')
			          copyReplaceAll: '    i32 332, label %h_op0_s1_0' , String lf
			          with: ''.
		silent := WriteStream on: String new.
		self
			expectPass: 'p1_wasm_full_468_switch_with_canonical_clean'
			errors: (LLVMIRVerifierPass1And2
					 verifyPass1WasmOn: (LLVMIRVerifier parseIrText: p1W468)
					 canonicalPath: wCanon pathString
					 strictHeartbeatSites: true
					 repoRoot: wtd pathString
					 warningStream: silent) first;
			expectFail: 'p1_wasm_partial_466_switch_rejected_with_canonical'
			errors: (LLVMIRVerifierPass1And2
					 verifyPass1WasmOn: (LLVMIRVerifier parseIrText: p1W466)
					 canonicalPath: wCanon pathString
					 strictHeartbeatSites: true
					 repoRoot: wtd pathString
					 warningStream: silent) first
			substring: 'must cover all 468';
			expectFail: 'p1_wasm_minimal_2_switch_rejected_with_canonical'
			errors: (LLVMIRVerifierPass1And2
					 verifyPass1WasmOn: (LLVMIRVerifier parseIrText: p1W)
					 canonicalPath: wCanon pathString
					 strictHeartbeatSites: true
					 repoRoot: wtd pathString
					 warningStream: silent) first
			substring: 'must cover all 468' ]
		ensure: [ wtd ensureDeleteAll ]
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runPass2StencilsTests [

	| cls p2X64 p2A64 h2X64 h2A64 jitGood |
	cls := self class.
	p2X64 := cls makeMinimalPass2LlForArch: 'x86_64'.
	p2A64 := cls makeMinimalPass2LlForArch: 'aarch64'.
	h2X64 := cls makeMinimalPass2HeaderForArch: 'x86_64'.
	h2A64 := cls makeMinimalPass2HeaderForArch: 'aarch64'.
	jitGood := cls makeMinimalJitInc.

	self
		expectPass: 'p2_x64_ll_clean'
		errors: (LLVMIRVerifier verifyPass2StencilsIr: p2X64 arch: 'x86_64') first;
		expectPass: 'p2_a64_ll_clean'
		errors: (LLVMIRVerifier verifyPass2StencilsIr: p2A64 arch: 'aarch64') first;
		expectPass: 'p2_x64_hdr_clean'
		errors: (LLVMIRVerifier verifyPass2StencilsHeader: h2X64 arch: 'x86_64') first;
		expectPass: 'p2_a64_hdr_clean'
		errors: (LLVMIRVerifier verifyPass2StencilsHeader: h2A64 arch: 'aarch64') first;
		expectFail: 'p2_x64_missing_rbp'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsIr: (p2X64 copyReplaceAll: ',={rbp}' with: '')
				 arch: 'x86_64') first
		substring: '={rbp}';
		expectFail: 'p2_a64_missing_x16_x21'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsIr: (p2A64 copyReplaceAll: ',={x21}' with: '')
				 arch: 'aarch64') first
		substring: '={x21}';
		expectFail: 'p2_a64_tstbr14_cold'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: (h2A64 copyReplaceAll: 'RELOC_A64_CONDBR19' with: 'RELOC_A64_TSTBR14')
				 arch: 'aarch64') first
		substring: 'RELOC_A64_TSTBR14 targeting HOLE_COLD';
		expectFail: 'p2_missing_cold_companion'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: (h2X64 copyReplaceAll: 'ST_X86_64_STENCIL_FAST_COLD_S0' with: '0xFFFFU')
				 arch: 'x86_64') first
		substring: 'cold_companion == 0xFFFFU';
		expectFail: 'p2_got_reloc'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: (h2X64 copyReplaceAll: 'RELOC_X64_REL32' with: 'RELOC_X64_GOT_PC32')
				 arch: 'x86_64') first
		substring: 'GOT relocation';
		expectFail: 'p2_reloc_oob'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: (h2X64 copyReplaceAll: '{ 4, RELOC_X64_REL32' with: '{ 6, RELOC_X64_REL32')
				 arch: 'x86_64') first
		substring: 'exceeds stencil size';
		expectFail: 'p2_x64_bad_addend'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: (h2X64 copyReplaceAll: 'HOLE_COLD, -4' with: 'HOLE_COLD, 0')
				 arch: 'x86_64') first
		substring: 'addend=0 (expected -4)';
		expectFail: 'p2_hole_only_in_comment'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: h2X64
				 arch: 'x86_64'
				 jitIncText: '/* HOLE_COLD mentioned only in comment */' , String lf) first
		substring: 'no `case HOLE_COLD:`';
		expectPass: 'p2_c4_jit_inc_out_entry_clean'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: h2X64
				 arch: 'x86_64'
				 jitIncText: jitGood) first;
		expectFail: 'p2_c4_jit_inc_pic_miss_missing_clear'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: h2X64
				 arch: 'x86_64'
				 jitIncText: (jitGood
						  copyReplaceAll: 'int32_t llvmir_rt_jit_pic_miss(LLVMIRHotState *st) {' , String lf , '        st->jitOutEntry = NULL;'
						  with: 'int32_t llvmir_rt_jit_pic_miss(LLVMIRHotState *st) {')) first
		substring: 'llvmir_rt_jit_pic_miss` missing `st->jitOutEntry = NULL;`';
		expectFail: 'p2_c4_jit_inc_prim_fallback_clear_after_call'
		errors: (LLVMIRVerifier
				 verifyPass2StencilsHeader: h2X64
				 arch: 'x86_64'
				 jitIncText: (jitGood
						  copyReplaceAll: 'st->jitOutEntry = NULL;' , String lf , '        pf();'
						  with: 'pf();' , String lf , '        st->jitOutEntry = NULL;')) first
		substring: 'llvmir_rt_jit_prim_fallback` executes `pf(` before clearing'
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runPass3AotTests [

	| cls p3X64 p3A64 p3W p3Dbg dbgFn dbgBlocks dbgSuccs |
	cls := self class.
	p3X64 := cls makeMinimalPass3AotForTarget: 'x86_64'.
	p3A64 := cls makeMinimalPass3AotForTarget: 'aarch64'.
	p3W := cls makeMinimalPass3AotForTarget: 'wasm64'.
	p3Dbg := (cls
		          replaceFirst: 'noinline nounwind {'
		          with: 'noinline nounwind !dbg !7 {'
		          in: p3X64)
		         copyReplaceAll: '%lim = load volatile ptr, ptr %vm_limp, align 8'
		         with: '%lim = load volatile ptr, ptr %vm_limp, align 8, !dbg !8'.

	self
		expectPass: 'p3_x64_clean'
		errors: (LLVMIRVerifier verifyPass3AotIr: p3X64 target: 'x86_64' canonicalPath: nil) first;
		expectPass: 'p3_a64_clean'
		errors: (LLVMIRVerifier verifyPass3AotIr: p3A64 target: 'aarch64' canonicalPath: nil) first;
		expectPass: 'p3_wasm_clean'
		errors: (LLVMIRVerifier verifyPass3AotIr: p3W target: 'wasm64' canonicalPath: nil) first;
		expectPass: 'p3_x64_debug_info_clean'
		errors: (LLVMIRVerifier verifyPass3AotIr: p3Dbg target: 'x86_64' canonicalPath: nil) first;
		expectFail: 'p3_x64_debug_info_non_volatile_limp'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Dbg
						  copyReplaceAll: 'load volatile ptr, ptr %vm_limp, align 8, !dbg !8'
						  with: 'load ptr, ptr %vm_limp, align 8, !dbg !8')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'non-volatile load of %vm_limp'.

	dbgBlocks := Dictionary new
		             at: 'b255' put: { { 1. '%m = and i64 %i, 255, !dbg !42' } };
		             at: 'b2040' put: { { 2. '%m = and i64 %i, 2040, !dbg !99' } };
		             at: 'b511' put: { { 3. '%m = and i64 %i, 511, !dbg !42' } };
		             yourself.
	dbgFn := IdentityDictionary new
		         at: #name put: 't';
		         at: #blocks put: dbgBlocks;
		         at: #blockOrder put: #( 'b255' 'b2040' 'b511' );
		         yourself.
	dbgSuccs := Dictionary new
		            at: 'b255' put: #( 'sp' );
		            at: 'b2040' put: #( 'sp' );
		            at: 'b511' put: #( 'sp' );
		            yourself.
	((LLVMIRVerifierPass3AndSimd
		  isPeriodicSafepointGate: 'b255'
		  in: dbgFn
		  succs: dbgSuccs
		  directSafepoints: (Set with: 'sp')) and: [
		 (LLVMIRVerifierPass3AndSimd
			  isPeriodicSafepointGate: 'b2040'
			  in: dbgFn
			  succs: dbgSuccs
			  directSafepoints: (Set with: 'sp')) and: [
			 (LLVMIRVerifierPass3AndSimd
				  isPeriodicSafepointGate: 'b511'
				  in: dbgFn
				  succs: dbgSuccs
				  directSafepoints: (Set with: 'sp')) not ] ]) ifFalse: [
		self expectPass: 'p3_periodic_safepoint_gate_dbg' errors: #( 'periodic safepoint gate check failed' ) ].

	self
		expectFail: 'p3_wasm_nounwind'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (cls replaceFirst: 'noinline {' with: 'noinline nounwind {' in: p3W)
				 target: 'wasm64'
				 canonicalPath: nil) first
		substring: 'forbidden `nounwind`';
		expectFail: 'p3_wasm_hb_sub_nsw'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3W copyReplaceAll: 'sub i32 %hbc, 1' with: 'sub nsw i32 %hbc, 1')
				 target: 'wasm64'
				 canonicalPath: nil) first
		substring: 'forbidden `nsw`';
		expectFail: 'p3_ext_b_i32'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3X64 copyReplaceAll: '%ext_b = phi i64' with: '%ext_b = phi i32')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: '`%ext_b` must be `i64`';
		expectFail: 'p3_op_ret_top_unguarded'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3X64
						  copyReplaceAll: '  %rt_empty = icmp eq i32 %d, 0' , String lf , '  br i1 %rt_empty, label %bail_generic, label %op_ret_top_ok' , String lf
						  with: '  br label %op_ret_top_ok' , String lf)
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: '`op_ret_top:` missing';
		expectFail: 'p3_scan_leaf_allows_253_94'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3X64 copyReplaceAll: '%st_ret = or i1 %st_r93, %st_252_94' with: '%st_ret = or i1 %st_r93, %st_r94')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'reject (253, 94)';
		expectFail: 'p3_missing_epoch_check'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (cls replaceFirst: '  %same_ep = icmp eq i64 %ep0, %ep1' , String lf with: '' in: p3X64)
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'missing g_aot_epoch';
		expectFail: 'p3_non_volatile_limp_native'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3X64 copyReplaceAll: 'load volatile ptr, ptr %vm_limp' with: 'load ptr, ptr %vm_limp')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'non-volatile load of %vm_limp';
		expectFail: 'p3_loop_missing_safepoint_scc'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3X64
						  copyReplaceAll:
							  '%lim = load volatile ptr, ptr %vm_limp, align 8' , String lf
							  , '  %ev = icmp ult ptr %sp_in, %lim' , String lf
							  , '  br i1 %ev, label %ev_chk, label %pc_0_entry'
						  with: 'br label %pc_0_entry')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_cross_pc_b_cycle_not_exempt'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3X64
						  copyReplaceAll: 'bail:' , String lf , '  ret i64 7'
						  with:
							  'pc_1_b_0:' , String lf , '  br label %pc_2_b_0' , String lf
							  , 'pc_2_b_0:' , String lf , '  br label %pc_1_b_0' , String lf
							  , 'bail:' , String lf , '  ret i64 7')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_table_over_512'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: ((p3X64
						   copyReplaceAll: '[1 x %struct.LLVMIRAotEntry]'
						   with: '[513 x %struct.LLVMIRAotEntry]')
						  copyReplaceAll: 'constant i32 1'
						  with: 'constant i32 513')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'out of allowed range [1, 512]'
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runPass3StripMinedAndProbeTests [

	| cls p3X64 smLoop p3Sm p3Probe |
	cls := self class.
	p3X64 := cls makeMinimalPass3AotForTarget: 'x86_64'.
	smLoop := cls joinLines: #(
		          'v1_pc_0_vec_outer:'
		          '  %vgt = icmp ugt i64 %m, 256'
		          '  %vchk = select i1 %vgt, i64 256, i64 %m'
		          '  br label %v1_pc_0_vec_inner'
		          'v1_pc_0_vec_inner:'
		          '  %vk = phi i64 [ 0, %v1_pc_0_vec_outer ], [ %vkn, %v1_pc_0_vec_inner ]'
		          '  %vf = fadd double 1.0, 2.0'
		          '  %vkn = add nuw nsw i64 %vk, 1'
		          '  %vkm = icmp ult i64 %vkn, %vchk'
		          '  br i1 %vkm, label %v1_pc_0_vec_inner, label %v1_pc_0_vec_olatch'
		          'v1_pc_0_vec_olatch:'
		          '  br label %pc_0_entry'
		          'bail:'
		          '  ret i64 7' ).
	p3Sm := p3X64 copyReplaceAll: 'bail:' , String lf , '  ret i64 7' with: smLoop.

	self
		expectPass: 'p3_strip_mined_inner_ok'
		errors: (LLVMIRVerifier verifyPass3AotIr: p3Sm target: 'x86_64' canonicalPath: nil) first;
		expectFail: 'p3_strip_mined_inner_fast_math_reject'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Sm copyReplaceAll: 'fadd double' with: 'fadd fast double')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_strip_mined_inner_select_fast_reject'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Sm copyReplaceAll: '%vf = fadd double 1.0, 2.0' with: '%vf = select fast i1 true, double 1.0, double 2.0')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_strip_mined_inner_fneg_contract_reject'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Sm copyReplaceAll: '%vf = fadd double 1.0, 2.0' with: '%vf = fneg contract double 1.0')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_strip_mined_inner_phi_nsz_reject'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Sm
						  copyReplaceAll: '%vf = fadd double 1.0, 2.0'
						  with: '%vf = phi nsz double [ 0.0, %v1_pc_0_vec_outer ], [ 1.0, %v1_pc_0_vec_inner ]')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_strip_mined_inner_fpext_nnan_reject'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Sm copyReplaceAll: '%vf = fadd double 1.0, 2.0' with: '%vf = fpext nnan float 1.0 to double')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_strip_mined_inner_fptrunc_arcp_reject'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Sm copyReplaceAll: '%vf = fadd double 1.0, 2.0' with: '%vf = fptrunc arcp double 1.0 to float')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle';
		expectFail: 'p3_strip_mined_inner_volatile_reject'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Sm copyReplaceAll: '%vf = fadd double 1.0, 2.0' with: '%vf = load volatile double, ptr %vm, align 8')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: 'unguarded cycle'.

	"@orc_send_probe %ep0/%ep1 epoch guard positive and negative checks"
	p3Probe := p3X64 , String lf , (cls joinLines: #(
		           'define internal i64 @orc_send_probe(ptr %vm, ptr %aot_fn) noinline nounwind {'
		           'entry:'
		           '  %p_ep = getelementptr inbounds i8, ptr %vm, i64 424'
		           '  %ep = load ptr, ptr %p_ep, align 8'
		           '  %ep0 = load i64, ptr %ep, align 8'
		           '  %ares = call i64 %aot_fn(ptr %vm)'
		           '  %ep1 = load i64, ptr %ep, align 8'
		           '  %probe_same_ep = icmp eq i64 %ep0, %ep1'
		           '  ret i64 %ares'
		           '}' )).
	self
		expectPass: 'p3_orc_send_probe_epoch_clean'
		errors: (LLVMIRVerifier verifyPass3AotIr: p3Probe target: 'x86_64' canonicalPath: nil) first;
		expectFail: 'p3_orc_send_probe_missing_epoch_cmp'
		errors: (LLVMIRVerifier
				 verifyPass3AotIr: (p3Probe copyReplaceAll: '%probe_same_ep = icmp eq i64 %ep0, %ep1' with: '%probe_same_ep = icmp eq i64 %ep0, %ep0')
				 target: 'x86_64'
				 canonicalPath: nil) first
		substring: '@orc_send_probe missing g_aot_epoch'
]

{ #category : 'running' }
LLVMIRVerifierSelfTests >> runSimdPrimsTests [

	| cls simdGood a64ElfDis a64MachoDis |
	cls := self class.
	simdGood := cls makeMinimalSimdGoodLl.
	a64ElfDis := cls joinLines: #(
		             'cmeq v0.16b, v0.16b, v1.16b'
		             'fadd v0.4s, v0.4s, v1.4s'
		             'fmul v0.4s, v0.4s, v1.4s'
		             'fadd v0.2d, v0.2d, v1.2d'
		             'fcvtl v0.2d, v0.2s'
		             'add v0.4s, v0.4s, v1.4s' ).
	a64MachoDis := cls joinLines: {
			               ('cmeq.16b' , String tab , 'v0, v0, v1').
			               ('fadd.4s' , String tab , 'v0, v0, v1').
			               ('fmul.4s' , String tab , 'v0, v0, v1').
			               ('fadd.2d' , String tab , 'v0, v0, v1').
			               ('fcvtl' , String tab , 'v0, v0').
			               ('add.4s' , String tab , 'v0, v0, v1') }.

	self
		expectPass: 'simd_x64_valid'
		errors: (LLVMIRVerifier verifySimdPrimsIr: simdGood target: 'x86_64' expectSimd: true) first;
		expectPass: 'simd_mat2x2_v2f32_and_mat3x3_v3f64_valid'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: ((simdGood
						   copyReplaceAll:
							   '@llvmir_simd_mat2x2_mul_f32(ptr %a) {' , String lf , 'entry:' , String lf
							   , '  %v = load <4 x float>, ptr %a, align 4'
						   with:
							   '@llvmir_simd_mat2x2_mul_f32(ptr %a) {' , String lf , 'entry:' , String lf
							   , '  %v = load <2 x float>, ptr %a, align 4')
						  copyReplaceAll:
							  '@llvmir_simd_mat3x3_mul_f64(ptr %a) {' , String lf , 'entry:' , String lf
							  , '  %v = load <2 x double>, ptr %a, align 8'
						  with:
							  '@llvmir_simd_mat3x3_mul_f64(ptr %a) {' , String lf , 'entry:' , String lf
							  , '  %v = load <3 x double>, ptr %a, align 8')
				 target: 'x86_64'
				 expectSimd: true) first;
		expectFail: 'simd_missing_export'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: (simdGood copyReplaceAll: '@llvmir_simd_f32_hash' with: '@other_fn')
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'Missing required SIMD kernel export `@llvmir_simd_f32_hash`';
		expectFail: 'simd_missing_matrix_export'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: (simdGood copyReplaceAll: '@llvmir_simd_gemm_f32' with: '@other_gemm')
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'Missing required SIMD kernel export `@llvmir_simd_gemm_f32`';
		expectFail: 'simd_matrix_kernel_went_scalar'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: (simdGood
						  copyReplaceAll:
							  '@llvmir_simd_mat3x3_mul_f32(ptr %a) {' , String lf , 'entry:' , String lf
							  , '  %v = load <4 x float>, ptr %a, align 4' , String lf
						  with:
							  '@llvmir_simd_mat3x3_mul_f32(ptr %a) {' , String lf , 'entry:' , String lf
							  , '  %v = load float, ptr %a, align 4' , String lf)
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'SIMD kernel `@llvmir_simd_mat3x3_mul_f32` went scalar';
		expectFail: 'simd_unlowered_matrix_decl'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: simdGood , String lf
					 , 'declare <4 x float> @llvm.matrix.transpose.v4f32(<4 x float>, i32 immarg, i32 immarg)' , String lf
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'unlowered `@llvm.matrix.transpose.v4f32` declaration';
		expectFail: 'simd_unlowered_matrix_call'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: (simdGood
						  copyReplaceAll:
							  '@llvmir_simd_mat2x2_mul_f32(ptr %a) {' , String lf , 'entry:' , String lf
						  with:
							  '@llvmir_simd_mat2x2_mul_f32(ptr %a) {' , String lf , 'entry:' , String lf
							  , '  %m = call <4 x float> @llvm.matrix.transpose.v4f32(<4 x float> zeroinitializer, i32 2, i32 2)'
							  , String lf)
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'unlowered `@llvm.matrix.*` call';
		expectFail: 'simd_vm_callback'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: simdGood , String lf , 'declare void @llvmir_rt_generic(ptr)' , String lf
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'forbidden VM callback `@llvmir_rt_generic`';
		expectFail: 'simd_single_fn_scalar'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: (simdGood
						  copyReplaceAll: '@llvmir_simd_f32_div_array(ptr %a) {' , String lf , 'entry:' , String lf , '  %v = load <4 x float>, ptr %a, align 4' , String lf
						  with: '@llvmir_simd_f32_div_array(ptr %a) {' , String lf , 'entry:' , String lf , '  %v = load float, ptr %a, align 4' , String lf)
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'SIMD kernel `@llvmir_simd_f32_div_array` went scalar';
		expectFail: 'simd_no_vectors'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: (simdGood copyReplaceAll: '<16 x i8>' with: 'i8')
				 target: 'x86_64'
				 expectSimd: true) first
		substring: 'Expected <16 x i8> vector operations';
		expectPass: 'simd_no_vectors_allowed_when_off'
		errors: (LLVMIRVerifier
				 verifySimdPrimsIr: (simdGood copyReplaceAll: '<16 x i8>' with: 'i8')
				 target: 'x86_64'
				 expectSimd: false) first;
		expectPass: 'simd_a64_elf_disasm'
		errors: (LLVMIRVerifier verifySimdPrimsDisasm: a64ElfDis target: 'aarch64') first;
		expectPass: 'simd_a64_macho_disasm'
		errors: (LLVMIRVerifier verifySimdPrimsDisasm: a64MachoDis target: 'aarch64') first;
		expectFail: 'simd_a64_macho_missing_fadd4s'
		errors: (LLVMIRVerifier
				 verifySimdPrimsDisasm: (a64MachoDis copyReplaceAll: 'fadd.4s' with: 'fsub.4s')
				 target: 'aarch64') first
		substring: 'missing expected vector instruction `fadd.4s`'
]

{ #category : 'private - mutations' }
LLVMIRVerifierSelfTests class >> replaceFirst: oldSub with: newSub in: text after: marker [
	| index |
	index := text findString: marker.
	^ (text copyFrom: 1 to: index - 1)
	  , (self replaceFirst: oldSub with: newSub in: (text copyFrom: index to: text size))
]

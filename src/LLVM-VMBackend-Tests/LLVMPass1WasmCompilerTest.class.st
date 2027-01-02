"
SUnit verification suite for `LLVMPass1WasmCompiler`, `LLVMPass1WasmHandlerLowerer`,
and `LLVMPass1WasmRuntimeHelpers`:

- Mini-`canonical.ll` lowering across all 4 `(address32, withAOT)` flag combinations;
- Single-loop reducible `dispatch:` 512-space (`0..255` TOS=0 + `256..511` TOS=1) `switch`,
  opcode 224 (`extA`) omission guard, `KEEP(bc)` inline-asm barriers, and grouped
  slot-masked handler families;
- Biased `%fpb = %fp - 128` non-negative constant offset folding for frame slots and
  short temps `0..11`;
- `--address32` (`i32` native Wasm SSA address locals) vs 64-bit `ptr` memory64 mode;
- `--aot` Pass-3 WebAssembly Entry-0 and OSR dispatch hooks;
- Emscripten SjLj safety (zero `nounwind`, zero `noreturn`) and wrapping `sub i32`
  `@ioHeartbeatPollCountdown` invariants matching `verify_ir.py --mode pass1-wasm`;
- Multi-block CFG diamond `spphi`/`tosphi` insertion, internal `wbchk`/`allocok` `phi`
  remapping, and inconsistent-TOS error detection;
- Incremental UTF-8 LF file writing and wasm64 target header inheritance;
- Full `canonical.ll` lowering across all 4 combinations when `LLVMVMBuildFiles` finds the one of a VM build.
"
Class {
	#name : 'LLVMPass1WasmCompilerTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers - verification' }
LLVMPass1WasmCompilerTest >> assertPass1WasmInvariantsIn: irText address32: addr32Bool withAOT: aotBool expectFullSwitch: fullSwitchBool [

	| lines strippedLines hbLoads hbStores hbBlocks keepCount switchInfo s0Set s1Set definedLabels expectedAty |
	lines := irText lines.
	self assert: (irText includesSubstring: 'target triple = "wasm64-unknown-emscripten"').
	self assert: (irText includesSubstring: 'target datalayout = "e-m:e-p:64:64').
	self assert: (irText includesSubstring:
			 'define i64 @llvmir_trampoline_run(ptr %vm, ptr %ip0, ptr %sp0, ptr %fp0, i64 %tos0, i64 %method0) {').

	"1. Zero nounwind and zero noreturn anywhere outside comments and quoted strings (Emscripten SjLj safety)."
	strippedLines := lines collect: [ :raw |
		                 self stripQuotesFrom: (LLVMCanonicalModule stripCommentFrom: raw) ].
	strippedLines do: [ :clean |
		self
			deny: (self containsWord: 'nounwind' in: clean)
			description: 'Forbidden nounwind in Pass-1 Wasm IR: ' , clean.
		self
			deny: (self containsWord: 'noreturn' in: clean)
			description: 'Forbidden noreturn in Pass-1 Wasm IR: ' , clean ].

	"2. Collect defined basic-block labels, heartbeat sites, and KEEP(bc) barriers."
	definedLabels := Set new.
	hbLoads := 0.
	hbStores := 0.
	hbBlocks := Set new.
	keepCount := 0.
	[
		| curBlock |
		curBlock := nil.
		lines do: [ :raw |
			| clean trimmed lbl |
			clean := (LLVMCanonicalModule stripCommentFrom: raw) trimRight.
			trimmed := clean trimBoth.
			lbl := LLVMCanonicalModule parseLabelLine: raw.
			lbl
				ifNotNil: [
					definedLabels add: lbl.
					curBlock := lbl ]
				ifNil: [
					((trimmed includesSubstring: '@ioHeartbeatPollCountdown') and: [
						 trimmed ~= '@ioHeartbeatPollCountdown = external global i32, align 4' ])
						ifTrue: [
							(trimmed includesSubstring: '= load i32, ptr @ioHeartbeatPollCountdown, align 4')
								ifTrue: [
									hbLoads := hbLoads + 1.
									curBlock ifNotNil: [ hbBlocks add: curBlock ] ]
								ifFalse: [
									self
										assert:
											((trimmed beginsWith: 'store i32 %') and: [
												 trimmed endsWith: ', ptr @ioHeartbeatPollCountdown, align 4' ])
										description: 'Unexpected @ioHeartbeatPollCountdown access: ' , trimmed.
									hbStores := hbStores + 1 ] ].
					(trimmed includesSubstring: '= sub nsw i32 ') ifTrue: [
						self deny: (trimmed includesSubstring: 'hb') ].
					(trimmed includesSubstring: 'call i32 asm "", "=r,0"(i32 ') ifTrue: [
						keepCount := keepCount + 1 ] ] ] ] value.

	self assert: hbLoads equals: hbStores.
	self assert: hbLoads >= 4.
	self assert: (hbBlocks anySatisfy: [ :b | b includesSubstring: 'op225_s0' ]).
	self assert: (hbBlocks anySatisfy: [ :b | b includesSubstring: 'op225_s1' ]).
	self assert: (hbBlocks includes: 'st_act_done').
	self assert: (hbBlocks includes: 'cl_after_nil').
	self assert: keepCount > 10.

	"3. Address SSA type in dispatch header."
	expectedAty := addr32Bool
		               ifTrue: [ 'i32' ]
		               ifFalse: [ 'ptr' ].
	self assert: (irText includesSubstring: '  %ip = phi ' , expectedAty , ' [ ').
	self assert: (irText includesSubstring: '  %sp = phi ' , expectedAty , ' [ ').
	self assert: (irText includesSubstring: '  %fpb = phi ' , expectedAty , ' [ ').
	self assert: (irText includesSubstring: '  %tos = phi i64 [ ').
	self assert: (irText includesSubstring: '  %method = phi i64 [ ').
	self assert: (irText includesSubstring: '  %bc = phi i32 [ ').

	"4. AOT hooks present iff withAOT is true."
	aotBool
		ifTrue: [
			self assert: (irText includesSubstring: 'declare i32 @llvmir_rt_wasm_aot_enter(').
			self assert: (definedLabels includes: 'cold_aot_enter').
			self assert: (definedLabels includes: 'st_call_aot').
			self assert: (definedLabels includes: 'ev_call_aot').
			self assert: (definedLabels includes: 'sm_call_aot') ]
		ifFalse: [
			self deny: (irText includesSubstring: 'llvmir_rt_wasm_aot_enter').
			self deny: (definedLabels includes: 'cold_aot_enter').
			self deny: (definedLabels includes: 'st_call_aot') ].

	"5. Single-loop dispatch switch invariants."
	switchInfo := self parseDispatchSwitchFrom: lines.
	self assert: (definedLabels includes: (switchInfo at: #defaultLabel)).
	s0Set := Set new.
	s1Set := Set new.
	(switchInfo at: #cases) do: [ :assoc |
		| cid targetLbl expectedTag |
		cid := assoc key.
		targetLbl := assoc value.
		self assert: (cid between: 0 and: 511).
		self
			assert: (definedLabels includes: targetLbl)
			description: 'Undefined switch target label: ' , targetLbl.
		expectedTag := cid < 256
			               ifTrue: [ '_s0_' ]
			               ifFalse: [ '_s1_' ].
		self assert: (targetLbl includesSubstring: expectedTag).
		cid < 256
			ifTrue: [ s0Set add: cid ]
			ifFalse: [ s1Set add: cid - 256 ] ].
	self assert: s0Set equals: s1Set.
	self deny: (s0Set includes: 224).
	fullSwitchBool ifTrue: [
		self assert: (switchInfo at: #cases) size equals: 468.
		self assert: s0Set size equals: 234 ]
]

{ #category : 'helpers - verification' }
LLVMPass1WasmCompilerTest >> containsWord: wordString in: textString [

	| pos n wlen |
	n := textString size.
	wlen := wordString size.
	pos := 1.
	[
		pos := textString findString: wordString startingAt: pos.
		pos > 0 ] whileTrue: [
		| beforeOk afterOk |
		beforeOk := pos = 1 or: [
			            | c |
			            c := textString at: pos - 1.
			            (c isAlphaNumeric or: [ c == $_ ]) not ].
		afterOk := pos + wlen > n or: [
			           | c |
			           c := textString at: pos + wlen.
			           (c isAlphaNumeric or: [ c == $_ ]) not ].
		(beforeOk and: [ afterOk ]) ifTrue: [ ^ true ].
		pos := pos + 1 ].
	^ false
]

{ #category : 'running' }
LLVMPass1WasmCompilerTest >> defaultTimeLimit [

	^ 120 seconds
]

{ #category : 'helpers - verification' }
LLVMPass1WasmCompilerTest >> extractBlockLinesLabeled: blockLabel from: irText [

	| lines startIdx out i |
	lines := irText lines.
	startIdx := (1 to: lines size)
		            detect: [ :idx | (lines at: idx) = (blockLabel , ':') ]
		            ifNone: [
			            self fail: 'Missing basic block ' , blockLabel.
			            0 ].
	out := OrderedCollection with: (lines at: startIdx).
	i := startIdx + 1.
	[
		i <= lines size and: [
			| ln |
			ln := lines at: i.
			ln ~= '}' and: [ (LLVMCanonicalModule parseLabelLine: ln) isNil ] ] ]
		whileTrue: [
			out add: (lines at: i).
			i := i + 1 ].
	^ String lf join: out
]

{ #category : 'fixtures - canonical IR' }
LLVMPass1WasmCompilerTest >> miniCanonicalIr [
	"Self-contained mini-canonical.ll defining all 47 canonical bytecode functions in LLVMHotStateOffsets>>opcodeTable, exercising every Pass-1 Wasm intrinsic, grouped family, superinstruction, and cold/hot merge target."

	| rich richNames stubs |
	rich := 'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64) #1

define hidden i64 @bc_push_ivar() #0 {
  %1 = tail call i32 @vm_imm_slot() #2
  %2 = tail call i64 @vm_get_receiver()
  %3 = zext i32 %1 to i64
  %4 = shl nuw nsw i64 %3, 3
  %5 = add nuw nsw i64 %4, 8
  %6 = tail call i64 @vm_mem_ldq(i64 noundef %2, i64 noundef %5) #2, !tbaa !10
  tail call void @vm_stack_push(i64 noundef %6)
  %7 = tail call i64 @vm_dispatch_next(i32 noundef 1)
  ret i64 %7
}

define hidden i64 @bc_push_lit_var() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_read_literal(i32 %1)
  %3 = and i64 %2, 7
  %4 = icmp eq i64 %3, 0
  br i1 %4, label %5, label %8, !prof !20
5:
  %6 = tail call i64 @vm_mem_ldq(i64 %2, i64 16)
  tail call void @vm_stack_push(i64 %6)
  %7 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %7
8:
  %9 = tail call i64 @vm_cold_generic()
  ret i64 %9
}

define hidden i64 @bc_push_lit() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_read_literal(i32 %1)
  tail call void @vm_stack_push(i64 %2)
  %3 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %3
}

define hidden i64 @bc_push_temp() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_get_temp(i32 %1)
  tail call void @vm_stack_push(i64 %2)
  %3 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %3
}

define hidden i64 @bc_push_temp_u8() {
  %1 = tail call i32 @vm_imm_u8(i32 1)
  %2 = tail call i64 @vm_get_temp_dyn(i32 %1)
  tail call void @vm_stack_push(i64 %2)
  %3 = tail call i64 @vm_dispatch_next(i32 2)
  ret i64 %3
}

define hidden i64 @bc_push_rcvr() {
  %1 = tail call i64 @vm_get_receiver()
  tail call void @vm_stack_push(i64 %1)
  %2 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %2
}

define hidden i64 @bc_push_true() {
  %1 = tail call i64 @vm_true()
  tail call void @vm_stack_push(i64 %1)
  %2 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %2
}

define hidden i64 @bc_push_false() {
  %1 = tail call i64 @vm_false()
  tail call void @vm_stack_push(i64 %1)
  %2 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %2
}

define hidden i64 @bc_push_nil() {
  %1 = tail call i64 @vm_nil()
  tail call void @vm_stack_push(i64 %1)
  %2 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %2
}

define hidden i64 @bc_push_one() {
  tail call void @vm_stack_push(i64 9)
  %1 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %1
}

define hidden i64 @bc_push_this_context() {
  %1 = tail call i32 @vm_frame_has_context()
  %2 = icmp ne i32 %1, 0
  br i1 %2, label %have, label %marry
have:
  %3 = tail call i64 @vm_frame_context()
  tail call void @vm_stack_push(i64 %3)
  %4 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %4
marry:
  %5 = tail call i64 @vm_cold_marry_this_context()
  ret i64 %5
}

define hidden i64 @bc_dup() {
  %1 = tail call i64 @vm_stack_peek(i32 0)
  tail call void @vm_stack_push(i64 %1)
  %2 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %2
}

define hidden i64 @bc_return_top() {
  %1 = tail call i64 @vm_stack_pop()
  %2 = tail call i64 @vm_return_method(i64 %1)
  ret i64 %2
}

define hidden i64 @bc_return_top_block() {
  %1 = tail call i64 @vm_stack_pop()
  %2 = tail call i64 @vm_return_block(i64 %1)
  ret i64 %2
}

define hidden i64 @bc_send_add() {
  %1 = tail call i64 @vm_stack_peek(i32 1)
  %2 = tail call i64 @vm_stack_peek(i32 0)
  %3 = and i64 %1, %2
  %4 = and i64 %3, 1
  %5 = icmp ne i64 %4, 0
  br i1 %5, label %fast, label %slow
fast:
  tail call void @vm_stack_drop(i32 1)
  %6 = add i64 %1, %2
  %7 = sub i64 %6, 1
  tail call void @vm_stack_replace_top(i64 %7)
  %8 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %8
slow:
  %9 = tail call i64 @vm_cold_arith_mixed()
  ret i64 %9
}

define hidden i64 @bc_send_div() {
  tail call void @vm_stack_drop(i32 2)
  %1 = tail call i64 @vm_cold_float_box(double 1.5)
  ret i64 %1
}

define hidden i64 @bc_send_lt() {
  %1 = tail call i64 @vm_stack_pop()
  %2 = tail call i64 @vm_stack_pop()
  %3 = icmp slt i64 %2, %1
  %4 = zext i1 %3 to i32
  %5 = tail call i64 @vm_cmp_branch_or_push(i32 %4, i32 1)
  ret i64 %5
}

define hidden i64 @bc_send_at() {
  %1 = tail call i64 @vm_stack_peek(i32 1)
  %2 = tail call ptr @vm_at_cache_entry(i64 %1, i32 0)
  %3 = load i64, ptr %2, align 8
  %4 = icmp eq i64 %3, %1
  br i1 %4, label %hit, label %miss
hit:
  %5 = tail call i32 @vm_mem_ldbu(i64 %1, i64 8)
  %6 = zext i32 %5 to i64
  tail call void @vm_stack_drop(i32 1)
  tail call void @vm_stack_replace_top(i64 %6)
  %7 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %7
miss:
  %8 = tail call i64 @vm_cold_generic()
  ret i64 %8
}

define hidden i64 @bc_send_special() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_special_selector(i32 %1)
  %3 = tail call i32 @vm_special_nargs(i32 %1)
  %4 = tail call i64 @vm_send_selector(i64 %2, i32 %3, i32 1)
  ret i64 %4
}

define hidden i64 @bc_send_value_0() {
  %1 = tail call i64 @vm_send_closure_value(i32 0)
  ret i64 %1
}

define hidden i64 @bc_send_value_1() {
  %1 = tail call i64 @vm_send_closure_value(i32 1)
  ret i64 %1
}

define hidden i64 @bc_send_lit_0() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_read_literal(i32 %1)
  %3 = tail call i64 @vm_send_selector(i64 %2, i32 0, i32 1)
  ret i64 %3
}

define hidden i64 @bc_send_super_ext() {
  %1 = tail call i32 @vm_imm_u8(i32 1)
  %2 = tail call i64 @vm_read_literal(i32 %1)
  %3 = tail call i64 @vm_send_super(i64 %2, i32 42, i32 1, i32 3)
  ret i64 %3
}

define hidden i64 @bc_jump_short() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = add i32 %1, 1
  %3 = tail call i64 @vm_branch_rel(i32 %2, i32 1)
  ret i64 %3
}

define hidden i64 @bc_jump_true_short() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_stack_peek(i32 0)
  %3 = tail call i64 @vm_branch_if_true(i64 %2, i32 %1, i32 1)
  ret i64 %3
}

define hidden i64 @bc_jump_false_short() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_stack_peek(i32 0)
  %3 = tail call i64 @vm_branch_if_false(i64 %2, i32 %1, i32 1)
  ret i64 %3
}

define hidden i64 @bc_pop_store_ivar() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_get_receiver()
  %3 = tail call i32 @vm_mem_ldw(i64 %2, i64 0)
  %4 = tail call i64 @vm_stack_pop()
  %5 = tail call i32 @vm_needs_write_barrier(i64 %2, i32 %3, i64 %4)
  %6 = icmp eq i32 %5, 0
  br i1 %6, label %ok, label %wb
ok:
  %7 = zext i32 %1 to i64
  %8 = shl nuw nsw i64 %7, 3
  %9 = add nuw nsw i64 %8, 8
  tail call void @vm_mem_stq(i64 %2, i64 %9, i64 %4)
  %10 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %10
wb:
  %11 = tail call i64 @vm_cold_context_ivar(i32 %1)
  ret i64 %11
}

define hidden i64 @bc_pop_store_temp() {
  %1 = tail call i32 @vm_imm_slot()
  %2 = tail call i64 @vm_stack_pop()
  tail call void @vm_set_temp(i32 %1, i64 %2)
  %3 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %3
}

define hidden i64 @bc_pop_store_temp_u8() {
  %1 = tail call i32 @vm_imm_u8(i32 1)
  %2 = tail call i64 @vm_stack_pop()
  tail call void @vm_set_temp_dyn(i32 %1, i64 %2)
  %3 = tail call i64 @vm_dispatch_next(i32 2)
  ret i64 %3
}

define hidden i64 @bc_extb_jump() {
  %1 = tail call i32 @vm_imm_i8(i32 1)
  %2 = icmp slt i32 %1, 0
  br i1 %2, label %back, label %fwd
back:
  %3 = tail call i64 @vm_branch_back_rel(i32 %1, i32 4)
  ret i64 %3
fwd:
  %4 = tail call i64 @vm_branch_rel(i32 %1, i32 4)
  ret i64 %4
}

define hidden i64 @bc_push_new_array() {
  %1 = tail call i64 @vm_alloc_eden_try(i64 24, i64 0)
  %2 = icmp ne i64 %1, 0
  br i1 %2, label %ok, label %slow
ok:
  %3 = tail call i64 @vm_point_header()
  tail call void @vm_mem_stq(i64 %1, i64 0, i64 %3)
  tail call void @vm_mem_stb(i64 %1, i64 8, i32 7)
  tail call void @vm_stack_push(i64 %1)
  %4 = tail call i64 @vm_dispatch_next(i32 2)
  ret i64 %4
slow:
  %5 = tail call i64 @vm_cold_generic()
  ret i64 %5
}

define hidden i64 @bc_push_full_closure() {
  %1 = tail call i32 @vm_imm_u8(i32 2)
  tail call void @vm_stack_flush()
  %2 = tail call i64 @vm_stack_peek_dyn(i32 %1)
  tail call void @vm_stack_drop_dyn(i32 %1)
  %3 = tail call i64 @vm_read_method_header()
  %4 = tail call i64 @vm_get_method()
  %5 = tail call i64 @vm_hidden_roots()
  %6 = add i64 %2, %3
  %7 = add i64 %4, %5
  %8 = icmp eq i64 %6, %7
  br i1 %8, label %marry, label %done
marry:
  %9 = tail call i64 @vm_cold_marry_for_closure(i32 %1)
  ret i64 %9
done:
  %10 = tail call i32 @vm_peek_next_op()
  %11 = tail call i32 @vm_has_tos()
  %12 = tail call i32 @vm_try_fuse_push_one_add()
  %13 = add i32 %10, %11
  %14 = add i32 %13, %12
  %15 = zext i32 %14 to i64
  tail call void @vm_stack_push(i64 %15)
  %16 = tail call i64 @vm_dispatch_next(i32 4)
  ret i64 %16
}
'.

	richNames := ((LLVMCanonicalModule fromString: rich) functions keys) asSet.
	stubs := OrderedCollection new.
	LLVMHotStateOffsets opcodeTable valuesDo: [ :entry |
		| fnName |
		fnName := entry first.
		(richNames includes: fnName) ifFalse: [
			richNames add: fnName.
			stubs add: 'define hidden i64 @' , fnName , '() {' , String lf
				, '  %1 = tail call i64 @vm_dispatch_next(i32 1)' , String lf
				, '  ret i64 %1' , String lf , '}' ] ].

	^ rich , String lf , (String lf join: stubs) , String lf
	  , '!20 = !{!"branch_weights", i32 2000, i32 1}' , String lf
]

{ #category : 'helpers - verification' }
LLVMPass1WasmCompilerTest >> parseDispatchSwitchFrom: lines [

	| dispIdx inSw defaultLbl cases prevCid |
	dispIdx := (1 to: lines size)
		           detect: [ :idx | (lines at: idx) = 'dispatch:' ]
		           ifNone: [
			           self fail: 'Missing dispatch: label'.
			           0 ].
	inSw := false.
	defaultLbl := nil.
	cases := OrderedCollection new: 512.
	prevCid := -1.
	dispIdx + 1 to: lines size do: [ :idx |
		| s |
		s := (lines at: idx) trimBoth.
		inSw
			ifFalse: [
				(s beginsWith: 'switch i32 %bc, label %') ifTrue: [
					| start lbr |
					start := 'switch i32 %bc, label %' size + 1.
					lbr := s indexOf: $[ startingAt: start.
					defaultLbl := (s copyFrom: start to: lbr - 1) trimBoth.
					inSw := true ] ]
			ifTrue: [
				s = ']' ifTrue: [
					^ Dictionary new
						  at: #defaultLabel put: defaultLbl;
						  at: #cases put: cases;
						  yourself ].
				self assert: (s beginsWith: 'i32 ').
				[
					| comma cid lblPos cidStr targetLbl |
					comma := s indexOf: $,.
					cidStr := (s copyFrom: 5 to: comma - 1) trimBoth.
					cid := cidStr asInteger.
					self
						assert: cid > prevCid
						description: 'Switch cases must be strictly ascending: ' , cid printString.
					prevCid := cid.
					lblPos := (s findString: 'label %' startingAt: comma + 1) + 'label %' size.
					targetLbl := (s copyFrom: lblPos to: s size) trimBoth.
					cases add: cid -> targetLbl ] value ] ].
	self fail: 'Unterminated switch in dispatch:'
]

{ #category : 'helpers' }
LLVMPass1WasmCompilerTest >> runPrimitive: aPrimitive sentBy: bytecode stack: anArray address32: aBoolean prepare: aBlock [
	"Run the blocks of the interpreter that do at: and at:put: for a send whose callee is aPrimitive, one of #at, #stringAt,
	 #atPut and #stringAtPut. anArray is the stack of the send, top first."

	| compiler helpers lines machine |
	compiler := LLVMPass1WasmCompiler new
		            canonicalModule: (LLVMCanonicalModule fromString: '');
		            address32: aBoolean;
		            initializeCompilerState;
		            yourself.
	helpers := LLVMPass1WasmRuntimeHelpers new
		           compiler: compiler;
		           yourself.
	lines := OrderedCollection new.
	helpers
		emitHotPrimAtWithPf: '%st_pf' into: lines;
		emitHotPrimAtPutWithPf: '%st_pf' into: lines.
	machine := LLVMIrMachine atBytecodeWithStack: anArray tosInRegister: false.
	#( #( #at offPrimAt ) #( #stringAt offPrimSat ) #( #atPut offPrimAtput ) #( #stringAtPut offPrimSatput ) )
		withIndexDo: [ :each :i |
			machine vmFieldAt: (LLVMHotStateOffsets perform: each second) put: 500 + i.
			each first = aPrimitive ifTrue: [ machine valueOf: '%st_pf' put: 500 + i ] ].
	machine
		integerAt: LLVMIrMachine ipAddress size: 1 put: bytecode;
		vmFieldAt: LLVMHotStateOffsets offAc put: 16r9000;
		valueOf: '%st_ip' put: LLVMIrMachine ipAddress;
		valueOf: '%st_sp' put: (machine valueOf: '%sp');
		valueOf: '%st_fpb' put: 16r5000;
		valueOf: '%st_m' put: 16r6000;
		valueOf: '%st_rcvr' put: anArray last;
		valueOf: '%st_nargs' put: anArray size - 1;
		valueOf: '%hp_isac1' put: (anArray size = 2
				 ifTrue: [ 1 ]
				 ifFalse: [ 0 ]);
		valueOf: '%hp_r_ptr' put: 1.
	aBlock value: machine.
	^ machine run: lines from: 'hp_chk_at'
]

{ #category : 'helpers - verification' }
LLVMPass1WasmCompilerTest >> stripQuotesFrom: aLine [

	^ String streamContents: [ :s |
		  | inQuote i n |
		  inQuote := false.
		  i := 1.
		  n := aLine size.
		  [ i <= n ] whileTrue: [
			  | ch |
			  ch := aLine at: i.
			  (inQuote and: [ ch == $\ ])
				  ifTrue: [ i := i + 2 ]
				  ifFalse: [
					  ch == $"
						  ifTrue: [
							  inQuote := inQuote not.
							  s nextPut: $" ]
						  ifFalse: [ inQuote ifFalse: [ s nextPut: ch ] ].
					  i := i + 1 ] ] ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testAccessFillsTheAtCacheForTheNextOne [
	"The entry of the receiver holds the receiver, its size, its format and no fixed fields, from the second word on. The
	 format of a String is 32 more than that of its bytes. at:put: has the second half, 2048 bytes further. Only the
	 bytecodes of at: and at:put: fill the cache."

	#( false true ) do: [ :address32 |
		#( #( #at 112 2 3 2 ) #( #at 112 19 5 19 ) #( #stringAt 112 19 5 51 ) #( #atPut 113 2 3 2 ) #( #atPut 113 19 5 19 )
		   #( #stringAtPut 113 19 5 51 ) #( #at 128 2 3 nil ) #( #atPut 129 19 5 nil ) ) do: [ :spec |
			| receiver isPut entry element address machine stack |
			receiver := 16rA1F8.
			isPut := spec first endsWith: 'Put'.
			entry := 16r9000 + (((receiver bitShift: -1) bitAnd: 252) * 8) + (isPut
				          ifTrue: [ 2048 ]
				          ifFalse: [ 0 ]).
			element := (spec first beginsWith: 'string')
				           ifTrue: [ 65 * 8 + 2 ]
				           ifFalse: [ 65 * 8 + 1 ].
			address := receiver + 8 + (1 * (spec third = 2
					            ifTrue: [ 8 ]
					            ifFalse: [ 1 ])).
			stack := {
				         (2 * 8 + 1).
				         receiver }.
			isPut ifTrue: [ stack := { element } , stack ].
			machine := self
				           runPrimitive: spec first
				           sentBy: spec second
				           stack: stack
				           address32: address32
				           prepare: [ :m |
					           m
						           integerAt: receiver size: 4 put: 1000 + (spec third bitShift: 24);
						           integerAt: receiver + 7 size: 1 put: (spec third = 2
								            ifTrue: [ 3 ]
								            ifFalse: [ 1 ]).
					           0 to: 4 do: [ :i | m wordAt: entry + (i * 8) put: 0 ].
					           m wordAt: receiver + 16 put: 0.
					           isPut ifFalse: [
						           spec third = 2
							           ifTrue: [ m wordAt: address put: element ]
							           ifFalse: [ m integerAt: address size: 1 put: 65 ] ] ].
			self assert: machine target equals: 'dispatch'.
			self
				assert: spec printString , ((0 to: 4) collect: [ :i | machine wordAt: entry + (i * 8) ]) asArray printString
				equals: spec printString , (spec last
						 ifNil: [ #( 0 0 0 0 0 ) ]
						 ifNotNil: [ :format |
							 {
								 0.
								 receiver.
								 spec fourth.
								 format.
								 0 } ]) printString.
			isPut ifTrue: [
				self
					assert: (spec third = 2
							 ifTrue: [ machine wordAt: address ]
							 ifFalse: [ machine integerAt: address size: 1 ])
					equals: (spec third = 2
							 ifTrue: [ element ]
							 ifFalse: [ 65 ]) ] ] ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testAddress32NativeI32LocalsVsPtr64Mode [

	| ir64 ir32 entry64 entry32 pushIvar32 |
	ir64 := LLVMPass1WasmCompiler
		        compileCanonicalString: self miniCanonicalIr
		        address32: false
		        withAOT: false.
	ir32 := LLVMPass1WasmCompiler
		        compileCanonicalString: self miniCanonicalIr
		        address32: true
		        withAOT: false.

	self assert: (ir64 includesSubstring: '(address32=False)').
	self assert: (ir32 includesSubstring: '(address32=True)').

	entry64 := self extractBlockLinesLabeled: 'entry' from: ir64.
	entry32 := self extractBlockLinesLabeled: 'entry' from: ir32.

	"64-bit mode keeps %ip0/%sp0/%fp0 as ptr and loads %vm_mc/%vm_limp as ptr align 8."
	self deny: (entry64 includesSubstring: 'ptrtoint ptr %ip0').
	self assert: (entry64 includesSubstring: '%vm_mc = load ptr, ptr ').
	self assert: (entry64 includesSubstring: '%vm_limp = load ptr, ptr ').

	"address32 mode narrows %ip0/%sp0/%fp0 to i32 and loads %vm_mc/%vm_limp as i32 align 4."
	self assert: (entry32 includesSubstring: '= ptrtoint ptr %ip0 to i64').
	self assert: (entry32 includesSubstring: '= trunc i64 ').
	self assert: (entry32 includesSubstring: '%vm_mc = load i32, ptr ').
	self assert: (entry32 includesSubstring: '%vm_limp = load i32, ptr ').

	"Constant-slot push_ivar (op 0..15) keeps i64 GEP on zext(b32) so LLVM folds offset=8+8*n."
	pushIvar32 := self extractBlockLinesLabeled: 'h_op0_s0_0' from: ir32.
	self assert: (pushIvar32 includesSubstring: '= getelementptr i8, ptr ').

	"Write-barrier checks permanent space (offset 120) in 64-bit mode, omitted in 32-bit linear memory."
	self assert: (ir64 includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 120').
	self deny: (ir32 includesSubstring: 'getelementptr inbounds i8, ptr %vm, i64 120')
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testColdBlocksCallTheFunctionOfTheirExit [

	| called block |
	called := Dictionary new.
	(LLVMPass1WasmCompiler compileCanonicalString: self miniCanonicalIr address32: false withAOT: false) linesDo: [ :line |
		(LLVMCanonicalModule parseLabelLine: line) ifNotNil: [ :label | block := label ].
		(line beginsWith: '  call void @llvmir_rt_') ifTrue: [
			called at: block put: ((line copyAfter: $@) copyUpTo: $() ] ].
	#( #( 'cold_generic_s0' 'llvmir_rt_generic' ) #( 'cold_float_box' 'llvmir_rt_float_box' )
	   #( 'cold_marry_tc' 'llvmir_rt_marry_this_context' ) #( 'cold_marry_cl' 'llvmir_rt_marry_for_closure' )
	   #( 'cold_ctx_ivar' 'llvmir_rt_context_ivar' ) #( 'cold_overflow' 'llvmir_rt_overflow' )
	   #( 'cold_events' 'llvmir_rt_events' ) #( 'cold_return' 'llvmir_rt_return' )
	   #( 'cold_send_miss' 'llvmir_rt_send_miss' ) ) do: [ :pair |
		self
			assert: pair first -> (called at: pair first ifAbsent: [ nil ])
			equals: pair first -> pair second ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testColdCallsPassTheStateInOrder [
	"Every exit to the runtime is emitted by one method: a wrong order would be wrong everywhere. The base that the blocks
	 share lies below the frame pointer, or is the frame pointer."

	#( false true ) do: [ :address32 |
		| compiler lines machine |
		compiler := LLVMPass1WasmCompiler new
			            canonicalModule: (LLVMCanonicalModule fromString: '');
			            address32: address32;
			            initializeCompilerState;
			            yourself.
		lines := OrderedCollection with: 'start:'.
		LLVMPass1WasmRuntimeHelpers new
			compiler: compiler;
			emitColdCall: 'overflow' state: 'ov' moreArguments: '' into: lines.
		lines add: '  unreachable'.
		machine := LLVMIrMachine new.
		machine
			valueOf: '%vm' put: 16r4000;
			valueOf: '%ov_ip' put: 16r6010;
			valueOf: '%ov_sp' put: 16r3000;
			valueOf: '%ov_fpb' put: 16r5000 - compiler fpBias;
			valueOf: '%ov_m' put: 16r6000;
			run: lines from: 'start'.
		self assert: machine calls first asArray equals: #( 16r4000 16r6010 16r3000 16r5000 16r6000 ) ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testColdCallsPassTheStateOfTheirBlock [
	"Every cold exit leaves ip, sp, fp and method in phis of its own; the runtime function it calls must get these four."

	#( true false ) do: [ :address32 |
		| definitions phis calls |
		definitions := Dictionary new.
		calls := 0.
		(LLVMPass1WasmCompiler compileCanonicalString: self miniCanonicalIr address32: address32 withAOT: false) linesDo: [ :line |
			(LLVMCanonicalModule parseLabelLine: line) ifNotNil: [ phis := OrderedCollection new ].
			(line beginsWith: '  %') ifTrue: [
				| name |
				name := LLVMCanonicalModule extractIdentifierFrom: line startingAt: 4.
				definitions at: name put: line.
				(line includesSubstring: ' = phi ') ifTrue: [ phis add: name ] ].
			((line beginsWith: '  call void @llvmir_rt_') and: [ line includesSubstring: '(ptr %vm, ptr ' ]) ifTrue: [
				| arguments |
				calls := calls + 1.
				arguments := (line copyAfter: $,) substrings: ','.
				(arguments first: 4) with: (phis first: 4) do: [ :argument :phi |
					| name definition |
					name := LLVMCanonicalModule
						        extractIdentifierFrom: argument
						        startingAt: (argument indexOf: $%) + 1.
					[
						definition := definitions at: name.
						definition includesSubstring: ' = phi ' ] whileFalse: [
						name := LLVMCanonicalModule
							        extractIdentifierFrom: definition
							        startingAt: (definition indexOf: $% startingAt: 4) + 1 ].
					self assert: name equals: phi ] ] ].
		self assert: calls equals: 11 ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testFpBias128PositiveOffsetFolding [

	| ir64 ir32 entry64 entry32 rcvr64 temp0 temp11 tempDyn ctxHave retMethod coldGen |
	ir64 := LLVMPass1WasmCompiler
		        compileCanonicalString: self miniCanonicalIr
		        address32: false
		        withAOT: false.
	ir32 := LLVMPass1WasmCompiler
		        compileCanonicalString: self miniCanonicalIr
		        address32: true
		        withAOT: false.

	entry64 := self extractBlockLinesLabeled: 'entry' from: ir64.
	entry32 := self extractBlockLinesLabeled: 'entry' from: ir32.
	self assert: (entry64 includesSubstring: '= getelementptr i8, ptr %fp0, i64 -128').
	self assert: (entry32 includesSubstring: ', -128').

	"Receiver at %fp - 32 -> %fpb + 96."
	rcvr64 := self extractBlockLinesLabeled: 'h_op76_s0_0' from: ir64.
	self assert: (rcvr64 includesSubstring: '= getelementptr i8, ptr %fpb, i64 96').

	"Short temps 0..11 fold non-negative constant offset (128 - 40 - 8*n = 88 - 8*n)."
	temp0 := self extractBlockLinesLabeled: 'h_op64_s0_0' from: ir64.
	self assert: (temp0 includesSubstring: '= getelementptr i8, ptr %fpb, i64 105').
	self assert: (temp0 includesSubstring: ', i64 88').
	temp11 := self extractBlockLinesLabeled: 'h_op75_s0_0' from: ir64.
	self deny: (temp11 includesSubstring: ', i64 -').

	"Dynamic temp (push_temp_u8, op 229) folds positive base offset 88 (128 - 40)."
	tempDyn := self extractBlockLinesLabeled: 'h_op229_s0_0' from: ir32.
	self assert: (tempDyn includesSubstring: ', i64 88').

	"Frame hasContext (%fp - 22 -> %fpb + 106) and context (%fp - 16 -> %fpb + 112)."
	ctxHave := self extractBlockLinesLabeled: 'h_op82_s0_0' from: ir64.
	self assert: (ctxHave includesSubstring: '= getelementptr i8, ptr %fpb, i64 106').
	self assert: (ir64 includesSubstring: '= getelementptr i8, ptr %fpb, i64 112').

	"Fast StackPage return folds flags (%fpb + 104), callerFP (%fpb + 128), callerIP (%fpb + 136), and bias-adjusts caller SP (+ 152) and caller fpb (- 128)."
	retMethod := self extractBlockLinesLabeled: 'hot_ret_method' from: ir64.
	self assert: (retMethod includesSubstring: 'i64 104').
	self assert: (retMethod includesSubstring: 'i64 128').
	self assert: (ir64 includesSubstring: 'add nuw nsw i32 %rm_na8, 152').
	self assert: (ir64 includesSubstring: 'i64 136').

	"Cold C call reconstructs unbiased %fp = %fpb + 128."
	coldGen := self extractBlockLinesLabeled: 'cold_generic_s0' from: ir64.
	self assert: (coldGen includesSubstring: ', i64 128')
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testFullCanonicalLlAllFourModesWhenRepoPresent [

	| canonRef |
	canonRef := LLVMVMBuildFiles canonicalLl ifNil: [ self skip: 'No canonical.ll of a VM build' ].

	#(
		#( false false )
		#( true false )
		#( false true )
		#( true true )
	) do: [ :combo |
		| addr32 aot ir |
		addr32 := combo first.
		aot := combo second.
		ir := LLVMPass1WasmCompiler
			      compileCanonicalFile: canonRef
			      address32: addr32
			      withAOT: aot.
		self
			assertPass1WasmInvariantsIn: ir
			address32: addr32
			withAOT: aot
			expectFullSwitch: true ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testMiniCanonicalAllFourFlagCombinations [

	| mini |
	mini := self miniCanonicalIr.
	#(
		#( false false )
		#( true false )
		#( false true )
		#( true true )
	) do: [ :combo |
		| addr32 aot ir |
		addr32 := combo first.
		aot := combo second.
		ir := LLVMPass1WasmCompiler
			      compileCanonicalString: mini
			      address32: addr32
			      withAOT: aot.
		self
			assertPass1WasmInvariantsIn: ir
			address32: addr32
			withAOT: aot
			expectFullSwitch: true ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testMultiBlockDiamondPhiInsertionAndInconsistentTosError [

	| diamondIr compiler resS0 resS1 linesS0 linesS1 badIr errMsg |
	diamondIr := 'define hidden i64 @bc_push_zero() {
entry:
  %1 = tail call i64 @vm_get_receiver()
  %2 = and i64 %1, 1
  %3 = icmp eq i64 %2, 0
  br i1 %3, label %left, label %right
left:
  %4 = tail call i32 @vm_needs_write_barrier(i64 %1, i32 0, i64 %1)
  %5 = zext i32 %4 to i64
  tail call void @vm_stack_push(i64 %5)
  br label %join
right:
  %6 = tail call i64 @vm_alloc_eden_try(i64 16, i64 8)
  tail call void @vm_stack_push(i64 %6)
  br label %join
join:
  %tag = phi i64 [ 10, %left ], [ 20, %right ]
  %top = tail call i64 @vm_stack_pop()
  %sum = add i64 %top, %tag
  tail call void @vm_stack_push(i64 %sum)
  %r = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %r
}'.
	compiler := LLVMPass1WasmCompiler new
		            canonicalModule: (LLVMCanonicalModule fromString: diamondIr);
		            address32: true;
		            withAOT: false;
		            initializeCompilerState;
		            yourself.
	resS0 := compiler
		         lowerCaseHandlerTag: 'op80'
		         function: (compiler canonicalModule functionNamed: 'bc_push_zero')
		         inTos: 0
		         slotSpec: 0.
	linesS0 := String lf join: resS0 second.
	self assert: (linesS0 includesSubstring: 'spphi').
	self assert: (linesS0 includesSubstring: ' = phi i32 ').
	self assert: (linesS0 includesSubstring: 'tosphi').
	self assert: (linesS0 includesSubstring: ' = phi i64 ').
	self assert: (linesS0 includesSubstring: '[ 10, %h_op80_s0_wbdone').
	self assert: (linesS0 includesSubstring: '[ 20, %h_op80_s0_allocdone').
	self assert: (linesS0 includesSubstring: '[ 0, %h_op80_s0_left ]').

	resS1 := compiler
		         lowerCaseHandlerTag: 'op80'
		         function: (compiler canonicalModule functionNamed: 'bc_push_zero')
		         inTos: 1
		         slotSpec: 0.
	linesS1 := String lf join: resS1 second.
	self assert: (linesS1 includesSubstring: 'store i64 %tos').
	self assert: (linesS1 includesSubstring: 'spphi').
	self assert: (linesS1 includesSubstring: 'tosphi').

	badIr := 'define hidden i64 @bc_push_zero() {
entry:
  %1 = tail call i64 @vm_get_receiver()
  %2 = icmp eq i64 %1, 0
  br i1 %2, label %a, label %b
a:
  tail call void @vm_stack_push(i64 1)
  br label %join
b:
  br label %join
join:
  %3 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %3
}'.
	errMsg := nil.
	[
		LLVMPass1WasmCompiler
			compilePartialCanonicalString: badIr
			address32: false
			withAOT: false ]
		on: Error
		do: [ :ex | errMsg := ex messageText ].
	self assert: errMsg isNotNil.
	self assert: (errMsg includesSubstring: 'inconsistent TOS at join')
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testRejectsMissingCanonicalHandlersAndEmptyModule [

	| emptyIr emptyErr missingRcvrIr missingRcvrErr modErr |
	emptyIr := 'target triple = "wasm64-unknown-emscripten"'.
	emptyErr := nil.
	[
		LLVMPass1WasmCompiler
			compileCanonicalString: emptyIr
			address32: true
			withAOT: false ]
		on: Error
		do: [ :ex | emptyErr := ex messageText ].
	self assert: emptyErr isNotNil.
	self assert: (emptyErr beginsWith:
			 'Canonical function @bc_push_lit_var (for grouped family push_lit_var, opcodes ').
	self assert: (emptyErr endsWith: ') not found').

	missingRcvrIr := self miniCanonicalIr
		                 copyReplaceAll: '@bc_push_rcvr('
		                 with: '@bc_push_rcvr_removed('.
	missingRcvrErr := nil.
	[
		LLVMPass1WasmCompiler
			compileCanonicalString: missingRcvrIr
			address32: true
			withAOT: false ]
		on: Error
		do: [ :ex | missingRcvrErr := ex messageText ].
	self
		assert: missingRcvrErr
		equals: 'Canonical function @bc_push_rcvr (for opcode 76) not found'.

	modErr := nil.
	[
		LLVMPass1WasmCompiler
			compileCanonicalModule: (LLVMCanonicalModule fromString: missingRcvrIr)
			canonicalHeaderText: emptyIr
			address32: false
			withAOT: false ]
		on: Error
		do: [ :ex | modErr := ex messageText ].
	self
		assert: modErr
		equals: 'Canonical function @bc_push_rcvr (for opcode 76) not found'
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testSingleLoopDispatchGroupedSlotMaskingAndPushOneAddSuperinstruction [

	| ir sw caseMap litVarS0 litS0 sendSplS0 sendSplS1 jumpShortS0 op81S1 |
	ir := LLVMPass1WasmCompiler
		      compileCanonicalString: self miniCanonicalIr
		      address32: false
		      withAOT: false.
	sw := self parseDispatchSwitchFrom: ir lines.
	caseMap := Dictionary newFrom: (sw at: #cases).

	"Grouped families map multiple opcodes to one shared slot-masked block per TOS state."
	16 to: 31 do: [ :op |
		self assert: (caseMap at: op) equals: 'h_push_lit_var_s0_0'.
		self assert: (caseMap at: op + 256) equals: 'h_push_lit_var_s1_0' ].
	32 to: 63 do: [ :op |
		self assert: (caseMap at: op) equals: 'h_push_lit_s0_0'.
		self assert: (caseMap at: op + 256) equals: 'h_push_lit_s1_0' ].
	#( 115 116 117 123 124 125 ) do: [ :op |
		self assert: (caseMap at: op) equals: 'h_send_special_s0_0'.
		self assert: (caseMap at: op + 256) equals: 'h_send_special_s1_0' ].

	litVarS0 := self extractBlockLinesLabeled: 'h_push_lit_var_s0_0' from: ir.
	self assert: (litVarS0 includesSubstring: '= and i32 %bc, 15').
	litS0 := self extractBlockLinesLabeled: 'h_push_lit_s0_0' from: ir.
	self assert: (litS0 includesSubstring: '= and i32 %bc, 31').
	sendSplS0 := self extractBlockLinesLabeled: 'h_send_special_s0_0' from: ir.
	self assert: (sendSplS0 includesSubstring: '= sub i32 %bc, 96').
	sendSplS1 := self extractBlockLinesLabeled: 'h_send_special_s1_0' from: ir.
	self assert: (sendSplS1 includesSubstring: '= sub i32 %bc, 352').
	jumpShortS0 := self extractBlockLinesLabeled: 'h_jump_short_s0_0' from: ir.
	self assert: (jumpShortS0 includesSubstring: '= and i32 %bc, 7').

	"PushOne (op 81) in State 1 fuses `pushOne + add (96)` with overflow check."
	op81S1 := self extractBlockLinesLabeled: 'h_op81_s1_0' from: ir.
	self assert: (op81S1 includesSubstring: '= icmp eq i8 ').
	self assert: (op81S1 includesSubstring: ', 96').
	self assert: (ir includesSubstring: '@llvm.sadd.with.overflow.i64(i64 %tos, i64 8)')
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testSubsetCanonicalModuleLowering [

	| subsetIr ir sw |
	subsetIr := 'define hidden i64 @bc_push_nil() {
  %1 = tail call i64 @vm_nil()
  tail call void @vm_stack_push(i64 %1)
  %2 = tail call i64 @vm_dispatch_next(i32 1)
  ret i64 %2
}
define hidden i64 @bc_return_top() {
  %1 = tail call i64 @vm_stack_pop()
  %2 = tail call i64 @vm_return_method(i64 %1)
  ret i64 %2
}'.
	ir := LLVMPass1WasmCompiler
		      compilePartialCanonicalString: subsetIr
		      address32: true
		      withAOT: false.
	sw := self parseDispatchSwitchFrom: ir lines.
	self assert: (sw at: #cases) size equals: 4.
	self assert: (ir includesSubstring: 'hot_ret_method:').
	self deny: (ir includesSubstring: 'hot_send_tag:')
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testTargetHeaderInheritanceAndIncrementalFileWrite [

	| customWasmHeader x64Header snippet irCustom irFallback tmpDir inFile outFile written1 written2 |
	customWasmHeader := 'target datalayout = "e-m:e-p:64:64-i64:64-n32:64-S128"' , String lf
	                    , 'target triple = "wasm64-unknown-emscripten"' , String lf.
	x64Header := 'target datalayout = "e-m:e-p270:32:32-i64:64-S128"' , String lf
	             , 'target triple = "x86_64-unknown-linux-gnu"' , String lf.
	snippet := 'define hidden i64 @bc_push_nil() { %1 = call i64 @vm_dispatch_next(i32 1) ret i64 %1 }'.

	irCustom := LLVMPass1WasmCompiler
		            compilePartialCanonicalString: customWasmHeader , snippet
		            address32: false
		            withAOT: false.
	self assert:
		(irCustom includesSubstring: 'target datalayout = "e-m:e-p:64:64-i64:64-n32:64-S128"').

	irFallback := LLVMPass1WasmCompiler
		              compilePartialCanonicalString: x64Header , snippet
		              address32: false
		              withAOT: false.
	self assert:
		(irFallback includesSubstring:
			 'target datalayout = "' , LLVMPass1WasmCompiler wasm64Datalayout , '"').
	self assert:
		(irFallback includesSubstring:
			 'target triple = "' , LLVMPass1WasmCompiler wasm64Triple , '"').

	tmpDir := FileLocator temp / ('llvm_pass1_wasm_test_' , UUID new asString).
	[
		tmpDir ensureCreateDirectory.
		inFile := tmpDir / 'mini_canonical.ll'.
		outFile := tmpDir / 'sub' / 'interp_pass1_wasm.ll'.
		inFile writeStreamEncoded: 'utf8' do: [ :ws | ws nextPutAll: self miniCanonicalIr ].

		written1 := LLVMPass1WasmCompiler
			            compileCanonicalFile: inFile
			            address32: true
			            withAOT: false
			            to: outFile.
		self assert: outFile exists.
		self deny: (written1 includes: Character cr).
		self
			assert: (outFile readStreamEncoded: 'utf8' do: [ :rs | rs contents ])
			equals: written1.

		"Second identical compile leaves file contents intact."
		written2 := LLVMPass1WasmCompiler
			            compileCanonicalFile: inFile
			            address32: true
			            withAOT: false
			            to: outFile.
		self assert: written2 equals: written1.

		"Changing flags updates output file."
		LLVMPass1WasmCompiler
			compileCanonicalFile: inFile
			address32: true
			withAOT: true
			to: outFile.
		self assert: ((outFile readStreamEncoded: 'utf8' do: [ :rs | rs contents ])
				 includesSubstring: 'llvmir_rt_wasm_aot_enter') ]
		ensure: [ tmpDir exists ifTrue: [ tmpDir ensureDeleteAll ] ]
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testWithAotHooksAndWithoutAotOmission [

	| irNoAot irAot evCallAot coldAotEnter |
	irNoAot := LLVMPass1WasmCompiler
		           compileCanonicalString: self miniCanonicalIr
		           address32: false
		           withAOT: false.
	irAot := LLVMPass1WasmCompiler
		         compileCanonicalString: self miniCanonicalIr
		         address32: true
		         withAOT: true.

	self deny: (irNoAot includesSubstring: 'llvmir_rt_wasm_aot_enter').
	self deny: (irNoAot includesSubstring: 'cold_aot_enter:').
	self deny: (irNoAot includesSubstring: 'st_call_aot:').
	self deny: (irNoAot includesSubstring: 'ev_call_aot:').
	self deny: (irNoAot includesSubstring: 'sm_call_aot:').

	self assert: (irAot includesSubstring:
			 'declare i32 @llvmir_rt_wasm_aot_enter(ptr, ptr, ptr, ptr, i64, i32, ptr) cold noinline').
	evCallAot := self extractBlockLinesLabeled: 'ev_call_aot' from: irAot.
	self assert: (evCallAot includesSubstring: 'store ptr null, ptr %ev_aot_p, align 8').
	self assert: (evCallAot includesSubstring: '%ev_dpc = shl i32 %ev_pc1, 8').

	coldAotEnter := self extractBlockLinesLabeled: 'cold_aot_enter' from: irAot.
	self assert: (coldAotEnter includesSubstring: 'call i32 @llvmir_rt_wasm_aot_enter(')
]

{ #category : 'tests' }
LLVMPass1WasmCompilerTest >> testZeroNounwindZeroNoreturnSjLjSafetyAndHeartbeatWrappingSub [

	| ir hbSubLines |
	self assert: (self containsWord: 'nounwind' in: 'define i64 @foo() nounwind {').
	self deny: (self containsWord: 'nounwind' in: 'define i64 @foo_nounwind_bar() {').

	ir := LLVMPass1WasmCompiler
		      compileCanonicalString: self miniCanonicalIr
		      address32: true
		      withAOT: true.

	"All runtime helper declarations are cold noinline without nounwind or noreturn."
	#(
		'llvmir_rt_generic'
		'llvmir_rt_send_miss'
		'llvmir_rt_exec_method'
		'llvmir_rt_call_prim'
		'llvmir_rt_overflow'
		'llvmir_rt_events'
		'llvmir_rt_return'
		'llvmir_rt_arith_mixed'
		'llvmir_rt_float_box'
		'llvmir_rt_marry_this_context'
		'llvmir_rt_marry_for_closure'
		'llvmir_rt_context_ivar'
		'llvmir_rt_wasm_aot_enter'
	) do: [ :rtSym |
		self assert: (ir includesSubstring: '@' , rtSym , '(').
		self assert: (ir includesSubstring: ' cold noinline') ].

	"Every heartbeat countdown decrement uses wrapping `sub i32 ..., 1` (never nsw/nuw)."
	hbSubLines := ir lines select: [ :ln |
		              (ln includesSubstring: 'hb') and: [ ln includesSubstring: ' = sub ' ] ].
	self assert: hbSubLines size equals: 4.
	hbSubLines do: [ :ln |
		self assert: (ln includesSubstring: ' = sub i32 %').
		self deny: (ln includesSubstring: 'nsw').
		self deny: (ln includesSubstring: 'nuw') ]
]

"
Self-contained SUnit verification suite for `LLVMIRVerifier`,
`LLVMIRVerifierPass1And2`, `LLVMIRVerifierPass3AndSimd`, and
`LLVMIRVerifierSelfTests`, covering all 5 verification modes, built-in
`--self-test` invariants, `--mutate-real` across all 5 modes, pure-Smalltalk
ELF64 `.text` SSE2/NEON SIMD object verification, and CLI/environment entry
points.
"
Class {
	#name : 'LLVMIRVerifierTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'private - elf64 helpers' }
LLVMIRVerifierTest >> buildSimdElf64Machine: eMachine codeBytes: codeBytes [

	^ LLVMElf64StencilExtractorTest new
		  buildElf64Machine: eMachine
		  stencils: { (Dictionary new
				   at: #name put: 'llvmir_simd_kernel';
				   at: #sectionName put: '.text';
				   at: #code put: codeBytes;
				   yourself) }
]

{ #category : 'private - helpers' }
LLVMIRVerifierTest >> pharoVmRepoRootOrNil [

	| val ref |
	val := OSEnvironment current at: 'PHARO_VM_REPO_ROOT' ifAbsent: [ nil ].
	(val isNil or: [ val isEmpty ]) ifTrue: [ ^ nil ].
	ref := val asFileReference.
	^ (ref exists and: [ ref isDirectory ])
		  ifTrue: [ ref ]
		  ifFalse: [ nil ]
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testCommentStrippingAndParserInvariants [

	| cCode strippedC mod |
	self
		assert: (LLVMIRVerifier stripIrComment: '  %x = add i64 1, 2 ; comment')
		equals: '  %x = add i64 1, 2 '.
	self
		assert: (LLVMIRVerifier stripIrComment: 'module asm "movq $0, %rax ; keep inside string" ; drop')
		equals: 'module asm "movq $0, %rax ; keep inside string" '.
	self
		assert: (LLVMIRVerifier stripQuotedStrings: 'call void @f("nounwind \"quoted\"") #0')
		equals: 'call void @f("") #0'.

	cCode := 'int x = 1; /* block' , String lf , 'comment HOLE_COLD */ char *s = "/* not comment */"; // line HOLE_PIC0' , String lf , 'case HOLE_IMM0:'.
	strippedC := LLVMIRVerifier stripCComments: cCode.
	self deny: (strippedC includesSubstring: 'HOLE_COLD').
	self deny: (strippedC includesSubstring: 'HOLE_PIC0').
	self assert: (strippedC includesSubstring: '/* not comment */').
	self assert: (strippedC includesSubstring: 'case HOLE_IMM0:').

	self assert: (LLVMIRVerifier extractCcFromPrefix: 'define internal cc 10 i64 ') equals: 'ghccc'.
	self assert: (LLVMIRVerifier extractCcFromPrefix: 'define internal preserve_nonecc i64 ') equals: 'preserve_nonecc'.
	self assert: (LLVMIRVerifier extractCcFromPrefix: 'define dso_local i64 ') equals: 'ccc'.

	mod := LLVMIRVerifier parseIrText:
		       'target datalayout = "e-m:e-i64:64"' , String lf
		       , 'target triple = "x86_64-unknown-linux-gnu"' , String lf
		       , '@tbl = internal constant [2 x ptr] [' , String lf
		       , '  ptr @f0,' , String lf
		       , '  ptr @f1' , String lf
		       , ']' , String lf
		       , 'attributes #0 = { noinline "frame-pointer"="none" }' , String lf
		       , 'define internal ghccc i64 @f0(ptr %vm) #0 {' , String lf
		       , 'entry:' , String lf
		       , '  ret i64 0, !dbg !12' , String lf
		       , '}' , String lf.
	self assert: mod datalayout equals: 'e-m:e-i64:64'.
	self assert: mod triple equals: 'x86_64-unknown-linux-gnu'.
	self assert: (mod globalsRaw includesKey: 'tbl').
	self assert: ((mod funcs at: 'f0') at: #cc) equals: 'ghccc'.
	self
		assert: (((mod funcs at: 'f0') at: #blocks) at: 'entry') first second
		equals: 'ret i64 0'
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testOptionalRealRepoArtifactsWhenEnvProvided [
	"When PHARO_VM_REPO_ROOT is set in the environment, verify real native & Wasm build artifacts."

	| root nativeDir wasmDir silentOut silentErr |
	root := self pharoVmRepoRootOrNil.
	root ifNil: [ ^ self ].
	silentOut := WriteStream on: String new.
	silentErr := WriteStream on: String new.

	nativeDir := root / 'build' / 'stack-llvm-jit-aot' / 'llvmir'.
	(nativeDir / 'interp_pass1.ll') isFile ifTrue: [
		| res mut |
		res := LLVMIRVerifier
			       runWithOptions: (Dictionary new
					        at: #mode put: 'pass1-native';
					        at: #arch put: 'x86_64';
					        at: #canonicalPath put: (nativeDir / 'canonical.ll') pathString;
					        at: #repoRoot put: root pathString;
					        at: #inputPath put: (nativeDir / 'interp_pass1.ll') pathString;
					        yourself)
			       stdout: silentOut
			       stderr: silentErr.
		self assert: res first isEmpty.
		mut := LLVMIRVerifier
			       runMutateRealForMode: 'pass1-native'
			       options: (Dictionary new
					        at: #arch put: 'x86_64';
					        at: #canonicalPath put: (nativeDir / 'canonical.ll') pathString;
					        at: #repoRoot put: root pathString;
					        at: #inputPath put: (nativeDir / 'interp_pass1.ll') pathString;
					        yourself)
			       stdout: silentOut
			       stderr: silentErr.
		self assert: mut second equals: 0 ].

	wasmDir := root / 'build-wasm' / 'cmake' / 'llvmir'.
	(wasmDir / 'interp_pass1_wasm.ll') isFile ifTrue: [
		| mut |
		mut := LLVMIRVerifier
			       runMutateRealForMode: 'pass1-wasm'
			       options: (Dictionary new
					        at: #canonicalPath put: (wasmDir / 'canonical.ll') pathString;
					        at: #repoRoot put: root pathString;
					        at: #inputPath put: (wasmDir / 'interp_pass1_wasm.ll') pathString;
					        yourself)
			       stdout: silentOut
			       stderr: silentErr.
		self assert: mut equals: #( 5 0 ) ].

	(nativeDir / 'simd_prims_x86_64.ll') isFile ifTrue: [
		| res |
		res := LLVMIRVerifier
			       runWithOptions: (Dictionary new
					        at: #mode put: 'simd-prims';
					        at: #target put: 'x86_64';
					        at: #inputPath put: (nativeDir / 'simd_prims_x86_64.ll') pathString;
					        yourself)
			       stdout: silentOut
			       stderr: silentErr.
		self assert: res first isEmpty ].

	(wasmDir / 'simd_prims_wasm.ll') isFile ifTrue: [
		| res |
		res := LLVMIRVerifier
			       runWithOptions: (Dictionary new
					        at: #mode put: 'simd-prims';
					        at: #target put: 'wasm64';
					        at: #inputPath put: (wasmDir / 'simd_prims_wasm.ll') pathString;
					        yourself)
			       stdout: silentOut
			       stderr: silentErr.
		self assert: res first isEmpty ]
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testPass1NativeAndHybridVerificationAndMutateReal [

	| plainIr hybIr res outBuf errBuf plainMut hybMut |
	plainIr := ((LLVMIRVerifierSelfTests makeMinimalPass1NativeForArch: 'x86_64')
		            copyReplaceAll: '[ ptr @vm_h_0_'
		            with: '[' , String lf , '  ptr @vm_h_0_')
		           copyReplaceAll: ' ]'
		           with: String lf , ']'.
	plainIr := plainIr
		           copyReplaceAll: 'nop_s0, '
		           with: 'nop_s0,' , String lf , '  '.
	hybIr := ((LLVMIRVerifierSelfTests makeMinimalPass1HybridForArch: 'x86_64')
		          copyReplaceAll: '[ ptr @vm_h_0_'
		          with: '[' , String lf , '  ptr @vm_h_0_')
		         copyReplaceAll: ' ]'
		         with: String lf , ']'.
	hybIr := hybIr
		         copyReplaceAll: 'nop_s0, '
		         with: 'nop_s0,' , String lf , '  '.

	res := LLVMIRVerifier
		       verifyPass1NativeIr: hybIr
		       arch: 'x86_64'
		       canonicalPath: nil.
	self assert: res first isEmpty.
	self assert: (res second at: 'vm_h_handlers') equals: 2.
	self assert: (res second at: 'allocas_in_handlers') equals: 0.

	outBuf := WriteStream on: String new.
	errBuf := WriteStream on: String new.
	plainMut := LLVMIRVerifier
		            runMutateRealForMode: 'pass1-native'
		            options: (Dictionary new
				             at: #arch put: 'x86_64';
				             at: #irText put: plainIr;
				             yourself)
		            stdout: outBuf
		            stderr: errBuf.
	"Plain fixture has no indirect handler call (`%je(`), so test Hybrid fixture with all 9 mutations!"
	outBuf := WriteStream on: String new.
	errBuf := WriteStream on: String new.
	hybMut := LLVMIRVerifier
		          runMutateRealForMode: 'pass1-native'
		          options: (Dictionary new
				           at: #arch put: 'x86_64';
				           at: #irText put: hybIr;
				           yourself)
		          stdout: outBuf
		          stderr: errBuf.
	self assert: hybMut equals: #( 9 0 ).
	self assert: errBuf contents isEmpty.
	self assert: plainMut first >= 6
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testPass1WasmVerificationAndMutateReal [

	| wasmIr res mut outBuf errBuf |
	wasmIr := LLVMIRVerifierSelfTests makeMinimalPass1Wasm.
	res := LLVMIRVerifier verifyPass1WasmIr: wasmIr canonicalPath: nil.
	self assert: res first isEmpty.
	self assert: (res second at: 'switch_cases') equals: 2.
	self assert: (res second at: 'keep_barriers') equals: 1.
	self assert: (res second at: 'heartbeat_loads') equals: 2.

	outBuf := WriteStream on: String new.
	errBuf := WriteStream on: String new.
	mut := LLVMIRVerifier
		       runMutateRealForMode: 'pass1-wasm'
		       options: (Dictionary new
				        at: #irText put: wasmIr;
				        yourself)
		       stdout: outBuf
		       stderr: errBuf.
	self assert: mut equals: #( 5 0 ).
	self assert: errBuf contents isEmpty
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testPass2StencilsLlHeaderJitIncAndMutateReal [

	| tmpDir |
	tmpDir := FileLocator temp / ('verify_ir_p2_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		| jitFile x64Hdr a64Hdr outBuf errBuf mutX64 mutA64 |
		jitFile := tmpDir / 'jit_pass2.inc'.
		jitFile binaryWriteStreamDo: [ :ws |
			ws nextPutAll: LLVMIRVerifierSelfTests makeMinimalJitInc utf8Encoded ].
		x64Hdr := tmpDir / 'stencils_x86_64.h'.
		x64Hdr binaryWriteStreamDo: [ :ws |
			ws nextPutAll: (LLVMIRVerifierSelfTests makeMinimalPass2HeaderForArch: 'x86_64') utf8Encoded ].
		a64Hdr := tmpDir / 'stencils_aarch64.h'.
		a64Hdr binaryWriteStreamDo: [ :ws |
			ws nextPutAll: (LLVMIRVerifierSelfTests makeMinimalPass2HeaderForArch: 'aarch64') utf8Encoded ].

		outBuf := WriteStream on: String new.
		errBuf := WriteStream on: String new.
		mutX64 := LLVMIRVerifier
			          runMutateRealForMode: 'pass2-stencils'
			          options: (Dictionary new
					           at: #arch put: 'x86_64';
					           at: #irText put: (LLVMIRVerifierSelfTests makeMinimalPass2LlForArch: 'x86_64');
					           at: #headerPath put: x64Hdr pathString;
					           at: #jitIncPath put: jitFile pathString;
					           yourself)
			          stdout: outBuf
			          stderr: errBuf.
		self assert: mutX64 equals: #( 3 0 ).
		self assert: errBuf contents isEmpty.

		mutA64 := LLVMIRVerifier
			          runMutateRealForMode: 'pass2-stencils'
			          options: (Dictionary new
					           at: #arch put: 'aarch64';
					           at: #irText put: (LLVMIRVerifierSelfTests makeMinimalPass2LlForArch: 'aarch64');
					           at: #headerPath put: a64Hdr pathString;
					           at: #jitIncPath put: jitFile pathString;
					           yourself)
			          stdout: outBuf
			          stderr: errBuf.
		self assert: mutA64 equals: #( 4 0 ).
		self assert: errBuf contents isEmpty ]
		ensure: [ tmpDir ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testPass3AotTarjanSccSafepointsEpochGuardsAndMutateReal [

	| p3X64 p3Wasm intraIr badE0Ir outBuf errBuf mutNative mutWasm |
	p3X64 := LLVMIRVerifierSelfTests makeMinimalPass3AotForTarget: 'x86_64'.
	p3Wasm := LLVMIRVerifierSelfTests makeMinimalPass3AotForTarget: 'wasm64'.

	"Same-PC intra-bytecode micro-loop (pc_4_b_0 <-> pc_4_b_1) is exempt, whereas Entry-0 stub passing %tos fails"
	intraIr := p3X64
		           copyReplaceAll: 'bail:' , String lf , '  ret i64 7'
		           with: 'pc_4_b_0:' , String lf , '  br i1 true, label %pc_4_b_1, label %bail' , String lf
			           , 'pc_4_b_1:' , String lf , '  br label %pc_4_b_0' , String lf
			           , 'bail:' , String lf , '  ret i64 7'.
	self assert: (LLVMIRVerifier verifyPass3AotIr: intraIr target: 'x86_64' canonicalPath: nil) first isEmpty.

	badE0Ir := p3X64 , String lf
	           , 'define internal ghccc i64 @llvmir_aot_e0_m000(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {' , String lf
	           , 'entry:' , String lf
	           , '  %r = musttail call ghccc i64 @llvmir_aot_exec_e0(ptr %vm, ptr @llvmir_aot_fn_m000_test, ptr %sp, ptr %fp, i64 %tos, i64 %method)' , String lf
	           , '  ret i64 %r' , String lf , '}' , String lf.
	self assert: ((LLVMIRVerifier verifyPass3AotIr: badE0Ir target: 'x86_64' canonicalPath: nil) first
			 anySatisfy: [ :e | e includesSubstring: 'Entry-0 stub must pass `i64 0`' ]).

	outBuf := WriteStream on: String new.
	errBuf := WriteStream on: String new.
	mutNative := LLVMIRVerifier
		             runMutateRealForMode: 'pass3-aot'
		             options: (Dictionary new
				              at: #target put: 'x86_64';
				              at: #irText put: p3X64;
				              yourself)
		             stdout: outBuf
		             stderr: errBuf.
	self assert: mutNative equals: #( 5 0 ).

	mutWasm := LLVMIRVerifier
		           runMutateRealForMode: 'pass3-aot'
		           options: (Dictionary new
				            at: #target put: 'wasm64';
				            at: #irText put: p3Wasm;
				            yourself)
		           stdout: outBuf
		           stderr: errBuf.
	self assert: mutWasm equals: #( 6 0 ).
	self assert: errBuf contents isEmpty
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testPass3AotColdHelperCallingConventionStrictVerification [
	"Wave 2B H3: verifyPass3AotIr: must reject ANY declare/call calling-convention mismatch on the 7 AOT-only cold helpers (e.g. preserve_mostcc declare + ccc call), reject ANY preserve_mostcc on Wasm, and accept matching preserve_mostcc on native and matching ccc on native/Wasm."

	| p3X64 p3Wasm pmMatchIr mismatchSendMissIr mismatchEventsIr wasmPmDeclIr wasmPmCallIr errs |
	p3X64 := LLVMIRVerifierSelfTests makeMinimalPass3AotForTarget: 'x86_64'.
	p3Wasm := LLVMIRVerifierSelfTests makeMinimalPass3AotForTarget: 'wasm64'.

	"1. Matching ccc passes on both native and Wasm."
	self assert: (LLVMIRVerifier verifyPass3AotIr: p3X64 target: 'x86_64' canonicalPath: nil) first isEmpty.
	self assert: (LLVMIRVerifier verifyPass3AotIr: p3Wasm target: 'wasm64' canonicalPath: nil) first isEmpty.

	"2. Matching preserve_mostcc on native passes."
	pmMatchIr := (p3X64
		              copyReplaceAll: 'declare i32 @llvmir_rt_aot_events('
		              with: 'declare preserve_mostcc i32 @llvmir_rt_aot_events(')
		             copyReplaceAll: 'call i32 @llvmir_rt_aot_events('
		             with: 'call preserve_mostcc i32 @llvmir_rt_aot_events('.
	pmMatchIr := pmMatchIr
		             copyReplaceAll: 'declare preserve_mostcc i32 @llvmir_rt_aot_events(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
		             with: 'declare preserve_mostcc i32 @llvmir_rt_aot_events(ptr, ptr, ptr, ptr, i64, i32) cold noinline nounwind'
			             , String lf
			             , 'declare preserve_mostcc i32 @llvmir_rt_aot_send_miss(ptr, ptr, ptr, ptr, i64, i64, i32, i32, i32) cold noinline nounwind'.
	pmMatchIr := pmMatchIr , String lf
	             , 'define internal i64 @orc_send_probe_test(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %m) noinline nounwind {' , String lf
	             , 'entry:' , String lf
	             , '  %rc = call preserve_mostcc i32 @llvmir_rt_aot_send_miss(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %m, i64 0, i32 1, i32 0, i32 0)' , String lf
	             , '  ret i64 7' , String lf , '}' , String lf.
	self
		assert: (LLVMIRVerifier verifyPass3AotIr: pmMatchIr target: 'x86_64' canonicalPath: nil) first isEmpty.

	"3. Mismatched declare preserve_mostcc + ccc call on @llvmir_rt_aot_send_miss MUST be rejected (C1 regression guard)."
	mismatchSendMissIr := pmMatchIr
		                      copyReplaceAll: 'call preserve_mostcc i32 @llvmir_rt_aot_send_miss('
		                      with: 'call i32 @llvmir_rt_aot_send_miss('.
	errs := (LLVMIRVerifier verifyPass3AotIr: mismatchSendMissIr target: 'x86_64' canonicalPath: nil) first.
	self
		assert: (errs anySatisfy: [ :e |
				 (e includesSubstring: 'calling convention mismatch') and: [
					 e includesSubstring: '@llvmir_rt_aot_send_miss' ] ])
		description: 'Expected CC mismatch rejection on @llvmir_rt_aot_send_miss, got: ' , errs printString.

	"4. Mismatched declare ccc + preserve_mostcc call on @llvmir_rt_aot_events MUST be rejected."
	mismatchEventsIr := p3X64
		                    copyReplaceAll: 'call i32 @llvmir_rt_aot_events('
		                    with: 'call preserve_mostcc i32 @llvmir_rt_aot_events('.
	errs := (LLVMIRVerifier verifyPass3AotIr: mismatchEventsIr target: 'x86_64' canonicalPath: nil) first.
	self
		assert: (errs anySatisfy: [ :e |
				 (e includesSubstring: 'calling convention mismatch') and: [
					 e includesSubstring: '@llvmir_rt_aot_events' ] ])
		description: 'Expected CC mismatch rejection on @llvmir_rt_aot_events, got: ' , errs printString.

	"5. WebAssembly MUST reject ANY preserve_mostcc on declarations or call sites."
	wasmPmDeclIr := (p3Wasm
		                 copyReplaceAll: 'declare i32 @llvmir_rt_aot_events('
		                 with: 'declare preserve_mostcc i32 @llvmir_rt_aot_events(')
		                copyReplaceAll: 'call i32 @llvmir_rt_aot_events('
		                with: 'call preserve_mostcc i32 @llvmir_rt_aot_events('.
	errs := (LLVMIRVerifier verifyPass3AotIr: wasmPmDeclIr target: 'wasm64' canonicalPath: nil) first.
	self
		assert: (errs anySatisfy: [ :e | e includesSubstring: 'forbidden `preserve_mostcc` on WebAssembly' ])
		description: 'Expected Wasm preserve_mostcc declaration rejection, got: ' , errs printString.

	wasmPmCallIr := p3Wasm
		                copyReplaceAll: 'call i32 @llvmir_rt_aot_events('
		                with: 'call preserve_mostcc i32 @llvmir_rt_aot_events('.
	errs := (LLVMIRVerifier verifyPass3AotIr: wasmPmCallIr target: 'wasm64' canonicalPath: nil) first.
	self
		assert: (errs anySatisfy: [ :e | e includesSubstring: 'forbidden `preserve_mostcc` in WebAssembly' ])
		description: 'Expected Wasm preserve_mostcc call rejection, got: ' , errs printString
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testPass3StripMinedInnerAllowsReassocContractAndRejectsPoisonFastMath [
	"Wave 2A H3: strip-mined inner loops permit ONLY `reassoc`/`contract` on FP binary ops (`fadd`/`fsub`/`fmul`/`fdiv`) while rejecting `fast`/`nnan`/`ninf`/`nsz`/`arcp`/`afn` and all flags on non-binary ops."

	| p3X64 smLoop p3Sm |
	p3X64 := LLVMIRVerifierSelfTests makeMinimalPass3AotForTarget: 'x86_64'.
	smLoop := LLVMIRVerifierSelfTests joinLines: #(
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

	#(
		'%vf = fadd reassoc contract double 1.0, 2.0'
		'%vf = fsub reassoc contract double 1.0, 2.0'
		'%vf = fmul reassoc contract double 1.0, 2.0'
		'%vf = fdiv reassoc contract double 1.0, 2.0'
		'%vf = fadd reassoc double 1.0, 2.0'
		'%vf = fmul contract double 1.0, 2.0'
	) do: [ :okStmt |
		| ir errs |
		ir := p3Sm copyReplaceAll: '%vf = fadd double 1.0, 2.0' with: okStmt.
		errs := (LLVMIRVerifier verifyPass3AotIr: ir target: 'x86_64' canonicalPath: nil) first.
		self assert: errs isEmpty description: 'Expected pass for ' , okStmt , ', got: ' , errs printString ].

	#(
		'%vf = fadd fast double 1.0, 2.0'
		'%vf = fadd nnan double 1.0, 2.0'
		'%vf = fadd ninf double 1.0, 2.0'
		'%vf = fadd nsz double 1.0, 2.0'
		'%vf = fadd arcp double 1.0, 2.0'
		'%vf = fadd afn double 1.0, 2.0'
		'%vf = fadd reassoc fast double 1.0, 2.0'
		'%vf = fadd contract nnan double 1.0, 2.0'
		'%vf = fmul reassoc ninf double 1.0, 2.0'
		'%vf = fneg contract double 1.0'
	) do: [ :badStmt |
		| ir errs |
		ir := p3Sm copyReplaceAll: '%vf = fadd double 1.0, 2.0' with: badStmt.
		errs := (LLVMIRVerifier verifyPass3AotIr: ir target: 'x86_64' canonicalPath: nil) first.
		self
			assert: (errs anySatisfy: [ :e | e includesSubstring: 'unguarded cycle' ])
			description: 'Expected rejection for ' , badStmt ]
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testRunSelfTestPassesAllInvariants [

	| outBuf errBuf res |
	outBuf := WriteStream on: String new.
	errBuf := WriteStream on: String new.
	res := LLVMIRVerifier runSelfTestOnStdout: outBuf stderr: errBuf.
	self assert: res first >= 86.
	self assert: res second equals: 0.
	self assert: errBuf contents isEmpty.
	self assert: (outBuf contents includesSubstring: 'verify_ir --self-test: ').
	self assert: (outBuf contents includesSubstring: ', 0 failed')
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testRunWithOptionsStampFileAndCliEnvironmentEntryPoints [

	| tmpDir |
	tmpDir := FileLocator temp / ('verify_ir_cli_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		| llFile stampFile outBuf errBuf env |
		llFile := tmpDir / 'p1.ll'.
		stampFile := tmpDir / 'sub' / 'verify.stamp'.
		llFile binaryWriteStreamDo: [ :ws |
			ws nextPutAll: (LLVMIRVerifierSelfTests makeMinimalPass1NativeForArch: 'x86_64') utf8Encoded ].
		outBuf := WriteStream on: String new.
		errBuf := WriteStream on: String new.
		LLVMIRVerifier
			runWithOptions: (Dictionary new
					 at: #mode put: 'pass1-native';
					 at: #arch put: 'x86_64';
					 at: #inputPath put: llFile pathString;
					 at: #stampPath put: stampFile pathString;
					 yourself)
			stdout: outBuf
			stderr: errBuf.
		self assert: stampFile isFile.
		self assert: ((stampFile readStreamEncoded: 'utf8' do: #contents)
				 beginsWith: 'OK [pass1-native/x86_64] ').
		self assert: (outBuf contents includesSubstring: 'verify_ir [pass1-native/x86_64] OK').

		env := Dictionary new
			       at: 'AOT_VERIFY_MODE' put: 'pass1-native';
			       at: 'AOT_ARCH' put: 'x86_64';
			       at: 'AOT_VERIFY_INPUT' put: llFile pathString;
			       yourself.
		self assert: (LLVMIRVerifier runCliWithEnv: env) first isEmpty.

		self
			should: [
				LLVMIRVerifier
					runWithOptions: (Dictionary new
							 at: #mode put: 'pass1-native';
							 at: #arch put: 'aarch64';
							 at: #inputPath put: llFile pathString;
							 yourself)
					stdout: (WriteStream on: String new)
					stderr: (WriteStream on: String new) ]
			raise: Error ]
		ensure: [ tmpDir ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testMultiInputStampWrittenOnlyWhenAllInputsPass [

	| tmpDir |
	tmpDir := FileLocator temp / ('verify_ir_multi_' , UUID new asString36).
	tmpDir ensureCreateDirectory.
	[
		| goodIrFile goodIrFile2 badIrFile stampFile outBuf errBuf exitCode nonRaiseRes |
		goodIrFile := tmpDir / 'good1.ll'.
		goodIrFile2 := tmpDir / 'good2.ll'.
		badIrFile := tmpDir / 'bad.ll'.
		stampFile := tmpDir / 'out' / 'multi.stamp'.
		goodIrFile binaryWriteStreamDo: [ :ws |
			ws nextPutAll: (LLVMIRVerifierSelfTests makeMinimalPass1NativeForArch: 'x86_64') utf8Encoded ].
		goodIrFile2 binaryWriteStreamDo: [ :ws |
			ws nextPutAll: (LLVMIRVerifierSelfTests makeMinimalPass1NativeForArch: 'x86_64') utf8Encoded ].
		"badIrFile uses aarch64 preserve_nonecc under --arch x86_64 -> fails verification"
		badIrFile binaryWriteStreamDo: [ :ws |
			ws nextPutAll: (LLVMIRVerifierSelfTests makeMinimalPass1NativeForArch: 'aarch64') utf8Encoded ].

		"1. Pre-existing stale stamp MUST be removed and NOT recreated when 2nd input fails"
		stampFile parent ensureCreateDirectory.
		stampFile binaryWriteStreamDo: [ :ws | ws nextPutAll: 'STALE' utf8Encoded ].
		self assert: stampFile isFile.

		outBuf := WriteStream on: String new.
		errBuf := WriteStream on: String new.
		exitCode := [
			            LLVMIRVerifier
				            runWithOptions: (Dictionary new
						             at: #mode put: 'pass1-native';
						             at: #arch put: 'x86_64';
						             at: #inputPaths put: { goodIrFile pathString. badIrFile pathString };
						             at: #stampPath put: stampFile pathString;
						             yourself)
				            stdout: outBuf
				            stderr: errBuf.
			            0 ]
			            on: Error
			            do: [ :ex | 1 ].
		self deny: exitCode equals: 0.
		self deny: stampFile exists.
		self assert: (errBuf contents includesSubstring: 'FAILED').

		"2. With raiseOnError: false on fresh non-existent stampPath, error count is non-zero and stampPath is NOT created"
		nonRaiseRes := LLVMIRVerifier
			               runWithOptions: (Dictionary new
					                at: #mode put: 'pass1-native';
					                at: #arch put: 'x86_64';
					                at: #inputPaths put: { goodIrFile. badIrFile };
					                at: #stampPath put: stampFile pathString;
					                at: #raiseOnError put: false;
					                yourself)
			               stdout: (WriteStream on: String new)
			               stderr: (WriteStream on: String new).
		self deny: nonRaiseRes first isEmpty.
		self deny: stampFile exists.

		"3. When ALL inputs pass, stampPath IS created after the loop"
		outBuf := WriteStream on: String new.
		errBuf := WriteStream on: String new.
		self
			assert: (LLVMIRVerifier
					 runWithOptions: (Dictionary new
							  at: #mode put: 'pass1-native';
							  at: #arch put: 'x86_64';
							  at: #inputPaths put: { goodIrFile pathString. goodIrFile2 pathString };
							  at: #stampPath put: stampFile pathString;
							  yourself)
					 stdout: outBuf
					 stderr: errBuf) first isEmpty.
		self assert: stampFile isFile ]
		ensure: [ tmpDir ensureDeleteAll ]
]

{ #category : 'tests' }
LLVMIRVerifierTest >> testSimdPrimsIrDisasmAndPureSmalltalkElf64ObjectVerification [

	| x64GoodBytes x64GoodElf x64MissingBytes x64BadSse3Bytes a64Words a64Code a64GoodElf a64MissingElf wasmDis outBuf errBuf mut |
	"1. Pure-Smalltalk x86-64 ELF64 .o SSE2 check:
	    pcmpeqb (66 0F 74 C1), pmovmskb (66 0F D7 C1), addps (0F 58 D0), mulps (0F 59 D0),
	    addpd (66 0F 58 D9), paddd (66 0F FE CA), cmpeqps (0F C2 C8 00), ret (C3)"
	x64GoodBytes := #[
		                16r66 16r0F 16r74 16rC1
		                16r66 16r0F 16rD7 16rC1
		                16r0F 16r58 16rD0
		                16r0F 16r59 16rD0
		                16r66 16r0F 16r58 16rD9
		                16r66 16r0F 16rFE 16rCA
		                16r0F 16rC2 16rC8 16r00
		                16rC3 ].
	x64GoodElf := self buildSimdElf64Machine: 62 codeBytes: x64GoodBytes.
	self assert: (LLVMIRVerifier verifySimdPrimsObjectBytes: x64GoodElf target: 'x86_64') first isEmpty.
	self
		assert: ((LLVMIRVerifier verifySimdPrimsObjectBytes: x64GoodElf target: 'x86_64') second at: 'sse2_verified')
		equals: 1.

	"cmpneqps (imm8=4 instead of 0) -> missing cmpeqps"
	x64MissingBytes := x64GoodBytes copy.
	x64MissingBytes at: 26 put: 4.
	self assert: ((LLVMIRVerifier
			  verifySimdPrimsObjectBytes: (self buildSimdElf64Machine: 62 codeBytes: x64MissingBytes)
			  target: 'x86_64') first
			 anySatisfy: [ :e | e includesSubstring: 'missing expected vector instruction `cmpeqps`' ]).

	"Injecting SSSE3 pshufb (66 0F 38 00 C1) -> forbidden non-SSE2 instruction"
	x64BadSse3Bytes := #[ 16r66 16r0F 16r38 16r00 16rC1 ] , x64GoodBytes.
	self assert: ((LLVMIRVerifier
			  verifySimdPrimsObjectBytes: (self buildSimdElf64Machine: 62 codeBytes: x64BadSse3Bytes)
			  target: 'x86_64') first
			 anySatisfy: [ :e | e includesSubstring: 'forbidden non-SSE2 instructions: pshufb' ]).

	"2. Pure-Smalltalk AArch64 ELF64 .o NEON check:
	    cmeq.16b (0x6E218C00), fadd.4s (0x4E20D420), fmul.4s (0x6E20DC20),
	    fadd.2d (0x4E64D424), fcvtl (0x0E617844), add.4s (0x4EA08480), ret (0xD65F03C0)"
	a64Words := #( 16r6E218C00 16r4E20D420 16r6E20DC20 16r4E64D424 16r0E617844 16r4EA08480 16rD65F03C0 ).
	a64Code := ByteArray new: a64Words size * 4.
	a64Words withIndexDo: [ :w :i |
		LLVMElf64ObjectReader putUint32LE: w into: a64Code at: (i - 1) * 4 ].
	a64GoodElf := self buildSimdElf64Machine: 183 codeBytes: a64Code.
	self assert: (LLVMIRVerifier verifySimdPrimsObjectBytes: a64GoodElf target: 'aarch64') first isEmpty.
	self
		assert: ((LLVMIRVerifier verifySimdPrimsObjectBytes: a64GoodElf target: 'aarch64') second at: 'neon_verified')
		equals: 1.

	a64MissingElf := self
		                 buildSimdElf64Machine: 183
		                 codeBytes: (a64Code copyFrom: 1 to: 16).
	self assert: ((LLVMIRVerifier verifySimdPrimsObjectBytes: a64MissingElf target: 'aarch64') first
			 anySatisfy: [ :e | e includesSubstring: 'missing expected vector instruction `fcvtl`' ]).

	"3. Wasm SIMD128 disassembly text check, non-ELF wasm64 .o handling without --objdump, & simd-prims mutate-real"
	wasmDis := 'i8x16.eq v128.any_true f32x4.add f32x4.mul f32x4.eq f64x2.add i32x4.add'.
	self assert: (LLVMIRVerifier verifySimdPrimsDisasm: wasmDis target: 'wasm64') first isEmpty.
	self assert: ((LLVMIRVerifier
			  verifySimdPrimsObjectBytes: #[ 16r00 16r61 16r73 16r6D 16r01 16r00 16r00 16r00 ]
			  target: 'wasm64') first
			 anySatisfy: [ :e | e includesSubstring: 'supply disasmText:' ]).
	self
		assert: (LLVMIRVerifierPass3AndSimd
				 verifySimdPrimsObjectFile: '/tmp/nonexistent_wasm_simd.o'
				 target: 'wasm64'
				 disasmText: nil
				 expectSimd: true) first isEmpty.

	outBuf := WriteStream on: String new.
	errBuf := WriteStream on: String new.
	mut := LLVMIRVerifier
		       runMutateRealForMode: 'simd-prims'
		       options: (Dictionary new
				        at: #target put: 'x86_64';
				        at: #irText put: LLVMIRVerifierSelfTests makeMinimalSimdGoodLl;
				        yourself)
		       stdout: outBuf
		       stderr: errBuf.
	self assert: mut equals: #( 3 0 ).
	self assert: errBuf contents isEmpty
]

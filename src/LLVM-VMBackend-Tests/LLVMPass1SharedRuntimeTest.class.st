"
SUnit verification suite for `LLVMPass1SharedRuntimeEmitter` and
`LLVMPass1JitBridgeRuntimeEmitter`:
- `sharedRuntimeIr` / `sharedRuntimeIrWithJIT: false` and `sharedRuntimeIrWithJIT: true`
- `jitExportedSharedFunctionNames` exact order and linkage promotion
- all 20 `(helper x jit x aot)` 3-probe `methodCache` send-helper combinations
- C4 `st->jitOutEntry` (`offset 328`) clearing strictly before every indirect `musttail` JIT entry
- C4 `op 224` (`extA`) + `op 249` (`bc_push_full_closure`) non-inline generic-thunk atomicity safety
"
Class {
	#name : 'LLVMPass1SharedRuntimeTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers' }
LLVMPass1SharedRuntimeTest >> assertEveryMusttailImmediatelyReturnedIn: irString [

	| lines |
	lines := irString lines.
	1 to: lines size do: [ :idx |
		| trimmed |
		trimmed := (lines at: idx) trimBoth.
		(trimmed includesSubstring: '= musttail call ghccc i64 ') ifTrue: [
			| eqIdx lhs nextLine |
			eqIdx := trimmed findString: ' = musttail call '.
			self assert: eqIdx > 1.
			lhs := trimmed copyFrom: 1 to: eqIdx - 1.
			self
				assert: idx < lines size
				description: 'musttail call at end of IR without following ret'.
			nextLine := (lines at: idx + 1) trimBoth.
			self
				assert: nextLine
				equals: 'ret i64 ' , lhs ] ]
]

{ #category : 'helpers' }
LLVMPass1SharedRuntimeTest >> definedFunctionNamesIn: irString [

	| names |
	names := OrderedCollection new.
	irString linesDo: [ :line |
		(line beginsWith: 'define ') ifTrue: [
			| atIdx parenIdx |
			atIdx := line findString: '@'.
			self assert: atIdx > 0.
			parenIdx := line findString: '(' startingAt: atIdx.
			self assert: parenIdx > atIdx.
			names add: (line copyFrom: atIdx + 1 to: parenIdx - 1) ] ].
	^ names asArray
]

{ #category : 'helpers' }
LLVMPass1SharedRuntimeTest >> extractFunctionNamed: funcName from: irString [

	| needle lines collecting |
	needle := '@' , funcName , '('.
	lines := OrderedCollection new.
	collecting := false.
	irString linesDo: [ :ln |
		collecting
			ifFalse: [
				((ln beginsWith: 'define ') and: [ (ln findString: needle) > 0 ])
					ifTrue: [
						collecting := true.
						lines add: ln ] ]
			ifTrue: [
				lines add: ln.
				ln = '}' ifTrue: [ ^ String lf join: lines ] ] ].
	self fail: 'Missing function @' , funcName.
	^ ''
]

{ #category : 'helpers' }
LLVMPass1SharedRuntimeTest >> sendHelperSpecs [

	^ {
		  { 'llvmir_send_0'. 0. false }.
		  { 'llvmir_send_1'. 1. false }.
		  { 'llvmir_send_2'. 2. false }.
		  { 'llvmir_send_dyn'. nil. false }.
		  { 'llvmir_send_super'. nil. true } }
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testAll20SendHelperCombinations [

	| emittedCount |
	emittedCount := 0.
	self sendHelperSpecs do: [ :spec |
		| name fixedNargs isSuper |
		name := spec first.
		fixedNargs := spec second.
		isSuper := spec third.
		#( false true ) do: [ :jit |
			#( false true ) do: [ :aot |
				| ir expectedLinkage |
				ir := LLVMPass1SharedRuntimeEmitter
					      emitSendHelperNamed: name
					      fixedNargs: fixedNargs
					      isSuper: isSuper
					      jit: jit
					      aot: aot.
				emittedCount := emittedCount + 1.

				expectedLinkage := jit
					                   ifTrue: [ 'dso_local' ]
					                   ifFalse: [ 'internal' ].
				self assert: (ir beginsWith:
						 'define ' , expectedLinkage , ' ghccc i64 @' , name
						 , '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %sel, i64 %method) nounwind {').
				self assert: (ir endsWith: String lf , '}').
				self assertEveryMusttailImmediatelyReturnedIn: ir.

				"Receiver loading & argumentCount updates"
				fixedNargs
					ifNotNil: [
						fixedNargs = 0
							ifTrue: [
								self assert: (ir includesSubstring: '  %rcvr = load i64, ptr %sp, align 8').
								self deny: (ir includesSubstring: '%p_rcvr =') ]
							ifFalse: [
								self assert: (ir includesSubstring:
										 '  %p_rcvr = getelementptr inbounds i64, ptr %sp, i64 ' , fixedNargs printString) ].
						self assert: (ir includesSubstring:
								 '  store i64 ' , fixedNargs printString , ', ptr %acpm, align 8').
						self assert: (ir includesSubstring:
								 '  store i64 ' , fixedNargs printString , ', ptr %acph, align 8').
						self assert: (ir includesSubstring:
								 '  store i64 ' , fixedNargs printString , ', ptr %acpc, align 8') ]
					ifNil: [
						self assert: (ir includesSubstring: '  %nargs = load i64, ptr %acp, align 8').
						self assert: (ir includesSubstring: '  %p_rcvr = getelementptr inbounds i64, ptr %sp, i64 %nargs').
						self deny: (ir includesSubstring: '%acpm').
						self deny: (ir includesSubstring: '%acph').
						self deny: (ir includesSubstring: '%acpc') ].

				"Class tag extraction: super vs normal send"
				isSuper
					ifTrue: [
						self assert: (ir includesSubstring:
								 '  %p_st = getelementptr inbounds i8, ptr %vm, i64 '
								 , LLVMHotStateOffsets offOutTos printString).
						self deny: (ir includesSubstring: 'load_cls:');
						deny: (ir includesSubstring: '%ctag = phi i64') ]
					ifFalse: [
						self assert: (ir includesSubstring: 'load_cls:').
						self assert: (ir includesSubstring:
								 '  %ctag = phi i64 [ %tag0, %0 ], [ %rci64, %load_cls ]') ].

				"3-probe methodCache lookup"
				self assert: (ir includesSubstring:
						 '  %entry = phi ptr [ %e0, %probe ], [ %e1, %probe1 ], [ %e2, %probe2 ]').

				"Pure-method dispatch across all 4 (jit, aot) modes"
				jit
					ifTrue: [
						self assert: (ir includesSubstring: '  %p_je = getelementptr inbounds i8, ptr %entry, i64 56').
						self assert: (ir includesSubstring: '@llvmir_jit_thunk_compile(').
						self assert: (ir includesSubstring: '@llvmir_jit_resume_s1(').
						self deny: (ir includesSubstring: '@llvmir_aot_exec_e0(').
						aot
							ifTrue: [
								self assert: (ir includesSubstring: 'go_jit_chk:').
								self assert: (ir includesSubstring: 'aot_tick:').
								self assert: (ir includesSubstring: '2130706432').
								self assert: (ir includesSubstring: '16777216') ]
							ifFalse: [
								self deny: (ir includesSubstring: 'go_jit_chk:').
								self deny: (ir includesSubstring: 'aot_tick:') ] ]
					ifFalse: [
						self deny: (ir includesSubstring: '@llvmir_jit_thunk_compile(').
						self deny: (ir includesSubstring: '@llvmir_jit_resume_s1(').
						self assert: (ir includesSubstring: 'ptr @vm_dispatch_s1, i64 0, i64 %bi_q').
						aot
							ifTrue: [
								self assert: (ir includesSubstring: '  %p_ae = getelementptr inbounds i8, ptr %entry, i64 56').
								self assert: (ir includesSubstring: '@llvmir_aot_exec_e0(') ]
							ifFalse: [
								self deny: (ir includesSubstring: 'ptr %entry, i64 56').
								self deny: (ir includesSubstring: '@llvmir_aot_exec_e0(') ] ] ] ] ].
	self assert: emittedCount equals: 20
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testCompareAndBranchAndClosureHelpers [

	| ir cmpT cmpF cl0 cl1 |
	ir := LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: false.

	cmpT := self extractFunctionNamed: 'llvmir_cmp_true' from: ir.
	self assert: (cmpT includesSubstring: 'icmp eq i8 %nbm, -64').
	self assert: (cmpT includesSubstring: 'icmp eq i8 %nb, -17').
	self assert: (cmpT includesSubstring: 'icmp eq i8 %nbm, -72').
	self assert: (cmpT includesSubstring: 'icmp eq i8 %nb, -18').
	self assert: (cmpT includesSubstring:
			 '  %pt = getelementptr inbounds i8, ptr %vm, i64 '
			 , LLVMHotStateOffsets offTrue printString).

	cmpF := self extractFunctionNamed: 'llvmir_cmp_false' from: ir.
	self assert: (cmpF includesSubstring:
			 '  %pf = getelementptr inbounds i8, ptr %vm, i64 '
			 , LLVMHotStateOffsets offFalse printString).

	cl0 := self extractFunctionNamed: 'llvmir_closure_0' from: ir.
	self assert: (cl0 includesSubstring: 'icmp eq i32 %ci, 38').
	self assert: (cl0 includesSubstring: 'store i64 0, ptr %acp, align 8').
	self assert: (cl0 includesSubstring: 'ptr %splp, i64 408').
	self assert: (cl0 includesSubstring: '@llvmir_send_0(').

	cl1 := self extractFunctionNamed: 'llvmir_closure_1' from: ir.
	self assert: (cl1 includesSubstring: 'getelementptr inbounds i64, ptr %sp, i64 1').
	self assert: (cl1 includesSubstring: 'store i64 1, ptr %acp, align 8').
	self assert: (cl1 includesSubstring: 'ptr %splp, i64 424').
	self assert: (cl1 includesSubstring: '@llvmir_send_1(')
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testJitBridgeIrStandaloneAndStackRealignShims [

	| bridgeIr shimNames |
	bridgeIr := LLVMPass1JitBridgeRuntimeEmitter jitBridgeIr.
	self assert: bridgeIr size equals: 16104.
	self assert: (bridgeIr beginsWith: String lf , '; ===').
	self assert: (bridgeIr endsWith: '}' , String lf).
	self assertEveryMusttailImmediatelyReturnedIn: bridgeIr.

	shimNames := #(
		             'llvmir_jit_mega_fill_aligned'
		             'llvmir_jit_marry_fcl_aligned'
		             'llvmir_jit_marry_ctx_aligned'
		             'llvmir_jit_ctx_ivar_aligned'
	             ).
	shimNames do: [ :shim |
		| fnIr |
		fnIr := self extractFunctionNamed: shim from: bridgeIr.
		self assert: (fnIr includesSubstring: 'cold noinline nounwind "stackrealign" {').
		self deny: (fnIr includesSubstring: 'ghccc') ]
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testJitExportedSharedFunctionNames [

	| expected actual |
	expected := #(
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
	            ).
	actual := LLVMPass1SharedRuntimeEmitter jitExportedSharedFunctionNames.
	self assert: actual isArray.
	self assert: actual equals: expected.
	#(
		'llvmir_thunk_send_miss'
		'llvmir_thunk_call_prim'
		'llvmir_thunk_exec_method'
		'llvmir_cmp_true'
		'llvmir_cmp_false'
		'llvmir_activate_closure'
		'llvmir_send_hot_prim'
	) do: [ :internalOnly |
		self deny: (actual includes: internalOnly) ]
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testJitOutEntryClearingBeforeMusttail [
	"C4 hybrid Pass 1 / Pass 2 invariant: every thunk in `sharedRuntimeIrWithJIT: true`
	 that loads `st->jitOutEntry` (offset 328) MUST clear it to `ptr null` strictly
	 BEFORE the indirect `musttail call ghccc i64 %je*(...)`."

	| ir gepSuffix requiredThunks checkedBlocks |
	ir := LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: true.
	gepSuffix := ' = getelementptr inbounds i8, ptr %vm, i64 '
	             , LLVMHotStateOffsets offJitOutent printString.
	requiredThunks := #(
		                  'llvmir_thunk_overflow'
		                  'llvmir_thunk_events'
		                  'llvmir_thunk_generic_s0'
		                  'llvmir_thunk_return'
		                  'llvmir_thunk_caller_return'
		                  'llvmir_thunk_arith_mixed_s0'
		                  'llvmir_thunk_call_prim'
		                  'llvmir_jit_thunk_compile'
		                  'llvmir_jit_thunk_compile_block'
		                  'llvmir_jit_prim_fallback_slow_dispatch'
	                  ).

	requiredThunks do: [ :thunkName |
		| fnIr |
		fnIr := self extractFunctionNamed: thunkName from: ir.
		self
			assert: (fnIr includesSubstring: gepSuffix)
			description: '@' , thunkName , ' must access st->jitOutEntry' ].

	checkedBlocks := 0.
	(self definedFunctionNamesIn: ir) do: [ :fnName |
		| fnIr ptrToLoadedVal clearedPtrs |
		fnIr := self extractFunctionNamed: fnName from: ir.
		ptrToLoadedVal := Dictionary new.
		clearedPtrs := Set new.
		fnIr linesDo: [ :rawLine |
			| line |
			line := rawLine trimBoth.
			(line endsWith: gepSuffix) ifTrue: [
				| ptrVar |
				ptrVar := line copyUpTo: Character space.
				ptrToLoadedVal at: ptrVar put: nil ].
			ptrToLoadedVal keys do: [ :ptrVar |
				| loadPrefix clearStmt loadedVar |
				loadPrefix := '= load ptr, ptr ' , ptrVar , ', align 8'.
				(line endsWith: loadPrefix) ifTrue: [
					ptrToLoadedVal at: ptrVar put: (line copyUpTo: Character space) ].
				clearStmt := 'store ptr null, ptr ' , ptrVar , ', align 8'.
				line = clearStmt ifTrue: [ clearedPtrs add: ptrVar ].
				loadedVar := ptrToLoadedVal at: ptrVar.
				(loadedVar notNil and: [
					 line includesSubstring: 'musttail call ghccc i64 ' , loadedVar , '(' ])
					ifTrue: [
						self
							assert: (clearedPtrs includes: ptrVar)
							description: '@' , fnName , ' must clear ' , ptrVar
								, ' to null BEFORE musttail call to ' , loadedVar.
						checkedBlocks := checkedBlocks + 1 ] ] ].
		ptrToLoadedVal keysAndValuesDo: [ :ptrVar :loadedVar |
			loadedVar notNil ifTrue: [
				self
					assert: (clearedPtrs includes: ptrVar)
					description: '@' , fnName , ' loaded ' , ptrVar , ' without clearing it' ] ] ].
	"5 resume thunks + arith_mixed_s0 + call_prim + compile + compile_block + 2 slow_dispatch arms = 11"
	self assert: checkedBlocks equals: 12
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testResumeThunkTosPassingInJitMode [

	| ir arithS0 callPrim |
	ir := LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: true.

	#( 'llvmir_thunk_overflow' 'llvmir_thunk_events' 'llvmir_thunk_generic_s0' ) do: [ :th |
		| fnIr |
		fnIr := self extractFunctionNamed: th from: ir.
		self assert: (fnIr includesSubstring:
				 'musttail call ghccc i64 %je(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 0, i64 %nm)').
		self deny: (fnIr includesSubstring: '%jtos') ].

	#( 'llvmir_thunk_return' 'llvmir_thunk_caller_return' ) do: [ :th |
		| fnIr |
		fnIr := self extractFunctionNamed: th from: ir.
		self assert: (fnIr includesSubstring:
				 'musttail call ghccc i64 %je(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %jtos, i64 %nm)') ].

	arithS0 := self extractFunctionNamed: 'llvmir_thunk_arith_mixed_s0' from: ir.
	self assert: (arithS0 includesSubstring: 'switch i32 %is_s1, label %ret_s0 [').
	self assert: (arithS0 includesSubstring: 'i32 2, label %ret_jit0').

	callPrim := self extractFunctionNamed: 'llvmir_thunk_call_prim' from: ir.
	self assert: (callPrim includesSubstring:
			 'musttail call ghccc i64 %je(ptr %vm, ptr %nip, ptr %nsp, ptr %nfp, i64 %ot, i64 %nm)')
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testOp224ExtAClosureNonInlineSafety [
	"C4 invariant: SistaV1 opcode 224 (`extA`) MUST NOT have an inline Pass 1 handler.
	 Unmapped opcodes dispatch through `@llvmir_thunk_generic_s{0,1}` -> `@llvmir_rt_generic`
	 -> `interpretGeneric`, where `LLVMInterpPreparer` loops `extABytecode` back to
	 `llvmirGenericExt` so `op 224` + `op 249` (`bc_push_full_closure`) always execute
	 atomically with `extA == 0` upon returning to Pass 1."

	| opcodeTable irNoJit irJit genS1 genS0 syntheticC preparedC |
	opcodeTable := LLVMHotStateOffsets opcodeTable.
	self deny: (opcodeTable includesKey: 224).
	self assert: (opcodeTable at: 225) equals: #( 'bc_extb_jump' 0 ).
	self assert: (opcodeTable at: 249) equals: #( 'bc_push_full_closure' 0 ).

	irNoJit := LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: false.
	irJit := LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: true.
	{ irNoJit. irJit } do: [ :ir |
		self deny: (ir includesSubstring: 'vm_h_224_').
		genS1 := self extractFunctionNamed: 'llvmir_thunk_generic_s1' from: ir.
		self assert: (genS1 includesSubstring: 'store i64 %tos, ptr %sp1, align 8').
		self assert: (genS1 includesSubstring:
				 'musttail call ghccc i64 @llvmir_thunk_generic_s0(ptr %vm, ptr %ip, ptr %sp1, ptr %fp, i64 0, i64 %method)').
		genS0 := self extractFunctionNamed: 'llvmir_thunk_generic_s0' from: ir.
		self assert: (genS0 includesSubstring:
				 'call void @llvmir_rt_generic(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %method)') ].

	"Cross-check LLVMInterpPreparer transformInterpretBody: keeps extABytecode (case 224)
	 looping to llvmirGenericExt so op 224 + op 249 execute atomically inside interpretGeneric"
	syntheticC := String lf join: #(
		'sqInt'
		'interpret(void)'
		'{'
		'	currentBytecode = byteAtPointer(++local_instructionPointer);'
		'	/* end fetchByte */'
		'	/* end fetchNextBytecode */'
		'	while (1) {'
		'		switch (currentBytecode) {'
		'		case 224:'
		'			VM_LABEL(extABytecode);'
		'			extA = (extA << 8) + byteAtPointer(++local_instructionPointer);'
		'			break;'
		'			case 225:'
		'			VM_LABEL(extBBytecode);'
		'			extB = (extB << 8) + byteAtPointer(++local_instructionPointer);'
		'			break;'
		'			case 226:'
		'			VM_LABEL(commonSendOrdinary);'
		'	/* end findNewMethodInClassTag:ifFound: */'
		'			/* begin activateNewMethod */'
		'			activateNewMethod();'
		'			break;'
		'		}'
		'	}'
		'	local_instructionPointer -= 1;'
		'	return 0;'
		'}'
	).
	preparedC := LLVMInterpPreparer transformInterpretBody: syntheticC.
	self assert: (preparedC includesSubstring: 'llvmirGenericExt:').
	self assert: (preparedC includesSubstring:
			 'VM_LABEL(extABytecode);' , String lf
			 , '			extA = (extA << 8) + byteAtPointer(++local_instructionPointer);' , String lf
			 , '			goto llvmirGenericExt;' , String lf
			 , '			case 225:')
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testSharedRuntimeIrNoJitStructureAndFunctions [

	| ir defined expectedFunctions hotPrim |
	ir := LLVMPass1SharedRuntimeEmitter sharedRuntimeIr.
	self assert: ir equals: (LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: false).
	self assert: ir size equals: 50348.
	self assert: (ir beginsWith: String lf , '; ===').
	self assert: (ir endsWith: '}' , String lf).
	self deny: (ir includesSubstring: 'define dso_local ').
	self deny: (ir includesSubstring: '@llvmir_jit_').
	self deny: (ir includesSubstring: ' alloca ').
	self deny: (ir includesSubstring: 'noreturn').
	self deny: (ir includesSubstring: 'returns_twice').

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
	) do: [ :rtName |
		self assert: (ir includesSubstring: '@' , rtName , '(') ].

	expectedFunctions := #(
		                     'llvmir_thunk_generic_s1'
		                     'llvmir_thunk_generic_s0'
		                     'llvmir_thunk_overflow'
		                     'llvmir_thunk_events'
		                     'llvmir_thunk_return'
		                     'llvmir_thunk_caller_return'
		                     'llvmir_thunk_arith_mixed_s1'
		                     'llvmir_thunk_arith_mixed_s0'
		                     'llvmir_thunk_float_box'
		                     'llvmir_thunk_marry_this_context'
		                     'llvmir_thunk_marry_for_closure'
		                     'llvmir_thunk_context_ivar'
		                     'llvmir_thunk_send_miss'
		                     'llvmir_thunk_call_prim'
		                     'llvmir_thunk_exec_method'
		                     'llvmir_cmp_true'
		                     'llvmir_cmp_false'
		                     'llvmir_activate_closure'
		                     'llvmir_closure_0'
		                     'llvmir_closure_1'
		                     'llvmir_send_hot_prim'
	                     ).
	defined := self definedFunctionNamesIn: ir.
	self assert: defined equals: expectedFunctions.
	self assertEveryMusttailImmediatelyReturnedIn: ir.

	hotPrim := self extractFunctionNamed: 'llvmir_send_hot_prim' from: ir.
	self deny: (hotPrim includesSubstring: '@llvmir_jit_resume_s1').
	self assert: (hotPrim includesSubstring: 'icmp eq i8 %cur_op1, 112').
	self assert: (hotPrim includesSubstring: 'icmp eq i8 %cur_op4, 113')
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testSharedRuntimeIrWithJitTransformationAndBridge [

	| ir defined actClosure hotPrim |
	ir := LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: true.
	self assert: ir size equals: 69250.
	self assert: (ir endsWith: '}' , String lf).
	self deny: (ir includesSubstring: ' alloca ').
	self assertEveryMusttailImmediatelyReturnedIn: ir.

	LLVMPass1SharedRuntimeEmitter jitExportedSharedFunctionNames do: [ :fn |
		self assert: (ir includesSubstring: 'define dso_local ghccc i64 @' , fn , '(').
		self deny: (ir includesSubstring: 'define internal ghccc i64 @' , fn , '(') ].

	#(
		'llvmir_thunk_send_miss'
		'llvmir_thunk_call_prim'
		'llvmir_thunk_exec_method'
		'llvmir_cmp_true'
		'llvmir_cmp_false'
		'llvmir_activate_closure'
		'llvmir_send_hot_prim'
	) do: [ :internalFn |
		self assert: (ir includesSubstring: 'define internal ghccc i64 @' , internalFn , '(') ].

	actClosure := self extractFunctionNamed: 'llvmir_activate_closure' from: ir.
	self assert: (actClosure includesSubstring:
			 '  %p_mt = getelementptr inbounds i8, ptr %vm, i64 '
			 , LLVMHotStateOffsets offJitMtbl printString).
	self assert: (actClosure includesSubstring:
			 '  %p_bcnt = getelementptr inbounds i8, ptr %vm, i64 '
			 , LLVMHotStateOffsets offBlkCnts printString).
	self assert: (actClosure includesSubstring: '@llvmir_jit_thunk_compile_block(').

	hotPrim := self extractFunctionNamed: 'llvmir_send_hot_prim' from: ir.
	self deny: (hotPrim includesSubstring: '@vm_dispatch_s1').
	self assert: (hotPrim includesSubstring: '@llvmir_jit_resume_s1(').

	defined := self definedFunctionNamesIn: ir.
	#(
		'llvmir_jit_mega_fill_aligned'
		'llvmir_jit_marry_fcl_aligned'
		'llvmir_jit_marry_ctx_aligned'
		'llvmir_jit_ctx_ivar_aligned'
		'llvmir_jit_thunk_marry_fcl_s0'
		'llvmir_jit_thunk_marry_fcl_s1'
		'llvmir_jit_thunk_marry_ctx'
		'llvmir_jit_thunk_ctx_ivar'
		'llvmir_jit_resume_s1'
		'llvmir_jit_resume_p1_s1'
		'llvmir_jit_resume_or_heal_s1'
		'llvmir_jit_thunk_return_miss'
		'llvmir_jit_thunk_compile'
		'llvmir_jit_thunk_compile_block'
		'llvmir_jit_thunk_pic_miss_impl'
		'llvmir_jit_prim_fallback_slow_dispatch'
		'llvmir_jit_callee_tierup_stub'
	) do: [ :bridgeFn |
		self assert: (defined includes: bridgeFn) ].
	self assert: defined size equals: 38.

	self
		should: [ LLVMPass1SharedRuntimeEmitter transformSharedRuntimeForJIT: '; empty' ]
		raise: Error
]

{ #category : 'tests' }
LLVMPass1SharedRuntimeTest >> testZeroRawHeapOopsAndNoHardcodedWorkspacePaths [

	| allowedLargeConstants samples |
	allowedLargeConstants := #(
		                         4194295           "0x3FFFF7 Spur64 forwarded/classIndex mask"
		                         4194303           "0x3FFFFF Spur64 classIndex mask"
		                         8388608           "0x800000 Spur64 isImmutable bit"
		                         16777216          "0x01000000 hybrid AOT tier-up step"
		                         16777217          "0x01000001 Spur64 block frame flags"
		                         536870912         "0x20000000 Spur64 isRemembered bit"
		                         2130706432        "0x7F000000 hybrid AOT 7-bit tier-up mask"
		                         72057594037927935 "0x00FFFFFFFFFFFFFF Spur64 overflow slot mask"
	                         ) asSet.
	samples := OrderedCollection
		           with: (LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: false)
		           with: (LLVMPass1SharedRuntimeEmitter sharedRuntimeIrWithJIT: true).
	self sendHelperSpecs do: [ :spec |
		#( false true ) do: [ :jit |
			#( false true ) do: [ :aot |
				samples add: (LLVMPass1SharedRuntimeEmitter
						 emitSendHelperNamed: spec first
						 fixedNargs: spec second
						 isSuper: spec third
						 jit: jit
						 aot: aot) ] ] ].

	samples do: [ :ir |
		self deny: (ir includesSubstring: '/' , 'home' , '/').
		self deny: (ir includesSubstring: '/' , 'data' , '/').
		ir linesDo: [ :ln |
			| codePart |
			codePart := (ln includes: $;)
				            ifTrue: [ ln copyUpTo: $; ]
				            ifFalse: [ ln ].
			(codePart findTokens: ' ,()[]{}=+-') do: [ :tok |
				(tok isNotEmpty and: [ tok allSatisfy: [ :c | c isDigit ] ]) ifTrue: [
					| val |
					val := tok asInteger.
					val >= 1000000 ifTrue: [
						self
							assert: (allowedLargeConstants includes: val)
							description: 'Unexpected large constant in Pass 1 shared runtime IR: ' , tok ] ] ] ] ]
]

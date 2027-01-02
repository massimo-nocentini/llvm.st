"
SUnit verification suite for `LLVMPass1JitRsbStubsEmitter`,
`LLVMPass1JitRsbArithCmpStubs`, and `LLVMPass1JitRsbCollectionClosureStubs`
across `x86_64` (`ghccc`) and `aarch64` (`preserve_nonecc`).
"
Class {
	#name : 'LLVMPass1JitRsbStubsTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers' }
LLVMPass1JitRsbStubsTest >> declaredNamesIn: irString [

	| names |
	names := OrderedCollection new.
	irString linesDo: [ :line |
		(line beginsWith: 'declare ') ifTrue: [
			| atIdx parenIdx |
			atIdx := line findString: '@'.
			self assert: atIdx > 0.
			parenIdx := line findString: '(' startingAt: atIdx.
			self assert: parenIdx > atIdx.
			names add: (line copyFrom: atIdx + 1 to: parenIdx - 1) ] ].
	^ names asArray
]

{ #category : 'helpers' }
LLVMPass1JitRsbStubsTest >> definedNamesIn: irString [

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
LLVMPass1JitRsbStubsTest >> expectedDefinedSymbols [

	^ #(
		  'llvmir_jit_prim_class'
		  'llvmir_jit_prim_as_float'
		  'llvmir_jit_prim_hash_multiply'
		  'llvmir_jit_prim_imm_as_int'
		  'llvmir_jit_prim_id_hash'
		  'llvmir_jit_prim_size'
		  'llvmir_jit_prim_clone'
		  'llvmir_jit_prim_basic_new'
		  'llvmir_jit_prim_bitxor'
		  'llvmir_jit_prim_bitand'
		  'llvmir_jit_prim_bitor'
		  'llvmir_jit_prim_bitshift'
		  'llvmir_jit_prim_add'
		  'llvmir_jit_prim_sub'
		  'llvmir_jit_prim_mul'
		  'llvmir_jit_prim_mod'
		  'llvmir_jit_prim_intdiv'
		  'llvmir_jit_prim_lt'
		  'llvmir_jit_prim_gt'
		  'llvmir_jit_prim_le'
		  'llvmir_jit_prim_ge'
		  'llvmir_jit_prim_eq'
		  'llvmir_jit_prim_ne'
		  'llvmir_jit_prim_basic_new_arg'
		  'llvmir_jit_prim_as_char'
		  'llvmir_jit_prim_smi_as_char'
		  'llvmir_jit_prim_identical'
		  'llvmir_jit_prim_not_identical'
		  'llvmir_jit_prim_at'
		  'llvmir_jit_prim_string_at'
		  'llvmir_jit_prim_object_at'
		  'llvmir_jit_prim_string_compare'
		  'llvmir_jit_prim_at_put'
		  'llvmir_jit_prim_string_at_put'
		  'llvmir_jit_prim_string_hash'
		  'llvmir_jit_prim_index_of_ascii'
		  'llvmir_jit_prim_string_replace'
		  'llvmir_jit_pic_block_0'
		  'llvmir_jit_pic_block_slow_0_impl'
		  'llvmir_jit_pic_block_1'
		  'llvmir_jit_pic_block_slow_1_impl'
		  'llvmir_jit_pic_block_2'
		  'llvmir_jit_pic_block_slow_2_impl'
		  'llvmir_jit_pic_block_0_nocs'
		  'llvmir_jit_prim_make_point'
		  'llvmir_jit_prim_truncated'
		  'llvmir_jit_prim_int_at'
		  'llvmir_jit_prim_int_at_put'
		  'llvmir_jit_prim_perform_0'
		  'llvmir_jit_prim_perform_1'
		  'llvmir_jit_prim_perform_2'
		  'llvmir_jit_prim_perform_3'
		  'llvmir_jit_prim_perform_with_args'
		  'llvmir_jit_quick_inst_var'
		  'llvmir_jit_mega_send_0'
		  'llvmir_jit_mega_miss_0_impl'
		  'llvmir_jit_mega_send_1'
		  'llvmir_jit_mega_miss_1_impl'
		  'llvmir_jit_mega_send_2'
		  'llvmir_jit_mega_miss_2_impl'
	  )
]

{ #category : 'helpers' }
LLVMPass1JitRsbStubsTest >> extractFunctionNamed: funcName from: irString [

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
	self fail: 'Missing RSB stub function ' , funcName.
	^ ''
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testAll60DefinedStubSymbolsAndOrderAcrossTargets [

	| x64Ir a64Ir x64Names a64Names expected |
	x64Ir := LLVMPass1JitRsbStubsEmitter
		         emitForArch: 'x86_64'
		         callingConvention: 'ghccc'.
	a64Ir := LLVMPass1JitRsbStubsEmitter
		         emitForArch: 'aarch64'
		         callingConvention: 'preserve_nonecc'.

	self
		assert: (LLVMPass1JitRsbStubsEmitter emitForArch: 'x86_64')
		equals: x64Ir.
	self
		assert: (LLVMPass1JitRsbStubsEmitter emitForArch: 'aarch64')
		equals: a64Ir.

	expected := self expectedDefinedSymbols.
	x64Names := self definedNamesIn: x64Ir.
	a64Names := self definedNamesIn: a64Ir.

	self assert: x64Names size equals: 60.
	self assert: x64Names asSet size equals: 60.
	self assert: x64Names equals: expected.
	self assert: a64Names equals: expected.
	self assert: (x64Ir endsWith: String lf).
	self assert: (a64Ir endsWith: String lf)
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testArithmeticBitwiseComparisonAndConversionStubs [

	#( #( 'x86_64' 'ghccc' ) #( 'aarch64' 'preserve_nonecc' ) ) do: [ :spec |
		| ir addFn subFn mulFn modFn divFn bshFn ltFn eqFn asFloat truncFn immInt asChar smiChar identFn |
		ir := LLVMPass1JitRsbStubsEmitter
			      emitForArch: spec first
			      callingConvention: spec second.

		addFn := self extractFunctionNamed: 'llvmir_jit_prim_add' from: ir.
		self assert: (addFn includesSubstring: 'call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %rcvr, i64 %a0)').
		self assert: (addFn includesSubstring: '@llvmir_jit_prim_fallback_1').

		subFn := self extractFunctionNamed: 'llvmir_jit_prim_sub' from: ir.
		self assert: (subFn includesSubstring: 'call { i64, i1 } @llvm.ssub.with.overflow.i64(i64 %rcvr, i64 %a0)').

		mulFn := self extractFunctionNamed: 'llvmir_jit_prim_mul' from: ir.
		self assert: (mulFn includesSubstring: 'mul nsw i64 %rv, %av').

		modFn := self extractFunctionNamed: 'llvmir_jit_prim_mod' from: ir.
		self assert: (modFn includesSubstring: 'urem i64 %rv, %av').

		divFn := self extractFunctionNamed: 'llvmir_jit_prim_intdiv' from: ir.
		self assert: (divFn includesSubstring: 'udiv i64 %rv, %av').

		bshFn := self extractFunctionNamed: 'llvmir_jit_prim_bitshift' from: ir.
		self assert: (bshFn includesSubstring: 'icmp sge i64 %n, -61').
		self assert: (bshFn includesSubstring: 'icmp sle i64 %n, 60').

		ltFn := self extractFunctionNamed: 'llvmir_jit_prim_lt' from: ir.
		self assert: (ltFn includesSubstring: 'icmp slt i64 %rcvr, %arg').
		self assert: (ltFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offTrue printString).
		self assert: (ltFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offFalse printString).

		eqFn := self extractFunctionNamed: 'llvmir_jit_prim_eq' from: ir.
		self assert: (eqFn includesSubstring: 'icmp eq i64 %rcvr, %arg').

		asFloat := self extractFunctionNamed: 'llvmir_jit_prim_as_float' from: ir.
		self assert: (asFloat includesSubstring: '8070450532247928832').
		self assert: (asFloat includesSubstring: '2305843009213693950').

		truncFn := self extractFunctionNamed: 'llvmir_jit_prim_truncated' from: ir.
		self assert: (truncFn includesSubstring: 'fptosi double %d to i64').

		immInt := self extractFunctionNamed: 'llvmir_jit_prim_imm_as_int' from: ir.
		self assert: (immInt includesSubstring: 'xor i64 %rcvr, 3').

		asChar := self extractFunctionNamed: 'llvmir_jit_prim_as_char' from: ir.
		self assert: (asChar includesSubstring: '1073741823').
		self assert: (asChar includesSubstring: '@llvmir_jit_prim_fallback_1').

		smiChar := self extractFunctionNamed: 'llvmir_jit_prim_smi_as_char' from: ir.
		self assert: (smiChar includesSubstring: '@llvmir_jit_prim_fallback_0').

		identFn := self extractFunctionNamed: 'llvmir_jit_prim_identical' from: ir.
		self assert: (identFn includesSubstring: '4194295') ]
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testExternalDeclarationsAndCallingConventions [

	#(
		#( 'x86_64' 'ghccc' 'preserve_nonecc' )
		#( 'aarch64' 'preserve_nonecc' 'ghccc' )
	) do: [ :spec |
		| arch cc forbiddenCc ir decls defineCount musttailCount prevLine |
		arch := spec first.
		cc := spec second.
		forbiddenCc := spec third.
		ir := LLVMPass1JitRsbStubsEmitter
			      emitForArch: arch
			      callingConvention: cc.

		self deny: (ir includesSubstring: forbiddenCc).
		self deny: (ir includesSubstring: '{{').
		self deny: (ir includesSubstring: '}}').

		decls := self declaredNamesIn: ir.
		self
			assert: decls
			equals: #(
				'llvmir_thunk_overflow'
				'llvmir_jit_prim_fallback_0'
				'llvmir_jit_prim_fallback_1'
				'llvmir_jit_prim_fallback_2'
				'llvmir_jit_prim_fallback_3'
				'llvmir_jit_prim_fallback_4'
				'llvmir_jit_pic_block_slow_0'
				'llvmir_jit_pic_block_slow_1'
				'llvmir_jit_pic_block_slow_2'
				'llvmir_jit_mega_miss_0'
				'llvmir_jit_mega_miss_1'
				'llvmir_jit_mega_miss_2'
			).

		defineCount := 0.
		musttailCount := 0.
		prevLine := ''.
		ir linesDo: [ :ln |
			| trimmed |
			trimmed := ln trimBoth.
			(ln beginsWith: 'declare ') ifTrue: [
				self assert: (ln beginsWith: 'declare ' , cc , ' i64 @') ].
			(ln beginsWith: 'define ') ifTrue: [
				defineCount := defineCount + 1.
				self assert: (ln beginsWith: 'define dso_local ' , cc , ' i64 @') ].
			(trimmed beginsWith: 'ret i64 ') ifTrue: [
				self
					assert: (prevLine includesSubstring: '= musttail call ' , cc , ' i64 ')
					description: 'Every ret i64 must follow a musttail call with ' , cc ].
			(trimmed includesSubstring: 'musttail call ') ifTrue: [
				musttailCount := musttailCount + 1.
				self assert: (trimmed includesSubstring: 'musttail call ' , cc , ' i64 ') ].
			trimmed isEmpty ifFalse: [ prevLine := trimmed ] ].
		self assert: defineCount equals: 60.
		self assert: musttailCount >= 70 ].

	self
		should: [ LLVMPass1JitRsbStubsEmitter callingConventionForArch: 'riscv64' ]
		raise: Error
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testFullBlockClosurePerformAndMegamorphicStubs [

	#( #( 'x86_64' 'ghccc' ) #( 'aarch64' 'preserve_nonecc' ) ) do: [ :spec |
		| ir blk0 blk2 blkNocs blkSlow0 perf0 perf1 perfArgs mega0 mega2 miss0 miss2 |
		ir := LLVMPass1JitRsbStubsEmitter
			      emitForArch: spec first
			      callingConvention: spec second.

		blk0 := self extractFunctionNamed: 'llvmir_jit_pic_block_0' from: ir.
		self assert: (blk0 includesSubstring: 'icmp eq i64 %c_na, 1').
		self assert: (blk0 includesSubstring: 'store i64 16777217, ptr %f8').
		self assert: (blk0 includesSubstring: 'i64 ' , LLVMHotStateOffsets offJitMtbl printString).
		self assert: (blk0 includesSubstring: 'i64 ' , LLVMHotStateOffsets offStackLimP printString).
		self assert: (blk0 includesSubstring: '@llvmir_thunk_overflow').
		self assert: (blk0 includesSubstring: '@llvmir_jit_pic_block_slow_0').

		blk2 := self extractFunctionNamed: 'llvmir_jit_pic_block_2' from: ir.
		self assert: (blk2 includesSubstring: 'icmp eq i64 %c_na, 17').
		self assert: (blk2 includesSubstring: 'store i64 16777729, ptr %f8').
		self deny: (blk2 includesSubstring: '%sp0 = getelementptr').

		blkNocs := self extractFunctionNamed: 'llvmir_jit_pic_block_0_nocs' from: ir.
		self assert: (blkNocs includesSubstring: '@llvmir_jit_prim_fallback_0').
		self deny: (blkNocs includesSubstring: '@llvmir_thunk_overflow').

		blkSlow0 := self extractFunctionNamed: 'llvmir_jit_pic_block_slow_0_impl' from: ir.
		self assert: (blkSlow0 includesSubstring: 'i64 ' , LLVMHotStateOffsets offArgcP printString).
		self assert: (blkSlow0 includesSubstring: '@llvmir_activate_closure').
		self assert: (blkSlow0 includesSubstring: 'i32 256)').

		perf0 := self extractFunctionNamed: 'llvmir_jit_prim_perform_0' from: ir.
		self assert: (perf0 includesSubstring: 'i64 ' , LLVMHotStateOffsets offMc printString).
		self assert: (perf0 includesSubstring: 'icmp ule i64 %pf, 519').
		self assert: (perf0 includesSubstring: '@llvmir_jit_prim_fallback_1').

		perf1 := self extractFunctionNamed: 'llvmir_jit_prim_perform_1' from: ir.
		self assert: (perf1 includesSubstring: 'store i64 %a1, ptr %p_sel').
		self assert: (perf1 includesSubstring: '@llvmir_jit_prim_fallback_2').

		#( 2 3 ) do: [ :n |
			| perf |
			perf := self extractFunctionNamed: 'llvmir_jit_prim_perform_' , n printString from: ir.
			self assert: (perf includesSubstring: 'or i64 %ctag, ' , (n bitShift: 32) printString).
			self assert: (perf includesSubstring: 'store i64 %a' , (n - 1) printString , ', ptr %p_d').
			self assert: (perf includesSubstring:
					 '@llvmir_jit_prim_fallback_' , (n + 1) printString) ].

		perfArgs := self extractFunctionNamed: 'llvmir_jit_prim_perform_with_args' from: ir.
		self assert: (perfArgs includesSubstring: 'i64 ' , LLVMHotStateOffsets offJitMega printString).
		self assert: (perfArgs includesSubstring: 'i64 ' , LLVMHotStateOffsets offJitScr1 printString).
		self assert: (perfArgs includesSubstring: 'i8 4, label %d4').

		mega0 := self extractFunctionNamed: 'llvmir_jit_mega_send_0' from: ir.
		self assert: (mega0 includesSubstring: 'i64 ' , LLVMHotStateOffsets offJitScr0 printString).
		self assert: (mega0 includesSubstring: 'or i64 %ctag, 0').

		mega2 := self extractFunctionNamed: 'llvmir_jit_mega_send_2' from: ir.
		self assert: (mega2 includesSubstring: 'or i64 %ctag, 8589934592').

		miss0 := self extractFunctionNamed: 'llvmir_jit_mega_miss_0_impl' from: ir.
		self assert: (miss0 includesSubstring: '%sp_m = getelementptr inbounds i64, ptr %sp, i64 -1').
		self assert: (miss0 includesSubstring: '@llvmir_jit_thunk_pic_miss_impl').

		miss2 := self extractFunctionNamed: 'llvmir_jit_mega_miss_2_impl' from: ir.
		self deny: (miss2 includesSubstring: '%sp_m') ]
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testHardwareRsbReturnInlineAsmConstraints [

	#(
		#( 'x86_64' 'ghccc' 'call void asm sideeffect "retq", "{r13},{r12},{rbx},{r14},{rsi},~{memory}"' '"{x20}' )
		#( 'aarch64' 'preserve_nonecc' 'call void asm sideeffect "ret", "{x20},{x22},{x23},{x24},{x25},~{memory}"' '"retq"' )
	) do: [ :spec |
		| ir expectedAsm forbiddenAsm lines asmCount |
		ir := LLVMPass1JitRsbStubsEmitter
			      emitForArch: spec first
			      callingConvention: spec second.
		expectedAsm := spec third.
		forbiddenAsm := spec fourth.

		self assert: (ir includesSubstring: expectedAsm).
		self deny: (ir includesSubstring: forbiddenAsm).

		lines := ir lines.
		asmCount := 0.
		1 to: lines size do: [ :idx |
			| ln |
			ln := lines at: idx.
			(ln includesSubstring: expectedAsm) ifTrue: [
				asmCount := asmCount + 1.
				self
					assert: ((lines at: idx - 2) includesSubstring: 'getelementptr inbounds i8, ptr %fp, i64 -8')
					description: 'RSB return must reload caller CompiledMethod pointer from fp - 8'.
				self
					assert: ((lines at: idx - 1) includesSubstring: '= load i64, ptr %p_cm')
					description: 'RSB return must load caller CompiledMethod oop before retq/ret'.
				self
					assert: (lines at: idx + 1)
					equals: '  unreachable' ] ].
		self assert: asmCount equals: 53 ]
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testSizeLeavesOutTheNamedVariables [
	"The number of named variables is in the class of the receiver, found by its index in the pages of the class table.
	 Without a page or a class, or with fewer slots than named variables, the primitive decides."

	#( 'x86_64' 'aarch64' ) do: [ :arch |
		| ir |
		ir := LLVMPass1JitRsbStubsEmitter emitForArch: arch.
		#( #( 5 2 #none 3 ) #( 2 2 #none 0 ) #( 300 1 #none 299 ) #( 1 2 #none nil ) #( 5 2 #page nil ) #( 5 2 #class nil ) ) do: [ :spec |
			| machine receiver nilOop roots page class |
			receiver := 16r8008.
			nilOop := 16r7020.
			roots := 16r9000.
			page := 16rA000.
			class := 16rE000.
			machine := LLVMIrMachine atBytecodeWithStack: #( 1001 ) tosInRegister: false.
			machine
				valueOf: '%rcvr' put: receiver;
				valueOf: '%callee_m' put: 16r6000;
				wordAt: receiver - 8 put: spec first + (255 bitShift: 56);
				integerAt: receiver size: 4 put: 2048 + 1000 + (3 bitShift: 24);
				integerAt: receiver + 7 size: 1 put: (spec first min: 255);
				vmFieldAt: LLVMHotStateOffsets offNil put: nilOop;
				vmFieldAt: LLVMHotStateOffsets offHiddenRoots put: roots;
				wordAt: roots + 8 + (2 * 8) put: (spec third = #page
						 ifTrue: [ nilOop ]
						 ifFalse: [ page ]);
				wordAt: page + 8 + (1000 * 8) put: (spec third = #class
						 ifTrue: [ nilOop ]
						 ifFalse: [ class ]);
				wordAt: class + 24 put: (3 bitShift: 19) + (spec second * 8) + 1;
				wordAt: 16r5000 - 8 put: 16r6000.
			machine run: (self extractFunctionNamed: 'llvmir_jit_prim_size' from: ir) lines.
			spec last
				ifNil: [ self assert: machine target equals: '@llvmir_jit_prim_fallback_0' ]
				ifNotNil: [ :size |
					self assert: machine target equals: 'unreachable'.
					self assert: machine calls last fourth equals: size * 8 + 1 ] ] ]
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testZeroRawHeapOopsDiscipline [

	| allowedLargeConstants |
	allowedLargeConstants := #(
		                         1664525             "LCG hash multiplier"
		                         4194295             "0x3FFFF7 forwarded/classIndex mask"
		                         4194303             "0x3FFFFF Spur64 classIndex mask"
		                         8388608             "0x800000 Spur64 immutable bit"
		                         16777217            "0x01000001 Spur64 0-arg block frame flags"
		                         16777473            "0x01000101 Spur64 1-arg block frame flags"
		                         16777729            "0x01000201 Spur64 2-arg block frame flags"
		                         268435455           "0x0FFFFFFF 28-bit hash mask"
		                         536870912           "0x20000000 Spur64 remembered bit"
		                         1073741823          "0x3FFFFFFF max Character codePoint"
		                         4294967296          "1 << 32 mega ctna tag"
		                         8589934592          "2 << 32 mega ctna tag"
		                         12884901888         "3 << 32 mega ctna tag"
		                         72057593513639937   "abs(clone_hdr_mask)"
		                         72057594037927935   "0x00FFFFFFFFFFFFFF Spur64 overflow slot-count mask"
		                         1152921504606846976 "1 << 60 SmallInteger maxVal + 1"
		                         2305843009213693950 "SmallFloat64 exponent range span"
		                         8070450532247928832 "SmallFloat64 exponent bias"
	                         ) asSet.

	#( #( 'x86_64' 'ghccc' ) #( 'aarch64' 'preserve_nonecc' ) ) do: [ :spec |
		| ir |
		ir := LLVMPass1JitRsbStubsEmitter
			      emitForArch: spec first
			      callingConvention: spec second.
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
							description: 'Unexpected large constant in RSB stub IR: ' , tok ] ] ] ] ]
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testHotLeafAndBlockStubsHaveZeroCAbiCalls [

	| coldOrMegaFillAllowed |
	coldOrMegaFillAllowed := #(
		                         'llvmir_jit_pic_block_slow_0_impl'
		                         'llvmir_jit_pic_block_slow_1_impl'
		                         'llvmir_jit_pic_block_slow_2_impl'
		                         'llvmir_jit_prim_perform_2'
		                         'llvmir_jit_prim_perform_3'
		                         'llvmir_jit_prim_perform_with_args'
		                         'llvmir_jit_mega_send_0'
		                         'llvmir_jit_mega_send_1'
		                         'llvmir_jit_mega_send_2'
	                         ) asSet.

	#( #( 'x86_64' 'ghccc' ) #( 'aarch64' 'preserve_nonecc' ) ) do: [ :spec |
		| ir hotZeroCCount |
		ir := LLVMPass1JitRsbStubsEmitter
			      emitForArch: spec first
			      callingConvention: spec second.
		hotZeroCCount := 0.
		self expectedDefinedSymbols do: [ :fnName |
			| fnIr |
			fnIr := self extractFunctionNamed: fnName from: ir.
			(coldOrMegaFillAllowed includes: fnName)
				ifFalse: [
					hotZeroCCount := hotZeroCCount + 1.
					fnIr linesDo: [ :ln |
						| trimmed |
						trimmed := ln trimBoth.
						((trimmed includesSubstring: 'call ') and: [
							 (trimmed includesSubstring: 'musttail call ') not ]) ifTrue: [
							| isInlineAsm isOverflowIntrinsic |
							isInlineAsm := trimmed includesSubstring: 'call void asm sideeffect '.
							isOverflowIntrinsic := (trimmed includesSubstring:
								                        '@llvm.sadd.with.overflow.i64') or: [
								                       trimmed includesSubstring:
									                       '@llvm.ssub.with.overflow.i64' ].
							self
								assert: (isInlineAsm or: [ isOverflowIntrinsic ])
								description: 'Hot RSB stub ' , fnName , ' must make zero C ABI calls: '
									, trimmed ] ] ]
				ifTrue: [
					self assert: ((fnIr includesSubstring: '@llvmir_rt_jit_prim_fallback(')
							 or: [ fnIr includesSubstring: '@llvmir_jit_mega_fill_aligned(' ]) ] ].
		self assert: hotZeroCCount equals: 51 ]
]

{ #category : 'tests' }
LLVMPass1JitRsbStubsTest >> testObjectAllocationCollectionAndStringStubs [

	#( #( 'x86_64' 'ghccc' ) #( 'aarch64' 'preserve_nonecc' ) ) do: [ :spec |
		| ir clsFn cloneFn newFn newArgFn ptFn atFn atPutFn strCmp strHash idxAscii strRepl intAt intAtPut |
		ir := LLVMPass1JitRsbStubsEmitter
			      emitForArch: spec first
			      callingConvention: spec second.

		clsFn := self extractFunctionNamed: 'llvmir_jit_prim_class' from: ir.
		self assert: (clsFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offHiddenRoots printString).
		self deny: (clsFn includesSubstring: '@llvmir_jit_prim_fallback_').

		cloneFn := self extractFunctionNamed: 'llvmir_jit_prim_clone' from: ir.
		self assert: (cloneFn includesSubstring: '-72057593513639937').
		self assert: (cloneFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offFreeStartP printString).
		self assert: (cloneFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offScavThrP printString).

		newFn := self extractFunctionNamed: 'llvmir_jit_prim_basic_new' from: ir.
		self assert: (newFn includesSubstring: '!llvm.loop !2').

		newArgFn := self extractFunctionNamed: 'llvmir_jit_prim_basic_new_arg' from: ir.
		self assert: (newArgFn includesSubstring: 'icmp ult i64 %nel, 2033').

		ptFn := self extractFunctionNamed: 'llvmir_jit_prim_make_point' from: ir.
		self assert: (ptFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offPointHdr printString).

		atFn := self extractFunctionNamed: 'llvmir_jit_prim_at' from: ir.
		self assert: (atFn includesSubstring: '72057594037927935').
		#( 'load i32, ptr %wp, align 4' 'zext i16 %h16 to i64' 'icmp ult i64 %q64, 1152921504606846976' ) do: [ :piece |
			self assert: (atFn includesSubstring: piece) ].

		atPutFn := self extractFunctionNamed: 'llvmir_jit_prim_at_put' from: ir.
		self assert: (atPutFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offSpaceMask printString).
		self assert: (atPutFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offOldMask printString).
		self assert: (atPutFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offPermStart printString).
		self assert: (atPutFn includesSubstring: 'i64 ' , LLVMHotStateOffsets offNewMask printString).
		self assert: (atPutFn includesSubstring: '@llvmir_jit_prim_fallback_2').
		"32-, 16- and 64-bit elements: SmallInteger tag, value range, store width"
		#(
			'icmp eq i64 %ivt, 1'
			'icmp ult i64 %iv, 4294967296' 'store i32 %w32, ptr %wp, align 4'
			'icmp ult i64 %iv, 65536' 'store i16 %h16, ptr %hp, align 2'
			'icmp sge i64 %val, 0' 'store i64 %iv, ptr %qp, align 8'
		) do: [ :piece |
			self assert: (atPutFn includesSubstring: piece) ].

		strCmp := self extractFunctionNamed: 'llvmir_jit_prim_string_compare' from: ir.
		self assert: (strCmp includesSubstring: 'icmp uge i64 %minl, 32').

		strHash := self extractFunctionNamed: 'llvmir_jit_prim_string_hash' from: ir.
		self assert: (strHash includesSubstring: 'mul i32 %h1, 1664525').

		idxAscii := self extractFunctionNamed: 'llvmir_jit_prim_index_of_ascii' from: ir.
		self assert: (idxAscii includesSubstring: '@llvmir_jit_prim_fallback_3').

		strRepl := self extractFunctionNamed: 'llvmir_jit_prim_string_replace' from: ir.
		self assert: (strRepl includesSubstring: 'icmp uge i64 %cnt, 64').
		self assert: (strRepl includesSubstring: '@llvmir_jit_prim_fallback_4').

		intAt := self extractFunctionNamed: 'llvmir_jit_prim_int_at' from: ir.
		self assert: (intAt includesSubstring: 'sext i32 %lv32 to i64').

		intAtPut := self extractFunctionNamed: 'llvmir_jit_prim_int_at_put' from: ir.
		self assert: (intAtPut includesSubstring: 'store i32 %v32, ptr %lp, align 4') ]
]

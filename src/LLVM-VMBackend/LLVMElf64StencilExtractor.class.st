"
Pure-Smalltalk ELF64 Copy-and-Patch JIT stencil extractor (`x86_64` and `aarch64`),
porting the former Python tool `extract_stencils.py` with zero external tool dependencies.

Parses relocatable ELF64 `.o` bytes via `LLVMElf64ObjectReader`, validates hole
symbols and rejects GOT indirection, enforces entry RSB frame safety, trims
trailing unconditional `HOLE_FALLTHROUGH` jumps (and inverts / redirects eligible
trailing conditional fallthrough branches while never trimming cold-tail
companions), optionally computes Intel Skylake/Cascade Lake 32-byte JCC-erratum
masks and full machine-code RSB / Darwin `x18` invariants directly from raw
instruction bytes, and emits a deterministic C header for `jit_pass2.inc`.
"
Class {
	#name : 'LLVMElf64StencilExtractor',
	#superclass : 'Object',
	#instVars : [
		'annotateMachineCode',
		'expectedArch',
		'lastArch',
		'lastStencilCount',
		'lastTotalBytes',
		'lastTrimmedCount'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'aarch64 decoding' }
LLVMElf64StencilExtractor class >> a64BranchInfoForWord: insn atOffset: off [
	"Decode an AArch64 PC-relative branch word at 0-based byte offset `off`.
	 Returns { kindOrNil . targetByteOffsetOrNil }."

	(insn bitAnd: 16rFC000000) = 16r14000000 ifTrue: [
		^ {
			  'B'.
			  off + ((LLVMElf64ObjectReader
				    signExtend: (insn bitAnd: 16r03FFFFFF)
				    bits: 26) bitShift: 2) } ].
	(insn bitAnd: 16rFC000000) = 16r94000000 ifTrue: [
		^ {
			  'BL'.
			  off + ((LLVMElf64ObjectReader
				    signExtend: (insn bitAnd: 16r03FFFFFF)
				    bits: 26) bitShift: 2) } ].
	(insn bitAnd: 16rFF000010) = 16r54000000 ifTrue: [
		^ {
			  'BCOND'.
			  off + ((LLVMElf64ObjectReader
				    signExtend: ((insn bitShift: -5) bitAnd: 16r7FFFF)
				    bits: 19) bitShift: 2) } ].
	(insn bitAnd: 16r7E000000) = 16r34000000 ifTrue: [
		^ {
			  'CBZ'.
			  off + ((LLVMElf64ObjectReader
				    signExtend: ((insn bitShift: -5) bitAnd: 16r7FFFF)
				    bits: 19) bitShift: 2) } ].
	(insn bitAnd: 16r7E000000) = 16r36000000 ifTrue: [
		^ {
			  'TBZ'.
			  off + ((LLVMElf64ObjectReader
				    signExtend: ((insn bitShift: -5) bitAnd: 16r3FFF)
				    bits: 14) bitShift: 2) } ].
	^ { nil. nil }
]

{ #category : 'aarch64 decoding' }
LLVMElf64StencilExtractor class >> a64GprAndSpForWord: w [
	"Return { gprSet . usesSpBoolean } for explicit GPR/SP operands of an AArch64 instruction word.
	 Fails closed with an explicit Error on unrecognized AArch64 instruction encodings."

	| gprs usesSp addGpr addGprOrSp |
	gprs := Set new.
	usesSp := false.
	addGpr := [ :r | r < 31 ifTrue: [ gprs add: r ] ].
	addGprOrSp := [ :r |
		r = 31
			ifTrue: [ usesSp := true ]
			ifFalse: [ gprs add: r ] ].

	"1. Branches, exception generation, hints/barriers, and system register transfers"
	(w bitAnd: 16r7C000000) = 16r14000000 ifTrue: [ ^ { gprs. false } ].
	(w bitAnd: 16rFF000010) = 16r54000000 ifTrue: [ ^ { gprs. false } ].
	((w bitAnd: 16r7E000000) = 16r34000000 or: [
		 (w bitAnd: 16r7E000000) = 16r36000000 ]) ifTrue: [
		addGpr value: (w bitAnd: 16r1F).
		^ { gprs. false } ].
	(w bitAnd: 16rFFFFFC1F) = 16rD65F0000 ifTrue: [
		| rn |
		rn := (w bitShift: -5) bitAnd: 16r1F.
		rn = 30 ifFalse: [ addGpr value: rn ].
		^ { gprs. false } ].
	((w bitAnd: 16rFFFFFC1F) = 16rD61F0000 or: [
		 (w bitAnd: 16rFFFFFC1F) = 16rD63F0000 ]) ifTrue: [
		addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
		^ { gprs. false } ].
	((w bitAnd: 16rFFFFF01F) = 16rD503201F or: [
		 (w bitAnd: 16rFFFFF01F) = 16rD503301F ]) ifTrue: [ ^ { gprs. false } ].
	((w bitAnd: 16rFFD00000) = 16rD5100000 or: [
		 (w bitAnd: 16rFFD80000) = 16rD5080000 ]) ifTrue: [
		addGpr value: (w bitAnd: 16r1F).
		^ { gprs. false } ].
	(w bitAnd: 16rFFE0001F) = 16rD4200000 ifTrue: [ ^ { gprs. false } ].

	"2. Data processing - immediate"
	(w bitAnd: 16r1F000000) = 16r10000000 ifTrue: [
		addGpr value: (w bitAnd: 16r1F).
		^ { gprs. false } ].
	(w bitAnd: 16r1F800000) = 16r11000000 ifTrue: [
		addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
		(w bitAnd: 16r20000000) = 0
			ifTrue: [ addGprOrSp value: (w bitAnd: 16r1F) ]
			ifFalse: [ addGpr value: (w bitAnd: 16r1F) ].
		^ { gprs. usesSp } ].
	((w bitAnd: 16r1F800000) = 16r12000000 and: [
		 (w bitAnd: 16r80400000) ~= 16r00400000 ]) ifTrue: [
		addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
		(w bitAnd: 16r60000000) ~= 16r60000000
			ifTrue: [ addGprOrSp value: (w bitAnd: 16r1F) ]
			ifFalse: [ addGpr value: (w bitAnd: 16r1F) ].
		^ { gprs. usesSp } ].
	((w bitAnd: 16r1F800000) = 16r12800000 and: [
		 (w bitAnd: 16r60000000) ~= 16r20000000 ]) ifTrue: [
		addGpr value: (w bitAnd: 16r1F).
		^ { gprs. false } ].
	((w bitAnd: 16r1F800000) = 16r13000000 and: [
		 (w bitAnd: 16r60000000) ~= 16r60000000 ]) ifTrue: [
		addGpr value: (w bitAnd: 16r1F).
		addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
		^ { gprs. false } ].
	((w bitAnd: 16r1F800000) = 16r13800000 and: [
		 (w bitAnd: 16r60200000) = 0 ]) ifTrue: [
		addGpr value: (w bitAnd: 16r1F).
		addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
		addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
		^ { gprs. false } ].

	"3. Loads and stores (including PC-relative load-literal without Rn)"
	(w bitAnd: 16r0A000000) = 16r08000000 ifTrue: [
		| isSimd |
		isSimd := (w bitAnd: 16r04000000) ~= 0.
		((w bitShift: -24) bitAnd: 16r3B) = 16r18 ifTrue: [
			(isSimd not and: [ (w bitAnd: 16rC0000000) ~= 16rC0000000 ]) ifTrue: [
				addGpr value: (w bitAnd: 16r1F) ].
			^ { gprs. false } ].
		(w bitAnd: 16r3A000000) = 16r28000000 ifTrue: [
			addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
			isSimd ifFalse: [
				addGpr value: (w bitAnd: 16r1F).
				addGpr value: ((w bitShift: -10) bitAnd: 16r1F) ].
			^ { gprs. usesSp } ].
		(w bitAnd: 16r3B000000) = 16r39000000 ifTrue: [
			addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
			(isSimd not and: [ (w bitAnd: 16rFFC00000) ~= 16rF9800000 ]) ifTrue: [
				addGpr value: (w bitAnd: 16r1F) ].
			^ { gprs. usesSp } ].
		(w bitAnd: 16r3B000000) = 16r38000000 ifTrue: [
			(w bitAnd: 16r00200000) = 0 ifTrue: [
				addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
				(isSimd not and: [ (w bitAnd: 16rFFE00C00) ~= 16rF8800000 ]) ifTrue: [
					addGpr value: (w bitAnd: 16r1F) ].
				^ { gprs. usesSp } ].
			(w bitAnd: 16r00200C00) = 16r00200800 ifTrue: [
				addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
				addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
				(isSimd not and: [ (w bitAnd: 16rFFE00C00) ~= 16rF8A00800 ]) ifTrue: [
					addGpr value: (w bitAnd: 16r1F) ].
				^ { gprs. usesSp } ].
			(isSimd not and: [ (w bitAnd: 16r00200C00) = 16r00200000 ]) ifTrue: [
				addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
				addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
				addGpr value: (w bitAnd: 16r1F).
				^ { gprs. usesSp } ] ].
		(isSimd not and: [ (w bitAnd: 16r3F000000) = 16r08000000 ]) ifTrue: [
			addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			(w bitAnd: 16r00200000) ~= 0 ifTrue: [
				addGpr value: ((w bitShift: -10) bitAnd: 16r1F) ].
			^ { gprs. usesSp } ].
		(isSimd and: [
			 (w bitAnd: 16rBF000000) = 16r0C000000 or: [
				 (w bitAnd: 16rBF000000) = 16r0D000000 ] ]) ifTrue: [
			addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
			(w bitAnd: 16r00800000) ~= 0 ifTrue: [
				addGpr value: ((w bitShift: -16) bitAnd: 16r1F) ].
			^ { gprs. usesSp } ] ].

	"4. Data processing - register"
	(w bitAnd: 16r0E000000) = 16r0A000000 ifTrue: [
		(w bitAnd: 16r1FE00000) = 16r0B200000 ifTrue: [
			addGprOrSp value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			(w bitAnd: 16r20000000) = 0
				ifTrue: [ addGprOrSp value: (w bitAnd: 16r1F) ]
				ifFalse: [ addGpr value: (w bitAnd: 16r1F) ].
			^ { gprs. usesSp } ].
		((w bitAnd: 16r1F200000) = 16r0B000000 and: [
			 (w bitAnd: 16r00C00000) ~= 16r00C00000 ]) ifTrue: [
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			^ { gprs. false } ].
		(w bitAnd: 16r1F000000) = 16r0A000000 ifTrue: [
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			^ { gprs. false } ].
		(w bitAnd: 16r5FE00000) = 16r1AC00000 ifTrue: [
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			^ { gprs. false } ].
		(w bitAnd: 16r5FE00000) = 16r5AC00000 ifTrue: [
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			^ { gprs. false } ].
		(w bitAnd: 16r1FE0FC00) = 16r1A000000 ifTrue: [
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			^ { gprs. false } ].
		(w bitAnd: 16r1FE00410) = 16r1A400000 ifTrue: [
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			(w bitAnd: 16r00000800) = 0 ifTrue: [
				addGpr value: ((w bitShift: -16) bitAnd: 16r1F) ].
			^ { gprs. false } ].
		(w bitAnd: 16r1FE00800) = 16r1A800000 ifTrue: [
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			^ { gprs. false } ].
		((w bitAnd: 16r1F000000) = 16r1B000000 and: [
			 (w bitAnd: 16r60000000) = 0 ]) ifTrue: [
			addGpr value: (w bitAnd: 16r1F).
			addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -16) bitAnd: 16r1F).
			addGpr value: ((w bitShift: -10) bitAnd: 16r1F).
			^ { gprs. false } ] ].

	"5. Data processing - scalar FP and Advanced SIMD (including FP/SIMD <-> GPR transfers)"
	(w bitAnd: 16r0E000000) = 16r0E000000 ifTrue: [
		(w bitAnd: 16r7F20FC00) = 16r1E200000 ifTrue: [
			| opcode |
			opcode := (w bitShift: -16) bitAnd: 7.
			(#( 2 3 7 ) includes: opcode)
				ifTrue: [ addGpr value: ((w bitShift: -5) bitAnd: 16r1F) ]
				ifFalse: [ addGpr value: (w bitAnd: 16r1F) ].
			^ { gprs. false } ].
		(w bitAnd: 16r7F200000) = 16r1E000000 ifTrue: [
			| rmode opcode |
			rmode := (w bitShift: -19) bitAnd: 3.
			opcode := (w bitShift: -16) bitAnd: 7.
			(rmode = 0 and: [ opcode = 2 or: [ opcode = 3 ] ]) ifTrue: [
				addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
				^ { gprs. false } ].
			(rmode = 3 and: [ opcode = 0 or: [ opcode = 1 ] ]) ifTrue: [
				addGpr value: (w bitAnd: 16r1F).
				^ { gprs. false } ].
			self error:
				'Unhandled AArch64 instruction word ' , (self formatHexWord: w) ].
		(w bitAnd: 16rFFE00400) = 16r6E000400 ifTrue: [
			^ { gprs. false } ].
		(w bitAnd: 16rBFE08400) = 16r0E000400 ifTrue: [
			| imm4 |
			imm4 := (w bitShift: -11) bitAnd: 16rF.
			(imm4 = 1 or: [ imm4 = 3 ]) ifTrue: [
				addGpr value: ((w bitShift: -5) bitAnd: 16r1F).
				^ { gprs. false } ].
			(imm4 = 5 or: [ imm4 = 7 ]) ifTrue: [
				addGpr value: (w bitAnd: 16r1F).
				^ { gprs. false } ].
			(imm4 bitAnd: 1) = 0 ifTrue: [ ^ { gprs. false } ].
			self error:
				'Unhandled AArch64 instruction word ' , (self formatHexWord: w) ].
		((w bitAnd: 16r5F207C00) = 16r1E204000
			 or: [ (w bitAnd: 16r5F203C07) = 16r1E202000
			 or: [ (w bitAnd: 16r5F201FE0) = 16r1E201000
			 or: [ (w bitAnd: 16r5F200C10) = 16r1E200400
			 or: [ (w bitAnd: 16r5F200C00) = 16r1E200800
			 or: [ (w bitAnd: 16r5F200C00) = 16r1E200C00
			 or: [ (w bitAnd: 16r5F000000) = 16r1F000000
			 or: [ (w bitAnd: 16r9E000000) = 16r0E000000
			 or: [ (w bitAnd: 16rDE000000) = 16r5E000000 ] ] ] ] ] ] ] ])
			ifTrue: [ ^ { gprs. false } ] ].

	self error:
		'Unhandled AArch64 instruction word ' , (self formatHexWord: w)
]

{ #category : 'aarch64 decoding' }
LLVMElf64StencilExtractor class >> formatHexWord: anInteger [

	| digits out |
	digits := '0123456789abcdef'.
	out := String new: 10.
	out
		at: 1 put: $0;
		at: 2 put: $x.
	0 to: 7 do: [ :i |
		| nib |
		nib := (anInteger bitShift: (7 - i) * -4) bitAnd: 16rF.
		out at: 3 + i put: (digits at: nib + 1) ].
	^ out
]

{ #category : 'aarch64 decoding' }
LLVMElf64StencilExtractor class >> a64InvertCondBranch: insn [

	((insn bitAnd: 16rFF000010) = 16r54000000 and: [
		 (insn bitAnd: 16rF) < 14 ]) ifTrue: [ ^ insn bitXor: 1 ].
	(insn bitAnd: 16r7E000000) = 16r34000000 ifTrue: [
		^ insn bitXor: (1 bitShift: 24) ].
	(insn bitAnd: 16r7E000000) = 16r36000000 ifTrue: [
		^ insn bitXor: (1 bitShift: 24) ].
	^ nil
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> coldCompanionExactNames [

	^ #(
		  'stencil_send_add_s1'
		  'stencil_send_sub_s1'
		  'stencil_send_at_s1'
		  'stencil_send_at_put_s1'
	  )
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> coldFallbackFusedNames [

	^ #(
		  'stencil_fused_add_one_s0'
		  'stencil_fused_add_one_s1'
		  'stencil_fused_sub_one_s0'
		  'stencil_fused_sub_one_s1'
		  'stencil_fused_sub_two_s0'
		  'stencil_fused_sub_two_s1'
		  'stencil_fused_add_imm_s0'
		  'stencil_fused_add_imm_s1'
		  'stencil_fused_add1_temp_store_s0'
		  'stencil_fused_sub1_temp_store_s0'
		  'stencil_fused_is_nil_jfalse_s0'
		  'stencil_fused_is_nil_jfalse_s1'
		  'stencil_fused_is_nil_jtrue_s0'
		  'stencil_fused_is_nil_jtrue_s1'
		  'stencil_fused_dup_is_nil_jfalse_s0'
		  'stencil_fused_dup_is_nil_jfalse_s1'
		  'stencil_fused_dup_is_nil_jtrue_s0'
		  'stencil_fused_dup_is_nil_jtrue_s1'
	  )
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectBytes: aByteArray [

	^ self extractFromObjectBytes: aByteArray annotateMachineCode: false
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectBytes: aByteArray annotateMachineCode: aBoolean [

	^ self
		  extractFromObjectBytes: aByteArray
		  expectedArch: nil
		  annotateMachineCode: aBoolean
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectBytes: aByteArray expectedArch: archOrNil annotateMachineCode: aBoolean [

	^ self new
		  expectedArch: archOrNil;
		  annotateMachineCode: aBoolean;
		  extractFromBytes: aByteArray
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectFile: elfObjectPath [

	^ self extractFromObjectFile: elfObjectPath annotateMachineCode: false
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectFile: elfObjectPath annotateMachineCode: aBoolean [

	^ self
		  extractFromObjectFile: elfObjectPath
		  expectedArch: nil
		  annotateMachineCode: aBoolean
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectFile: elfObjectPath expectedArch: archOrNil annotateMachineCode: aBoolean [

	| elfBytes |
	elfBytes := elfObjectPath asFileReference binaryReadStreamDo: [ :s |
		            s contents ].
	^ self
		  extractFromObjectBytes: elfBytes
		  expectedArch: archOrNil
		  annotateMachineCode: aBoolean
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectFile: elfObjectPath toHeaderFile: headerOutPath [

	^ self
		  extractFromObjectFile: elfObjectPath
		  toHeaderFile: headerOutPath
		  annotateMachineCode: false
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectFile: elfObjectPath toHeaderFile: headerOutPath annotateMachineCode: aBoolean [

	^ self
		  extractFromObjectFile: elfObjectPath
		  toHeaderFile: headerOutPath
		  expectedArch: nil
		  annotateMachineCode: aBoolean
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor class >> extractFromObjectFile: elfObjectPath toHeaderFile: headerOutPath expectedArch: archOrNil annotateMachineCode: aBoolean [

	| headerText |
	headerText := self
		              extractFromObjectFile: elfObjectPath
		              expectedArch: archOrNil
		              annotateMachineCode: aBoolean.
	LLVMGeneratedFile write: headerText to: headerOutPath.
	^ headerText
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> fusedPic0Names [

	^ #(
		  'stencil_fused_push_rcvr_send_pic_0_s0'
		  'stencil_fused_push_rcvr_send_pic_0_s1'
		  'stencil_fused_push_temp_send_pic_0_s0'
		  'stencil_fused_push_temp_send_pic_0_s1'
		  'stencil_fused_push_ivar_send_pic_0_s0'
		  'stencil_fused_push_ivar_send_pic_0_s1'
	  )
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> gotRelocTypes [
	"R_X86_64_GOTPCREL (9), R_X86_64_GOTPCRELX (41), R_X86_64_REX_GOTPCRELX (42),
	 R_AARCH64_ADR_GOT_PAGE (311), R_AARCH64_LD64_GOT_LO12_NC (312)."

	^ #( 9 41 42 311 312 )
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> holeEnumMap [

	| d |
	d := Dictionary new: 48.
	d
		at: '__vm_hole_imm0' put: 'HOLE_IMM0';
		at: '__vm_hole_imm1' put: 'HOLE_IMM1';
		at: '__vm_hole_cur_ip_off' put: 'HOLE_CUR_IP_OFF';
		at: '__vm_hole_caller_ip_off' put: 'HOLE_CALLER_IP_OFF';
		at: '__vm_hole_target_ip_off' put: 'HOLE_TARGET_IP_OFF';
		at: '__vm_hole_lit_off' put: 'HOLE_LIT_OFF';
		at: '__vm_imm_imm0' put: 'HOLE_IMM0';
		at: '__vm_imm_imm1' put: 'HOLE_IMM1';
		at: '__vm_imm_cur_ip_off' put: 'HOLE_CUR_IP_OFF';
		at: '__vm_imm_caller_ip_off' put: 'HOLE_CALLER_IP_OFF';
		at: '__vm_imm_target_ip_off' put: 'HOLE_TARGET_IP_OFF';
		at: '__vm_imm_lit_off' put: 'HOLE_LIT_OFF';
		at: '__vm_hole_pic0' put: 'HOLE_PIC0';
		at: '__vm_hole_self' put: 'HOLE_SELF';
		at: '__vm_hole_next_pc' put: 'HOLE_NEXT_PC';
		at: '__vm_hole_target' put: 'HOLE_TARGET';
		at: '__vm_hole_fallthrough' put: 'HOLE_FALLTHROUGH';
		at: '__vm_hole_cold' put: 'HOLE_COLD';
		at: '__vm_hole_thunk_generic_s0' put: 'HOLE_THUNK_GENERIC_S0';
		at: '__vm_hole_thunk_generic_s1' put: 'HOLE_THUNK_GENERIC_S1';
		at: '__vm_hole_thunk_arith_mixed_s0' put: 'HOLE_THUNK_ARITH_MIXED_S0';
		at: '__vm_hole_thunk_arith_mixed_s1' put: 'HOLE_THUNK_ARITH_MIXED_S1';
		at: '__vm_hole_thunk_float_box' put: 'HOLE_THUNK_FLOAT_BOX';
		at: '__vm_hole_thunk_marry_this_context' put: 'HOLE_THUNK_MARRY_THIS_CONTEXT';
		at: '__vm_hole_thunk_marry_for_closure' put: 'HOLE_THUNK_MARRY_FOR_CLOSURE';
		at: '__vm_hole_thunk_marry_fcl_s0' put: 'HOLE_THUNK_MARRY_FCL_S0';
		at: '__vm_hole_thunk_marry_fcl_s1' put: 'HOLE_THUNK_MARRY_FCL_S1';
		at: '__vm_hole_thunk_context_ivar' put: 'HOLE_THUNK_CONTEXT_IVAR';
		at: '__vm_hole_thunk_overflow' put: 'HOLE_THUNK_OVERFLOW';
		at: '__vm_hole_thunk_events' put: 'HOLE_THUNK_EVENTS';
		at: '__vm_hole_thunk_return' put: 'HOLE_THUNK_RETURN';
		at: '__vm_hole_thunk_caller_return' put: 'HOLE_THUNK_CALLER_RETURN';
		at: '__vm_hole_thunk_return_miss' put: 'HOLE_THUNK_RETURN_MISS';
		at: '__vm_hole_thunk_pic_miss' put: 'HOLE_THUNK_PIC_MISS';
		at: '__vm_hole_thunk_mega_send_0' put: 'HOLE_THUNK_MEGA_SEND_0';
		at: '__vm_hole_thunk_mega_send_1' put: 'HOLE_THUNK_MEGA_SEND_1';
		at: '__vm_hole_thunk_mega_send_2' put: 'HOLE_THUNK_MEGA_SEND_2';
		at: '__vm_hole_send_0' put: 'HOLE_SEND_0';
		at: '__vm_hole_send_1' put: 'HOLE_SEND_1';
		at: '__vm_hole_send_2' put: 'HOLE_SEND_2';
		at: '__vm_hole_send_dyn' put: 'HOLE_SEND_DYN';
		at: '__vm_hole_send_super' put: 'HOLE_SEND_SUPER';
		at: '__vm_hole_closure_0' put: 'HOLE_CLOSURE_0';
		at: '__vm_hole_closure_1' put: 'HOLE_CLOSURE_1'.
	^ d
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> holeKindNames [
	"Ordered LLVMIRStencilHoleKind enum names (0..37) matching the former extract_stencils.py."

	^ #(
		  'HOLE_IMM0'
		  'HOLE_IMM1'
		  'HOLE_CUR_IP_OFF'
		  'HOLE_CALLER_IP_OFF'
		  'HOLE_TARGET_IP_OFF'
		  'HOLE_LIT_OFF'
		  'HOLE_PIC0'
		  'HOLE_SELF'
		  'HOLE_NEXT_PC'
		  'HOLE_TARGET'
		  'HOLE_FALLTHROUGH'
		  'HOLE_COLD'
		  'HOLE_THUNK_GENERIC_S0'
		  'HOLE_THUNK_GENERIC_S1'
		  'HOLE_THUNK_ARITH_MIXED_S0'
		  'HOLE_THUNK_ARITH_MIXED_S1'
		  'HOLE_THUNK_FLOAT_BOX'
		  'HOLE_THUNK_MARRY_THIS_CONTEXT'
		  'HOLE_THUNK_MARRY_FOR_CLOSURE'
		  'HOLE_THUNK_MARRY_FCL_S0'
		  'HOLE_THUNK_MARRY_FCL_S1'
		  'HOLE_THUNK_CONTEXT_IVAR'
		  'HOLE_THUNK_OVERFLOW'
		  'HOLE_THUNK_EVENTS'
		  'HOLE_THUNK_RETURN'
		  'HOLE_THUNK_CALLER_RETURN'
		  'HOLE_THUNK_RETURN_MISS'
		  'HOLE_THUNK_PIC_MISS'
		  'HOLE_THUNK_MEGA_SEND_0'
		  'HOLE_THUNK_MEGA_SEND_1'
		  'HOLE_THUNK_MEGA_SEND_2'
		  'HOLE_SEND_0'
		  'HOLE_SEND_1'
		  'HOLE_SEND_2'
		  'HOLE_SEND_DYN'
		  'HOLE_SEND_SUPER'
		  'HOLE_CLOSURE_0'
		  'HOLE_CLOSURE_1'
	  )
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> inlineColdFusedNames [

	^ #(
		  'stencil_fused_add_temp_s1'
		  'stencil_fused_sub_temp_s1'
		  'stencil_fused_le_temp_jfalse_s1'
		  'stencil_fused_lt_temp_jfalse_s1'
		  'stencil_fused_le_imm_jfalse_s0'
		  'stencil_fused_le_imm_jfalse_s1'
		  'stencil_fused_lt_imm_jfalse_s0'
		  'stencil_fused_lt_imm_jfalse_s1'
		  'stencil_fused_add_temps_store_s0'
	  )
]

{ #category : 'cold companions' }
LLVMElf64StencilExtractor class >> isColdCompanionStencil: stencilName [

	^ (stencilName endsWith: '_cold')
		  or: [ (stencilName endsWith: '_cold_s0')
		  or: [ (stencilName endsWith: '_cold_s1')
		  or: [ (self coldCompanionExactNames includes: stencilName)
		  or: [ (stencilName beginsWith: 'stencil_jit_return_slow_')
		  or: [ (stencilName beginsWith: 'stencil_jit_return_block_slow_')
		  or: [ stencilName beginsWith: 'stencil_jit_cold_fallback_' ] ] ] ] ] ]
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> picColdAArch64Names [

	^ #(
		  'stencil_send_at_cold_s1'
		  'stencil_send_at_put_cold_s1'
		  'stencil_send_at_put_pop_cold_s1'
		  'stencil_send_size_cold_s0'
		  'stencil_send_size_cold_s1'
		  'stencil_send_eq_cold_s0'
		  'stencil_send_eq_cold_s1'
		  'stencil_fused_eq_jfalse_cold_s0'
		  'stencil_fused_eq_jfalse_cold_s1'
		  'stencil_fused_eq_jtrue_cold_s0'
		  'stencil_fused_eq_jtrue_cold_s1'
		  'stencil_send_ne_cold_s0'
		  'stencil_send_ne_cold_s1'
		  'stencil_fused_ne_jfalse_cold_s0'
		  'stencil_fused_ne_jfalse_cold_s1'
		  'stencil_fused_ne_jtrue_cold_s0'
		  'stencil_fused_ne_jtrue_cold_s1'
		  'stencil_send_add_cold_s1'
		  'stencil_send_sub_cold_s1'
		  'stencil_send_mul_cold_s1'
		  'stencil_fused_add_temp_cold_s1'
		  'stencil_fused_sub_temp_cold_s1'
	  )
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> relocKindEnumNames [

	^ #(
		  'RELOC_X64_IMM32'
		  'RELOC_X64_IMM32S'
		  'RELOC_X64_PC32'
		  'RELOC_X64_REL32'
		  'RELOC_X64_GOT_PC32'
		  'RELOC_X64_ABS64'
		  'RELOC_A64_JUMP26'
		  'RELOC_A64_CALL26'
		  'RELOC_A64_CONDBR19'
		  'RELOC_A64_TSTBR14'
		  'RELOC_A64_ADR_HI21'
		  'RELOC_A64_ADD_LO12'
		  'RELOC_A64_LDST8_LO12'
		  'RELOC_A64_LDST16_LO12'
		  'RELOC_A64_LDST32_LO12'
		  'RELOC_A64_LDST64_LO12'
		  'RELOC_A64_LDST128_LO12'
		  'RELOC_A64_GOT_PAGE'
		  'RELOC_A64_GOT_LO12'
		  'RELOC_A64_ABS64'
	  )
]

{ #category : 'constants' }
LLVMElf64StencilExtractor class >> relocKindMap [

	| d |
	d := Dictionary new: 24.
	d
		at: 10 put: 'RELOC_X64_IMM32';
		at: 11 put: 'RELOC_X64_IMM32S';
		at: 2 put: 'RELOC_X64_PC32';
		at: 4 put: 'RELOC_X64_REL32';
		at: 1 put: 'RELOC_X64_ABS64';
		at: 282 put: 'RELOC_A64_JUMP26';
		at: 283 put: 'RELOC_A64_CALL26';
		at: 280 put: 'RELOC_A64_CONDBR19';
		at: 279 put: 'RELOC_A64_TSTBR14';
		at: 275 put: 'RELOC_A64_ADR_HI21';
		at: 277 put: 'RELOC_A64_ADD_LO12';
		at: 278 put: 'RELOC_A64_LDST8_LO12';
		at: 284 put: 'RELOC_A64_LDST16_LO12';
		at: 285 put: 'RELOC_A64_LDST32_LO12';
		at: 286 put: 'RELOC_A64_LDST64_LO12';
		at: 299 put: 'RELOC_A64_LDST128_LO12';
		at: 257 put: 'RELOC_A64_ABS64'.
	^ d
]

{ #category : 'cold companions' }
LLVMElf64StencilExtractor class >> resolveColdCompanionName: stencilName [
	"Single source of truth mapping a hot stencil with HOLE_COLD to its cold companion stencil,
	 implemented with pure Smalltalk prefix/suffix matching (zero regexes)."

	| hasTosSuffix tosSuffix |
	(self isColdCompanionStencil: stencilName) ifTrue: [ ^ nil ].
	(stencilName beginsWith: 'stencil_jit_prologue_') ifTrue: [
		^ 'stencil_jit_prologue_cold' ].
	hasTosSuffix := (stencilName endsWith: '_s0') or: [
		                stencilName endsWith: '_s1' ].
	tosSuffix := hasTosSuffix
		             ifTrue: [
		             stencilName
			             copyFrom: stencilName size - 1
			             to: stencilName size ]
		             ifFalse: [ nil ].

	"stencil_send_pic_(special_[012]|[012n])_(s[01]|smi_s1)"
	(stencilName beginsWith: 'stencil_send_pic_') ifTrue: [
		| mid |
		mid := (stencilName endsWith: '_smi_s1')
			       ifTrue: [
				       stencilName size > 24
					       ifTrue: [
					       stencilName copyFrom: 18 to: stencilName size - 7 ]
					       ifFalse: [ nil ] ]
			       ifFalse: [
				       (hasTosSuffix and: [ stencilName size > 20 ])
					       ifTrue: [
					       stencilName copyFrom: 18 to: stencilName size - 3 ]
					       ifFalse: [ nil ] ].
		(#( 'special_0' 'special_1' 'special_2' '0' '1' '2' 'n' )
			 includes: mid) ifTrue: [
			^ 'stencil_send_pic_' , mid , '_cold' ] ].

	"stencil_send_super_pic_([012n])_s[01]"
	(hasTosSuffix and: [
		 (stencilName beginsWith: 'stencil_send_super_pic_') and: [
			 stencilName size > 26 ] ]) ifTrue: [
		| mid |
		mid := stencilName copyFrom: 24 to: stencilName size - 3.
		(#( '0' '1' '2' 'n' ) includes: mid) ifTrue: [
			^ 'stencil_send_super_pic_' , mid , '_cold' ] ].

	"stencil_(pop_store_ivar_([0-7]|u8)|store_ivar_u8|push_lit_var_([0-7]|u8))_s[01]"
	hasTosSuffix ifTrue: [
		| stem |
		stem := stencilName copyFrom: 1 to: stencilName size - 3.
		stem = 'stencil_store_ivar_u8' ifTrue: [
			^ 'stencil_jit_cold_fallback_' , tosSuffix ].
		(stem beginsWith: 'stencil_pop_store_ivar_') ifTrue: [
			| slot |
			slot := stem copyFrom: 24 to: stem size.
			(#( '0' '1' '2' '3' '4' '5' '6' '7' 'u8' ) includes: slot) ifTrue: [
				^ 'stencil_jit_cold_fallback_' , tosSuffix ] ].
		(stem beginsWith: 'stencil_push_lit_var_') ifTrue: [
			| slot |
			slot := stem copyFrom: 22 to: stem size.
			(#( '0' '1' '2' '3' '4' '5' '6' '7' 'u8' ) includes: slot) ifTrue: [
				^ 'stencil_jit_cold_fallback_' , tosSuffix ] ] ].

	(self fusedPic0Names includes: stencilName) ifTrue: [
		^ 'stencil_send_pic_0_cold' ].

	"stencil_fused_push_(ivar|temp)_ret_top_(na[012n])_s0"
	((stencilName endsWith: '_s0') and: [
		 ((stencilName beginsWith: 'stencil_fused_push_ivar_ret_top_')
			  or: [
			  stencilName beginsWith: 'stencil_fused_push_temp_ret_top_' ])
			 and: [ stencilName size > 35 ] ]) ifTrue: [
		| na |
		na := stencilName copyFrom: 33 to: stencilName size - 3.
		(#( 'na0' 'na1' 'na2' 'nan' ) includes: na) ifTrue: [
			^ 'stencil_jit_return_slow_' , na ] ].

	"(stencil_(send|fused)_.+)_fast_(s[01])"
	(((stencilName endsWith: '_fast_s0') or: [
		  stencilName endsWith: '_fast_s1' ]) and: [
		 ((stencilName beginsWith: 'stencil_send_') and: [
			  stencilName size > 21 ]) or: [
			 (stencilName beginsWith: 'stencil_fused_') and: [
				 stencilName size > 22 ] ] ]) ifTrue: [
		^ (stencilName copyFrom: 1 to: stencilName size - 8) , '_cold_'
		  , tosSuffix ].

	"stencil_return_(rcvr|true|false|nil|top)_(na[012n])_(s[01])
	 and stencil_return_(nil|top)_block_(na[012n])_(s[01])"
	(hasTosSuffix and: [
		 (stencilName beginsWith: 'stencil_return_') and: [
			 stencilName size > 21 and: [
				 (stencilName at: stencilName size - 6) = $_ ] ] ]) ifTrue: [
		| na kind |
		na := stencilName
			      copyFrom: stencilName size - 5
			      to: stencilName size - 3.
		kind := stencilName copyFrom: 16 to: stencilName size - 7.
		(#( 'na0' 'na1' 'na2' 'nan' ) includes: na) ifTrue: [
			(#( 'rcvr' 'true' 'false' 'nil' 'top' ) includes: kind) ifTrue: [
				^ (kind = 'top' and: [ tosSuffix = 's1' ])
					  ifTrue: [ 'stencil_jit_return_slow_s1_' , na ]
					  ifFalse: [ 'stencil_jit_return_slow_' , na ] ].
			(#( 'nil_block' 'top_block' ) includes: kind) ifTrue: [
				^ (kind = 'top_block' and: [ tosSuffix = 's1' ])
					  ifTrue: [ 'stencil_jit_return_block_slow_s1_' , na ]
					  ifFalse: [ 'stencil_jit_return_block_slow_' , na ] ] ] ].

	(self inlineColdFusedNames includes: stencilName) ifTrue: [
		^ (stencilName copyFrom: 1 to: stencilName size - 3) , '_cold_'
		  , tosSuffix ].

	(self coldFallbackFusedNames includes: stencilName) ifTrue: [
		^ 'stencil_jit_cold_fallback_' , tosSuffix ].

	^ nil
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor class >> x64ModRMOneByteOpcodes [

	^ #(
		  16r00 16r01 16r02 16r03 16r08 16r09 16r0A 16r0B
		  16r10 16r11 16r12 16r13 16r18 16r19 16r1A 16r1B
		  16r20 16r21 16r22 16r23 16r28 16r29 16r2A 16r2B
		  16r30 16r31 16r32 16r33 16r38 16r39 16r3A 16r3B
		  16r63 16r69 16r6B
		  16r80 16r81 16r83 16r84 16r85 16r86 16r87
		  16r88 16r89 16r8A 16r8B 16r8C 16r8D 16r8E 16r8F
		  16rC0 16rC1 16rC6 16rC7
		  16rD0 16rD1 16rD2 16rD3
		  16rF6 16rF7 16rFE 16rFF
	  )
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor class >> x64ModRMThreeByte0F38Opcodes [

	^ #(
		  16r00 16r01 16r02 16r03 16r04 16r05 16r06 16r07 16r08 16r09 16r0A 16r0B
		  16r17 16r1C 16r1D 16r1E
		  16r20 16r21 16r22 16r23 16r24 16r25 16r28 16r29 16r2A 16r2B
		  16r30 16r31 16r32 16r33 16r34 16r35 16r37 16r38 16r39 16r3A 16r3B 16r3C 16r3D 16r3E 16r3F
		  16r40
	  )
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor class >> x64ModRMThreeByte0F3AOpcodes [

	^ #(
		  16r08 16r09 16r0A 16r0B 16r0C 16r0D 16r0E 16r0F
		  16r14 16r15 16r16 16r17
		  16r20 16r21 16r22
	  )
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor class >> x64ModRMTwoByteOpcodes [

	^ #(
		  16r10 16r11 16r12 16r13 16r14 16r15 16r16 16r17
		  16r18 16r19 16r1A 16r1B 16r1C 16r1D 16r1E 16r1F
		  16r28 16r29 16r2A 16r2C 16r2D 16r2E 16r2F
		  16r40 16r41 16r42 16r43 16r44 16r45 16r46 16r47
		  16r48 16r49 16r4A 16r4B 16r4C 16r4D 16r4E 16r4F
		  16r50 16r51 16r52 16r53 16r54 16r55 16r56 16r57
		  16r58 16r59 16r5A 16r5B 16r5C 16r5D 16r5E 16r5F
		  16r60 16r61 16r62 16r63 16r64 16r65 16r66 16r67
		  16r68 16r69 16r6A 16r6B 16r6C 16r6D 16r6E 16r6F
		  16r70 16r71 16r72 16r73 16r74 16r75 16r76 16r7C 16r7D 16r7E 16r7F
		  16r90 16r91 16r92 16r93 16r94 16r95 16r96 16r97
		  16r98 16r99 16r9A 16r9B 16r9C 16r9D 16r9E 16r9F
		  16rA3 16rA4 16rA5 16rAB 16rAC 16rAD 16rAF
		  16rB0 16rB1 16rB3 16rB6 16rB7 16rB8 16rBA 16rBB 16rBC 16rBD 16rBE 16rBF
		  16rC0 16rC1 16rC2 16rC4 16rC5 16rC6
		  16rD0 16rD1 16rD2 16rD3 16rD4 16rD5 16rD6 16rD7
		  16rD8 16rD9 16rDA 16rDB 16rDC 16rDD 16rDE 16rDF
		  16rE0 16rE1 16rE2 16rE3 16rE4 16rE5 16rE6 16rE7
		  16rE8 16rE9 16rEA 16rEB 16rEC 16rED 16rEE 16rEF
		  16rF1 16rF2 16rF3 16rF4 16rF5 16rF6 16rF7 16rF8
		  16rF9 16rFA 16rFB 16rFC 16rFD 16rFE
	  )
]

{ #category : 'machine-code verification' }
LLVMElf64StencilExtractor >> annotateA64Stencil: stencilDict [
	"Pure-Smalltalk AArch64 RSB / sp / x30 / x29 / Darwin x18 safety verifier."

	| curName code sz isPic isRet strIdxs ldrIdxs blrIdxs firstCond words |
	curName := stencilDict at: #name.
	code := stencilDict at: #code.
	sz := code size.
	isPic := (curName beginsWith: 'stencil_send_pic')
		         or: [
			         ((curName beginsWith: 'stencil_send_super_pic_')
				          and: [
					          curName size = 27
						          and: [
							          (#( $0 $1 $2 $n ) includes: (curName at: 24))
								          and: [
									          (curName endsWith: '_s0') or: [
										          curName endsWith: '_s1' ] ] ] ])
				         or: [
					         (curName beginsWith:
						          'stencil_fused_push_rcvr_send_pic')
						         or: [
							         (curName beginsWith:
								          'stencil_fused_push_temp_send_pic')
								         or: [
									         (curName beginsWith:
										          'stencil_fused_push_ivar_send_pic')
										         or: [
										         self class picColdAArch64Names
											         includes: curName ] ] ] ] ].
	isRet := (curName beginsWith: 'stencil_return_') or: [
		         curName includesSubstring: '_ret_top' ].
	strIdxs := OrderedCollection new.
	ldrIdxs := OrderedCollection new.
	blrIdxs := OrderedCollection new.
	firstCond := nil.
	words := OrderedCollection new: sz // 4.
	0 to: sz - 4 by: 4 do: [ :off |
		words add: {
				off.
				(LLVMElf64ObjectReader uint32LEFrom: code at: off) } ].
	words withIndexDo: [ :pair :idx1 |
		| idx addr w regInfo gprs usesSp brKind isBl isBlr |
		idx := idx1 - 1.
		addr := pair first.
		w := pair second.
		regInfo := self class a64GprAndSpForWord: w.
		gprs := regInfo first.
		usesSp := regInfo second.
		(gprs includes: 18) ifTrue: [
			self error:
				'Darwin x18 safety violation in AArch64 stencil ''' , curName , '''' ].
		(gprs includes: 29) ifTrue: [
			self error:
				'AArch64 x29 frame-pointer violation in stencil ''' , curName , '''' ].
		(isRet not and: [ (w bitAnd: 16rFFFFFC1F) = 16rD65F0000 ]) ifTrue: [
			self error:
				'RSB safety violation: non-return AArch64 stencil ''' , curName
				, ''' executes ret' ].
		brKind := (self class a64BranchInfoForWord: w atOffset: addr) first.
		(firstCond isNil and: [
			 #( 'BCOND' 'CBZ' 'TBZ' ) includes: brKind ]) ifTrue: [
			firstCond := idx ].
		isBl := (w bitAnd: 16rFC000000) = 16r94000000.
		isBlr := (w bitAnd: 16rFFFFFC1F) = 16rD63F0000.
		isPic
			ifFalse: [
				(isBl or: [ isBlr ]) ifTrue: [
					self error:
						'RSB safety violation: non-send_pic AArch64 stencil '''
						, curName , ''' executes bl/blr' ].
				(gprs includes: 30) ifTrue: [
					self error:
						'RSB safety violation: non-send_pic AArch64 stencil '''
						, curName , ''' touches x30' ].
				(usesSp and: [
					 ((w bitAnd: 16rFFFFFFE0) = 16r910003E0 and: [
						  (w bitAnd: 16r1F) < 31 ]) not ]) ifTrue: [
					self error:
						'RSB safety violation: non-send_pic AArch64 stencil '''
						, curName , ''' mutates sp' ] ]
			ifTrue: [
				isBl ifTrue: [
					self error:
						'RSB safety violation: send_pic AArch64 stencil '''
						, curName , ''' uses bl' ].
				isBlr
					ifTrue: [
						w = 16rD63F0200 ifFalse: [
							self error:
								'RSB safety violation: send_pic AArch64 stencil '''
								, curName , ''' blr must use x16' ].
						blrIdxs add: idx ]
					ifFalse: [
						w = 16rF81F0FFE
							ifTrue: [ strIdxs add: idx ]
							ifFalse: [
								w = 16rF84107FE
									ifTrue: [ ldrIdxs add: idx ]
									ifFalse: [
										(usesSp or: [ gprs includes: 30 ]) ifTrue: [
											self error:
												'RSB safety violation: unexpected sp/x30 touch in AArch64 send_pic stencil '''
												, curName , '''' ] ] ] ] ] ].
	isPic ifTrue: [
		| sIdx bIdx lIdx sAddr lAddr coldOffs |
		(blrIdxs size = 1 and: [ strIdxs size = 1 and: [ ldrIdxs size = 1 ] ])
			ifFalse: [
				self error:
					'RSB safety violation in AArch64 stencil ''' , curName
					, ''': expected exactly 1 str_x30 / blr / ldr_x30' ].
		sIdx := strIdxs first.
		bIdx := blrIdxs first.
		lIdx := ldrIdxs first.
		(sIdx < bIdx and: [ lIdx = (bIdx + 1) ]) ifFalse: [
			self error:
				'RSB safety violation in AArch64 stencil ''' , curName
				, ''': expected str_x30 < blr and ldr_x30 == blr+1' ].
		sAddr := (words at: sIdx + 1) first.
		lAddr := (words at: lIdx + 1) first.
		(firstCond isNil or: [ sIdx <= firstCond ]) ifTrue: [
			self error:
				'RSB shrink-wrap violation in AArch64 stencil ''' , curName
				, ''': str x30 is not strictly after PIC check branch' ].
		coldOffs := ((stencilDict at: #relocs)
			             select: [ :r | (r at: #hole) = 'HOLE_COLD' ]
			             thenCollect: [ :r | r at: #offset ]) asSet.
		(coldOffs anySatisfy: [ :off | off >= sAddr ]) ifTrue: [
			self error:
				'RSB shrink-wrap violation in AArch64 stencil ''' , curName
				, ''': HOLE_COLD branch at/after str x30' ].
		sIdx + 1 to: lIdx + 1 do: [ :wi |
			| brk |
			brk := (self class
				        a64BranchInfoForWord: (words at: wi) second
				        atOffset: (words at: wi) first) first.
			(#( 'B' 'BCOND' 'CBZ' 'TBZ' ) includes: brk) ifTrue: [
				self error:
					'RSB shrink-wrap violation in AArch64 stencil ''' , curName
					, ''': branch inside [str x30..ldr x30]' ] ].
		((curName endsWith: '_cold') or: [
			 curName includesSubstring: '_cold_s' ])
			ifFalse: [
				(coldOffs anySatisfy: [ :off | off < sAddr ]) ifFalse: [
					self error:
						'RSB shrink-wrap violation in hot AArch64 stencil '''
						, curName
						, ''': missing HOLE_COLD miss branch before str x30' ].
				lAddr + 4 = sz ifFalse: [
					self error:
						'RSB ReturnMap violation in hot AArch64 stencil '''
						, curName , ''': ldr x30 is not final instruction' ] ]
			ifTrue: [
				| hasMiss |
				hasMiss := false.
				1 to: sIdx do: [ :wi |
					| info brk tgt |
					info := self class
						        a64BranchInfoForWord: (words at: wi) second
						        atOffset: (words at: wi) first.
					brk := info first.
					tgt := info second.
					(#( 'BCOND' 'CBZ' 'TBZ' ) includes: brk) ifTrue: [
						tgt > lAddr ifTrue: [ hasMiss := true ].
						(tgt < sAddr and: [
							 words anySatisfy: [ :p2 |
								 | a2 w2 |
								 a2 := p2 first.
								 w2 := p2 second.
								 a2 >= tgt and: [
									 a2 < sAddr and: [
										 (self class
											  a64BranchInfoForWord: w2
											  atOffset: a2) first = 'B' or: [
											 (w2 bitAnd: 16rFFFFFC1F) = 16rD61F0000 ] ] ] ] ])
							ifTrue: [ hasMiss := true ] ] ].
				hasMiss ifFalse: [
					self error:
						'RSB shrink-wrap violation in cold AArch64 stencil '''
						, curName
						, ''': missing miss/fallback branch before str x30' ] ] ]
]

{ #category : 'accessing' }
LLVMElf64StencilExtractor >> annotateMachineCode [

	^ annotateMachineCode
]

{ #category : 'accessing' }
LLVMElf64StencilExtractor >> annotateMachineCode: aBoolean [

	annotateMachineCode := aBoolean
]

{ #category : 'machine-code verification' }
LLVMElf64StencilExtractor >> annotateStencils: stencils forArch: arch eMachine: eMachine [

	annotateMachineCode ifFalse: [ ^ self ].
	(arch = 'x86_64' and: [ eMachine = LLVMElf64ObjectReader emX8664 ])
		ifTrue: [
			stencils do: [ :st | self annotateX64Stencil: st ].
			^ self ].
	(arch = 'aarch64' and: [ eMachine = LLVMElf64ObjectReader emAArch64 ])
		ifTrue: [ stencils do: [ :st | self annotateA64Stencil: st ] ]
]

{ #category : 'machine-code verification' }
LLVMElf64StencilExtractor >> annotateX64Stencil: stencilDict [
	"Pure-Smalltalk Intel Skylake/Cascade Lake 32-byte JCC-erratum mask computer
	 and full-instruction zero-%rsp-mutation RSB safety verifier."

	| code n pos mask prevAddr prevCat |
	code := stencilDict at: #code.
	n := code size.
	pos := 0.
	mask := 0.
	prevAddr := 0.
	prevCat := nil.
	[ pos < n ] whileTrue: [
		| decoded len cat rspBad |
		decoded := self decodeX64InsnIn: code at: pos.
		len := decoded first.
		pos + len > n ifTrue: [
			self error:
				'Truncated x86-64 instruction in stencil '''
				, (stencilDict at: #name) , ''' at byte +' , pos printString ].
		cat := decoded second.
		rspBad := decoded third.
		rspBad ifTrue: [
			self error:
				'RSB safety violation in x86-64 stencil '''
				, (stencilDict at: #name) , ''' at byte +' , pos printString ].
		(#( #jmpDirect #jccOrJmpInd #callOrRet ) includes: cat) ifTrue: [
			| start end |
			start := (cat = #jccOrJmpInd and: [ prevCat = #fusible ])
				         ifTrue: [ prevAddr ]
				         ifFalse: [ pos ].
			end := pos + len.
			0 to: 31 do: [ :align |
				| a b |
				a := align + start.
				b := align + end.
				((b bitAnd: 31) = 0 or: [
					 (a bitShift: -5) ~= ((b - 1) bitShift: -5) ]) ifTrue: [
					mask := mask bitOr: (1 bitShift: align) ] ] ].
		prevAddr := pos.
		prevCat := cat.
		pos := pos + len ].
	stencilDict at: #jccBadMask put: mask
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor >> decodeX64InsnIn: code at: start [
	"Decode one x86-64 instruction at 0-based offset `start` in `code`.
	 Returns { byteLength . categorySymbol . rspViolationBoolean }."

	| prefixes p n has66 hasF2 hasF3 rex rexW rexR rexX rexB op modrmInfo mod reg rm memRsp isByteOp immSz regTouchesRsp rmTouchesRsp hasRegField rspBad cat |
	prefixes := self scanX64PrefixesIn: code at: start.
	p := prefixes first.
	has66 := prefixes second.
	hasF2 := prefixes third.
	hasF3 := prefixes fourth.
	rex := prefixes fifth.
	n := code size.
	p >= n ifTrue: [
		self error: 'Truncated x86-64 instruction prefix at +' , start printString ].
	rexW := (rex bitAnd: 8) ~= 0.
	rexR := (rex bitAnd: 4) ~= 0.
	rexX := (rex bitAnd: 2) ~= 0.
	rexB := (rex bitAnd: 1) ~= 0.
	op := code at: p + 1.
	p := p + 1.

	op = 16r0F ifTrue: [
		^ self
			  decodeX64TwoByteInsnIn: code
			  start: start
			  at: p
			  hasF2: hasF2
			  hasF3: hasF3
			  rex: rex ].

	(op between: 16r50 and: 16r5F) ifTrue: [
		^ { (p - start). #other. true } ].
	((op between: 16r70 and: 16r7F) or: [ op = 16rE3 ]) ifTrue: [
		^ { (p + 1 - start). #jccOrJmpInd. false } ].
	op = 16rEB ifTrue: [ ^ { (p + 1 - start). #jmpDirect. false } ].
	op = 16rE9 ifTrue: [ ^ { (p + 4 - start). #jmpDirect. false } ].
	op = 16rE8 ifTrue: [ ^ { (p + 4 - start). #callOrRet. false } ].
	(op = 16rC3 or: [ op = 16rCB ]) ifTrue: [
		^ { (p - start). #callOrRet. false } ].
	(op = 16rC2 or: [ op = 16rCA ]) ifTrue: [
		^ { (p + 2 - start). #callOrRet. false } ].
	op = 16rC9 ifTrue: [ ^ { (p - start). #other. true } ].
	op = 16rC8 ifTrue: [ ^ { (p + 3 - start). #other. true } ].
	(#( 16r90 16r98 16r99 16r9E 16r9F 16rCC 16rF4 16rF8 16rF9 16rFC 16rFD )
		 includes: op) ifTrue: [ ^ { (p - start). #other. false } ].
	(op between: 16r91 and: 16r97) ifTrue: [
		^ {
			  (p - start).
			  #other.
			  ((op bitAnd: 7) bitOr: (rexB ifTrue: [ 8 ] ifFalse: [ 0 ])) = 4 } ].
	(op between: 16rB0 and: 16rB7) ifTrue: [
		^ {
			  (p + 1 - start).
			  #other.
			  (rex ~= 0 and: [ (op bitAnd: 7) = 4 and: [ rexB not ] ]) } ].
	(op between: 16rB8 and: 16rBF) ifTrue: [
		immSz := rexW
			         ifTrue: [ 8 ]
			         ifFalse: [ has66 ifTrue: [ 2 ] ifFalse: [ 4 ] ].
		^ {
			  (p + immSz - start).
			  #other.
			  ((op bitAnd: 7) bitOr: (rexB ifTrue: [ 8 ] ifFalse: [ 0 ])) = 4 } ].
	(#( 16r04 16r24 16r2C 16r3C 16rA8 ) includes: op) ifTrue: [
		^ { (p + 1 - start). #fusible. false } ].
	(#( 16r0C 16r14 16r1C 16r34 16r6A ) includes: op) ifTrue: [
		^ { (p + 1 - start). #other. (op = 16r6A) } ].
	(#( 16r05 16r25 16r2D 16r3D 16rA9 ) includes: op) ifTrue: [
		immSz := (has66 and: [ rexW not ]) ifTrue: [ 2 ] ifFalse: [ 4 ].
		^ { (p + immSz - start). #fusible. false } ].
	(#( 16r0D 16r15 16r1D 16r35 16r68 ) includes: op) ifTrue: [
		immSz := (has66 and: [ rexW not ]) ifTrue: [ 2 ] ifFalse: [ 4 ].
		^ { (p + immSz - start). #other. (op = 16r68) } ].

	(self class x64ModRMOneByteOpcodes includes: op) ifFalse: [
		self error:
			'Unhandled x86-64 opcode ' , (self formatHexByte: op)
			, ' at +' , start printString ].
	modrmInfo := self
		             decodeX64ModRMIn: code
		             at: p
		             rexB: rexB
		             rexX: rexX.
	p := modrmInfo first.
	mod := modrmInfo second.
	reg := modrmInfo third.
	rm := modrmInfo fourth.
	memRsp := modrmInfo at: 5.

	isByteOp := #(
		            16r00 16r02 16r08 16r0A 16r10 16r12 16r18 16r1A
		            16r20 16r22 16r28 16r2A 16r30 16r32 16r38 16r3A
		            16r80 16r84 16r86 16r88 16r8A 16rC0 16rC6 16rD0
		            16rD2 16rF6 16rFE
	            ) includes: op.
	immSz := 0.
	(#( 16r6B 16r80 16r83 16rC0 16rC1 16rC6 ) includes: op)
		ifTrue: [ immSz := 1 ]
		ifFalse: [
			(#( 16r69 16r81 16rC7 ) includes: op)
				ifTrue: [
					immSz := (has66 and: [ rexW not ])
						         ifTrue: [ 2 ]
						         ifFalse: [ 4 ] ]
				ifFalse: [
					(op = 16rF6 and: [ reg <= 1 ])
						ifTrue: [ immSz := 1 ]
						ifFalse: [
							(op = 16rF7 and: [ reg <= 1 ]) ifTrue: [
								immSz := (has66 and: [ rexW not ])
									         ifTrue: [ 2 ]
									         ifFalse: [ 4 ] ] ] ] ].
	p := p + immSz.
	p > n ifTrue: [
		self error: 'Truncated x86-64 immediate at +' , start printString ].

	regTouchesRsp := ((reg bitOr: (rexR ifTrue: [ 8 ] ifFalse: [ 0 ])) = 4)
		                 and: [ isByteOp not or: [ rex ~= 0 ] ].
	rmTouchesRsp := mod = 3 and: [
		                ((rm bitOr: (rexB ifTrue: [ 8 ] ifFalse: [ 0 ])) = 4)
			                and: [ isByteOp not or: [ rex ~= 0 ] ] ].
	hasRegField := (#(
		                 16r80 16r81 16r83 16r8F 16rC0 16rC1 16rC6 16rC7
		                 16rD0 16rD1 16rD2 16rD3 16rF6 16rF7 16rFE 16rFF
	                 ) includes: op) not.
	rspBad := memRsp
		          or: [
			          rmTouchesRsp
				          or: [
					          (hasRegField and: [ regTouchesRsp ])
						          or: [
						          op = 16r8F or: [ op = 16rFF and: [ reg = 6 ] ] ] ] ].
	(op = 16r89 and: [
		 rexW and: [
			 rexR not and: [
				 reg = 4 and: [ memRsp not and: [ rmTouchesRsp not ] ] ] ] ])
		ifTrue: [ rspBad := false ].
	(op = 16r8B and: [
		 rexW and: [
			 mod = 3 and: [
				 rmTouchesRsp and: [ regTouchesRsp not and: [ memRsp not ] ] ] ] ])
		ifTrue: [ rspBad := false ].

	cat := #other.
	(#( 16r00 16r01 16r02 16r03 16r20 16r21 16r22 16r23 16r28 16r29 16r2A
	    16r2B 16r38 16r39 16r3A 16r3B 16r84 16r85 ) includes: op)
		ifTrue: [ cat := #fusible ]
		ifFalse: [
			((#( 16r80 16r81 16r83 ) includes: op) and: [
				 #( 0 4 5 7 ) includes: reg ])
				ifTrue: [ cat := #fusible ]
				ifFalse: [
					((op = 16rF6 or: [ op = 16rF7 or: [ op = 16rFE ] ])
						 and: [ reg <= 1 ])
						ifTrue: [ cat := #fusible ]
						ifFalse: [
							op = 16rFF ifTrue: [
								reg <= 1 ifTrue: [ cat := #fusible ].
								(reg = 2 or: [ reg = 3 ]) ifTrue: [ cat := #callOrRet ].
								(reg = 4 or: [ reg = 5 ]) ifTrue: [
									cat := #jccOrJmpInd ] ] ] ] ].
	^ { (p - start). cat. rspBad }
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor >> decodeX64TwoByteInsnIn: code start: start at: pos0 hasF2: hasF2 hasF3: hasF3 rex: rex [
	"Decode a 0x0F two-byte or 0x0F 0x38 / 0x0F 0x3A three-byte x86-64 instruction."

	| p n rexR rexX rexB op2 modrmInfo mod reg rm memRsp regFull rmFull rspBad cat |
	p := pos0.
	n := code size.
	p >= n ifTrue: [
		self error: 'Truncated x86-64 0x0F opcode at +' , start printString ].
	rexR := (rex bitAnd: 4) ~= 0.
	rexX := (rex bitAnd: 2) ~= 0.
	rexB := (rex bitAnd: 1) ~= 0.
	op2 := code at: p + 1.
	p := p + 1.
	(op2 between: 16r80 and: 16r8F) ifTrue: [
		p + 4 > n ifTrue: [
			self error: 'Truncated x86-64 0x0F Jcc rel32 at +' , start printString ].
		^ { (p + 4 - start). #jccOrJmpInd. false } ].
	(#( 16r05 16r0B 16r31 16rA2 ) includes: op2) ifTrue: [
		^ { (p - start). #other. false } ].
	(op2 between: 16rC8 and: 16rCF) ifTrue: [
		^ {
			  (p - start).
			  #other.
			  ((op2 bitAnd: 7) bitOr: (rexB ifTrue: [ 8 ] ifFalse: [ 0 ])) = 4 } ].
	op2 = 16r38 ifTrue: [
		| op3 |
		p >= n ifTrue: [
			self error: 'Truncated x86-64 0x0F 0x38 opcode at +' , start printString ].
		op3 := code at: p + 1.
		p := p + 1.
		(self class x64ModRMThreeByte0F38Opcodes includes: op3) ifFalse: [
			self error:
				'Unhandled x86-64 three-byte opcode 0x0f 0x38 '
				, (self formatHexByte: op3) , ' at +' , start printString ].
		modrmInfo := self
			             decodeX64ModRMIn: code
			             at: p
			             rexB: rexB
			             rexX: rexX.
		^ { (modrmInfo first - start). #other. (modrmInfo at: 5) } ].
	op2 = 16r3A ifTrue: [
		| op3 nextPos gprTouch |
		p >= n ifTrue: [
			self error: 'Truncated x86-64 0x0F 0x3A opcode at +' , start printString ].
		op3 := code at: p + 1.
		p := p + 1.
		(self class x64ModRMThreeByte0F3AOpcodes includes: op3) ifFalse: [
			self error:
				'Unhandled x86-64 three-byte opcode 0x0f 0x3a '
				, (self formatHexByte: op3) , ' at +' , start printString ].
		modrmInfo := self
			             decodeX64ModRMIn: code
			             at: p
			             rexB: rexB
			             rexX: rexX.
		nextPos := modrmInfo first + 1.
		nextPos > n ifTrue: [
			self error:
				'Truncated x86-64 0x0F 0x3A immediate at +' , start printString ].
		"0F 3A 14..17 (pextrb/w/d/q, extractps) and 20/22 (pinsrb, pinsrd/q) touch GPR r/m when mod=3;
		 0F 3A 21 (insertps xmm, xmm/m32, imm8) and 08..0F have XMM register operands only."
		gprTouch := ((op3 between: 16r14 and: 16r17) or: [
			             op3 = 16r20 or: [ op3 = 16r22 ] ])
			            and: [
				            modrmInfo second = 3 and: [
					            ((modrmInfo fourth) bitOr:
						             (rexB ifTrue: [ 8 ] ifFalse: [ 0 ])) = 4 ] ].
		^ { (nextPos - start). #other. ((modrmInfo at: 5) or: [ gprTouch ]) } ].
	(self class x64ModRMTwoByteOpcodes includes: op2) ifFalse: [
		self error:
			'Unhandled x86-64 two-byte opcode 0x0f '
			, (self formatHexByte: op2) , ' at +' , start printString ].
	modrmInfo := self
		             decodeX64ModRMIn: code
		             at: p
		             rexB: rexB
		             rexX: rexX.
	p := modrmInfo first.
	mod := modrmInfo second.
	reg := modrmInfo third.
	rm := modrmInfo fourth.
	memRsp := modrmInfo at: 5.
	(#( 16r70 16r71 16r72 16r73 16rA4 16rAC 16rBA 16rC2 16rC4 16rC5 16rC6 )
		 includes: op2) ifTrue: [
		p := p + 1.
		p > n ifTrue: [
			self error:
				'Truncated x86-64 0x0F immediate at +' , start printString ] ].
	cat := (#( 16r58 16r5C 16rC2 ) includes: op2)
		       ifTrue: [ #fusible ]
		       ifFalse: [ #other ].
	regFull := reg bitOr: (rexR ifTrue: [ 8 ] ifFalse: [ 0 ]).
	rmFull := rm bitOr: (rexB ifTrue: [ 8 ] ifFalse: [ 0 ]).
	rspBad := memRsp.
	((op2 between: 16r40 and: 16r4F) or: [
		 #( 16rA3 16rA4 16rA5 16rAB 16rAC 16rAD 16rAF 16rB3 16rB7 16rB8
		    16rBB 16rBC 16rBD 16rBF 16rC1 ) includes: op2 ]) ifTrue: [
		(regFull = 4 or: [ mod = 3 and: [ rmFull = 4 ] ]) ifTrue: [
			rspBad := true ] ].
	(op2 = 16rB6 or: [ op2 = 16rBE ]) ifTrue: [
		(regFull = 4 or: [ mod = 3 and: [ rex ~= 0 and: [ rmFull = 4 ] ] ])
			ifTrue: [ rspBad := true ] ].
	op2 = 16rC0 ifTrue: [
		(rex ~= 0 and: [ regFull = 4 or: [ mod = 3 and: [ rmFull = 4 ] ] ])
			ifTrue: [ rspBad := true ] ].
	op2 = 16rB0 ifTrue: [
		(mod = 3 and: [ rex ~= 0 and: [ rmFull = 4 ] ]) ifTrue: [
			rspBad := true ] ].
	op2 = 16rB1 ifTrue: [
		(mod = 3 and: [ rmFull = 4 ]) ifTrue: [ rspBad := true ] ].
	(op2 between: 16r90 and: 16r9F) ifTrue: [
		(mod = 3 and: [ rex ~= 0 and: [ rmFull = 4 ] ]) ifTrue: [
			rspBad := true ] ].
	op2 = 16rBA ifTrue: [
		"Group 8: bt (/4, read-only), bts (/5), btr (/6), btc (/7) r/m, imm8.
		 reg is an opcode extension, NOT a GPR operand."
		reg < 4 ifTrue: [
			self error:
				'Unhandled x86-64 0x0f 0xba /' , reg printString , ' at +'
				, start printString ].
		(reg >= 5 and: [ mod = 3 and: [ rmFull = 4 ] ]) ifTrue: [
			rspBad := true ] ].
	op2 = 16r7E ifTrue: [
		"F3 0F 7E is movq xmm, xmm/m64 (XMM operands only); 0F 7E / 66 0F 7E writes GPR r/m."
		(hasF3 not and: [ hasF2 not and: [ mod = 3 and: [ rmFull = 4 ] ] ])
			ifTrue: [ rspBad := true ] ].
	op2 = 16r2A ifTrue: [
		"F2/F3 0F 2A is cvtsi2sd/ss xmm, r/m32/64; unprefixed/66 uses MMX."
		((hasF2 or: [ hasF3 ]) and: [ mod = 3 and: [ rmFull = 4 ] ]) ifTrue: [
			rspBad := true ] ].
	(op2 = 16r6E or: [ op2 = 16rC4 ]) ifTrue: [
		(mod = 3 and: [ rmFull = 4 ]) ifTrue: [ rspBad := true ] ].
	(op2 = 16r2C or: [ op2 = 16r2D ]) ifTrue: [
		((hasF2 or: [ hasF3 ]) and: [ regFull = 4 ]) ifTrue: [ rspBad := true ] ].
	(#( 16r50 16rC5 16rD7 ) includes: op2) ifTrue: [
		regFull = 4 ifTrue: [ rspBad := true ] ].
	^ { (p - start). cat. rspBad }
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor >> decodeX64ModRMIn: code at: pos0 rexB: rexB rexX: rexX [
	"Decode ModR/M (+ optional SIB + disp) at 0-based `pos0`.
	 Returns { nextPos . mod . reg . rm . memUsesRspBoolean }."

	| pos modrm mod reg rm memUsesRsp |
	pos := pos0.
	pos >= code size ifTrue: [
		self error: 'Truncated x86-64 ModR/M byte at +' , pos0 printString ].
	modrm := code at: pos + 1.
	pos := pos + 1.
	mod := (modrm bitShift: -6) bitAnd: 3.
	reg := (modrm bitShift: -3) bitAnd: 7.
	rm := modrm bitAnd: 7.
	memUsesRsp := false.
	mod ~= 3 ifTrue: [
		rm = 4
			ifTrue: [
				| sib base |
				pos >= code size ifTrue: [
					self error: 'Truncated x86-64 SIB byte at +' , pos printString ].
				sib := code at: pos + 1.
				pos := pos + 1.
				base := (sib bitAnd: 7) bitOr: (rexB ifTrue: [ 8 ] ifFalse: [ 0 ]).
				(base = 4 and: [ (mod = 0 and: [ (sib bitAnd: 7) = 5 ]) not ])
					ifTrue: [ memUsesRsp := true ].
				(mod = 0 and: [ (sib bitAnd: 7) = 5 ])
					ifTrue: [ pos := pos + 4 ]
					ifFalse: [
						mod = 1 ifTrue: [ pos := pos + 1 ].
						mod = 2 ifTrue: [ pos := pos + 4 ] ] ]
			ifFalse: [
				(mod = 0 and: [ rm = 5 ])
					ifTrue: [ pos := pos + 4 ]
					ifFalse: [
						(rm bitOr: (rexB ifTrue: [ 8 ] ifFalse: [ 0 ])) = 4 ifTrue: [
							memUsesRsp := true ].
						mod = 1 ifTrue: [ pos := pos + 1 ].
						mod = 2 ifTrue: [ pos := pos + 4 ] ] ] ].
	pos > code size ifTrue: [
		self error: 'Truncated x86-64 displacement at +' , pos0 printString ].
	^ { pos. mod. reg. rm. memUsesRsp }
]

{ #category : 'emitting' }
LLVMElf64StencilExtractor >> emitHeaderForArch: arch eMachine: eMachine stencils: stencils [

	| archUpper guard holeNames relocNames nameToIdx lf |
	archUpper := arch asUppercase.
	guard := 'PHARO_LLVMIR_STENCILS_' , archUpper , '_H'.
	holeNames := self class holeKindNames.
	relocNames := self class relocKindEnumNames.
	nameToIdx := Dictionary new: stencils size * 2.
	stencils withIndexDo: [ :st :idx1 |
		nameToIdx at: (st at: #name) put: idx1 - 1 ].
	lf := Character lf.

	^ String streamContents: [ :out |
		  out
			  nextPutAll: '/* Auto-generated by LLVMElf64StencilExtractor of llvm.st for ';
			  nextPutAll: arch;
			  nextPutAll: ' (ELF e_machine=';
			  nextPutAll: eMachine printString;
			  nextPutAll: ') */';
			  nextPut: lf;
			  nextPutAll: '#ifndef ';
			  nextPutAll: guard;
			  nextPut: lf;
			  nextPutAll: '#define ';
			  nextPutAll: guard;
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: '#include <stddef.h>';
			  nextPut: lf;
			  nextPutAll: '#include <stdint.h>';
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: '#ifndef PHARO_LLVMIR_STENCIL_TYPES_DEFINED';
			  nextPut: lf;
			  nextPutAll: '#define PHARO_LLVMIR_STENCIL_TYPES_DEFINED';
			  nextPut: lf;
			  nextPutAll: 'typedef enum {';
			  nextPut: lf.
		  holeNames withIndexDo: [ :hn :idx1 |
			  out
				  nextPutAll: '    ';
				  nextPutAll: hn;
				  nextPutAll: ' = ';
				  nextPutAll: (idx1 - 1) printString.
			  idx1 < holeNames size ifTrue: [ out nextPut: $, ].
			  out nextPut: lf ].
		  out
			  nextPutAll: '} LLVMIRStencilHoleKind;';
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: 'typedef enum {';
			  nextPut: lf.
		  relocNames withIndexDo: [ :rk :idx1 |
			  out
				  nextPutAll: '    ';
				  nextPutAll: rk.
			  idx1 = 1 ifTrue: [ out nextPutAll: ' = 0' ].
			  idx1 < relocNames size ifTrue: [ out nextPut: $, ].
			  out nextPut: lf ].
		  out
			  nextPutAll: '} LLVMIRStencilRelocKind;';
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: 'typedef struct {';
			  nextPut: lf;
			  nextPutAll: '    uint16_t               offset;';
			  nextPut: lf;
			  nextPutAll: '    LLVMIRStencilRelocKind kind;';
			  nextPut: lf;
			  nextPutAll: '    LLVMIRStencilHoleKind  hole;';
			  nextPut: lf;
			  nextPutAll: '    int32_t                addend;';
			  nextPut: lf;
			  nextPutAll: '} LLVMIRStencilReloc;';
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: 'typedef struct {';
			  nextPut: lf;
			  nextPutAll: '    const char               *name;';
			  nextPut: lf;
			  nextPutAll: '    const uint8_t            *code;';
			  nextPut: lf;
			  nextPutAll: '    uint16_t                  size;';
			  nextPut: lf;
			  nextPutAll: '    uint16_t                  num_relocs;';
			  nextPut: lf;
			  nextPutAll: '    const LLVMIRStencilReloc *relocs;';
			  nextPut: lf;
			  nextPutAll: '    uint32_t                  jcc_bad_mask;';
			  nextPut: lf;
			  nextPutAll: '    uint16_t                  cold_companion;';
			  nextPut: lf;
			  nextPutAll: '} LLVMIRStencilDesc;';
			  nextPut: lf;
			  nextPutAll: '#endif';
			  nextPut: lf;
			  nextPut: lf.

		  stencils do: [ :st |
			  | stName code rels |
			  stName := st at: #name.
			  code := st at: #code.
			  rels := st at: #relocs.
			  out
				  nextPutAll: 'static const uint8_t llvmir_';
				  nextPutAll: arch;
				  nextPut: $_;
				  nextPutAll: stName;
				  nextPutAll: '_code[] = { '.
			  code isEmpty
				  ifTrue: [
					  out nextPutAll: (arch = 'aarch64'
							   ifTrue: [ '0x1f, 0x20, 0x03, 0xd5' ]
							   ifFalse: [ '0x90' ]) ]
				  ifFalse: [
					  1 to: code size do: [ :bi |
						  bi > 1 ifTrue: [ out nextPutAll: ', ' ].
						  out nextPutAll: (self formatHexByte: (code at: bi)) ] ].
			  out
				  nextPutAll: ' };';
				  nextPut: lf.
			  rels ifNotEmpty: [
				  out
					  nextPutAll: 'static const LLVMIRStencilReloc llvmir_';
					  nextPutAll: arch;
					  nextPut: $_;
					  nextPutAll: stName;
					  nextPutAll: '_relocs[] = { '.
				  1 to: rels size do: [ :ri |
					  | r |
					  r := rels at: ri.
					  ri > 1 ifTrue: [ out nextPutAll: ', ' ].
					  out
						  nextPutAll: '{ ';
						  nextPutAll: (r at: #offset) printString;
						  nextPutAll: ', ';
						  nextPutAll: (r at: #kind);
						  nextPutAll: ', ';
						  nextPutAll: (r at: #hole);
						  nextPutAll: ', ';
						  nextPutAll: (r at: #addend) printString;
						  nextPutAll: ' }' ].
				  out
					  nextPutAll: ' };';
					  nextPut: lf ] ].

		  out
			  nextPut: lf;
			  nextPutAll: 'enum LLVMIRStencilId_';
			  nextPutAll: arch;
			  nextPutAll: ' {';
			  nextPut: lf.
		  stencils withIndexDo: [ :st :idx1 |
			  out
				  nextPutAll: '    ST_';
				  nextPutAll: archUpper;
				  nextPut: $_;
				  nextPutAll: (st at: #name) asUppercase;
				  nextPutAll: ' = ';
				  nextPutAll: (idx1 - 1) printString;
				  nextPut: $,;
				  nextPut: lf ].
		  out
			  nextPutAll: '    ST_';
			  nextPutAll: archUpper;
			  nextPutAll: '_COUNT = ';
			  nextPutAll: stencils size printString;
			  nextPut: lf;
			  nextPutAll: '};';
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: 'static const LLVMIRStencilDesc llvmir_';
			  nextPutAll: arch;
			  nextPutAll: '_stencils[';
			  nextPutAll: stencils size printString;
			  nextPutAll: '] = {';
			  nextPut: lf.

		  stencils do: [ :st |
			  | stName code rels rptr compName compExpr |
			  stName := st at: #name.
			  code := st at: #code.
			  rels := st at: #relocs.
			  rptr := rels isEmpty
				          ifTrue: [ 'NULL' ]
				          ifFalse: [ 'llvmir_' , arch , '_' , stName , '_relocs' ].
			  compName := self class resolveColdCompanionName: stName.
			  compExpr := compName
				              ifNil: [ '0xFFFFU' ]
				              ifNotNil: [
					              (nameToIdx includesKey: compName) ifFalse: [
						              self error:
							              'Cold companion ''' , compName
							              , ''' for stencil ''' , stName
							              , ''' not found in extracted ELF object' ].
					              'ST_' , archUpper , '_' , compName asUppercase ].
			  out
				  nextPutAll: '    { "';
				  nextPutAll: stName;
				  nextPutAll: '", llvmir_';
				  nextPutAll: arch;
				  nextPut: $_;
				  nextPutAll: stName;
				  nextPutAll: '_code, ';
				  nextPutAll: code size printString;
				  nextPutAll: ', ';
				  nextPutAll: rels size printString;
				  nextPutAll: ', ';
				  nextPutAll: rptr;
				  nextPutAll: ', ';
				  nextPutAll: (self formatHexUint32: (st at: #jccBadMask));
				  nextPutAll: ', ';
				  nextPutAll: compExpr;
				  nextPutAll: ' },';
				  nextPut: lf ].

		  out
			  nextPutAll: '};';
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: '/* Arch-neutral stencil aliases for DRY runtime stitcher (jit_pass2.inc) */';
			  nextPut: lf;
			  nextPutAll: '#ifndef PHARO_LLVMIR_STENCIL_ALIASES_DEFINED';
			  nextPut: lf;
			  nextPutAll: '#define PHARO_LLVMIR_STENCIL_ALIASES_DEFINED';
			  nextPut: lf.
		  stencils do: [ :st |
			  | upperName |
			  upperName := (st at: #name) asUppercase.
			  out
				  nextPutAll: '#define ST_';
				  nextPutAll: upperName;
				  nextPutAll: ' ST_';
				  nextPutAll: archUpper;
				  nextPut: $_;
				  nextPutAll: upperName;
				  nextPut: lf ].
		  out
			  nextPutAll: '#define ST_COUNT ST_';
			  nextPutAll: archUpper;
			  nextPutAll: '_COUNT';
			  nextPut: lf;
			  nextPutAll: '#define llvmir_stencils llvmir_';
			  nextPutAll: arch;
			  nextPutAll: '_stencils';
			  nextPut: lf;
			  nextPutAll: '#endif';
			  nextPut: lf;
			  nextPut: lf;
			  nextPutAll: '#endif /* ';
			  nextPutAll: guard;
			  nextPutAll: ' */';
			  nextPut: lf ]
]

{ #category : 'accessing' }
LLVMElf64StencilExtractor >> expectedArch [

	^ expectedArch
]

{ #category : 'accessing' }
LLVMElf64StencilExtractor >> expectedArch: aStringOrNil [

	expectedArch := aStringOrNil
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor >> extractFromBytes: aByteArray [

	| reader arch stencils |
	reader := LLVMElf64ObjectReader on: aByteArray.
	arch := reader archName.
	(expectedArch notNil and: [ expectedArch ~= arch ]) ifTrue: [
		self error:
			'ELF64 e_machine=' , reader eMachine printString , ' (' , arch
			, ') does not match expected --arch ' , expectedArch ].
	stencils := self extractStencilsFromReader: reader.
	lastArch := arch.
	lastStencilCount := stencils size.
	lastTotalBytes := stencils inject: 0 into: [ :sum :st | sum + (st at: #code) size ].
	lastTrimmedCount := stencils count: [ :st | st at: #trimmedFallthrough ].
	self
		annotateStencils: stencils
		forArch: arch
		eMachine: reader eMachine.
	^ self
		  emitHeaderForArch: arch
		  eMachine: reader eMachine
		  stencils: stencils
]

{ #category : 'extracting' }
LLVMElf64StencilExtractor >> extractStencilsFromReader: reader [

	| holeMap gotTypes kindMap eMachine stencilSymbols stencilSecIndices secRelocs stencils |
	holeMap := self class holeEnumMap.
	gotTypes := self class gotRelocTypes.
	kindMap := self class relocKindMap.
	eMachine := reader eMachine.

	stencilSymbols := OrderedCollection new.
	stencilSecIndices := Set new.
	reader symbols do: [ :sym |
		((sym at: #name) beginsWith: 'stencil_') ifTrue: [
			| shndx |
			shndx := sym at: #shndx.
			shndx <= 0 ifTrue: [
				self error:
					'Undefined ELF64 stencil symbol: ' , (sym at: #name) ].
			stencilSymbols add: sym.
			stencilSecIndices add: shndx ] ].

	secRelocs := Dictionary new.
	reader sections do: [ :sec |
		| secIdx secName rawRels |
		secIdx := sec at: #idx.
		secName := sec at: #name.
		rawRels := reader relocationsForSectionIndex: secIdx.
		(rawRels isNotEmpty and: [
			 (secName beginsWith: '.text.stencil_') or: [
				 stencilSecIndices includes: secIdx ] ]) ifTrue: [
			| mapped |
			mapped := OrderedCollection new: rawRels size.
			rawRels do: [ :raw |
				| rType symName holeKind relocKind |
				rType := raw at: #type.
				symName := raw at: #symbolName.
				(gotTypes includes: rType) ifTrue: [
					self error:
						'Unsupported GOT relocation (type=' , rType printString
						, ') for ''' , symName , ''' in section ' , secName
						, '; stencils must use dso_local PC-relative addressing without GOT indirection' ].
				holeKind := holeMap at: symName ifAbsent: [
					            self error:
						            'Unexpected relocation symbol ''' , symName
						            , ''' (type=' , rType printString
						            , ') in section ' , secName ].
				relocKind := kindMap at: rType ifAbsent: [
					             self error:
						             'Unsupported relocation type ' , rType printString
						             , ' for ''' , symName , ''' in section ' , secName ].
				mapped add: (self
						 makeRelocOffset: (raw at: #offset)
						 kind: relocKind
						 hole: holeKind
						 addend: (raw at: #addend)) ].
			secRelocs at: secIdx put: mapped asArray ] ].

	stencils := OrderedCollection new: stencilSymbols size.
	stencilSymbols do: [ :sym |
		| symName shndx sec symVal symSize code sortedSecRels rels trimResult |
		symName := sym at: #name.
		shndx := sym at: #shndx.
		sec := reader sectionAtIndex: shndx.
		symVal := sym at: #value.
		symSize := sym at: #size.
		code := reader sectionBytesFor: sec from: symVal size: symSize.
		sortedSecRels := (secRelocs at: shndx ifAbsent: [ #(  ) ]) sorted: [
			                 :a
			                 :b | (a at: #offset) <= (b at: #offset) ].
		rels := OrderedCollection new.
		sortedSecRels do: [ :r |
			| rOff |
			rOff := r at: #offset.
			(symVal <= rOff and: [ rOff < (symVal + symSize) ]) ifTrue: [
				rels add: (self
						 makeRelocOffset: rOff - symVal
						 kind: (r at: #kind)
						 hole: (r at: #hole)
						 addend: (r at: #addend)) ] ].
		rels := rels asArray.

		eMachine = LLVMElf64ObjectReader emX8664 ifTrue: [
			self validateX8664EntryRsbFor: symName code: code ].

		trimResult := eMachine = LLVMElf64ObjectReader emX8664
			              ifTrue: [
				              self
					              trimX8664StencilName: symName
					              code: code
					              relocs: rels ]
			              ifFalse: [
				              self
					              trimAArch64StencilName: symName
					              code: code
					              relocs: rels ].

		stencils add: (Dictionary new
				 at: #name put: symName;
				 at: #code put: trimResult first;
				 at: #relocs put: trimResult second;
				 at: #trimmedFallthrough put: trimResult third;
				 at: #jccBadMask put: 0;
				 yourself) ].

	^ (stencils sorted: [ :a :b | (a at: #name) < (b at: #name) ])
		  asArray
]

{ #category : 'formatting' }
LLVMElf64StencilExtractor >> formatHexByte: anInteger [

	| digits |
	digits := '0123456789abcdef'.
	^ String
		  with: $0
		  with: $x
		  with: (digits at: ((anInteger bitShift: -4) bitAnd: 16rF) + 1)
		  with: (digits at: (anInteger bitAnd: 16rF) + 1)
]

{ #category : 'formatting' }
LLVMElf64StencilExtractor >> formatHexUint32: anInteger [

	| digits out |
	digits := '0123456789abcdef'.
	out := String new: 11.
	out
		at: 1 put: $0;
		at: 2 put: $x;
		at: 11 put: $U.
	0 to: 7 do: [ :i |
		| nib |
		nib := (anInteger bitShift: (7 - i) * -4) bitAnd: 16rF.
		out at: 3 + i put: (digits at: nib + 1) ].
	^ out
]

{ #category : 'formatting' }
LLVMElf64StencilExtractor >> formatSummaryForOutput: outputPathString [

	^ String streamContents: [ :s |
		  s
			  nextPutAll: 'extract_stencils [';
			  nextPutAll: (lastArch ifNil: [ '?' ]);
			  nextPutAll: ']: ';
			  print: (lastStencilCount ifNil: [ 0 ]);
			  nextPutAll: ' stencils, ';
			  print: (lastTotalBytes ifNil: [ 0 ]);
			  nextPutAll: ' bytes total, ';
			  print: (lastTrimmedCount ifNil: [ 0 ]);
			  nextPutAll: ' trailing fallthrough jmps trimmed -> ';
			  nextPutAll: outputPathString ]
]

{ #category : 'initialization' }
LLVMElf64StencilExtractor >> initialize [

	super initialize.
	annotateMachineCode := false.
	expectedArch := nil.
	lastArch := nil.
	lastStencilCount := 0.
	lastTotalBytes := 0.
	lastTrimmedCount := 0
]

{ #category : 'private' }
LLVMElf64StencilExtractor >> makeRelocOffset: offset kind: kind hole: hole addend: addend [

	^ Dictionary new
		  at: #offset put: offset;
		  at: #kind put: kind;
		  at: #hole put: hole;
		  at: #addend put: addend;
		  yourself
]

{ #category : 'x86-64 decoding' }
LLVMElf64StencilExtractor >> scanX64PrefixesIn: code at: start [
	"Answer { offset of the opcode. has 66. has F2. has F3. REX byte or 0 } of the x86-64 instruction at 0-based start.
	 Only a REX prefix right before the opcode counts."

	| p n has66 hasF2 hasF3 rex scanning |
	p := start.
	n := code size.
	has66 := false.
	hasF2 := false.
	hasF3 := false.
	rex := 0.
	scanning := true.
	[ scanning and: [ p < n ] ] whileTrue: [
		| b |
		b := code at: p + 1.
		b = 16r66
			ifTrue: [
				has66 := true.
				rex := 0.
				p := p + 1 ]
			ifFalse: [
				b = 16rF2
					ifTrue: [
						hasF2 := true.
						rex := 0.
						p := p + 1 ]
					ifFalse: [
						b = 16rF3
							ifTrue: [
								hasF3 := true.
								rex := 0.
								p := p + 1 ]
							ifFalse: [
								(#( 16rF0 16r2E 16r36 16r3E 16r26 16r64 16r65 16r67 )
									 includes: b)
									ifTrue: [
										rex := 0.
										p := p + 1 ]
									ifFalse: [
										(b between: 16r40 and: 16r4F)
											ifTrue: [
												rex := b.
												p := p + 1 ]
											ifFalse: [ scanning := false ] ] ] ] ] ].
	^ { p. has66. hasF2. hasF3. rex }
]

{ #category : 'trimming' }
LLVMElf64StencilExtractor >> trimAArch64StencilName: symName code: codeBytes relocs: relsArray [

	| code rels relOffs rLast rPrev |
	code := codeBytes.
	rels := relsArray.
	((self class isColdCompanionStencil: symName) or: [ rels isEmpty ])
		ifTrue: [ ^ { code. rels. false } ].
	relOffs := (rels collect: [ :r | r at: #offset ]) asSet.
	rLast := rels last.
	rPrev := rels size >= 2
		         ifTrue: [ rels at: rels size - 1 ]
		         ifFalse: [ nil ].

	"Case 1: trailing `<condbr19> __vm_hole_fallthrough; b __vm_hole_cold`"
	(rels size >= 2 and: [
		 code size >= 8 and: [
			 (rLast at: #hole) = 'HOLE_COLD' and: [
				 (rLast at: #kind) = 'RELOC_A64_JUMP26' and: [
					 (rLast at: #offset) = (code size - 4) and: [
						 (rPrev at: #hole) = 'HOLE_FALLTHROUGH' and: [
							 (rPrev at: #kind) = 'RELOC_A64_CONDBR19' and: [
								 (rPrev at: #offset) = (code size - 8) ] ] ] ] ] ] ])
		ifTrue: [
			| coldBOff hasBranchToColdB wCond inv |
			coldBOff := code size - 4.
			hasBranchToColdB := false.
			0 to: code size - 12 by: 4 do: [ :p |
				(relOffs includes: p) ifFalse: [
					| w tgt |
					w := LLVMElf64ObjectReader uint32LEFrom: code at: p.
					tgt := (self class a64BranchInfoForWord: w atOffset: p)
						       second.
					tgt = coldBOff ifTrue: [ hasBranchToColdB := true ] ] ].
			wCond := LLVMElf64ObjectReader
				         uint32LEFrom: code
				         at: code size - 8.
			inv := self class a64InvertCondBranch: wCond.
			(hasBranchToColdB not and: [ inv notNil ]) ifTrue: [
				| newCode newRels |
				newCode := code copy.
				LLVMElf64ObjectReader
					putUint32LE: inv
					into: newCode
					at: newCode size - 8.
				newRels := rels copyFrom: 1 to: rels size - 1.
				newRels
					at: newRels size
					put: (self
							 makeRelocOffset: (rPrev at: #offset)
							 kind: (rPrev at: #kind)
							 hole: 'HOLE_COLD'
							 addend: (rPrev at: #addend)).
				^ {
					  (newCode copyFrom: 1 to: newCode size - 4).
					  newRels.
					  true } ].
			^ { code. rels. false } ].

	"Case 2: trailing `b __vm_hole_fallthrough; b __vm_hole_cold`"
	(rels size >= 2 and: [
		 code size >= 8 and: [
			 (rLast at: #hole) = 'HOLE_COLD' and: [
				 (rLast at: #kind) = 'RELOC_A64_JUMP26' and: [
					 (rLast at: #offset) = (code size - 4) and: [
						 (rPrev at: #hole) = 'HOLE_FALLTHROUGH' and: [
							 (rPrev at: #kind) = 'RELOC_A64_JUMP26' and: [
								 (rPrev at: #offset) = (code size - 8) ] ] ] ] ] ] ])
		ifTrue: [
			| coldBOff redirectable blocked |
			coldBOff := code size - 4.
			redirectable := OrderedCollection new.
			blocked := false.
			0 to: code size - 12 by: 4 do: [ :p |
				(blocked not and: [ (relOffs includes: p) not ]) ifTrue: [
					| w info kind tgt |
					w := LLVMElf64ObjectReader uint32LEFrom: code at: p.
					info := self class a64BranchInfoForWord: w atOffset: p.
					kind := info first.
					tgt := info second.
					tgt = coldBOff ifTrue: [
						(kind = 'BCOND' or: [ kind = 'CBZ' ])
							ifTrue: [ redirectable add: p ]
							ifFalse: [ blocked := true ] ] ] ].
			(blocked not and: [ redirectable isNotEmpty ]) ifTrue: [
				| newCode newRels |
				newCode := code copy.
				newRels := (rels copyFrom: 1 to: rels size - 2)
					           asOrderedCollection.
				redirectable do: [ :p |
					| w |
					w := LLVMElf64ObjectReader uint32LEFrom: newCode at: p.
					LLVMElf64ObjectReader
						putUint32LE: (w bitAnd: 16rFF00001F)
						into: newCode
						at: p.
					newRels add: (self
							 makeRelocOffset: p
							 kind: 'RELOC_A64_CONDBR19'
							 hole: 'HOLE_COLD'
							 addend: 0) ].
				newRels := (newRels sorted: [ :a :b |
					            (a at: #offset) <= (b at: #offset) ]) asArray.
				^ {
					  (newCode copyFrom: 1 to: newCode size - 8).
					  newRels.
					  true } ].
			^ { code. rels. false } ].

	"Case 3: trailing `b __vm_hole_fallthrough` (0x14000000 + R_AARCH64_JUMP26)"
	(code size >= 4 and: [
		 (rLast at: #hole) = 'HOLE_FALLTHROUGH' and: [
			 (rLast at: #kind) = 'RELOC_A64_JUMP26' and: [
				 (rLast at: #offset) = (code size - 4) and: [
					 ((LLVMElf64ObjectReader
						   uint32LEFrom: code
						   at: (rLast at: #offset)) bitAnd: 16rFC000000)
					 = 16r14000000 ] ] ] ]) ifTrue: [
		^ {
			  (code copyFrom: 1 to: code size - 4).
			  (rels copyFrom: 1 to: rels size - 1).
			  true } ].

	^ { code. rels. false }
]

{ #category : 'trimming' }
LLVMElf64StencilExtractor >> trimX8664StencilName: symName code: codeBytes relocs: relsArray [

	| code rels rLast rPrev |
	code := codeBytes.
	rels := relsArray.
	((self class isColdCompanionStencil: symName) or: [ rels isEmpty ])
		ifTrue: [ ^ { code. rels. false } ].
	rLast := rels last.
	rPrev := rels size >= 2
		         ifTrue: [ rels at: rels size - 1 ]
		         ifFalse: [ nil ].

	"Case 1: `jcc __vm_hole_fallthrough; jmp __vm_hole_cold` -> `j!cc __vm_hole_cold`"
	(rels size >= 2 and: [
		 code size >= 11 and: [
			 (rLast at: #hole) = 'HOLE_COLD' and: [
				 (rLast at: #kind) = 'RELOC_X64_REL32' and: [
					 (rLast at: #offset) = (code size - 4) and: [
						 (code at: (rLast at: #offset)) = 16rE9 and: [
							 (rPrev at: #hole) = 'HOLE_FALLTHROUGH' and: [
								 (rPrev at: #kind) = 'RELOC_X64_REL32' and: [
									 (rPrev at: #offset) = (code size - 9) and: [
										 (code at: (rPrev at: #offset) - 1) = 16r0F and: [
											 (code at: (rPrev at: #offset))
												 between: 16r80
												 and: 16r8F ] ] ] ] ] ] ] ] ] ])
		ifTrue: [
			| jmpOff jccOff relBytes hasBranchToJmp |
			jmpOff := code size - 5.
			jccOff := code size - 11.
			relBytes := Set new.
			1 to: rels size - 2 do: [ :ri |
				| r rlen rOff |
				r := rels at: ri.
				rOff := r at: #offset.
				rlen := (r at: #kind) = 'RELOC_X64_ABS64'
					        ifTrue: [ 8 ]
					        ifFalse: [ 4 ].
				rOff to: rOff + rlen - 1 do: [ :bo | relBytes add: bo ] ].
			hasBranchToJmp := false.
			0 to: jccOff - 1 do: [ :p |
				(hasBranchToJmp not and: [ (relBytes includes: p) not ])
					ifTrue: [
						| b |
						b := code at: p + 1.
						(((b between: 16r70 and: 16r7F) or: [ b = 16rEB ])
							 and: [ p + 2 <= jccOff ])
							ifTrue: [
								| disp8 |
								disp8 := LLVMElf64ObjectReader int8From: code at: p + 1.
								p + 2 + disp8 = jmpOff ifTrue: [
									hasBranchToJmp := true ] ]
							ifFalse: [
								(b = 16r0F and: [
									 p + 6 <= jccOff and: [
										 (code at: p + 2) between: 16r80 and: 16r8F ] ])
									ifTrue: [
										| disp32 |
										disp32 := LLVMElf64ObjectReader
											          int32LEFrom: code
											          at: p + 2.
										p + 6 + disp32 = jmpOff ifTrue: [
											hasBranchToJmp := true ] ]
									ifFalse: [
										(b = 16rE9 and: [ p + 5 <= jccOff ]) ifTrue: [
											| disp32 |
											disp32 := LLVMElf64ObjectReader
												          int32LEFrom: code
												          at: p + 1.
											p + 5 + disp32 = jmpOff ifTrue: [
												hasBranchToJmp := true ] ] ] ] ] ].
			hasBranchToJmp ifFalse: [
				| newCode newRels prevOff |
				newCode := code copy.
				prevOff := rPrev at: #offset.
				newCode
					at: prevOff
					put: ((newCode at: prevOff) bitXor: 1).
				newRels := rels copyFrom: 1 to: rels size - 1.
				newRels
					at: newRels size
					put: (self
							 makeRelocOffset: prevOff
							 kind: (rPrev at: #kind)
							 hole: 'HOLE_COLD'
							 addend: (rPrev at: #addend)).
				^ {
					  (newCode copyFrom: 1 to: newCode size - 5).
					  newRels.
					  true } ].
			^ { code. rels. false } ].

	"Case 2: trailing 5-byte `E9 <rel32> jmp __vm_hole_fallthrough`"
	(code size >= 5 and: [
		 (rLast at: #hole) = 'HOLE_FALLTHROUGH' and: [
			 (rLast at: #kind) = 'RELOC_X64_REL32' and: [
				 (rLast at: #offset) = (code size - 4) and: [
					 (code at: (rLast at: #offset)) = 16rE9 ] ] ] ]) ifTrue: [
		^ {
			  (code copyFrom: 1 to: code size - 5).
			  (rels copyFrom: 1 to: rels size - 1).
			  true } ].

	^ { code. rels. false }
]

{ #category : 'validation' }
LLVMElf64StencilExtractor >> validateX8664EntryRsbFor: symName code: code [

	| b0 startsPush startsSubRsp |
	code isEmpty ifTrue: [ ^ self ].
	b0 := code at: 1.
	startsPush := (b0 between: 16r50 and: 16r57) or: [
		              code size >= 2 and: [
			              b0 = 16r41 and: [ (code at: 2) between: 16r50 and: 16r57 ] ] ].
	startsSubRsp := code size >= 3 and: [
		                b0 = 16r48 and: [
			                ((code at: 2) = 16r81 or: [ (code at: 2) = 16r83 ])
				                and: [ (code at: 3) = 16rEC ] ] ].
	(startsPush or: [ startsSubRsp ]) ifTrue: [
		self error:
			'RSB safety violation: x86-64 stencil ''' , symName
			, ''' modifies %rsp at entry' ]
]

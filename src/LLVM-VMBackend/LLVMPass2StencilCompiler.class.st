"
Pure-Smalltalk Pass 2 Copy-and-Patch Baseline JIT Stencil Compiler for Pharo Spur64
(`x86_64` and `aarch64`), porting the former Python tool `lower_pass2.py`.

Lowers `canonical.ll` (`LLVMCanonicalModule`) into position-independent Copy-and-Patch
stencil LLVM IR with:
- 6 pinned VM registers (`ghccc` on `x86_64`, `preserve_nonecc` on `aarch64`);
- zero C ABI calls inside stencils (every cold path `musttail`s a thunk hole);
- zero raw Spur64 heap oops inside RX code pages (strict W^X);
- constant FP-offset temp access, constant-nargs RSB fast returns, 4-way PIC sends,
  and hot fused superinstructions;
- optional delegation to `LLVMPass2SpecializedStencils` when loaded for specialized
  prologues, fast/cold split companions, NLRs, and remote-temp stencils.
"
Class {
	#name : 'LLVMPass2StencilCompiler',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'specs' }
LLVMPass2StencilCompiler class >> addSpecTo: specs key: keyString bcFn: bcFnString states: statesArray options: aDictionary [
	"One stencil for each state of the tos register. The options say what is a constant in it (fixedSlot,
	 fixedFpOff, fixedNargs) and how it leaves (flushOnBranch, splitColdGeneric)."

	statesArray do: [ :s |
		| d |
		d := Dictionary new: 8.
		d
			at: #name put: keyString , '_s' , s printString;
			at: #bcFn put: bcFnString;
			at: #inTos put: s;
			at: #fixedSlot put: nil;
			at: #fixedFpOff put: nil;
			at: #fixedNargs put: nil;
			at: #flushOnBranch put: false;
			at: #splitColdGeneric put: false;
			addAll: aDictionary.
		specs add: d ]
]

{ #category : 'specs' }
LLVMPass2StencilCompiler class >> buildStencilSpecs [
	"Answer OrderedCollection of 403 canonical stencil specification Dictionaries."

	| specs addIn addWith add split |
	specs := OrderedCollection new: 430.
	split := #splitColdGeneric -> true.
	addIn := [ :states :key :bcFn :options |
		         self
			         addSpecTo: specs
			         key: key
			         bcFn: bcFn
			         states: states
			         options: options asDictionary ].
	addWith := [ :key :bcFn :options |
		           addIn value: #( 0 1 ) value: key value: bcFn value: options ].
	add := [ :key :bcFn | addWith value: key value: bcFn value: #(  ) ].

	"--- Pushes ---"
	0 to: 15 do: [ :i |
		addWith value: 'push_ivar_' , i printString value: 'bc_push_ivar' value: { #fixedSlot -> i } ].
	add value: 'push_ivar_u8' value: 'bc_push_ivar_u8'.
	0 to: 7 do: [ :i |
		addWith value: 'push_lit_var_' , i printString value: 'bc_push_lit_var' value: { #fixedSlot -> i. split } ].
	addWith value: 'push_lit_var_u8' value: 'bc_push_lit_var_u8' value: { split }.
	0 to: 15 do: [ :i |
		addWith value: 'push_lit_' , i printString value: 'bc_push_lit' value: { #fixedSlot -> i } ].
	add value: 'push_lit_u8' value: 'bc_push_lit_u8'.

	"Constant FP-offset temp pushes/stores (zero numArgs branching!)"
	LLVMHotStateOffsets specialFpOffsets do: [ :off |
		| tag |
		tag := LLVMHotStateOffsets fpOffTag: off.
		addWith value: 'push_temp_fp_' , tag value: 'bc_jit_push_temp_fp' value: { #fixedFpOff -> off }.
		addWith value: 'pop_store_temp_fp_' , tag value: 'bc_jit_pop_store_temp_fp' value: { #fixedFpOff -> off }.
		addWith value: 'store_temp_fp_' , tag value: 'bc_jit_store_temp_fp' value: { #fixedFpOff -> off } ].
	add value: 'push_temp_fp_any' value: 'bc_jit_push_temp_fp'.
	add value: 'pop_store_temp_fp_any' value: 'bc_jit_pop_store_temp_fp'.
	add value: 'store_temp_fp_any' value: 'bc_jit_store_temp_fp'.

	add value: 'push_rcvr' value: 'bc_push_rcvr'.
	add value: 'push_true' value: 'bc_push_true'.
	add value: 'push_false' value: 'bc_push_false'.
	add value: 'push_nil' value: 'bc_push_nil'.
	add value: 'push_zero' value: 'bc_push_zero'.
	add value: 'push_one' value: 'bc_push_one'.
	add value: 'push_smi_imm' value: 'bc_jit_push_smi_imm'.
	add value: 'push_char_u8' value: 'bc_push_char_u8'.
	add value: 'push_this_context' value: 'bc_push_this_context'.
	add value: 'dup' value: 'bc_dup'.
	add value: 'push_new_array' value: 'bc_push_new_array'.
	add value: 'push_full_closure' value: 'bc_push_full_closure'.
	add value: 'push_remote_temp' value: 'bc_push_remote_temp'.

	"--- Stores & Pop ---"
	0 to: 7 do: [ :i |
		addWith value: 'pop_store_ivar_' , i printString value: 'bc_pop_store_ivar' value: { #fixedSlot -> i. split } ].
	addWith value: 'pop_store_ivar_u8' value: 'bc_pop_store_ivar_u8' value: { split }.
	addWith value: 'store_ivar_u8' value: 'bc_store_ivar_u8' value: { split }.
	add value: 'store_remote_temp' value: 'bc_store_remote_temp'.
	add value: 'pop_store_remote_temp' value: 'bc_pop_store_remote_temp'.
	add value: 'pop' value: 'bc_pop'.
	add value: 'ext_nop' value: 'bc_ext_nop'.

	"--- Returns (specialized for numArgs = 0, 1, 2 + generic) ---"
	#(
		#( 'return_rcvr' 'bc_return_rcvr' )
		#( 'return_true' 'bc_return_true' )
		#( 'return_false' 'bc_return_false' )
		#( 'return_nil' 'bc_return_nil' )
		#( 'return_top' 'bc_return_top' )
		#( 'return_nil_block' 'bc_return_nil_block' )
		#( 'return_top_block' 'bc_return_top_block' )
	) do: [ :pair |
		| rkey rfn |
		rkey := pair first.
		rfn := pair second.
		#( 0 1 2 ) do: [ :na |
			addWith value: rkey , '_na' , na printString value: rfn value: { #fixedNargs -> na } ].
		add value: rkey , '_nan' value: rfn ].

	"--- Arithmetic, Comparisons & Special Primitives ---"
	#(
		'send_add' 'send_sub' 'send_mul' 'send_div' 'send_mod'
		'send_make_point' 'send_point_x' 'send_point_y'
		'send_bitshift' 'send_intdiv' 'send_bitand' 'send_bitor'
		'send_eq' 'send_ne'
		'send_at' 'send_at_put' 'send_size'
		'send_identical' 'send_not_identical' 'send_class'
		'send_value_0' 'send_value_1' 'send_super_ext'
	) do: [ :key | add value: key value: 'bc_' , key ].

	"--- 2-Way PIC Message Sends ---"
	add value: 'send_pic_0' value: 'bc_jit_send_pic_0'.
	add value: 'send_pic_1' value: 'bc_jit_send_pic_1'.
	add value: 'send_pic_2' value: 'bc_jit_send_pic_2'.
	add value: 'send_pic_n' value: 'bc_jit_send_pic_n'.
	add value: 'send_pic_special_0' value: 'bc_jit_send_pic_special_0'.
	add value: 'send_pic_special_1' value: 'bc_jit_send_pic_special_1'.
	add value: 'send_pic_special_2' value: 'bc_jit_send_pic_special_2'.

	"--- Jumps ---"
	add value: 'jump_fwd' value: 'bc_jit_jump_fwd'.
	addIn value: #( 1 ) value: 'jump_fwd_flush' value: 'bc_jit_jump_fwd' value: { #flushOnBranch -> true }.
	addIn value: #( 0 ) value: 'jump_back' value: 'bc_jit_jump_back' value: #(  ).
	addIn value: #( 1 ) value: 'jump_back_flush' value: 'bc_jit_jump_back' value: { #flushOnBranch -> true }.
	add value: 'jump_true' value: 'bc_jump_true_u8'.
	add value: 'jump_false' value: 'bc_jump_false_u8'.
	"Out-of-line copies: where a fused compare+jump resumes once its comparison was answered elsewhere"
	#(
		#( 'jump_true_cold' 'bc_jump_true_u8' )
		#( 'jump_false_cold' 'bc_jump_false_u8' )
	) do: [ :pair |
		addIn value: #( 1 ) value: pair first value: pair second value: #(  ) ].

	"--- JIT Structural Helpers ---"
	addIn value: #( 1 ) value: 'jit_flush_tos' value: 'bc_jit_flush_tos' value: #(  ).
	add value: 'jit_cold_fallback' value: 'bc_jit_cold_fallback'.

	"--- Hot Fused Superinstructions ---"
	#( 'eq' 'ne' 'ident' 'not_ident' ) do: [ :op |
		add value: 'fused_' , op , '_jfalse' value: 'bc_fused_' , op , '_jfalse'.
		add value: 'fused_' , op , '_jtrue' value: 'bc_fused_' , op , '_jtrue' ].

	addWith value: 'fused_add_one' value: 'bc_fused_add_imm' value: { #fixedSlot -> 8. split }.
	addWith value: 'fused_sub_one' value: 'bc_fused_add_imm' value: { #fixedSlot -> -8. split }.
	addWith value: 'fused_sub_two' value: 'bc_fused_add_imm' value: { #fixedSlot -> -16. split }.
	addWith value: 'fused_add_imm' value: 'bc_fused_add_imm' value: { split }.
	addWith value: 'fused_lt_imm_jfalse' value: 'bc_fused_lt_imm_jfalse' value: { split }.
	addWith value: 'fused_le_imm_jfalse' value: 'bc_fused_le_imm_jfalse' value: { split }.

	#(
		#( 'fused_add_temp' 'bc_fused_add_temp' )
		#( 'fused_sub_temp' 'bc_fused_sub_temp' )
		#( 'fused_le_temp_jfalse' 'bc_fused_le_temp_jfalse' )
		#( 'fused_lt_temp_jfalse' 'bc_fused_lt_temp_jfalse' )
	) do: [ :pair |
		addIn value: #( 1 ) value: pair first value: pair second value: { split } ].

	#(
		#( 'fused_add1_temp_store' 'bc_fused_add1_temp_store' )
		#( 'fused_sub1_temp_store' 'bc_fused_sub1_temp_store' )
		#( 'fused_add_temps_store' 'bc_fused_add_temps_store' )
	) do: [ :pair |
		addIn value: #( 0 ) value: pair first value: pair second value: { split } ].

	addWith value: 'fused_is_nil_jfalse' value: 'bc_fused_is_nil_jfalse' value: { split }.
	addWith value: 'fused_is_nil_jtrue' value: 'bc_fused_is_nil_jtrue' value: { split }.
	addWith value: 'fused_dup_is_nil_jfalse' value: 'bc_fused_dup_is_nil_jfalse' value: { split }.
	addWith value: 'fused_dup_is_nil_jtrue' value: 'bc_fused_dup_is_nil_jtrue' value: { split }.

	{
		{ 'na0'. 0 }.
		{ 'na1'. 1 }.
		{ 'na2'. 2 }.
		{ 'nan'. nil } } do: [ :pair |
		| naTag naVal |
		naTag := pair first.
		naVal := pair second.
		addIn value: #( 0 ) value: 'fused_push_ivar_ret_top_' , naTag value: 'bc_fused_push_ivar_ret_top' value: { #fixedNargs -> naVal }.
		addIn value: #( 0 ) value: 'fused_push_temp_ret_top_' , naTag value: 'bc_fused_push_temp_ret_top' value: { #fixedNargs -> naVal } ].

	add value: 'fused_push_rcvr_send_pic_0' value: 'bc_fused_push_rcvr_send_pic_0'.
	add value: 'fused_push_temp_send_pic_0' value: 'bc_fused_push_temp_send_pic_0'.

	^ specs
]

{ #category : 'targets' }
LLVMPass2StencilCompiler class >> callingConventionForTarget: targetString [

	^ LLVMPass2SpecializedStencils callingConventionForTarget: targetString
]

{ #category : 'compiling' }
LLVMPass2StencilCompiler class >> compileCanonicalFile: canonicalPath target: targetString [

	^ self
		  compileCanonicalModule: (LLVMCanonicalModule fromFile: canonicalPath)
		  target: targetString
]

{ #category : 'compiling' }
LLVMPass2StencilCompiler class >> compileCanonicalFile: canonicalPath target: targetString to: outputPath [
	"Compile canonicalPath to Pass-2 stencil LLVM IR for targetString and write UTF-8 LF to outputPath only when new or changed."

	| irText outRef prev |
	irText := self compileCanonicalFile: canonicalPath target: targetString.
	outRef := outputPath asFileReference.
	prev := outRef exists
		        ifTrue: [ outRef readStreamEncoded: 'utf8' do: [ :rs | rs contents ] ]
		        ifFalse: [ nil ].
	prev = irText ifFalse: [
		outRef parent ensureCreateDirectory.
		outRef exists ifTrue: [ outRef ensureDelete ].
		outRef writeStreamEncoded: 'utf8' do: [ :ws | ws nextPutAll: irText ] ].
	^ irText
]

{ #category : 'compiling' }
LLVMPass2StencilCompiler class >> compileCanonicalModule: anLLVMCanonicalModule target: targetString [

	| ccStr parts |
	ccStr := self callingConventionForTarget: targetString.
	parts := OrderedCollection new: 600.
	parts add: '; Generated by LLVMPass2StencilCompiler of llvm.st for ' , targetString.
	parts add: (LLVMPass2HoleHelpers targetHeaderFor: targetString).
	parts addAll: anLLVMCanonicalModule llvmDecls.
	parts add: (LLVMPass2HoleHelpers makeHoleDeclsCc: ccStr target: targetString).

	self buildStencilSpecs do: [ :sp |
		(anLLVMCanonicalModule
			 functionNamed: (sp at: #bcFn)
			 ifAbsent: [ nil ]) ifNotNil: [ :cf |
			parts add: (self
					 lowerStencilSpec: sp
					 function: cf
					 inModule: anLLVMCanonicalModule
					 target: targetString
					 callingConvention: ccStr) ] ].

	LLVMPass2SpecializedStencils emitAllForTarget: targetString callingConvention: ccStr into: parts.

	parts add: self metadataFooter.
	^ String lf join: parts
]

{ #category : 'compiling' }
LLVMPass2StencilCompiler class >> compileCanonicalString: canonicalIrString target: targetString [

	^ self
		  compileCanonicalModule: (LLVMCanonicalModule fromString: canonicalIrString)
		  target: targetString
]

{ #category : 'lowering' }
LLVMPass2StencilCompiler class >> lowerStencilNamed: stencilName function: aCanonicalFunction profMap: profMap inTos: inTos callingConvention: ccStr target: targetString fixedSlot: fixedSlot fixedFpOff: fixedFpOff fixedNargs: fixedNargs flushOnBranch: flushOnBranch splitColdGeneric: splitColdGeneric [

	^ LLVMPass2CanonicalLowerer new
		  stencilName: stencilName;
		  canonicalFunction: aCanonicalFunction;
		  profMap: profMap;
		  inTos: inTos;
		  ccStr: ccStr;
		  target: targetString;
		  fixedSlot: fixedSlot;
		  fixedFpOff: fixedFpOff;
		  fixedNargs: fixedNargs;
		  flushOnBranch: flushOnBranch;
		  splitColdGeneric: splitColdGeneric;
		  lower
]

{ #category : 'lowering' }
LLVMPass2StencilCompiler class >> lowerStencilSpec: specDict function: aCanonicalFunction inModule: anLLVMCanonicalModule target: targetString callingConvention: ccStr [

	^ self
		  lowerStencilNamed: (specDict at: #name)
		  function: aCanonicalFunction
		  profMap: anLLVMCanonicalModule profMap
		  inTos: (specDict at: #inTos)
		  callingConvention: ccStr
		  target: targetString
		  fixedSlot: (specDict at: #fixedSlot)
		  fixedFpOff: (specDict at: #fixedFpOff)
		  fixedNargs: (specDict at: #fixedNargs)
		  flushOnBranch: (specDict at: #flushOnBranch)
		  splitColdGeneric: (specDict at: #splitColdGeneric)
]

{ #category : 'lowering' }
LLVMPass2StencilCompiler class >> lowerStencilSpec: specDict inModule: anLLVMCanonicalModule target: targetString callingConvention: ccStr [

	| cf |
	cf := anLLVMCanonicalModule functionNamed: (specDict at: #bcFn).
	^ self
		  lowerStencilSpec: specDict
		  function: cf
		  inModule: anLLVMCanonicalModule
		  target: targetString
		  callingConvention: ccStr
]

{ #category : 'declarations' }
LLVMPass2StencilCompiler class >> metadataFooter [

	^ String lf
	  , '!0 = !{!"branch_weights", i32 2000, i32 1}' , String lf
	  , '!1 = !{!"branch_weights", i32 1, i32 2000}' , String lf
	  , '!2 = distinct !{!2, !3}' , String lf
	  , '!3 = !{!"llvm.loop.vectorize.enable", i1 false}' , String lf
	  , '!4 = !{i64 -2147483648, i64 2147483647}' , String lf
	  , '!5 = !{i64 0, i64 2147483647}' , String lf
]

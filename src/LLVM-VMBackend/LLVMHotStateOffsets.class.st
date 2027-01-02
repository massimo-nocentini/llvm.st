"
Shared LLVMIRHotState byte offsets, SistaV1 256-entry opcode dispatch table,
terminating VM intrinsic sets, and specialized FP offset helpers for Pass 1
(native & WebAssembly) and Pass 2 (Copy-and-Patch JIT stencils).
"
Class {
	#name : 'LLVMHotStateOffsets',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offAc [ ^ 32 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offAotFastFlags [ ^ 280 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offAotOutEntryWithJIT: jitBoolean [
	"aotOutEntry comes after the JIT fields, when there are any."

	^ jitBoolean ifTrue: [ 416 ] ifFalse: [ 296 ]
]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offAotOutPcWithJIT: jitBoolean [

	^ jitBoolean ifTrue: [ 432 ] ifFalse: [ 312 ]
]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offArgcP [ ^ 80 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offArrApCi [ ^ 372 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offArrAtCi [ ^ 360 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offAssocCi [ ^ 284 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offBarrApCi [ ^ 380 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offBarrAtCi [ ^ 368 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offBarrSzCi [ ^ 396 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offBlkCnts [ ^ 336 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offBstrApCi [ ^ 376 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offBstrAtCi [ ^ 364 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offBsymEqCi [ ^ 392 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offCharEqId [ ^ 400 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offCleanClCi [ ^ 288 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offEqIdentTbl [ ^ 384 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offFalse [ ^ 16 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offFreeStartP [ ^ 64 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offHiddenRoots [ ^ 48 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offInt32ApMatch [ ^ 404 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offInt32AtMatch [ ^ 292 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offJitBaselr [ ^ 352 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offJitBasersp [ ^ 344 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offJitMega [ ^ 408 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offJitMtbl [ ^ 304 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offJitOutent [ ^ 328 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offJitScr0 [ ^ 312 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offJitScr1 [ ^ 320 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offMc [ ^ 24 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offNewMask [ ^ 104 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offNewStart [ ^ 112 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offNil [ ^ 0 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offOldMask [ ^ 96 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offOutFp [ ^ 208 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offOutIp [ ^ 192 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offOutMethod [ ^ 216 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offOutSp [ ^ 200 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offOutTos [ ^ 224 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPermStart [ ^ 120 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPointHdr [ ^ 232 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimAt [ ^ 160 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimAtput [ ^ 176 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimClass [ ^ 136 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimFcl [ ^ 128 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimFclNocs [ ^ 272 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimIdent [ ^ 144 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimIdhash [ ^ 264 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimMkpt [ ^ 240 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimNew [ ^ 152 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimNewArg [ ^ 256 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimSat [ ^ 168 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimSatput [ ^ 184 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offPrimSize [ ^ 248 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offRetmap [ ^ 296 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offScavThrP [ ^ 72 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offSpaceMask [ ^ 88 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offSplSels [ ^ 56 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offStackLimP [ ^ 40 ]

{ #category : 'offsets' }
LLVMHotStateOffsets class >> offTrue [ ^ 8 ]

{ #category : 'fp offsets' }
LLVMHotStateOffsets class >> fpOffTag: anInteger [

	^ anInteger >= 0
		  ifTrue: [ 'p' , anInteger printString ]
		  ifFalse: [ 'm' , anInteger negated printString ]
]

{ #category : 'fp offsets' }
LLVMHotStateOffsets class >> specialFpOffsets [

	^ #( 16 24 32 40 -40 -48 -56 -64 -72 -80 -88 -96 )
]

{ #category : 'intrinsics' }
LLVMHotStateOffsets class >> pass1TerminatingIntrinsics [

	^ #(
		  'vm_dispatch_next'
		  'vm_branch_rel'
		  'vm_branch_back_rel'
		  'vm_branch_if_true'
		  'vm_branch_if_false'
		  'vm_cmp_branch_or_push'
		  'vm_send_selector'
		  'vm_send_super'
		  'vm_send_closure_value'
		  'vm_return_method'
		  'vm_return_block'
		  'vm_cold_generic'
		  'vm_cold_arith_mixed'
		  'vm_cold_float_box'
		  'vm_cold_marry_this_context'
		  'vm_cold_marry_for_closure'
		  'vm_cold_context_ivar'
	  ) asSet
]

{ #category : 'intrinsics' }
LLVMHotStateOffsets class >> pass2TerminatingIntrinsics [

	^ self pass1TerminatingIntrinsics
		  addAll: #( 'vm_branch_cond_i1' 'vm_send_pic' 'vm_send_pic_special' );
		  yourself
]

{ #category : 'opcodes' }
LLVMHotStateOffsets class >> opcodeTable [
	"Return Dictionary mapping SistaV1 opcode (0..255) -> { canonicalFnName . slotImm }.
	 Unmapped opcodes route to @llvmir_thunk_generic_s{0,1}."

	| t |
	t := Dictionary new: 256.
	0 to: 15 do: [ :i | t at: i put: { 'bc_push_ivar'. i } ].
	0 to: 15 do: [ :i | t at: 16 + i put: { 'bc_push_lit_var'. i } ].
	0 to: 31 do: [ :i | t at: 32 + i put: { 'bc_push_lit'. i } ].
	0 to: 11 do: [ :i | t at: 64 + i put: { 'bc_push_temp'. i } ].
	t
		at: 76 put: #( 'bc_push_rcvr' 0 );
		at: 77 put: #( 'bc_push_true' 0 );
		at: 78 put: #( 'bc_push_false' 0 );
		at: 79 put: #( 'bc_push_nil' 0 );
		at: 80 put: #( 'bc_push_zero' 0 );
		at: 81 put: #( 'bc_push_one' 0 );
		at: 82 put: #( 'bc_push_this_context' 0 );
		at: 83 put: #( 'bc_dup' 0 );
		at: 88 put: #( 'bc_return_rcvr' 0 );
		at: 89 put: #( 'bc_return_true' 0 );
		at: 90 put: #( 'bc_return_false' 0 );
		at: 91 put: #( 'bc_return_nil' 0 );
		at: 92 put: #( 'bc_return_top' 0 );
		at: 93 put: #( 'bc_return_nil_block' 0 );
		at: 94 put: #( 'bc_return_top_block' 0 );
		at: 95 put: #( 'bc_ext_nop' 0 );
		at: 96 put: #( 'bc_send_add' 0 );
		at: 97 put: #( 'bc_send_sub' 0 );
		at: 98 put: #( 'bc_send_lt' 0 );
		at: 99 put: #( 'bc_send_gt' 0 );
		at: 100 put: #( 'bc_send_le' 0 );
		at: 101 put: #( 'bc_send_ge' 0 );
		at: 102 put: #( 'bc_send_eq' 0 );
		at: 103 put: #( 'bc_send_ne' 0 );
		at: 104 put: #( 'bc_send_mul' 0 );
		at: 105 put: #( 'bc_send_div' 0 );
		at: 106 put: #( 'bc_send_mod' 0 );
		at: 107 put: #( 'bc_send_make_point' 0 );
		at: 108 put: #( 'bc_send_bitshift' 0 );
		at: 109 put: #( 'bc_send_intdiv' 0 );
		at: 110 put: #( 'bc_send_bitand' 0 );
		at: 111 put: #( 'bc_send_bitor' 0 );
		at: 112 put: #( 'bc_send_at' 0 );
		at: 113 put: #( 'bc_send_at_put' 0 );
		at: 114 put: #( 'bc_send_size' 0 ).
	#( 115 116 117 123 124 125 ) do: [ :op |
		t at: op put: { 'bc_send_special'. op - 96 } ].
	t
		at: 118 put: #( 'bc_send_identical' 0 );
		at: 119 put: #( 'bc_send_class' 0 );
		at: 120 put: #( 'bc_send_not_identical' 0 );
		at: 121 put: #( 'bc_send_value_0' 0 );
		at: 122 put: #( 'bc_send_value_1' 0 );
		at: 126 put: #( 'bc_send_point_x' 0 );
		at: 127 put: #( 'bc_send_point_y' 0 ).
	0 to: 15 do: [ :i |
		t at: 128 + i put: { 'bc_send_lit_0'. i }.
		t at: 144 + i put: { 'bc_send_lit_1'. i }.
		t at: 160 + i put: { 'bc_send_lit_2'. i } ].
	0 to: 7 do: [ :i |
		t at: 176 + i put: { 'bc_jump_short'. i }.
		t at: 184 + i put: { 'bc_jump_true_short'. i }.
		t at: 192 + i put: { 'bc_jump_false_short'. i }.
		t at: 200 + i put: { 'bc_pop_store_ivar'. i }.
		t at: 208 + i put: { 'bc_pop_store_temp'. i } ].
	t
		at: 216 put: #( 'bc_pop' 0 );
		at: 225 put: #( 'bc_extb_jump' 0 );
		at: 226 put: #( 'bc_push_ivar_u8' 0 );
		at: 227 put: #( 'bc_push_lit_var_u8' 0 );
		at: 228 put: #( 'bc_push_lit_u8' 0 );
		at: 229 put: #( 'bc_push_temp_u8' 0 );
		at: 231 put: #( 'bc_push_new_array' 0 );
		at: 232 put: #( 'bc_push_int_u8' 0 );
		at: 233 put: #( 'bc_push_char_u8' 0 );
		at: 234 put: #( 'bc_send_ext' 0 );
		at: 235 put: #( 'bc_send_super_ext' 0 );
		at: 237 put: #( 'bc_jump_u8' 0 );
		at: 238 put: #( 'bc_jump_true_u8' 0 );
		at: 239 put: #( 'bc_jump_false_u8' 0 );
		at: 240 put: #( 'bc_pop_store_ivar_u8' 0 );
		at: 242 put: #( 'bc_pop_store_temp_u8' 0 );
		at: 243 put: #( 'bc_store_ivar_u8' 0 );
		at: 245 put: #( 'bc_store_temp_u8' 0 );
		at: 249 put: #( 'bc_push_full_closure' 0 );
		at: 251 put: #( 'bc_push_remote_temp' 0 );
		at: 252 put: #( 'bc_store_remote_temp' 0 );
		at: 253 put: #( 'bc_pop_store_remote_temp' 0 ).
	^ t
]

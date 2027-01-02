"
Orchestrator for all 137 specialized Pass 2 Copy-and-Patch stencils (Entry-1
callee prologues, 4-way PIC cold companions, 0-arg SMI PIC, hardware-RSB super
send PICs, SmallInt-hot / SmallFloat64+megamorphic-cold arithmetic, collection,
comparison & equality splits, fused superinstruction companions, ReturnMap slow
returns, CompiledBlock NLR returns, and FP-offset remote temp stencils) across
`x86_64` and `aarch64`.
"
Class {
	#name : 'LLVMPass2SpecializedStencils',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'utilities' }
LLVMPass2SpecializedStencils class >> callingConventionForTarget: targetString [

	targetString = 'x86_64' ifTrue: [ ^ 'ghccc ' ].
	targetString = 'aarch64' ifTrue: [ ^ 'preserve_nonecc ' ].
	self error: 'Unsupported Pass-2 target: ' , targetString printString
]

{ #category : 'emitting' }
LLVMPass2SpecializedStencils class >> emitAllForTarget: targetString [
	"Convenience entry point answering an OrderedCollection of all specialized stencil IR chunks."

	| parts |
	parts := OrderedCollection new: 140.
	self
		emitAllForTarget: targetString
		callingConvention: (self callingConventionForTarget: targetString)
		into: parts.
	^ parts
]

{ #category : 'emitting' }
LLVMPass2SpecializedStencils class >> emitAllForTarget: targetString callingConvention: ccStr into: partsOrderedCollection [
	"Append all specialized Pass 2 stencils in the exact emission order of the former lower_pass2.py."

	"1. Specialized Entry-1 callee fast prologues (na in {0, 1, 2, n} x nn in {0..4, any}) + cold tail"
	{
		{ 0. 'na0' }.
		{ 1. 'na1' }.
		{ 2. 'na2' }.
		{ nil. 'nan' } } do: [ :naSpec |
		| naVal naTag |
		naVal := naSpec first.
		naTag := naSpec second.
		{
			{ 0. 'nn0' }.
			{ 1. 'nn1' }.
			{ 2. 'nn2' }.
			{ 3. 'nn3' }.
			{ 4. 'nn4' }.
			{ nil. 'nny' } } do: [ :nnSpec |
			partsOrderedCollection add:
				(LLVMPass2PicAndPrologueStencils
					 emitPrologueStencilNamed: 'jit_prologue_' , naTag , '_' , nnSpec second
					 callingConvention: ccStr
					 target: targetString
					 fixedNa: naVal
					 fixedNn: nnSpec first) ] ].
	partsOrderedCollection add:
		(LLVMPass2PicAndPrologueStencils
			 emitPrologueColdStencilCallingConvention: ccStr
			 target: targetString).

	"2. Cold companions for 4-way PIC sends (Ways 1..3 + Mega + Miss)"
	{
		{ 'send_pic_0_cold'. 0. false }.
		{ 'send_pic_1_cold'. 1. false }.
		{ 'send_pic_2_cold'. 2. false }.
		{ 'send_pic_n_cold'. nil. false }.
		{ 'send_pic_special_0_cold'. 0. true }.
		{ 'send_pic_special_1_cold'. 1. true }.
		{ 'send_pic_special_2_cold'. 2. true } } do: [ :spec |
		partsOrderedCollection add:
			(LLVMPass2PicAndPrologueStencils
				 emitSendPicColdStencilNamed: spec first
				 callingConvention: ccStr
				 target: targetString
				 fixedNargs: spec second
				 isSpecial: spec third) ].

	"3. Ultra-lean 0-arg PIC send for statically known SmallInt TOS"
	partsOrderedCollection add:
		(LLVMPass2PicAndPrologueStencils
			 emitSendPic0SmiS1StencilCallingConvention: ccStr
			 target: targetString).

	"4. Direct monomorphic hardware-RSB super send stencils (0..2 and n args) + cold miss companions"
	#( 0 1 2 nil ) do: [ :naV |
		| naTag |
		naTag := naV ifNil: [ 'n' ] ifNotNil: [ naV printString ].
		#( 0 1 ) do: [ :s |
			partsOrderedCollection add:
				(LLVMPass2PicAndPrologueStencils
					 emitSendSuperPicStencilNamed:
						 'send_super_pic_' , naTag , '_s' , s printString
					 callingConvention: ccStr
					 target: targetString
					 fixedNargs: naV
					 inTos: s) ].
		partsOrderedCollection add:
			(LLVMPass2PicAndPrologueStencils
				 emitSendSuperPicColdStencilNamed:
					 'send_super_pic_' , naTag , '_cold'
				 callingConvention: ccStr
				 target: targetString
				 fixedNargs: naV) ].

	"5. Hot SmallInt-only split stencils + SmallFloat/mixed/RSB-mega cold companions for +, -, *"
	partsOrderedCollection
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFastAddsubS1StencilNamed: 'send_add_fast_s1'
				 callingConvention: ccStr
				 isSub: false);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFastAddsubS1StencilNamed: 'send_sub_fast_s1'
				 callingConvention: ccStr
				 isSub: true);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFastMulS1StencilNamed: 'send_mul_fast_s1'
				 callingConvention: ccStr);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitArithColdS1StencilNamed: 'send_add_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 opKind: 'add');
		add: (LLVMPass2ArithAndCollectionStencils
				 emitArithColdS1StencilNamed: 'send_sub_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 opKind: 'sub');
		add: (LLVMPass2ArithAndCollectionStencils
				 emitArithColdS1StencilNamed: 'send_mul_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 opKind: 'mul').

	"6. Hot pointer-Array split stencils + ByteString/ByteArray/mega_send cold companions"
	partsOrderedCollection
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFastAtS1StencilNamed: 'send_at_fast_s1'
				 callingConvention: ccStr);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitAtColdS1StencilCallingConvention: ccStr
				 target: targetString);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFastAtPutS1StencilNamed: 'send_at_put_fast_s1'
				 callingConvention: ccStr
				 popResult: false);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitAtPutColdS1StencilNamed: 'send_at_put_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 popResult: false);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFastAtPutS1StencilNamed: 'send_at_put_pop_fast_s1'
				 callingConvention: ccStr
				 popResult: true);
		add: (LLVMPass2ArithAndCollectionStencils
				 emitAtPutColdS1StencilNamed: 'send_at_put_pop_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 popResult: true).

	"7. Hot Array-only send_size split stencils + ByteString/ByteArray/mega_send_0 cold companions"
	#( 0 1 ) do: [ :s |
		partsOrderedCollection
			add: (LLVMPass2ArithAndCollectionStencils
					 emitFastSizeStencilNamed: 'send_size_fast_s' , s printString
					 callingConvention: ccStr
					 inTos: s);
			add: (LLVMPass2ArithAndCollectionStencils
					 emitSizeColdStencilNamed: 'send_size_cold_s' , s printString
					 callingConvention: ccStr
					 target: targetString
					 inTos: s) ].

	"8. Cold companions for vm_return_method and vm_return_block (sp == vm->jitBaseRsp)"
	{
		{ 0. 'na0' }.
		{ 1. 'na1' }.
		{ 2. 'na2' }.
		{ nil. 'nan' } } do: [ :naSpec |
		| naVal naTag |
		naVal := naSpec first.
		naTag := naSpec second.
		partsOrderedCollection
			add: (LLVMPass2CmpAndReturnStencils
					 emitReturnSlowStencilNamed: 'jit_return_slow_' , naTag
					 callingConvention: ccStr
					 target: targetString
					 fixedNargs: naVal
					 flushTos: false
					 isBlockRet: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitReturnSlowStencilNamed: 'jit_return_slow_s1_' , naTag
					 callingConvention: ccStr
					 target: targetString
					 fixedNargs: naVal
					 flushTos: true
					 isBlockRet: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitReturnSlowStencilNamed: 'jit_return_block_slow_' , naTag
					 callingConvention: ccStr
					 target: targetString
					 fixedNargs: naVal
					 flushTos: false
					 isBlockRet: true);
			add: (LLVMPass2CmpAndReturnStencils
					 emitReturnSlowStencilNamed: 'jit_return_block_slow_s1_' , naTag
					 callingConvention: ccStr
					 target: targetString
					 fixedNargs: naVal
					 flushTos: true
					 isBlockRet: true) ].

	"9. Dedicated Non-Local Return stencils for ops 88..92 inside CompiledBlocks"
	#( 'rcvr' 'true' 'false' 'nil' 'top' ) do: [ :vkind |
		#( 0 1 ) do: [ :s |
			partsOrderedCollection add:
				(LLVMPass2CmpAndReturnStencils
					 emitReturnNlrStencilNamed:
						 'return_' , vkind , '_nlr_s' , s printString
					 callingConvention: ccStr
					 target: targetString
					 valKind: vkind
					 inTos: s) ] ].

	"10. SmallFloat64 cold companions for fused FP-temp arithmetic"
	partsOrderedCollection
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFusedTempFloatColdStencilNamed: 'fused_add_temp_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 kind: 'add');
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFusedTempFloatColdStencilNamed: 'fused_sub_temp_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 kind: 'sub');
		add: (LLVMPass2ArithAndCollectionStencils
				 emitFusedTempFloatColdStencilNamed: 'fused_add_temps_store_cold_s0'
				 callingConvention: ccStr
				 target: targetString
				 kind: 'add_temps_store').

	"11. Fast SmallInt-only split stencils for <, >, <=, >= (pushed, + jfalse, + jtrue) and their
	 cold companions, which compare SmallIntegers with Floats"
	#(
		#( 'lt' 'sge' 'slt' )
		#( 'gt' 'sle' 'sgt' )
		#( 'le' 'sgt' 'sle' )
		#( 'ge' 'slt' 'sge' )
	) do: [ :spec |
		| op jfPred jtPred |
		op := spec first.
		jfPred := spec second.
		jtPred := spec third.
		#( 0 1 ) do: [ :s |
			partsOrderedCollection
				add: (LLVMPass2CmpAndReturnStencils
						 emitFastOrdCmpStencilNamed:
							 'fused_' , op , '_jfalse_fast_s' , s printString
						 callingConvention: ccStr
						 inTos: s
						 icmpPred: jfPred);
				add: (LLVMPass2CmpAndReturnStencils
						 emitFastOrdCmpStencilNamed:
							 'fused_' , op , '_jtrue_fast_s' , s printString
						 callingConvention: ccStr
						 inTos: s
						 icmpPred: jtPred);
				add: (LLVMPass2CmpAndReturnStencils
						 emitFastOrdPushStencilNamed:
							 'send_' , op , '_fast_s' , s printString
						 callingConvention: ccStr
						 inTos: s
						 icmpPred: jtPred).
			#(
				#( 'send_' '' 'push' )
				#( 'fused_' '_jfalse' 'jfalse' )
				#( 'fused_' '_jtrue' 'jtrue' )
			) do: [ :form |
				partsOrderedCollection add:
					(LLVMPass2CmpAndReturnStencils
						 emitNumericOrdColdStencilNamed:
							 form first , op , form second , '_cold_s' , s printString
						 callingConvention: ccStr
						 target: targetString
						 op: op
						 mode: form third
						 argument: 'stack'
						 inTos: s) ] ] ].

	"11b. The same cold companions for a constant or temporary argument (`x < 1 ifTrue:`, `x <= size ifTrue:`)"
	#( 'lt' 'le' ) do: [ :op |
		#( 0 1 ) do: [ :s |
			partsOrderedCollection add:
				(LLVMPass2CmpAndReturnStencils
					 emitNumericOrdColdStencilNamed:
						 'fused_' , op , '_imm_jfalse_cold_s' , s printString
					 callingConvention: ccStr
					 target: targetString
					 op: op
					 mode: 'jfalse'
					 argument: 'imm'
					 inTos: s) ].
		partsOrderedCollection add:
			(LLVMPass2CmpAndReturnStencils
				 emitNumericOrdColdStencilNamed: 'fused_' , op , '_temp_jfalse_cold_s1'
				 callingConvention: ccStr
				 target: targetString
				 op: op
				 mode: 'jfalse'
				 argument: 'temp'
				 inTos: 1) ].

	"12. Fused pushIvar(0..15) + 0-arg PIC send (`self ivar msg`)"
	#( 0 1 ) do: [ :s |
		partsOrderedCollection add:
			(LLVMPass2PicAndPrologueStencils
				 emitFusedPushIvarSendPic0StencilNamed:
					 'fused_push_ivar_send_pic_0_s' , s printString
				 callingConvention: ccStr
				 target: targetString
				 inTos: s) ].

	"13. Fast split equality & inequality stencils (SmallInt hot + SmallFloat/Character/Object/ByteSymbol/mega cold)"
	#( 0 1 ) do: [ :s |
		| sStr |
		sStr := s printString.
		partsOrderedCollection
			add: (LLVMPass2CmpAndReturnStencils
					 emitFastEqStencilNamed: 'send_eq_fast_s' , sStr
					 callingConvention: ccStr
					 inTos: s
					 mode: 'push'
					 negate: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitEqColdStencilNamed: 'send_eq_cold_s' , sStr
					 callingConvention: ccStr
					 target: targetString
					 inTos: s
					 mode: 'push'
					 negate: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitFastEqStencilNamed: 'fused_eq_jfalse_fast_s' , sStr
					 callingConvention: ccStr
					 inTos: s
					 mode: 'jfalse'
					 negate: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitEqColdStencilNamed: 'fused_eq_jfalse_cold_s' , sStr
					 callingConvention: ccStr
					 target: targetString
					 inTos: s
					 mode: 'jfalse'
					 negate: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitFastEqStencilNamed: 'fused_eq_jtrue_fast_s' , sStr
					 callingConvention: ccStr
					 inTos: s
					 mode: 'jtrue'
					 negate: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitEqColdStencilNamed: 'fused_eq_jtrue_cold_s' , sStr
					 callingConvention: ccStr
					 target: targetString
					 inTos: s
					 mode: 'jtrue'
					 negate: false);
			add: (LLVMPass2CmpAndReturnStencils
					 emitFastEqStencilNamed: 'send_ne_fast_s' , sStr
					 callingConvention: ccStr
					 inTos: s
					 mode: 'push'
					 negate: true);
			add: (LLVMPass2CmpAndReturnStencils
					 emitEqColdStencilNamed: 'send_ne_cold_s' , sStr
					 callingConvention: ccStr
					 target: targetString
					 inTos: s
					 mode: 'push'
					 negate: true);
			add: (LLVMPass2CmpAndReturnStencils
					 emitFastEqStencilNamed: 'fused_ne_jfalse_fast_s' , sStr
					 callingConvention: ccStr
					 inTos: s
					 mode: 'jfalse'
					 negate: true);
			add: (LLVMPass2CmpAndReturnStencils
					 emitEqColdStencilNamed: 'fused_ne_jfalse_cold_s' , sStr
					 callingConvention: ccStr
					 target: targetString
					 inTos: s
					 mode: 'jfalse'
					 negate: true);
			add: (LLVMPass2CmpAndReturnStencils
					 emitFastEqStencilNamed: 'fused_ne_jtrue_fast_s' , sStr
					 callingConvention: ccStr
					 inTos: s
					 mode: 'jtrue'
					 negate: true);
			add: (LLVMPass2CmpAndReturnStencils
					 emitEqColdStencilNamed: 'fused_ne_jtrue_cold_s' , sStr
					 callingConvention: ccStr
					 target: targetString
					 inTos: s
					 mode: 'jtrue'
					 negate: true) ].

	"14. Specialized FP-offset + slot-offset remote temp stencils"
	partsOrderedCollection add:
		(LLVMPass2CmpAndReturnStencils
			 emitRemoteTempFpStencilsCallingConvention: ccStr
			 target: targetString).

	^ partsOrderedCollection
]

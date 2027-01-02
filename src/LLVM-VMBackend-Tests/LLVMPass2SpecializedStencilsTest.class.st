"
SUnit verification suite for `LLVMPass2SpecializedStencils`,
`LLVMPass2PicAndPrologueStencils`, `LLVMPass2ArithAndCollectionStencils`, and
`LLVMPass2CmpAndReturnStencils` across `x86_64` (`ghccc`) and `aarch64`
(`preserve_nonecc`).
"
Class {
	#name : 'LLVMPass2SpecializedStencilsTest',
	#superclass : 'TestCase',
	#category : 'LLVM-VMBackend-Tests',
	#package : 'LLVM-VMBackend-Tests'
}

{ #category : 'helpers' }
LLVMPass2SpecializedStencilsTest >> definedStencilNamesIn: irString [

	| names |
	names := OrderedCollection new.
	irString linesDo: [ :line |
		(line beginsWith: 'define ') ifTrue: [
			| atIdx parenIdx |
			atIdx := line findString: '@stencil_'.
			self assert: atIdx > 0.
			parenIdx := line findString: '(' startingAt: atIdx.
			self assert: parenIdx > atIdx.
			names add: (line copyFrom: atIdx + 1 to: parenIdx - 1) ] ].
	^ names asArray
]

{ #category : 'helpers' }
LLVMPass2SpecializedStencilsTest >> emittedIrForTarget: targetString [

	| parts cc |
	parts := OrderedCollection new.
	cc := LLVMPass2SpecializedStencils callingConventionForTarget: targetString.
	LLVMPass2SpecializedStencils
		emitAllForTarget: targetString
		callingConvention: cc
		into: parts.
	^ String lf join: parts
]

{ #category : 'helpers' }
LLVMPass2SpecializedStencilsTest >> extractFunctionNamed: stencilFuncName from: irString [

	| needle lines collecting out |
	needle := '@' , stencilFuncName , '('.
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
				ln = '}' ifTrue: [
					out := String lf join: lines.
					^ out ] ] ].
	self fail: 'Missing stencil function ' , stencilFuncName.
	^ ''
]

{ #category : 'helpers' }
LLVMPass2SpecializedStencilsTest >> prepareObjectAt: address classIndex: classIndex format: format slots: slots on: machine [

	machine
		integerAt: address size: 4 put: classIndex + (format bitShift: 24);
		integerAt: address + 7 size: 1 put: (slots min: 255).
	slots >= 255 ifTrue: [ machine wordAt: address - 8 put: slots + (255 bitShift: 56) ].
	{
		(LLVMHotStateOffsets offBstrAtCi -> 52).
		(LLVMHotStateOffsets offBstrApCi -> 52).
		(LLVMHotStateOffsets offBarrAtCi -> 50).
		(LLVMHotStateOffsets offBarrApCi -> 50).
		(LLVMHotStateOffsets offBarrSzCi -> 50).
		(LLVMHotStateOffsets offInt32AtMatch -> 0).
		(LLVMHotStateOffsets offInt32ApMatch -> 0) } do: [ :each |
		machine integerAt: LLVMIrMachine vmAddress + each key size: 4 put: each value ]
]

{ #category : 'helpers' }
LLVMPass2SpecializedStencilsTest >> run: stencilName in: irString stack: anArray prepare: aBlock [
	"Run the stencil, whose name ends with the state of the tos register, on a stack that holds anArray, top first."

	| machine |
	machine := LLVMIrMachine atBytecodeWithStack: anArray tosInRegister: (stencilName endsWith: '_s1').
	aBlock value: machine.
	machine run: (self extractFunctionNamed: 'stencil_' , stencilName from: irString) lines.
	^ machine
]

{ #category : 'helpers' }
LLVMPass2SpecializedStencilsTest >> smallIntegerOop: anInteger [

	^ ((anInteger bitShift: 3) + 1) bitAnd: 16rFFFFFFFFFFFFFFFF
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testArithmeticAndCollectionSplitStencils [

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir addFast mulFast addCold atFast atCold atPutFast atPutPopFast sizeS0 sizeColdS0 ftfStore |
		ir := self emittedIrForTarget: target.

		addFast := self extractFunctionNamed: 'stencil_send_add_fast_s1' from: ir.
		self assert: (addFast includesSubstring: '@llvm.sadd.with.overflow.i64').
		self assert: (addFast includesSubstring: '@__vm_hole_cold').

		mulFast := self extractFunctionNamed: 'stencil_send_mul_fast_s1' from: ir.
		self assert: (mulFast includesSubstring: '@llvm.smul.with.overflow.i64').

		addCold := self extractFunctionNamed: 'stencil_send_add_cold_s1' from: ir.
		self assert: (addCold includesSubstring: '8070450532247928832').
		self assert: (addCold includesSubstring: '2305843009213693950').
		self assert: (addCold includesSubstring: '@__vm_hole_thunk_mega_send_1').
		self assert: (addCold includesSubstring: '@__vm_hole_thunk_arith_mixed_s1').

		atFast := self extractFunctionNamed: 'stencil_send_at_fast_s1' from: ir.
		self assert: (atFast includesSubstring: 'i64 ' , LLVMHotStateOffsets offArrAtCi printString).

		atCold := self extractFunctionNamed: 'stencil_send_at_cold_s1' from: ir.
		self assert: (atCold includesSubstring: 'i64 ' , LLVMHotStateOffsets offBstrAtCi printString).
		self assert: (atCold includesSubstring: 'i64 ' , LLVMHotStateOffsets offBarrAtCi printString).
		self assert: (atCold includesSubstring: 'i64 ' , LLVMHotStateOffsets offInt32AtMatch printString).
		self assert: (atCold includesSubstring: 'and i32 %hdr, ' , 16r1E3FFFFF printString).
		self assert: (atCold includesSubstring: 'sext i32 %w32 to i64').

		"The immutable bit is part of the header match of at:put:"
		#( 'stencil_send_at_put_cold_s1' 'stencil_send_at_put_pop_cold_s1' ) do: [ :name |
			| atPutCold |
			atPutCold := self extractFunctionNamed: name from: ir.
			self assert: (atPutCold includesSubstring: 'i64 ' , LLVMHotStateOffsets offInt32ApMatch printString).
			self assert: (atPutCold includesSubstring: 'and i32 %hdr, ' , 16r1EBFFFFF printString).
			self assert: (atPutCold includesSubstring: 'store i32 %w32, ptr %wep, align 4') ].

		atPutFast := self extractFunctionNamed: 'stencil_send_at_put_fast_s1' from: ir.
		self assert: (atPutFast includesSubstring: 'i64 %tos, i64 %method)').
		self assert: (atPutFast includesSubstring: 'i64 ' , LLVMHotStateOffsets offSpaceMask printString).

		atPutPopFast := self extractFunctionNamed: 'stencil_send_at_put_pop_fast_s1' from: ir.
		self assert: (atPutPopFast includesSubstring: 'i64 poison, i64 %method)').

		sizeS0 := self extractFunctionNamed: 'stencil_send_size_fast_s0' from: ir.
		self assert: (sizeS0 includesSubstring: 'icmp eq i32 %ci, 51').

		sizeColdS0 := self extractFunctionNamed: 'stencil_send_size_cold_s0' from: ir.
		self assert: (sizeColdS0 includesSubstring: '@__vm_hole_thunk_mega_send_0').
		self assert: (sizeColdS0 includesSubstring: '@__vm_hole_thunk_generic_s0').

		ftfStore := self extractFunctionNamed: 'stencil_fused_add_temps_store_cold_s0' from: ir.
		self assert: (ftfStore includesSubstring: 'fadd double %xd, %yd').
		self assert: (ftfStore includesSubstring: '@__vm_hole_thunk_generic_s0') ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testByteAccessInTheColdStencilsStopsAtTheLastByte [
	"An object of n bytes has the indexes 1 to n. Any other index is left to the interpreter, with the stack as it was."

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir |
		ir := self emittedIrForTarget: target.
		#( 1 5 8 2045 ) do: [ :bytes |
			#( 50 52 ) do: [ :classIndex |
				| slots format element |
				slots := bytes + 7 // 8.
				format := 16 + (slots * 8 - bytes).
				element := [ :byte |
					           classIndex = 52
						           ifTrue: [ byte * 8 + 2 ]
						           ifFalse: [ self smallIntegerOop: byte ] ].
				{ 0. 1. bytes. (bytes + 1). -1 } do: [ :index |
					#( 'send_at_cold_s1' 'send_at_put_cold_s1' 'send_at_put_pop_cold_s1' ) do: [ :name |
						| isPut isInside stack machine found |
						isPut := name includesSubstring: '_put_'.
						isInside := index between: 1 and: bytes.
						stack := {
							         (self smallIntegerOop: index).
							         16r9008 }.
						isPut ifTrue: [ stack := { element value: 200 } , stack ].
						machine := self
							           run: name
							           in: ir
							           stack: stack , #( 1001 )
							           prepare: [ :m |
								           self prepareObjectAt: 16r9008 classIndex: classIndex format: format slots: slots on: m.
								           m integerAt: 16r9010 + index - 1 size: 1 put: 99 ].
						found := {
							         machine target.
							         (machine stackFrom: machine arguments third).
							         machine arguments fifth.
							         (machine integerAt: 16r9010 + index - 1 size: 1) }.
						self
							assert: { name. bytes. index. found } printString
							equals: {
									name.
									bytes.
									index.
									(isInside
										 ifTrue: [
											 {
												 '@__vm_hole_fallthrough'.
												 #( 1001 ).
												 ((name includesSubstring: '_pop_')
													  ifTrue: [ #poison ]
													  ifFalse: [
														  element value: (isPut
																   ifTrue: [ 200 ]
																   ifFalse: [ 99 ]) ]).
												 (isPut
													  ifTrue: [ 200 ]
													  ifFalse: [ 99 ]) } ]
										 ifFalse: [
											 {
												 '@__vm_hole_thunk_generic_s1'.
												 (stack allButFirst , #( 1001 )).
												 stack first.
												 99 } ]) } printString ] ] ] ] ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testCallingConventionsAndSignatures [

	#(
		#( 'x86_64' 'ghccc ' 'preserve_nonecc' )
		#( 'aarch64' 'preserve_nonecc ' 'ghccc' )
	) do: [ :spec |
		| target expectedCc forbiddenCc ir defineCount musttailCount |
		target := spec first.
		expectedCc := spec second.
		forbiddenCc := spec third.
		ir := self emittedIrForTarget: target.
		self deny: (ir includesSubstring: forbiddenCc).
		defineCount := 0.
		musttailCount := 0.
		ir linesDo: [ :ln |
			(ln beginsWith: 'define ') ifTrue: [
				defineCount := defineCount + 1.
				self assert: (ln beginsWith: 'define dso_local ' , expectedCc , 'i64 @stencil_').
				self assert: (ln endsWith: '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {') ].
			(ln includesSubstring: 'musttail call ') ifTrue: [
				musttailCount := musttailCount + 1.
				self assert: (ln includesSubstring: 'musttail call ' , expectedCc , 'i64 ') ] ].
		self assert: defineCount equals: 176.
		self assert: musttailCount > 250 ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testComparisonEqualityRemoteTempAndReturnStencils [

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir ordLt eqColdJfalse neColdPush retSlow retBlkSlow nlrTrue rtfPop |
		ir := self emittedIrForTarget: target.

		ordLt := self extractFunctionNamed: 'stencil_fused_lt_jfalse_fast_s1' from: ir.
		self assert: (ordLt includesSubstring: 'icmp sge i64 %r, %tos').

		eqColdJfalse := self extractFunctionNamed: 'stencil_fused_eq_jfalse_cold_s1' from: ir.
		self assert: (eqColdJfalse includesSubstring: 'i64 ' , LLVMHotStateOffsets offCharEqId printString).
		self assert: (eqColdJfalse includesSubstring: 'i64 ' , LLVMHotStateOffsets offEqIdentTbl printString).
		self assert: (eqColdJfalse includesSubstring: 'i64 ' , LLVMHotStateOffsets offBsymEqCi printString).
		self assert: (eqColdJfalse includesSubstring: 'mg_mbb:').
		target = 'aarch64' ifTrue: [
			self assert: (eqColdJfalse includesSubstring: 'asm sideeffect "", "=r,0"(ptr @__vm_hole_cur_ip_off)') ].

		neColdPush := self extractFunctionNamed: 'stencil_send_ne_cold_s0' from: ir.
		self deny: (neColdPush includesSubstring: 'i64 ' , LLVMHotStateOffsets offEqIdentTbl printString).
		self assert: (neColdPush includesSubstring: 'fcmp une double %xd, %yd').

		retSlow := self extractFunctionNamed: 'stencil_jit_return_slow_s1_na2' from: ir.
		self assert: (retSlow includesSubstring: 'icmp uge i32 ').
		self assert: (retSlow includesSubstring: '16777216').
		self assert: (retSlow includesSubstring: '131071').
		self assert: (retSlow includesSubstring: '@__vm_hole_thunk_return_miss').

		retBlkSlow := self extractFunctionNamed: 'stencil_jit_return_block_slow_na0' from: ir.
		self deny: (retBlkSlow includesSubstring: '16777216').
		self assert: (retBlkSlow includesSubstring: '@__vm_hole_thunk_caller_return').

		nlrTrue := self extractFunctionNamed: 'stencil_return_true_nlr_s1' from: ir.
		self assert: (nlrTrue includesSubstring: 'i64 ' , LLVMHotStateOffsets offTrue printString).
		self assert: (nlrTrue includesSubstring: '@__vm_hole_thunk_return').

		rtfPop := self extractFunctionNamed: 'stencil_pop_store_remote_temp_fp_s0' from: ir.
		self assert: (rtfPop includesSubstring: 'i64 ' , LLVMHotStateOffsets offOldMask printString).
		self assert: (rtfPop includesSubstring: 'getelementptr inbounds i64, ptr %sp, i64 1') ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testFastComparesAnswerWhatSmalltalkAnswers [

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir |
		ir := self emittedIrForTarget: target.
		#( #( 'lt' #< ) #( 'le' #<= ) #( 'gt' #> ) #( 'ge' #>= ) #( 'eq' #= ) #( 'ne' #~= ) ) do: [ :spec |
			#( '_s0' '_s1' ) do: [ :state |
				#( #( 3 3 ) #( 3 5 ) #( 5 3 ) #( -4 2 ) #( 2 -4 ) ) do: [ :pair |
					| stack answer exitOf |
					stack := {
						         (self smallIntegerOop: pair second).
						         (self smallIntegerOop: pair first).
						         1001 }.
					answer := pair first perform: spec second with: pair second.
					exitOf := [ :name |
						          | machine |
						          machine := self run: name , '_fast' , state in: ir stack: stack prepare: [ :m |  ].
						          {
							          machine target.
							          (machine stackFrom: machine arguments third).
							          machine arguments fifth } ].
					self
						assert: (exitOf value: 'send_' , spec first)
						equals: {
								'@__vm_hole_fallthrough'.
								#( 1001 ).
								(answer
									 ifTrue: [ LLVMIrMachine trueOop ]
									 ifFalse: [ LLVMIrMachine falseOop ]) }.
					{
						(answer -> '_jtrue').
						(answer not -> '_jfalse') } do: [ :jump |
						self
							assert: (exitOf value: 'fused_' , spec first , jump value)
							equals: {
									(jump key
										 ifTrue: [ '@__vm_hole_target' ]
										 ifFalse: [ '@__vm_hole_fallthrough' ]).
									#( 1001 ).
									#poison } ] ] ] ] ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testHardwareRsbInlineAsmAndZeroCAbiCallInvariants [

	| prevLine rsbCount |
	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir |
		ir := self emittedIrForTarget: target.
		target = 'x86_64'
			ifTrue: [
				self assert: (ir includesSubstring: 'asm sideeffect "callq *$5"').
				self assert: (ir includesSubstring: 'asm sideeffect "callq *$6"').
				self deny: (ir includesSubstring: 'blr $6') ]
			ifFalse: [
				self assert: (ir includesSubstring: 'asm sideeffect "str x30, [sp, #-16]!\0A\09blr $6\0A\09ldr x30, [sp], #16"').
				self deny: (ir includesSubstring: 'callq *') ].

		prevLine := ''.
		rsbCount := 0.
		ir linesDo: [ :ln |
			| trimmed |
			trimmed := ln trimBoth.
			(trimmed beginsWith: 'ret i64 ') ifTrue: [
				self
					assert: (prevLine includesSubstring: '= musttail call ')
					description: 'Every ret i64 must be immediately preceded by a musttail call' ].
			((trimmed includesSubstring: ' call ') and: [
				 (trimmed includesSubstring: 'musttail call ') not ]) ifTrue: [
				| isInlineAsm isOverflowIntrinsic |
				isInlineAsm := trimmed includesSubstring: ' asm sideeffect '.
				isOverflowIntrinsic := (trimmed includesSubstring: '@llvm.sadd.with.overflow.i64')
					                       or: [
						                       (trimmed includesSubstring: '@llvm.ssub.with.overflow.i64')
							                       or: [ trimmed includesSubstring: '@llvm.smul.with.overflow.i64' ] ].
				isInlineAsm ifTrue: [ rsbCount := rsbCount + 1 ].
				self
					assert: (isInlineAsm or: [ isOverflowIntrinsic ])
					description: 'Zero C ABI calls allowed inside Pass 2 stencils: ' , trimmed ].
			trimmed isEmpty ifFalse: [ prevLine := trimmed ] ].
		self assert: rsbCount >= 30 ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testMegamorphicSendsPassTheirSelector [
	"The cold stencils send their special selector to a receiver of any other class. The callee finds the arguments and the
	 receiver of a send with arguments on the stack, and the caller goes on with what the callee leaves."

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir |
		ir := self emittedIrForTarget: target.
		#( #( 'send_add_cold_s1' #+ ) #( 'send_sub_cold_s1' #- ) #( 'send_mul_cold_s1' #* ) #( 'send_at_cold_s1' #at: )
		   #( 'send_at_put_cold_s1' #at:put: ) #( 'send_at_put_pop_cold_s1' #at:put: ) #( 'send_size_cold_s0' #size )
		   #( 'send_size_cold_s1' #size ) #( 'fused_add_temp_cold_s1' #+ ) #( 'fused_sub_temp_cold_s1' #- ) ) do: [ :spec |
			| receiver arguments isFused machine call index |
			receiver := 16r8000.
			arguments := (1 to: spec second numArgs) collect: [ :i | self smallIntegerOop: i ].
			isFused := spec first beginsWith: 'fused_'.
			machine := self
				           run: spec first
				           in: ir
				           stack: (isFused
						            ifTrue: [ { receiver. 1001 } ]
						            ifFalse: [ arguments reversed , { receiver. 1001 } ])
				           prepare: [ :m |
					           self prepareObjectAt: receiver classIndex: 1000 format: 1 slots: 2 on: m.
					           m
						           immediate: 'imm0' put: 40;
						           wordAt: (m valueOf: '%fp') + 40 put: (self smallIntegerOop: 1);
						           vmFieldAt: LLVMHotStateOffsets offSplSels put: 16r9000;
						           callResult: #( 16r2FF8 16r5100 77 16r6100 0 0 ).
					           0 to: 31 do: [ :i | m wordAt: 16r9000 + 8 + (i * 16) put: 16rA000 + i ] ].
			self assert: machine calls size equals: 1.
			call := machine calls first.
			index := call last - 16rA000.
			self assert: spec first , ' ' , (Smalltalk specialSelectorAt: index + 1) equals: spec first , ' ' , spec second.
			self
				assert: (machine nameOfAddress: call first)
				equals: '@__vm_hole_thunk_mega_send_' , arguments size printString.
			self assert: call third equals: LLVMIrMachine ipAddress + (isFused
					 ifTrue: [ 2 ]
					 ifFalse: [ 0 ]).
			self
				assert: (machine stackFrom: call fourth)
				equals: (arguments isEmpty
						 ifTrue: [ #( 1001 ) ]
						 ifFalse: [ arguments reversed , { receiver. 1001 } ]).
			self assert: (call at: 6) equals: receiver.
			self assert: machine target equals: '@__vm_hole_fallthrough'.
			self
				assert: machine arguments allButFirst asArray
				equals: {
						#poison.
						16r2FF8.
						16r5100.
						((spec first includesSubstring: '_pop_')
							 ifTrue: [ #poison ]
							 ifFalse: [ 77 ]).
						16r6100 } ] ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testMixedNumberComparisonsAreColdInlineCode [
	"SmallInteger with Float comparisons are answered in the cold stencils. Only SmallIntegers
	 that a double always represents are converted; everything else goes to arith_mixed."

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir names |
		ir := self emittedIrForTarget: target.
		names := OrderedCollection new.
		#( 'lt' 'gt' 'le' 'ge' ) do: [ :op |
			#( 'send_' 'fused_' 'fused_' ) with: #( '' '_jfalse' '_jtrue' ) do: [ :prefix :suffix |
				#( 's0' 's1' ) do: [ :state |
					names add: 'stencil_' , prefix , op , suffix , '_cold_' , state ] ] ].
		names addAll: #( 'stencil_fused_lt_imm_jfalse_cold_s0' 'stencil_fused_lt_imm_jfalse_cold_s1'
			   'stencil_fused_le_imm_jfalse_cold_s0' 'stencil_fused_le_imm_jfalse_cold_s1'
			   'stencil_fused_lt_temp_jfalse_cold_s1' 'stencil_fused_le_temp_jfalse_cold_s1' ).
		names do: [ :name |
			| fn |
			fn := self extractFunctionNamed: name from: ir.
			self assert: (fn includesSubstring: 'sitofp i64 ').
			self assert: (fn includesSubstring: 'icmp ult i64 ').
			self assert: (fn includesSubstring: '9007199254740992').
			self assert: (fn includesSubstring: 'fcmp o').
			self assert: (fn includesSubstring: '@__vm_hole_thunk_arith_mixed_s') ].

		"The constant and temp forms stand for a push and a comparison: they name the comparison's bytecode"
		self assert: ((self extractFunctionNamed: 'stencil_fused_lt_imm_jfalse_cold_s1' from: ir)
				 includesSubstring: (target = 'x86_64' ifTrue: [ '@__vm_imm_imm1' ] ifFalse: [ '@__vm_hole_imm1' ])).
		self assert: ((self extractFunctionNamed: 'stencil_fused_eq_jfalse_cold_s1' from: ir)
				 includesSubstring: 'sitofp i64 ') ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testPartAndFunctionCountsAcrossTargets [

	| x64Parts a64Parts x64Ir a64Ir x64Names a64Names |
	x64Parts := OrderedCollection new.
	LLVMPass2SpecializedStencils
		emitAllForTarget: 'x86_64'
		callingConvention: 'ghccc '
		into: x64Parts.
	a64Parts := LLVMPass2SpecializedStencils emitAllForTarget: 'aarch64'.

	self assert: x64Parts size equals: 171.
	self assert: a64Parts size equals: 171.

	x64Ir := String lf join: x64Parts.
	a64Ir := String lf join: a64Parts.
	x64Names := self definedStencilNamesIn: x64Ir.
	a64Names := self definedStencilNamesIn: a64Ir.

	self assert: x64Names size equals: 176.
	self assert: x64Names asSet size equals: 176.
	self assert: x64Names equals: a64Names.
	self assert: x64Names first equals: 'stencil_jit_prologue_na0_nn0'.
	self assert: x64Names last equals: 'stencil_pop_store_remote_temp_fp_s1'
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testPicSuperAndFusedIvarPicStencils [

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir pic0Cold picNCold picSp1Cold smiPic sup0 supCold ivarPic |
		ir := self emittedIrForTarget: target.

		pic0Cold := self extractFunctionNamed: 'stencil_send_pic_0_cold' from: ir.
		self assert: (pic0Cold includesSubstring: 'ptr @__vm_hole_pic0, i64 32').
		self assert: (pic0Cold includesSubstring: 'ptr @__vm_hole_pic0, i64 64').
		self assert: (pic0Cold includesSubstring: 'ptr @__vm_hole_pic0, i64 96').
		self assert: (pic0Cold includesSubstring: '@__vm_hole_thunk_mega_send_0').
		self assert: (pic0Cold includesSubstring: '@__vm_hole_thunk_pic_miss').

		picNCold := self extractFunctionNamed: 'stencil_send_pic_n_cold' from: ir.
		self deny: (picNCold includesSubstring: '@__vm_hole_thunk_mega_send_').

		picSp1Cold := self extractFunctionNamed: 'stencil_send_pic_special_1_cold' from: ir.
		self assert: (picSp1Cold includesSubstring: 'i64 ' , LLVMHotStateOffsets offSplSels printString).
		self assert: (picSp1Cold includesSubstring: '@__vm_hole_thunk_mega_send_1').

		smiPic := self extractFunctionNamed: 'stencil_send_pic_0_smi_s1' from: ir.
		self assert: (smiPic includesSubstring: 'load i32, ptr @__vm_hole_pic0, align 4').

		sup0 := self extractFunctionNamed: 'stencil_send_super_pic_0_s1' from: ir.
		self assert: (sup0 includesSubstring: 'icmp eq i32 ').
		self assert: (sup0 includesSubstring: ', 8').

		supCold := self extractFunctionNamed: 'stencil_send_super_pic_2_cold' from: ir.
		self assert: (supCold includesSubstring: 'store i64 2147483648').

		#( 's0' 's1' 'cold' ) do: [ :suffix |
			| supN |
			supN := self extractFunctionNamed: 'stencil_send_super_pic_n_' , suffix from: ir.
			self assert: (supN includesSubstring: (target = 'x86_64'
						 ifTrue: [ '@__vm_imm_imm0' ]
						 ifFalse: [ '@__vm_hole_imm0' ])).
			self deny: (supN includesSubstring: 'nil') ].

		ivarPic := self extractFunctionNamed: 'stencil_fused_push_ivar_send_pic_0_s1' from: ir.
		self assert: (ivarPic includesSubstring: 'ptr %fp, i64 -32').
		self assert: (ivarPic includesSubstring: '@__vm_hole_pic0') ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testPrologueAndPrologueColdStencils [

	#( 'x86_64' 'aarch64' ) do: [ :target |
		| ir pro00 pro23 proNanNny proCold |
		ir := self emittedIrForTarget: target.

		pro00 := self extractFunctionNamed: 'stencil_jit_prologue_na0_nn0' from: ir.
		self assert: (pro00 includesSubstring: 'store i64 1, ptr ').
		self assert: (pro00 includesSubstring: 'load volatile ptr').
		self assert: (pro00 includesSubstring: 'i64 %tos, i64 %method)').

		pro23 := self extractFunctionNamed: 'stencil_jit_prologue_na2_nn3' from: ir.
		self assert: (pro23 includesSubstring: 'store i64 513, ptr ').
		self assert: (pro23 includesSubstring: 'i64 -3').

		proNanNny := self extractFunctionNamed: 'stencil_jit_prologue_nan_nny' from: ir.
		self assert: (proNanNny includesSubstring: '!llvm.loop !2').

		proCold := self extractFunctionNamed: 'stencil_jit_prologue_cold' from: ir.
		self assert: (proCold includesSubstring: '@__vm_hole_thunk_overflow') ]
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testUnsupportedTargetSignalsError [

	self
		should: [ LLVMPass2SpecializedStencils callingConventionForTarget: 'riscv64' ]
		raise: Error
]

{ #category : 'tests' }
LLVMPass2SpecializedStencilsTest >> testWxRelocationAndZeroRawHeapOopsDiscipline [

	| x64Ir a64Ir allowedLargeConstants |
	x64Ir := self emittedIrForTarget: 'x86_64'.
	a64Ir := self emittedIrForTarget: 'aarch64'.

	"x86_64 uses inline @__vm_imm_* absolute symbols and zero @__vm_hole_{imm*,*_off} loads"
	self assert: (x64Ir includesSubstring: '@__vm_imm_imm0').
	self assert: (x64Ir includesSubstring: '@__vm_imm_caller_ip_off').
	#( 'imm0' 'imm1' 'cur_ip_off' 'caller_ip_off' 'target_ip_off' 'lit_off' ) do: [ :h |
		self deny: (x64Ir includesSubstring: '@__vm_hole_' , h) ].

	"aarch64 loads 32-bit constants from adjacent RW pool @__vm_hole_* and never uses @__vm_imm_*"
	self deny: (a64Ir includesSubstring: '@__vm_imm_').
	self assert: (a64Ir includesSubstring: '@__vm_hole_imm0').
	self assert: (a64Ir includesSubstring: '@__vm_hole_caller_ip_off').

	"Verify zero raw 64-bit Spur64 heap pointers appear anywhere in either target's IR:
	 any integer >= 1000000 must belong to the known architectural mask/tag set."
	allowedLargeConstants := #(
		4194295             "0x3FFFF7 forwarded/classIndex mask"
		4194303             "0x3FFFFF Spur64 classIndex mask"
		12582911            "0xBFFFFF Spur64 mutable + classIndex mask"
		16777216            "0x01000000 Spur64 block frame flag threshold"
		507510783           "0x1E3FFFFF Spur64 format (odd bit dropped) + classIndex mask"
		515899391           "0x1EBFFFFF the same with the immutable bit"
		536870912           "0x20000000 Spur64 remembered bit"
		2147483648          "0x80000000 SUPER_MISS_TAG, int32 range bias"
		4294967296          "1 << 32 int32 range size"
		72057594037927935   "0x00FFFFFFFFFFFFFF Spur64 overflow slot-count mask"
		9007199254740992    "2^53, lower end (negated) of the SmallIntegers compared as doubles"
		18014398509481984   "2^54, how many SmallIntegers are compared as doubles"
		2305843009213693950 "SmallFloat64 exponent range span"
		8070450532247928832 "SmallFloat64 exponent bias"
	) asSet.

	{ x64Ir. a64Ir } do: [ :ir |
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
							description: 'Unexpected large constant (potential raw oop): ' , tok ] ] ] ] ]
]

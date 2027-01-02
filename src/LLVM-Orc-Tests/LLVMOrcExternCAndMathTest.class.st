"
I verify `!llvmir.orc.extern_c` external C function compilation, variadic declarations and calls, direct zero-flush `primitiveInvokePrimitiveUnit` invocation, the expanded C99/C11 `<cmath>` and saturating/math intrinsic allowlist, C-ABI security hardening, custom symbol registration, and `RTLD_LOCAL` shared-library link-order resolution in `LLVMOrcPlugin` and `llvm.st`.
"
Class {
	#name : 'LLVMOrcExternCAndMathTest',
	#superclass : 'TestCase',
	#instVars : [
		'engine',
		'wasEnabled',
		'createdUnits'
	],
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'running' }
LLVMOrcExternCAndMathTest >> setUp [

	super setUp.
	engine := LLVMOrcEngine default.
	createdUnits := OrderedCollection new.
	wasEnabled := engine isAvailable
		              ifTrue: [ engine isEnabled ]
		              ifFalse: [ false ].
	engine isAvailable ifTrue: [ engine enable ]
]

{ #category : 'running' }
LLVMOrcExternCAndMathTest >> tearDown [

	engine isAvailable ifTrue: [
		createdUnits do: [ :u |
			[ engine retireCodeUnit: u ] on: Error do: [ :ignore | ] ].
		#( 'ws1_custom_case_fn' 'toupper' 'ws1_priority_sym' 'ws1_self_retire_cb' 'ws1_h3_scope_cb' 'ws1_ea_sym' 'ws1_hi64_sym' 'ws1_block_cb' 'labs' '12345' 'hgfedcba' ) do: [ :sym |
			[ engine unregisterExternalSymbol: sym ] on: Error do: [ :ignore | ] ].
		[ engine primitiveUnregisterNamedPrimitive: 'Ws1MockSelfRetireMod' name: 'ws1MockPrim' ]
			on: Error
			do: [ :ignore | ].
		[ engine primitiveUnregisterNamedPrimitive: 'Ws1MockH3OverrideMod' name: 'ws1MockNamedPrim0' ]
			on: Error
			do: [ :ignore | ].
		[ engine primitiveUnregisterNamedPrimitive: 'Ws1MockH3OverrideMod' name: 'ws1MockNamedPrim2' ]
			on: Error
			do: [ :ignore | ].
		[ engine reclaim ] on: Error do: [ :ignore | ].
		wasEnabled
			ifTrue: [ [ engine enable ] on: Error do: [ :ignore | ] ]
			ifFalse: [ [ engine disable ] on: Error do: [ :ignore | ] ] ].
	super tearDown
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testEnableExternalCFunctionsAllocatesDynamicMetadataAndDeduplicates [

	| mod id1 id2 ir assoc |
	mod := LLVMModule named: 'extern_c_meta_test'.
	self assert: (mod addMetadataNode: '!{!"pre0"}') equals: 0.
	self assert: (mod addMetadataNode: '!{!"pre1"}') equals: 1.

	id1 := mod enableExternalCFunctions.
	self assert: id1 equals: 2.

	id2 := mod enableExternalCFunctions.
	self assert: id2 equals: 2.
	self assert: mod metadataNodes size equals: 3.

	assoc := mod namedMetadata detect: [ :each | each key = 'llvmir.orc.extern_c' ].
	self assert: assoc value asArray equals: #( 2 ).

	ir := mod printIR.
	self assert: (ir includesSubstring: '!llvmir.orc.extern_c = !{!2}').
	self assert: (ir includesSubstring: '!2 = !{i32 1}').
	self deny: (ir includesSubstring: '!llvmir.orc.extern_c = !{!0}')
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testDeclareVariadicFunctionEmitsEllipsisWithoutBreakingFixedDeclarations [

	| mod fnVal dupVal ir |
	mod := LLVMModule named: 'variadic_decl_test'.
	fnVal := mod
		         declareVariadicFunction: 'snprintf'
		         returnType: LLVMType i32
		         paramTypes: {
				         LLVMType ptr.
				         LLVMType i64.
				         LLVMType ptr }.
	dupVal := mod
		          declareVariadicFunction: 'snprintf'
		          returnType: LLVMType i32
		          paramTypes: {
				          LLVMType ptr.
				          LLVMType i64.
				          LLVMType ptr }.
	mod
		declareVariadicFunction: 'var0_probe'
		returnType: LLVMType void
		paramTypes: #(  ).
	mod
		declareFunction: 'strlen'
		returnType: LLVMType i64
		paramTypes: { LLVMType ptr }.

	self assert: fnVal irOperand equals: '@snprintf'.
	self assert: dupVal irOperand equals: '@snprintf'.
	self assert: mod declarations size equals: 3.

	ir := mod printIR.
	self assert: (ir includesSubstring: 'declare i32 @snprintf(ptr, i64, ptr, ...)').
	self assert: (ir includesSubstring: 'declare void @var0_probe(...)').
	self assert: (ir includesSubstring: 'declare i64 @strlen(ptr)')
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testCallVariadicEmitsSignatureTypeInCallInstruction [

	| mod logGlobal fn bb b n v ir |
	mod := LLVMModule named: 'variadic_call_test'.
	mod
		declareVariadicFunction: 'snprintf'
		returnType: LLVMType i32
		paramTypes: {
				LLVMType ptr.
				LLVMType i64.
				LLVMType ptr }.
	logGlobal := mod
		             declareVariadicFunction: 'logf_var'
		             returnType: LLVMType void
		             paramTypes: { LLVMType ptr }.

	fn := mod
		      defineFunction: 'emit_fmt'
		      returnType: LLVMType i32
		      paramTypes: {
				      LLVMType ptr.
				      LLVMType ptr }
		      paramNames: #( 'buf' 'fmt' ).
	bb := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new
		     positionAtEnd: bb;
		     yourself.

	n := b
		     callVariadic: 'snprintf'
		     fixedParamTypes: {
				     LLVMType ptr.
				     LLVMType i64.
				     LLVMType ptr }
		     returnType: LLVMType i32
		     args: {
				     (fn argumentAt: 1).
				     (LLVMValue i64: 64).
				     (fn argumentAt: 2).
				     (LLVMValue f64: 3.5).
				     (LLVMValue i32: 42) }
		     name: 'fmt_len'.
	v := b
		     callVariadic: logGlobal
		     fixedParamTypes: { LLVMType ptr }
		     returnType: LLVMType void
		     args: { (fn argumentAt: 2) }.
	b ret: n.

	self assert: n type equals: LLVMType i32.
	self assert: v isNil.

	self
		should: [
			b
				callVariadic: 'snprintf'
				fixedParamTypes: {
						LLVMType ptr.
						LLVMType i64.
						LLVMType ptr }
				returnType: LLVMType i32
				args: { (fn argumentAt: 1) } ]
		raise: Error.

	ir := mod printIR.
	self assert: (ir includesSubstring:
			 n irOperand , ' = call i32 (ptr, i64, ptr, ...) @snprintf(ptr %buf, i64 64, ptr %fmt, double ').
	self assert: (ir includesSubstring: ', i32 42)').
	self assert: (ir includesSubstring: 'call void (ptr, ...) @logf_var(ptr %fmt)')
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testDirectInvokePrimitiveUnitZeroToThreeArgsAndFailure [

	| ir epochBefore unit aotIr aotUnit |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	self assert: engine isInvokePrimitiveUnitSupported.
	epochBefore := engine registryStats at: #aotEpoch.
	self assert: engine vmPrimitiveOverrides isEmpty.

	ir := '
declare i64 @llvmir_prim_arg_count()
declare i64 @llvmir_prim_stack_value(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @direct_prim_probe() nounwind {
entry:
  %argc = call i64 @llvmir_prim_arg_count()
  switch i64 %argc, label %fail [
    i64 1, label %arity0
    i64 2, label %arity1
    i64 3, label %arity2
    i64 4, label %arity3
  ]
arity0:
  call void @llvmir_prim_pop_then_push(i64 2, i64 337)
  ret void
arity1:
  %a1_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %a1 = ashr i64 %a1_oop, 3
  %neg = icmp slt i64 %a1, 0
  br i1 %neg, label %fail, label %arity1_ok
arity1_ok:
  %r1_v = add i64 1, 0
  %a1_10 = mul i64 %a1, 10
  %s1 = add i64 %a1_10, %r1_v
  %sh1 = shl i64 %s1, 3
  %oop1 = or i64 %sh1, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %oop1)
  ret void
arity2:
  %b2_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %a2_oop = call i64 @llvmir_prim_stack_value(i64 1)
  %a2 = ashr i64 %a2_oop, 3
  %b2 = ashr i64 %b2_oop, 3
  %a2_100 = mul i64 %a2, 100
  %s2 = add i64 %a2_100, %b2
  %sh2 = shl i64 %s2, 3
  %oop2 = or i64 %sh2, 1
  call void @llvmir_prim_pop_then_push(i64 4, i64 %oop2)
  ret void
arity3:
  %c3_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %b3_oop = call i64 @llvmir_prim_stack_value(i64 1)
  %a3_oop = call i64 @llvmir_prim_stack_value(i64 2)
  %a3 = ashr i64 %a3_oop, 3
  %b3 = ashr i64 %b3_oop, 3
  %c3 = ashr i64 %c3_oop, 3
  %a3_1000 = mul i64 %a3, 1000
  %b3_10 = mul i64 %b3, 10
  %ab3 = add i64 %a3_1000, %b3_10
  %s3 = add i64 %ab3, %c3
  %sh3 = shl i64 %s3, 3
  %oop3 = or i64 %sh3, 1
  call void @llvmir_prim_pop_then_push(i64 5, i64 %oop3)
  ret void
fail:
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
'.
	unit := engine
		        compilePrimitiveIR: ir
		        symbol: 'direct_prim_probe'
		        name: 'ws1_direct_prim'
		        optLevel: 2.
	createdUnits add: unit.

	self assert: (engine primitiveInvokePrimitiveUnit: unit handle) equals: 42.
	self assert: (engine invokePrimitiveUnit: unit) equals: 42.
	self assert: (engine primitiveInvokePrimitiveUnit: unit handle with: 7) equals: 71.
	self assert: (engine invokePrimitiveUnit: unit with: 7) equals: 71.
	self assert: (engine primitiveInvokePrimitiveUnit: unit handle with: 5 with: 9) equals: 509.
	self assert: (engine invokePrimitiveUnit: unit with: 5 with: 9) equals: 509.
	self
		assert: (engine primitiveInvokePrimitiveUnit: unit handle with: 3 with: 4 with: 8)
		equals: 3048.
	self assert: (engine invokePrimitiveUnit: unit with: 3 with: 4 with: 8) equals: 3048.

	self should: [ engine invokePrimitiveUnit: unit with: -5 ] raise: LLVMOrcError.
	self should: [ engine primitiveInvokePrimitiveUnit: -1 ] raise: LLVMOrcError.

	self assert: engine vmPrimitiveOverrides isEmpty.
	self assert: (engine registryStats at: #aotEpoch) equals: epochBefore.

	aotIr := '
define i64 @dummy_aot_entry(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %entry_pc) nounwind {
entry:
  ret i64 0
}
!llvmir.aot.entries = !{!0}
!0 = !{!"dummy_aot_entry", !"0x0000000000000001", !"0x0000000000000002", i32 4}
'.
	aotUnit := engine compileIR: aotIr name: 'ws1_non_prim_aot' optLevel: 0.
	createdUnits add: aotUnit.
	self should: [ engine invokePrimitiveUnit: aotUnit ] raise: LLVMOrcError.

	engine retireCodeUnit: unit.
	self should: [ engine invokePrimitiveUnit: unit ] raise: LLVMOrcError
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testInvokePrimitiveUnitGuardsMissingAndMismatchedPopThenPushWithoutStackCorruption [

	| noopUnit overpopUnit underpopUnit zeroPopUnit doublePopUnit popThenFailUnit failThenPopUnit validUnit caught canaryA canaryB canaryC wrongSession outOfRange wrongKind |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	canaryA := 'stack-canary-alpha' copy.
	canaryB := #( 11 22 33 44 ) copy.
	canaryC := 987654321.

	"1. Returning via ret void without pop_then_push or fail_for must fail cleanly with descriptive message"
	noopUnit := engine
		            compilePrimitiveIR: '
define void @noop_prim() nounwind {
entry:
  ret void
}
'
		            symbol: 'noop_prim'
		            name: 'ws1_noop_prim'
		            optLevel: 1.
	createdUnits add: noopUnit.
	caught := nil.
	[ engine invokePrimitiveUnit: noopUnit ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self deny: caught errorCode equals: #'bad number of arguments'.
	self assert: (caught pluginMessage includesSubstring: 'llvmir_prim_pop_then_push').

	"2. Over-popping (nItems = 8 when expected stack depth is 2) must be blocked before touching caller frame"
	overpopUnit := engine
		               compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @overpop_prim() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 8, i64 337)
  ret void
}
'
		               symbol: 'overpop_prim'
		               name: 'ws1_overpop_prim'
		               optLevel: 1.
	createdUnits add: overpopUnit.
	caught := nil.
	[ engine invokePrimitiveUnit: overpopUnit ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught pluginMessage includesSubstring: 'llvmir_prim_pop_then_push').
	self assert: canaryA equals: 'stack-canary-alpha'.
	self assert: canaryB equals: #( 11 22 33 44 ).
	self assert: canaryC equals: 987654321.

	"3. Under-popping (nItems = 1 when expected is 2) and non-positive nItems (0) must be blocked cleanly"
	underpopUnit := engine
		                compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @underpop_prim() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 1, i64 337)
  ret void
}
'
		                symbol: 'underpop_prim'
		                name: 'ws1_underpop_prim'
		                optLevel: 1.
	createdUnits add: underpopUnit.
	caught := nil.
	[ engine invokePrimitiveUnit: underpopUnit ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught pluginMessage includesSubstring: 'llvmir_prim_pop_then_push').

	zeroPopUnit := engine
		               compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @zeropop_prim() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 0, i64 337)
  ret void
}
'
		               symbol: 'zeropop_prim'
		               name: 'ws1_zeropop_prim'
		               optLevel: 1.
	createdUnits add: zeroPopUnit.
	self should: [ engine invokePrimitiveUnit: zeroPopUnit ] raise: LLVMOrcError.

	"4. Calling llvmir_prim_pop_then_push multiple times in one invocation must be rejected without double-popping"
	doublePopUnit := engine
		                 compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @doublepop_prim() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 2, i64 89)
  call void @llvmir_prim_pop_then_push(i64 2, i64 97)
  ret void
}
'
		                 symbol: 'doublepop_prim'
		                 name: 'ws1_doublepop_prim'
		                 optLevel: 1.
	createdUnits add: doublePopUnit.
	caught := nil.
	[ engine invokePrimitiveUnit: doublePopUnit ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught pluginMessage includesSubstring: 'multiple times').

	"5. Mixing pop_then_push and fail_for in either order must fail cleanly without corrupting receiver or sp"
	popThenFailUnit := engine
		                   compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)
define void @pop_then_fail_prim() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 2, i64 337)
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
'
		                   symbol: 'pop_then_fail_prim'
		                   name: 'ws1_pop_then_fail'
		                   optLevel: 1.
	createdUnits add: popThenFailUnit.
	caught := nil.
	[ engine invokePrimitiveUnit: popThenFailUnit ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: caught errorCode equals: #'bad argument'.

	failThenPopUnit := engine
		                   compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)
define void @fail_then_pop_prim() nounwind {
entry:
  call void @llvmir_prim_fail_for(i64 3)
  call void @llvmir_prim_pop_then_push(i64 2, i64 337)
  ret void
}
'
		                   symbol: 'fail_then_pop_prim'
		                   name: 'ws1_fail_then_pop'
		                   optLevel: 1.
	createdUnits add: failThenPopUnit.
	caught := nil.
	[ engine invokePrimitiveUnit: failThenPopUnit ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: caught errorCode equals: #'bad argument'.

	"6. Verify all handle and disabled-engine rejection paths"
	validUnit := engine
		             compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @ok_42_prim() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 2, i64 337)
  ret void
}
'
		             symbol: 'ok_42_prim'
		             name: 'ws1_ok_42'
		             optLevel: 1.
	createdUnits add: validUnit.
	self assert: (engine invokePrimitiveUnit: validUnit) equals: 42.

	wrongSession := validUnit handle bitXor: (1 << 44).
	caught := nil.
	[ engine primitiveInvokePrimitiveUnit: wrongSession ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught pluginMessage includesSubstring: 'session').

	outOfRange := 1 << 58.
	caught := nil.
	[ engine primitiveInvokePrimitiveUnit: outOfRange ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught pluginMessage includesSubstring: '58-bit').

	wrongKind := (validUnit handle bitClear: 16rF) bitOr: 2.
	caught := nil.
	[ engine primitiveInvokePrimitiveUnit: wrongKind ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: (caught pluginMessage includesSubstring: 'kind').

	self should: [ engine primitiveInvokePrimitiveUnit: 'notAnInt' ] raise: LLVMOrcError.

	engine disable.
	[
		caught := nil.
		[ engine invokePrimitiveUnit: validUnit ]
			on: LLVMOrcError
			do: [ :ex | caught := ex ].
		self assert: caught notNil.
		self assert: caught errorCode equals: #'no modification' ]
		ensure: [ engine enable ].
	self assert: (engine invokePrimitiveUnit: validUnit) equals: 42.
	self assert: canaryA equals: 'stack-canary-alpha'.
	self assert: canaryB equals: #( 11 22 33 44 ).
	self assert: canaryC equals: 987654321
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testSelfRetireDuringActiveExternCCallbackDefersReclaimAndImmediatelyUnhooksOverrides [

	| tfCallbackCls runnerCls sint64 unit cb callbackRan overridesDuring pendingDuring reclaimDuring nestedRes result reclaimedAfter |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	tfCallbackCls := Smalltalk globals at: #TFCallback ifAbsent: [ self skip: 'TFCallback is not in this image' ].
	runnerCls := Smalltalk globals at: #TFSameThreadRunner ifAbsent: [ self skip: 'TFSameThreadRunner is not in this image' ].
	sint64 := (Smalltalk globals at: #TFBasicType ifAbsent: [ self skip: 'TFBasicType is not in this image' ]) sint64.

	engine reclaim.
	callbackRan := false.
	overridesDuring := nil.
	pendingDuring := 0.
	reclaimDuring := -1.
	nestedRes := nil.
	unit := nil.

	cb := tfCallbackCls
		      forCallback: [ :argVal |
			      | nestedUnit |
			      callbackRan := true.
			      "Retire the currently executing primitive unit while __pharo_orc_entry_0 has active == 1 on the C stack!"
			      engine retireCodeUnit: unit.
			      overridesDuring := engine vmPrimitiveOverrides select: [ :d |
				                         (d at: #moduleName) = 'Ws1MockSelfRetireMod' ].
			      reclaimDuring := engine reclaim.
			      pendingDuring := engine registryStats at: #retiredPendingUnits.

			      "Re-invoking the retired unit must fail immediately"
			      self should: [ engine invokePrimitiveUnit: unit with: 1 ] raise: LLVMOrcError.

			      "Compile and invoke a nested primitive unit while unit is retired-pending on the C stack"
			      nestedUnit := engine
				                    compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @nested_during_retire() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 2, i64 801)
  ret void
}
'
				                    symbol: 'nested_during_retire'
				                    name: 'ws1_nested_during_retire'
				                    optLevel: 1.
			      createdUnits add: nestedUnit.
			      nestedRes := engine invokePrimitiveUnit: nestedUnit.
			      argVal + nestedRes ]
		      parameters: { sint64 }
		      returnType: sint64
		      runner: runnerCls uniqueInstance.

	self assert: (engine
			 registerExternalSymbol: 'ws1_self_retire_cb'
			 address: cb tfPointerAddress).

	unit := engine
		        compilePrimitiveIR: '
declare i64 @ws1_self_retire_cb(i64)
declare i64 @llvmir_prim_stack_value(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @self_retiring_prim() nounwind {
entry:
  %a_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %a = ashr i64 %a_oop, 3
  %r = call i64 @ws1_self_retire_cb(i64 %a)
  %sh = shl i64 %r, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'
		        symbol: 'self_retiring_prim'
		        name: 'ws1_self_retiring_prim'
		        optLevel: 2.
	createdUnits add: unit.

	self assert: (engine
			 primitiveRegisterNamedPrimitive: unit handle
			 module: 'Ws1MockSelfRetireMod'
			 name: 'ws1MockPrim').
	self assert: (engine vmPrimitiveOverrides anySatisfy: [ :d |
			 (d at: #moduleName) = 'Ws1MockSelfRetireMod' ]).

	result := engine invokePrimitiveUnit: unit with: 234.

	self assert: callbackRan.
	self assert: nestedRes equals: 100.
	self assert: result equals: 334.
	"Named primitive override MUST be unhooked immediately upon retireCodeUnit:, even while active == 1!"
	self assert: overridesDuring isEmpty.
	"Reclamation of JIT code pages MUST be deferred while active == 1 on the C stack!"
	self assert: reclaimDuring equals: 0.
	self assert: pendingDuring >= 1.

	"Now that invokePrimitiveUnit: has unwound (active == 0), reclaim frees the retired unit cleanly!"
	reclaimedAfter := engine reclaim.
	self assert: reclaimedAfter >= 1.
	self assert: (engine registryStats at: #retiredPendingUnits) equals: 0
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testExternCCallSiteExtensionMismatchAndAdditionalAbiAttributesRejected [

	| metaSuffix |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	metaSuffix := '!llvmir.orc.extern_c = !{!0}' , String lf , '!0 = !{i32 1}' , String lf.

	"1. Declaration has signext on i8 return, but call site omits signext"
	self
		assertCompilePrimitiveIR: '
declare signext i8 @ext_i8_ret_decl_only(i32)
define void @m5_call_omits_ret_ext() nounwind {
entry:
  %v = call i8 @ext_i8_ret_decl_only(i32 1)
  ret void
}
' , metaSuffix
		symbol: 'm5_call_omits_ret_ext'
		failsContaining: 'signext or zeroext'.

	"2. Declaration has signext on i16 parameter, but call site omits signext"
	self
		assertCompilePrimitiveIR: '
declare i32 @ext_i16_arg_decl_only(i16 signext)
define void @m5_call_omits_arg_ext() nounwind {
entry:
  %v = call i32 @ext_i16_arg_decl_only(i16 7)
  ret void
}
' , metaSuffix
		symbol: 'm5_call_omits_arg_ext'
		failsContaining: 'signext or zeroext'.

	"3. Call site conflicts with declaration extension (zeroext at call site vs signext on declare)"
	self
		assertCompilePrimitiveIR: '
declare signext i8 @ext_i8_ret_conflict(i32)
define void @m5_call_conflicts_ret_ext() nounwind {
entry:
  %v = call zeroext i8 @ext_i8_ret_conflict(i32 1)
  ret void
}
' , metaSuffix
		symbol: 'm5_call_conflicts_ret_ext'
		failsContaining: 'extension'.

	self
		assertCompilePrimitiveIR: '
declare i32 @ext_i16_arg_conflict(i16 signext)
define void @m5_call_conflicts_arg_ext() nounwind {
entry:
  %v = call i32 @ext_i16_arg_conflict(i16 zeroext 7)
  ret void
}
' , metaSuffix
		symbol: 'm5_call_conflicts_arg_ext'
		failsContaining: 'extension'.

	"4. Declaration omits byval/inreg, while call site attaches byval/inreg"
	self
		assertCompilePrimitiveIR: '
declare void @ext_plain_ptr_fn(ptr)
define void @m5_call_only_byval() nounwind {
entry:
  %p = alloca i64, align 8
  call void @ext_plain_ptr_fn(ptr byval(i64) %p)
  ret void
}
' , metaSuffix
		symbol: 'm5_call_only_byval'
		failsContaining: 'attribute'.

	"5. Additional ABI-altering attributes (byref, nest, swiftasync, returns_twice, musttail)"
	self
		assertCompilePrimitiveIR: '
declare void @ext_byref_fn(ptr byref(i64))
define void @m5_byref() nounwind {
entry:
  %p = alloca i64, align 8
  call void @ext_byref_fn(ptr byref(i64) %p)
  ret void
}
' , metaSuffix
		symbol: 'm5_byref'
		failsContaining: 'attribute'.

	self
		assertCompilePrimitiveIR: '
declare void @ext_nest_fn(ptr nest)
define void @m5_nest() nounwind {
entry:
  %p = alloca i64, align 8
  call void @ext_nest_fn(ptr nest %p)
  ret void
}
' , metaSuffix
		symbol: 'm5_nest'
		failsContaining: 'attribute'.

	self
		assertCompilePrimitiveIR: '
declare void @ext_swiftasync_fn(ptr swiftasync)
define void @m5_swiftasync() nounwind {
entry:
  %p = alloca i64, align 8
  call void @ext_swiftasync_fn(ptr swiftasync %p)
  ret void
}
' , metaSuffix
		symbol: 'm5_swiftasync'
		failsContaining: 'attribute'.

	self
		assertCompilePrimitiveIR: '
declare i32 @ext_returns_twice_fn(ptr) returns_twice
define void @m5_returns_twice() nounwind {
entry:
  %p = alloca i64, align 8
  %v = call i32 @ext_returns_twice_fn(ptr %p)
  ret void
}
' , metaSuffix
		symbol: 'm5_returns_twice'
		failsContaining: 'attribute'.

	self
		assertCompilePrimitiveIR: '
declare void @ext_musttail_target()
define void @m5_musttail_ext() nounwind {
entry:
  musttail call void @ext_musttail_target()
  ret void
}
' , metaSuffix
		symbol: 'm5_musttail_ext'
		failsContaining: 'musttail'.

	"6. i1 parameter on extern_c declaration"
	self
		assertCompilePrimitiveIR: '
declare i32 @ext_i1_param_fn(i1 zeroext)
define void @m5_i1_param() nounwind {
entry:
  %v = call i32 @ext_i1_param_fn(i1 zeroext true)
  ret void
}
' , metaSuffix
		symbol: 'm5_i1_param'
		failsContaining: 'parameter'.

	"7. Forbidden ABI-altering attribute on built-in allowed helper"
	self
		assertCompilePrimitiveIR: '
declare void @llvmir_prim_fail_for(i64 inreg)
define void @m5_helper_inreg() nounwind {
entry:
  call void @llvmir_prim_fail_for(i64 inreg 3)
  ret void
}
'
		symbol: 'm5_helper_inreg'
		failsContaining: 'attribute'.

	"8. Positive check: matching signext/zeroext on both declare and call executes narrow C-ABI cleanly"
	self withSharedLibraryFixturesDo: [ :libAPath :libBPath |
		| narrowIr narrowUnit |
		self assert: (engine loadLibrary: libAPath).
		narrowIr := '
declare signext i16 @ws1_narrow_ext_probe(i8 signext, i16 zeroext)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @run_narrow_probe() nounwind {
entry:
  %r16 = call signext i16 @ws1_narrow_ext_probe(i8 signext -5, i16 zeroext -6)
  %r64 = sext i16 %r16 to i64
  %sh = shl i64 %r64, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
' , metaSuffix.
		narrowUnit := engine
			              compilePrimitiveIR: narrowIr
			              symbol: 'run_narrow_probe'
			              name: 'ws1_narrow_ok'
			              optLevel: 0.
		createdUnits add: narrowUnit.
		self assert: (engine invokePrimitiveUnit: narrowUnit) equals: 525 ]
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testExternalAddressAndSymbolRegistrationBoundaryValidation [

	| probeUnit addrBuf toupperAddrInt eaLive eaNull callEaIr uEa caught |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	probeUnit := engine
		             compilePrimitiveIR: '
declare i32 @toupper(i32)
declare i64 @llvmir_prim_stack_value(i64)
declare ptr @llvmir_prim_bytes_data(i64, ptr)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @grab_toupper_ea() nounwind {
entry:
  %ba = call i64 @llvmir_prim_stack_value(i64 0)
  %len = alloca i64, align 8
  %p = call ptr @llvmir_prim_bytes_data(i64 %ba, ptr %len)
  %null = icmp eq ptr %p, null
  br i1 %null, label %fail, label %ok
ok:
  %a = ptrtoint ptr @toupper to i64
  store i64 %a, ptr %p, align 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %ba)
  ret void
fail:
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'
		             symbol: 'grab_toupper_ea'
		             name: 'ws1_grab_toupper_ea'
		             optLevel: 1.
	createdUnits add: probeUnit.
	addrBuf := ByteArray new: 8.
	engine invokePrimitiveUnit: probeUnit with: addrBuf.
	toupperAddrInt := addrBuf unsignedLongLongAt: 1.

	"1. Booleans (both true AND false), Characters, Floats, Strings must be rejected as addresses"
	#( true false $A 1.5 'notAnAddr' ) do: [ :badAddr |
		self
			should: [ engine registerExternalSymbol: 'ws1_ea_sym' address: badAddr ]
			raise: LLVMOrcError ].

	"2. Negative SmallInteger, LargeNegativeInteger, and >64-bit LargePositiveInteger must be rejected"
	self
		should: [ engine registerExternalSymbol: 'ws1_ea_sym' address: SmallInteger minVal ]
		raise: LLVMOrcError.
	self
		should: [ engine registerExternalSymbol: 'ws1_ea_sym' address: -16r10000000000000000 ]
		raise: LLVMOrcError.
	self
		should: [ engine registerExternalSymbol: 'ws1_ea_sym' address: 16r10000000000000000 ]
		raise: LLVMOrcError.

	"3. Valid 64-bit LargePositiveInteger (> SmallInteger maxVal, up to 2^64 - 1) is accepted and cleanly unregistered"
	self assert: (engine registerExternalSymbol: 'ws1_hi64_sym' address: SmallInteger maxVal + 1).
	self assert: (engine registerExternalSymbol: 'ws1_hi64_sym' address: 16rFFFFFFFFFFFFFFFF).
	self assert: (engine unregisterExternalSymbol: 'ws1_hi64_sym').

	"4. Malformed ByteArray lengths (0, 4, 7, 9 bytes) must be rejected"
	{ #[  ]. #[ 1 2 3 4 ]. #[ 1 2 3 4 5 6 7 ]. #[ 1 2 3 4 5 6 7 8 9 ] } do: [ :badBytes |
		self
			should: [ engine registerExternalSymbol: 'ws1_ea_sym' address: badBytes ]
			raise: LLVMOrcError ].

	"5. Non-String symbol names (SmallInteger, LargePositiveInteger with ASCII bytes, ByteArray) must be rejected"
	self
		should: [ engine registerExternalSymbol: 12345 address: toupperAddrInt ]
		raise: LLVMOrcError.
	self
		should: [ engine registerExternalSymbol: 16r6162636465666768 address: toupperAddrInt ]
		raise: LLVMOrcError.
	self
		should: [ engine registerExternalSymbol: #[ 102 111 111 ] address: toupperAddrInt ]
		raise: LLVMOrcError.

	"6. Non-String library paths (SmallInteger, LargePositiveInteger, ByteArray) must fail with #'bad argument'"
	{ 12345. 16r6162636465666768. #[ 102 111 111 ] } do: [ :badPath |
		caught := nil.
		[ engine loadLibrary: badPath ]
			on: LLVMOrcError
			do: [ :ex | caught := ex ].
		self assert: caught notNil.
		self assert: caught errorCode equals: #'bad argument' ].

	"7. ExternalAddress (live 8-byte pointer and ExternalAddress null) + ByteSymbol + FileReference loadLibrary:"
	eaLive := ExternalAddress fromAddress: toupperAddrInt.
	eaNull := ExternalAddress null.
	self assert: (engine registerExternalSymbol: #ws1_ea_sym address: eaLive).

	callEaIr := '
declare i32 @ws1_ea_sym(i32)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @call_ea_sym() nounwind {
entry:
  %r = call i32 @ws1_ea_sym(i32 98)
  %r64 = sext i32 %r to i64
  %sh = shl i64 %r64, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
	uEa := engine
		       compilePrimitiveIR: callEaIr
		       symbol: 'call_ea_sym'
		       name: 'ws1_ea_live_call'
		       optLevel: 1.
	createdUnits add: uEa.
	self assert: (engine invokePrimitiveUnit: uEa) equals: 66.

	"ExternalAddress null (8 zero bytes) and direct ByteSymbol primitive call unregister the symbol cleanly"
	self assert: (engine registerExternalSymbol: 'ws1_ea_sym' address: eaNull).
	self assert: (engine primitiveRegisterExternalSymbol: #ws1_ea_sym address: eaNull).
	self
		assertCompilePrimitiveIR: callEaIr
		symbol: 'call_ea_sym'
		failsContaining: 'ws1_ea_sym'.

	self withSharedLibraryFixturesDo: [ :libAPath :libBPath |
		self assert: (engine loadLibrary: libAPath asFileReference) ]
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testExpandedC99MathAllowlistDoubleAndFloatExecution [

	| isDarwin exp10D exp10F ir unit buf |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	isDarwin := ((engine info at: #hostTriple ifAbsent: [ '' ]) asLowercase
		             includesSubstring: 'darwin') or: [
		            (engine info at: #hostTriple ifAbsent: [ '' ]) asLowercase
			            includesSubstring: 'macos' ].
	exp10D := isDarwin ifTrue: [ '__exp10' ] ifFalse: [ 'exp10' ].
	exp10F := isDarwin ifTrue: [ '__exp10f' ] ifFalse: [ 'exp10f' ].

	ir := String streamContents: [ :s |
		      #( 'sin' 'cos' 'tan' 'asin' 'acos' 'atan' 'sinh' 'cosh' 'tanh'
		         'asinh' 'acosh' 'atanh' 'exp' 'exp2' 'expm1' 'log' 'log10'
		         'log2' 'log1p' 'sqrt' 'cbrt' 'erf' 'erfc' 'tgamma' 'lgamma'
		         'ceil' 'floor' 'trunc' 'round' 'rint' 'nearbyint' 'fabs' ) do: [ :fn |
			      s
				      nextPutAll: 'declare double @'; nextPutAll: fn; nextPutAll: '(double)'; lf;
				      nextPutAll: 'declare float @'; nextPutAll: fn; nextPutAll: 'f(float)'; lf ].
		      #( 'atan2' 'pow' 'hypot' 'fmod' 'remainder' 'copysign'
		         'fdim' 'fmax' 'fmin' 'nextafter' ) do: [ :fn |
			      s
				      nextPutAll: 'declare double @'; nextPutAll: fn; nextPutAll: '(double, double)'; lf;
				      nextPutAll: 'declare float @'; nextPutAll: fn; nextPutAll: 'f(float, float)'; lf ].
		      s
			      nextPutAll: 'declare double @fma(double, double, double)'; lf;
			      nextPutAll: 'declare float @fmaf(float, float, float)'; lf;
			      nextPutAll: 'declare double @ldexp(double, i32)'; lf;
			      nextPutAll: 'declare double @scalbn(double, i32)'; lf;
			      nextPutAll: 'declare float @ldexpf(float, i32)'; lf;
			      nextPutAll: 'declare float @scalbnf(float, i32)'; lf;
			      nextPutAll: 'declare double @frexp(double, ptr)'; lf;
			      nextPutAll: 'declare double @modf(double, ptr)'; lf;
			      nextPutAll: 'declare float @frexpf(float, ptr)'; lf;
			      nextPutAll: 'declare float @modff(float, ptr)'; lf;
			      nextPutAll: 'declare double @j0(double)'; lf;
			      nextPutAll: 'declare double @j1(double)'; lf;
			      nextPutAll: 'declare double @y0(double)'; lf;
			      nextPutAll: 'declare double @y1(double)'; lf;
			      nextPutAll: 'declare double @jn(i32, double)'; lf;
			      nextPutAll: 'declare double @yn(i32, double)'; lf;
			      nextPutAll: 'declare double @'; nextPutAll: exp10D; nextPutAll: '(double)'; lf;
			      nextPutAll: 'declare float @'; nextPutAll: exp10F; nextPutAll: '(float)'; lf.
		      isDarwin ifFalse: [
			      s
				      nextPutAll: 'declare void @sincos(double, ptr, ptr)'; lf;
				      nextPutAll: 'declare void @sincosf(float, ptr, ptr)'; lf ].
		      s
			      nextPutAll: 'declare i64 @llvmir_prim_stack_value(i64)'; lf;
			      nextPutAll: 'declare ptr @llvmir_prim_bytes_data(i64, ptr)'; lf;
			      nextPutAll: 'declare void @llvmir_prim_pop_then_push(i64, i64)'; lf;
			      nextPutAll: 'declare void @llvmir_prim_fail_for(i64)'; lf; lf;
			      nextPutAll: 'define void @test_all_c99_math() nounwind {'; lf;
			      nextPutAll: 'entry:'; lf;
			      nextPutAll: '  %buf_oop = call i64 @llvmir_prim_stack_value(i64 0)'; lf;
			      nextPutAll: '  %len_slot = alloca i64, align 8'; lf;
			      nextPutAll: '  %exp_d = alloca i32, align 4'; lf;
			      nextPutAll: '  %exp_f = alloca i32, align 4'; lf;
			      nextPutAll: '  %ip_d = alloca double, align 8'; lf;
			      nextPutAll: '  %ip_f = alloca float, align 4'; lf;
			      nextPutAll: '  %sc_s = alloca double, align 8'; lf;
			      nextPutAll: '  %sc_c = alloca double, align 8'; lf;
			      nextPutAll: '  %scf_s = alloca float, align 4'; lf;
			      nextPutAll: '  %scf_c = alloca float, align 4'; lf;
			      nextPutAll: '  %ptr = call ptr @llvmir_prim_bytes_data(i64 %buf_oop, ptr %len_slot)'; lf;
			      nextPutAll: '  %isnull = icmp eq ptr %ptr, null'; lf;
			      nextPutAll: '  br i1 %isnull, label %fail, label %run'; lf;
			      nextPutAll: 'run:'; lf;
			      nextPutAll: '  %x = load double, ptr %ptr, align 1'; lf;
			      nextPutAll: '  %xf = fptrunc double %x to float'; lf;
			      nextPutAll: '  %d_sin = call double @sin(double %x)'; lf;
			      nextPutAll: '  %d_cos = call double @cos(double %x)'; lf;
			      nextPutAll: '  %d_tan = call double @tan(double %x)'; lf;
			      nextPutAll: '  %d_asin = call double @asin(double %x)'; lf;
			      nextPutAll: '  %d_acos = call double @acos(double %x)'; lf;
			      nextPutAll: '  %d_atan = call double @atan(double %x)'; lf;
			      nextPutAll: '  %d_sinh = call double @sinh(double %x)'; lf;
			      nextPutAll: '  %d_cosh = call double @cosh(double %x)'; lf;
			      nextPutAll: '  %d_tanh = call double @tanh(double %x)'; lf;
			      nextPutAll: '  %d_asinh = call double @asinh(double %x)'; lf;
			      nextPutAll: '  %d_acosh = call double @acosh(double 1.5)'; lf;
			      nextPutAll: '  %d_atanh = call double @atanh(double %x)'; lf;
			      nextPutAll: '  %d_exp = call double @exp(double %x)'; lf;
			      nextPutAll: '  %d_exp2 = call double @exp2(double 3.0)'; lf;
			      nextPutAll: '  %d_expm1 = call double @expm1(double %x)'; lf;
			      nextPutAll: '  %d_log = call double @log(double 2.0)'; lf;
			      nextPutAll: '  %d_log10 = call double @log10(double 100.0)'; lf;
			      nextPutAll: '  %d_log2 = call double @log2(double 8.0)'; lf;
			      nextPutAll: '  %d_log1p = call double @log1p(double %x)'; lf;
			      nextPutAll: '  %d_sqrt = call double @sqrt(double 9.0)'; lf;
			      nextPutAll: '  %d_cbrt = call double @cbrt(double 27.0)'; lf;
			      nextPutAll: '  %d_erf = call double @erf(double %x)'; lf;
			      nextPutAll: '  %d_erfc = call double @erfc(double %x)'; lf;
			      nextPutAll: '  %d_tg = call double @tgamma(double 5.0)'; lf;
			      nextPutAll: '  %d_lg = call double @lgamma(double 5.0)'; lf;
			      nextPutAll: '  %d_ceil = call double @ceil(double 2.25)'; lf;
			      nextPutAll: '  %d_floor = call double @floor(double 2.75)'; lf;
			      nextPutAll: '  %d_trunc = call double @trunc(double -2.75)'; lf;
			      nextPutAll: '  %d_round = call double @round(double 2.5)'; lf;
			      nextPutAll: '  %d_rint = call double @rint(double 2.25)'; lf;
			      nextPutAll: '  %d_nb = call double @nearbyint(double 2.75)'; lf;
			      nextPutAll: '  %d_fabs = call double @fabs(double -4.5)'; lf;
			      nextPutAll: '  %f_sin = call float @sinf(float %xf)'; lf;
			      nextPutAll: '  %f_cos = call float @cosf(float %xf)'; lf;
			      nextPutAll: '  %f_tan = call float @tanf(float %xf)'; lf;
			      nextPutAll: '  %f_asin = call float @asinf(float %xf)'; lf;
			      nextPutAll: '  %f_acos = call float @acosf(float %xf)'; lf;
			      nextPutAll: '  %f_atan = call float @atanf(float %xf)'; lf;
			      nextPutAll: '  %f_sinh = call float @sinhf(float %xf)'; lf;
			      nextPutAll: '  %f_cosh = call float @coshf(float %xf)'; lf;
			      nextPutAll: '  %f_tanh = call float @tanhf(float %xf)'; lf;
			      nextPutAll: '  %f_asinh = call float @asinhf(float %xf)'; lf;
			      nextPutAll: '  %f_acosh = call float @acoshf(float 1.5)'; lf;
			      nextPutAll: '  %f_atanh = call float @atanhf(float %xf)'; lf;
			      nextPutAll: '  %f_exp = call float @expf(float %xf)'; lf;
			      nextPutAll: '  %f_exp2 = call float @exp2f(float 3.0)'; lf;
			      nextPutAll: '  %f_expm1 = call float @expm1f(float %xf)'; lf;
			      nextPutAll: '  %f_log = call float @logf(float 2.0)'; lf;
			      nextPutAll: '  %f_log10 = call float @log10f(float 100.0)'; lf;
			      nextPutAll: '  %f_log2 = call float @log2f(float 8.0)'; lf;
			      nextPutAll: '  %f_log1p = call float @log1pf(float %xf)'; lf;
			      nextPutAll: '  %f_sqrt = call float @sqrtf(float 9.0)'; lf;
			      nextPutAll: '  %f_cbrt = call float @cbrtf(float 27.0)'; lf;
			      nextPutAll: '  %f_erf = call float @erff(float %xf)'; lf;
			      nextPutAll: '  %f_erfc = call float @erfcf(float %xf)'; lf;
			      nextPutAll: '  %f_tg = call float @tgammaf(float 5.0)'; lf;
			      nextPutAll: '  %f_lg = call float @lgammaf(float 5.0)'; lf;
			      nextPutAll: '  %f_ceil = call float @ceilf(float 2.25)'; lf;
			      nextPutAll: '  %f_floor = call float @floorf(float 2.75)'; lf;
			      nextPutAll: '  %f_trunc = call float @truncf(float -2.75)'; lf;
			      nextPutAll: '  %f_round = call float @roundf(float 2.5)'; lf;
			      nextPutAll: '  %f_rint = call float @rintf(float 2.25)'; lf;
			      nextPutAll: '  %f_nb = call float @nearbyintf(float 2.75)'; lf;
			      nextPutAll: '  %f_fabs = call float @fabsf(float -4.5)'; lf;
			      nextPutAll: '  %d_at2 = call double @atan2(double 1.0, double 1.0)'; lf;
			      nextPutAll: '  %d_pow = call double @pow(double 2.0, double 5.0)'; lf;
			      nextPutAll: '  %d_hyp = call double @hypot(double 3.0, double 4.0)'; lf;
			      nextPutAll: '  %d_fmod = call double @fmod(double 7.5, double 2.0)'; lf;
			      nextPutAll: '  %d_rem = call double @remainder(double 7.5, double 2.0)'; lf;
			      nextPutAll: '  %d_cs = call double @copysign(double 3.0, double -1.0)'; lf;
			      nextPutAll: '  %d_fd = call double @fdim(double 5.0, double 2.0)'; lf;
			      nextPutAll: '  %d_fmax = call double @fmax(double 2.0, double 9.0)'; lf;
			      nextPutAll: '  %d_fmin = call double @fmin(double 2.0, double 9.0)'; lf;
			      nextPutAll: '  %d_na = call double @nextafter(double 1.0, double 2.0)'; lf;
			      nextPutAll: '  %f_at2 = call float @atan2f(float 1.0, float 1.0)'; lf;
			      nextPutAll: '  %f_pow = call float @powf(float 2.0, float 5.0)'; lf;
			      nextPutAll: '  %f_hyp = call float @hypotf(float 3.0, float 4.0)'; lf;
			      nextPutAll: '  %f_fmod = call float @fmodf(float 7.5, float 2.0)'; lf;
			      nextPutAll: '  %f_rem = call float @remainderf(float 7.5, float 2.0)'; lf;
			      nextPutAll: '  %f_cs = call float @copysignf(float 3.0, float -1.0)'; lf;
			      nextPutAll: '  %f_fd = call float @fdimf(float 5.0, float 2.0)'; lf;
			      nextPutAll: '  %f_fmax = call float @fmaxf(float 2.0, float 9.0)'; lf;
			      nextPutAll: '  %f_fmin = call float @fminf(float 2.0, float 9.0)'; lf;
			      nextPutAll: '  %f_na = call float @nextafterf(float 1.0, float 2.0)'; lf;
			      nextPutAll: '  %d_fma = call double @fma(double 2.0, double 3.0, double 4.0)'; lf;
			      nextPutAll: '  %f_fma = call float @fmaf(float 2.0, float 3.0, float 4.0)'; lf;
			      nextPutAll: '  %d_ld = call double @ldexp(double 1.5, i32 3)'; lf;
			      nextPutAll: '  %d_scb = call double @scalbn(double 1.5, i32 2)'; lf;
			      nextPutAll: '  %f_ld = call float @ldexpf(float 1.5, i32 3)'; lf;
			      nextPutAll: '  %f_scb = call float @scalbnf(float 1.5, i32 2)'; lf;
			      nextPutAll: '  %d_fr = call double @frexp(double 12.0, ptr %exp_d)'; lf;
			      nextPutAll: '  %d_mf = call double @modf(double 3.25, ptr %ip_d)'; lf;
			      nextPutAll: '  %f_fr = call float @frexpf(float 12.0, ptr %exp_f)'; lf;
			      nextPutAll: '  %f_mf = call float @modff(float 3.25, ptr %ip_f)'; lf;
			      nextPutAll: '  %d_j0 = call double @j0(double 0.0)'; lf;
			      nextPutAll: '  %d_j1 = call double @j1(double 0.0)'; lf;
			      nextPutAll: '  %d_y0 = call double @y0(double 1.0)'; lf;
			      nextPutAll: '  %d_y1 = call double @y1(double 1.0)'; lf;
			      nextPutAll: '  %d_jn = call double @jn(i32 0, double 0.0)'; lf;
			      nextPutAll: '  %d_yn = call double @yn(i32 0, double 1.0)'; lf;
			      nextPutAll: '  %d_e10 = call double @'; nextPutAll: exp10D; nextPutAll: '(double 2.0)'; lf;
			      nextPutAll: '  %f_e10 = call float @'; nextPutAll: exp10F; nextPutAll: '(float 2.0)'; lf.
		      isDarwin ifFalse: [
			      s
				      nextPutAll: '  call void @sincos(double %x, ptr %sc_s, ptr %sc_c)'; lf;
				      nextPutAll: '  call void @sincosf(float %xf, ptr %scf_s, ptr %scf_c)'; lf ].
		      s
			      nextPutAll: '  %s2 = fmul double %d_sin, %d_sin'; lf;
			      nextPutAll: '  %c2 = fmul double %d_cos, %d_cos'; lf;
			      nextPutAll: '  %trig_id = fadd double %s2, %c2'; lf;
			      nextPutAll: '  %fs2 = fmul float %f_sin, %f_sin'; lf;
			      nextPutAll: '  %fc2 = fmul float %f_cos, %f_cos'; lf;
			      nextPutAll: '  %ftrig_id_f = fadd float %fs2, %fc2'; lf;
			      nextPutAll: '  %ftrig_id = fpext float %ftrig_id_f to double'; lf;
			      nextPutAll: '  %f_hyp_d = fpext float %f_hyp to double'; lf;
			      nextPutAll: '  %f_fma_d = fpext float %f_fma to double'; lf;
			      nextPutAll: '  %f_e10_d = fpext float %f_e10 to double'; lf;
			      nextPutAll: '  %exp_d_v = load i32, ptr %exp_d, align 4'; lf;
			      nextPutAll: '  %exp_d_f = sitofp i32 %exp_d_v to double'; lf;
			      nextPutAll: '  %ip_d_v = load double, ptr %ip_d, align 8'; lf;
			      nextPutAll: '  %p1 = getelementptr i8, ptr %ptr, i64 8'; lf;
			      nextPutAll: '  %p2 = getelementptr i8, ptr %ptr, i64 16'; lf;
			      nextPutAll: '  %p3 = getelementptr i8, ptr %ptr, i64 24'; lf;
			      nextPutAll: '  %p4 = getelementptr i8, ptr %ptr, i64 32'; lf;
			      nextPutAll: '  %p5 = getelementptr i8, ptr %ptr, i64 40'; lf;
			      nextPutAll: '  %p6 = getelementptr i8, ptr %ptr, i64 48'; lf;
			      nextPutAll: '  %p7 = getelementptr i8, ptr %ptr, i64 56'; lf;
			      nextPutAll: '  %p8 = getelementptr i8, ptr %ptr, i64 64'; lf;
			      nextPutAll: '  %p9 = getelementptr i8, ptr %ptr, i64 72'; lf;
			      nextPutAll: '  %p10 = getelementptr i8, ptr %ptr, i64 80'; lf;
			      nextPutAll: '  store double %trig_id, ptr %p1, align 1'; lf;
			      nextPutAll: '  store double %ftrig_id, ptr %p2, align 1'; lf;
			      nextPutAll: '  store double %d_hyp, ptr %p3, align 1'; lf;
			      nextPutAll: '  store double %f_hyp_d, ptr %p4, align 1'; lf;
			      nextPutAll: '  store double %d_fma, ptr %p5, align 1'; lf;
			      nextPutAll: '  store double %f_fma_d, ptr %p6, align 1'; lf;
			      nextPutAll: '  store double %d_ld, ptr %p7, align 1'; lf;
			      nextPutAll: '  store double %exp_d_f, ptr %p8, align 1'; lf;
			      nextPutAll: '  store double %ip_d_v, ptr %p9, align 1'; lf;
			      nextPutAll: '  store double %d_e10, ptr %p10, align 1'; lf.
		      isDarwin ifFalse: [
			      s
				      nextPutAll: '  %scs_v = load double, ptr %sc_s, align 8'; lf;
				      nextPutAll: '  %scc_v = load double, ptr %sc_c, align 8'; lf;
				      nextPutAll: '  %sc_id = fadd double %d_j0, %f_e10_d'; lf;
				      nextPutAll: '  %p11 = getelementptr i8, ptr %ptr, i64 88'; lf;
				      nextPutAll: '  %p12 = getelementptr i8, ptr %ptr, i64 96'; lf;
				      nextPutAll: '  store double %scs_v, ptr %p11, align 1'; lf;
				      nextPutAll: '  store double %sc_id, ptr %p12, align 1'; lf ].
		      s
			      nextPutAll: '  call void @llvmir_prim_pop_then_push(i64 3, i64 %buf_oop)'; lf;
			      nextPutAll: '  ret void'; lf;
			      nextPutAll: 'fail:'; lf;
			      nextPutAll: '  call void @llvmir_prim_fail_for(i64 3)'; lf;
			      nextPutAll: '  ret void'; lf;
			      nextPutAll: '}'; lf ].

	unit := engine
		        compilePrimitiveIR: ir
		        symbol: 'test_all_c99_math'
		        name: 'ws1_c99_math'
		        optLevel: 0.
	createdUnits add: unit.

	buf := ByteArray new: 112.
	buf doubleAt: 1 put: 0.5.
	self assert: (engine invokePrimitiveUnit: unit with: buf) == buf.

	self assert: ((buf doubleAt: 9) - 1.0) abs < 1e-12.
	self assert: ((buf doubleAt: 17) - 1.0) abs < 1e-5.
	self assert: ((buf doubleAt: 25) - 5.0) abs < 1e-12.
	self assert: ((buf doubleAt: 33) - 5.0) abs < 1e-5.
	self assert: ((buf doubleAt: 41) - 10.0) abs < 1e-12.
	self assert: ((buf doubleAt: 49) - 10.0) abs < 1e-5.
	self assert: ((buf doubleAt: 57) - 12.0) abs < 1e-12.
	self assert: ((buf doubleAt: 65) - 4.0) abs < 1e-12.
	self assert: ((buf doubleAt: 73) - 3.0) abs < 1e-12.
	self assert: ((buf doubleAt: 81) - 100.0) abs < 1e-12.
	isDarwin ifFalse: [
		self assert: ((buf doubleAt: 89) - 0.5 sin) abs < 1e-12.
		self assert: ((buf doubleAt: 97) - 101.0) abs < 1e-4 ]
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testExpandedMathAndSaturatingIntrinsicsAtO0AndO2AndForbiddenPowiExp10 [

	| ir powiIr exp10Ir |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	ir := '
declare i32 @llvm.fptosi.sat.i32.f64(double)
declare i32 @llvm.fptoui.sat.i32.f64(double)
declare double @llvm.sin.f64(double)
declare double @llvm.cos.f64(double)
declare double @llvm.tan.f64(double)
declare double @llvm.asin.f64(double)
declare double @llvm.acos.f64(double)
declare double @llvm.atan.f64(double)
declare double @llvm.atan2.f64(double, double)
declare double @llvm.sinh.f64(double)
declare double @llvm.cosh.f64(double)
declare double @llvm.tanh.f64(double)
declare double @llvm.exp.f64(double)
declare double @llvm.exp2.f64(double)
declare double @llvm.log.f64(double)
declare double @llvm.log10.f64(double)
declare double @llvm.log2.f64(double)
declare double @llvm.pow.f64(double, double)
declare double @llvm.ldexp.f64.i32(double, i32)
declare { double, i32 } @llvm.frexp.f64.i32(double)
declare double @llvm.floor.f64(double)
declare double @llvm.ceil.f64(double)
declare double @llvm.trunc.f64(double)
declare double @llvm.rint.f64(double)
declare double @llvm.nearbyint.f64(double)
declare double @llvm.round.f64(double)
declare double @llvm.roundeven.f64(double)
declare double @llvm.copysign.f64(double, double)
declare double @llvm.minimum.f64(double, double)
declare double @llvm.maximum.f64(double, double)
declare i1 @llvm.is.fpclass.f64(double, i32)
declare i64 @llvmir_prim_stack_value(i64)
declare ptr @llvmir_prim_bytes_data(i64, ptr)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @test_math_sat_intrinsics() nounwind {
entry:
  %buf_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %len_slot = alloca i64, align 8
  %ptr = call ptr @llvmir_prim_bytes_data(i64 %buf_oop, ptr %len_slot)
  %isnull = icmp eq ptr %ptr, null
  br i1 %isnull, label %fail, label %run
run:
  %x = load double, ptr %ptr, align 1
  %p_nan = getelementptr i8, ptr %ptr, i64 8
  %nan = load double, ptr %p_nan, align 1

  %si_norm = call i32 @llvm.fptosi.sat.i32.f64(double 42.9)
  %si_hi = call i32 @llvm.fptosi.sat.i32.f64(double 1.0e30)
  %si_lo = call i32 @llvm.fptosi.sat.i32.f64(double -1.0e30)
  %si_nan = call i32 @llvm.fptosi.sat.i32.f64(double %nan)
  %ui_hi = call i32 @llvm.fptoui.sat.i32.f64(double 1.0e30)
  %ui_lo = call i32 @llvm.fptoui.sat.i32.f64(double -5.0)
  %ui_nan = call i32 @llvm.fptoui.sat.i32.f64(double %nan)

  %v_sin = call double @llvm.sin.f64(double %x)
  %v_cos = call double @llvm.cos.f64(double %x)
  %v_tan = call double @llvm.tan.f64(double %x)
  %v_asin = call double @llvm.asin.f64(double %x)
  %v_acos = call double @llvm.acos.f64(double %x)
  %v_atan = call double @llvm.atan.f64(double %x)
  %v_atan2 = call double @llvm.atan2.f64(double 1.0, double 1.0)
  %v_sinh = call double @llvm.sinh.f64(double %x)
  %v_cosh = call double @llvm.cosh.f64(double %x)
  %v_tanh = call double @llvm.tanh.f64(double %x)
  %v_exp = call double @llvm.exp.f64(double %x)
  %v_exp2 = call double @llvm.exp2.f64(double 4.0)
  %v_log = call double @llvm.log.f64(double 2.0)
  %v_log10 = call double @llvm.log10.f64(double 1000.0)
  %v_log2 = call double @llvm.log2.f64(double 16.0)
  %v_pow = call double @llvm.pow.f64(double 3.0, double 4.0)
  %v_ldexp = call double @llvm.ldexp.f64.i32(double 1.5, i32 4)
  %v_frexp = call { double, i32 } @llvm.frexp.f64.i32(double 24.0)
  %fr_mant = extractvalue { double, i32 } %v_frexp, 0
  %fr_exp = extractvalue { double, i32 } %v_frexp, 1
  %v_floor = call double @llvm.floor.f64(double 2.75)
  %v_ceil = call double @llvm.ceil.f64(double 2.25)
  %v_trunc = call double @llvm.trunc.f64(double -2.75)
  %v_rint = call double @llvm.rint.f64(double 2.25)
  %v_nb = call double @llvm.nearbyint.f64(double 2.75)
  %v_round = call double @llvm.round.f64(double 2.5)
  %v_re2 = call double @llvm.roundeven.f64(double 2.5)
  %v_re4 = call double @llvm.roundeven.f64(double 3.5)
  %v_cs = call double @llvm.copysign.f64(double 7.0, double -1.0)
  %v_min = call double @llvm.minimum.f64(double 3.0, double 9.0)
  %v_max = call double @llvm.maximum.f64(double 3.0, double 9.0)
  %is_nan = call i1 @llvm.is.fpclass.f64(double %nan, i32 3)
  %not_nan = call i1 @llvm.is.fpclass.f64(double %x, i32 3)

  %s2 = fmul double %v_sin, %v_sin
  %c2 = fmul double %v_cos, %v_cos
  %trig_id = fadd double %s2, %c2
  %ch2 = fmul double %v_cosh, %v_cosh
  %sh2 = fmul double %v_sinh, %v_sinh
  %hyp_id = fsub double %ch2, %sh2
  %re_sum = fadd double %v_re2, %v_re4
  %fr_exp_d = sitofp i32 %fr_exp to double
  %si_norm_d = sitofp i32 %si_norm to double
  %si_hi_d = sitofp i32 %si_hi to double
  %si_lo_d = sitofp i32 %si_lo to double
  %si_nan_d = sitofp i32 %si_nan to double
  %ui_hi_d = uitofp i32 %ui_hi to double
  %ui_lo_d = uitofp i32 %ui_lo to double
  %ui_nan_d = uitofp i32 %ui_nan to double
  %fpc_ok = and i1 %is_nan, true
  %fpc_i = zext i1 %fpc_ok to i32
  %nfpc_i = zext i1 %not_nan to i32
  %fpc_score = sub i32 %fpc_i, %nfpc_i
  %fpc_d = sitofp i32 %fpc_score to double

  %o1 = getelementptr i8, ptr %ptr, i64 16
  %o2 = getelementptr i8, ptr %ptr, i64 24
  %o3 = getelementptr i8, ptr %ptr, i64 32
  %o4 = getelementptr i8, ptr %ptr, i64 40
  %o5 = getelementptr i8, ptr %ptr, i64 48
  %o6 = getelementptr i8, ptr %ptr, i64 56
  %o7 = getelementptr i8, ptr %ptr, i64 64
  %o8 = getelementptr i8, ptr %ptr, i64 72
  %o9 = getelementptr i8, ptr %ptr, i64 80
  %o10 = getelementptr i8, ptr %ptr, i64 88
  %o11 = getelementptr i8, ptr %ptr, i64 96
  %o12 = getelementptr i8, ptr %ptr, i64 104
  %o13 = getelementptr i8, ptr %ptr, i64 112
  %o14 = getelementptr i8, ptr %ptr, i64 120
  %o15 = getelementptr i8, ptr %ptr, i64 128

  store double %trig_id, ptr %o1, align 1
  store double %hyp_id, ptr %o2, align 1
  store double %v_pow, ptr %o3, align 1
  store double %v_ldexp, ptr %o4, align 1
  store double %fr_mant, ptr %o5, align 1
  store double %fr_exp_d, ptr %o6, align 1
  store double %re_sum, ptr %o7, align 1
  store double %si_norm_d, ptr %o8, align 1
  store double %si_hi_d, ptr %o9, align 1
  store double %si_lo_d, ptr %o10, align 1
  store double %si_nan_d, ptr %o11, align 1
  store double %ui_hi_d, ptr %o12, align 1
  store double %ui_lo_d, ptr %o13, align 1
  store double %ui_nan_d, ptr %o14, align 1
  store double %fpc_d, ptr %o15, align 1

  call void @llvmir_prim_pop_then_push(i64 3, i64 %buf_oop)
  ret void
fail:
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
'.

	#( 0 2 ) do: [ :opt |
		| unit buf |
		unit := engine
			        compilePrimitiveIR: ir
			        symbol: 'test_math_sat_intrinsics'
			        name: 'ws1_intr_o' , opt asString
			        optLevel: opt.
		createdUnits add: unit.
		buf := ByteArray new: 136.
		buf doubleAt: 1 put: 0.5.
		buf doubleAt: 9 put: Float nan.
		self assert: (engine invokePrimitiveUnit: unit with: buf) == buf.
		self assert: ((buf doubleAt: 17) - 1.0) abs < 1e-12.
		self assert: ((buf doubleAt: 25) - 1.0) abs < 1e-12.
		self assert: ((buf doubleAt: 33) - 81.0) abs < 1e-12.
		self assert: ((buf doubleAt: 41) - 24.0) abs < 1e-12.
		self assert: ((buf doubleAt: 49) - 0.75) abs < 1e-12.
		self assert: ((buf doubleAt: 57) - 5.0) abs < 1e-12.
		self assert: ((buf doubleAt: 65) - 6.0) abs < 1e-12.
		self assert: (buf doubleAt: 73) equals: 42.0.
		self assert: (buf doubleAt: 81) equals: 2147483647.0.
		self assert: (buf doubleAt: 89) equals: -2147483648.0.
		self assert: (buf doubleAt: 97) equals: 0.0.
		self assert: (buf doubleAt: 105) equals: 4294967295.0.
		self assert: (buf doubleAt: 113) equals: 0.0.
		self assert: (buf doubleAt: 121) equals: 0.0.
		self assert: (buf doubleAt: 129) equals: 1.0 ].

	powiIr := '
declare double @llvm.powi.f64.i32(double, i32)
define void @bad_powi() nounwind {
entry:
  %v = call double @llvm.powi.f64.i32(double 2.0, i32 5)
  ret void
}
'.
	self
		assertCompilePrimitiveIR: powiIr
		symbol: 'bad_powi'
		failsContaining: 'forbidden intrinsic'.

	exp10Ir := '
declare double @llvm.exp10.f64(double)
define void @bad_exp10() nounwind {
entry:
  %v = call double @llvm.exp10.f64(double 2.0)
  ret void
}
'.
	self
		assertCompilePrimitiveIR: exp10Ir
		symbol: 'bad_exp10'
		failsContaining: 'forbidden intrinsic'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testRejectsControlCharactersAndEmptySymbolNamesBeforePrefixCheck [

	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	"1. Verbatim \01 prefix on internal function (bypasses starts_with('__pharo_orc_') unless control chars are rejected first)"
	self
		assertCompilePrimitiveIR: '
define internal void @"\01__pharo_orc_sneaky"() nounwind {
entry:
  ret void
}
define void @entry_h1_a() nounwind {
entry:
  call void @"\01__pharo_orc_sneaky"()
  ret void
}
'
		symbol: 'entry_h1_a'
		failsContaining: 'control character'.

	"2. Verbatim \01 prefix on external llvmir_ declaration rejected as control character BEFORE allowlist/extern_c"
	self
		assertCompilePrimitiveIR: '
declare i64 @"\01llvmir_prim_true_obj"()
define void @entry_h1_b() nounwind {
entry:
  %v = call i64 @"\01llvmir_prim_true_obj"()
  ret void
}
'
		symbol: 'entry_h1_b'
		failsContaining: 'control character'.

	"3. DEL (0x7F) control character in global variable name"
	self
		assertCompilePrimitiveIR: '
@"bad\7Fglobal" = internal global i64 0, align 8
define void @entry_h1_c() nounwind {
entry:
  store i64 1, ptr @"bad\7Fglobal", align 8
  ret void
}
'
		symbol: 'entry_h1_c'
		failsContaining: 'control character'.

	"4. Unnamed (empty-name) external global declaration and unnamed function"
	self
		assertCompilePrimitiveIR: '
@0 = external global i64, align 8
define void @entry_h1_d() nounwind {
entry:
  %v = load i64, ptr @0, align 8
  ret void
}
'
		symbol: 'entry_h1_d'
		failsContaining: 'empty'.

	self
		assertCompilePrimitiveIR: '
define internal void @0() nounwind {
entry:
  ret void
}
define void @entry_h1_e() nounwind {
entry:
  call void @0()
  ret void
}
'
		symbol: 'entry_h1_e'
		failsContaining: 'empty'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testRejectsExternWeakDeclarationsOnFunctionsAndGlobals [

	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	self
		assertCompilePrimitiveIR: '
declare extern_weak double @sin(double)
define void @entry_h2_fn() nounwind {
entry:
  %v = call double @sin(double 0.5)
  ret void
}
'
		symbol: 'entry_h2_fn'
		failsContaining: 'external linkage'.

	self
		assertCompilePrimitiveIR: '
@llvmir_aot_force_bail = extern_weak global i32
define void @entry_h2_gv() nounwind {
entry:
  %p = icmp eq ptr @llvmir_aot_force_bail, null
  ret void
}
'
		symbol: 'entry_h2_gv'
		failsContaining: 'external linkage'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testExternCMetadataPermittedOnlyOnPrimitiveUnits [

	| baseStrlenIr primExternCIr unit cstr aotCaught gdCaught |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	baseStrlenIr := '
declare i64 @strlen(ptr)
declare i64 @llvmir_prim_stack_value(i64)
declare ptr @llvmir_prim_bytes_data(i64, ptr)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @prim_strlen_probe() nounwind {
entry:
  %ba_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %len_slot = alloca i64, align 8
  %ptr = call ptr @llvmir_prim_bytes_data(i64 %ba_oop, ptr %len_slot)
  %isnull = icmp eq ptr %ptr, null
  br i1 %isnull, label %fail, label %ok
ok:
  %n = call i64 @strlen(ptr %ptr)
  %sh = shl i64 %n, 3
  %res = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %res)
  ret void
fail:
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
'.

	"1. Without !llvmir.orc.extern_c, strlen is still strictly forbidden"
	self
		assertCompilePrimitiveIR: baseStrlenIr
		symbol: 'prim_strlen_probe'
		failsContaining: 'forbidden external symbol: strlen'.

	"2. Malformed !llvmir.orc.extern_c operand is rejected"
	self
		assertCompilePrimitiveIR: baseStrlenIr , '!llvmir.orc.extern_c = !{!0}' , String lf , '!0 = !{i32 2}' , String lf
		symbol: 'prim_strlen_probe'
		failsContaining: '!llvmir.orc.extern_c'.

	"3. AOT method unit MUST reject !llvmir.orc.extern_c with exact message"
	aotCaught := nil.
	[
		| u |
		u := engine
			     compileIR: '
define i64 @aot_extern_c_bad(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %entry_pc) nounwind {
entry:
  ret i64 0
}
!llvmir.aot.entries = !{!0}
!llvmir.orc.extern_c = !{!1}
!0 = !{!"aot_extern_c_bad", !"0x0000000000000001", !"0x0000000000000002", i32 4}
!1 = !{i32 1}
'
			     name: 'ws1_bad_aot_extern_c'
			     optLevel: 0.
		createdUnits add: u ]
		on: LLVMOrcError
		do: [ :ex | aotCaught := ex ].
	self assert: aotCaught notNil.
	self assert: (aotCaught messageText includesSubstring:
			 '!llvmir.orc.extern_c is only permitted on primitive units').

	"4. Generic dispatcher unit MUST reject !llvmir.orc.extern_c with exact message"
	engine isGenericDispatcherSupported ifTrue: [
		gdCaught := nil.
		[
			| u |
			u := engine
				     installGenericDispatcherId: 65500
				     epoch: 1
				     ir: '
define i32 @gd_extern_c_bad(ptr %vm, ptr %sp, i32 %nargs, ptr %out_val, i64 %desc) nounwind {
entry:
  ret i32 0
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'
				     symbol: 'gd_extern_c_bad'
				     optLevel: 0.
			createdUnits add: u ]
			on: LLVMOrcError
			do: [ :ex | gdCaught := ex ].
		self assert: gdCaught notNil.
		self assert: (gdCaught messageText includesSubstring:
				 '!llvmir.orc.extern_c is only permitted on primitive units') ].

	"5. Primitive unit WITH !llvmir.orc.extern_c resolves and executes host strlen"
	primExternCIr := baseStrlenIr , '!llvmir.orc.extern_c = !{!0}' , String lf , '!0 = !{i32 1}' , String lf.
	unit := engine
		        compilePrimitiveIR: primExternCIr
		        symbol: 'prim_strlen_probe'
		        name: 'ws1_prim_strlen'
		        optLevel: 2.
	createdUnits add: unit.
	cstr := 'hello kaleidoscope' utf8Encoded , #[ 0 ].
	self assert: (engine invokePrimitiveUnit: unit with: cstr) equals: 18
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testExternCStillEnforcesPrototypesForVmAndAllowlistedHelpers [

	| metaSuffix |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	metaSuffix := '!llvmir.orc.extern_c = !{!0}' , String lf , '!0 = !{i32 1}' , String lf.

	"1. frexp with wrong parameter 1 type (double instead of ptr) must be rejected even in extern_c mode"
	self
		assertCompilePrimitiveIR: '
declare double @frexp(double, double)
define void @bad_frexp_extern_c() nounwind {
entry:
  %v = call double @frexp(double 12.0, double 1.0)
  ret void
}
' , metaSuffix
		symbol: 'bad_frexp_extern_c'
		failsContaining: 'frexp'.

	"2. memcpy with wrong arity/return type must be rejected even in extern_c mode"
	self
		assertCompilePrimitiveIR: '
declare void @memcpy(ptr, ptr)
define void @bad_memcpy_extern_c() nounwind {
entry:
  ret void
}
' , metaSuffix
		symbol: 'bad_memcpy_extern_c'
		failsContaining: 'memcpy'.

	"3. Unknown llvmir_ prefix helper must be rejected even in extern_c mode"
	self
		assertCompilePrimitiveIR: '
declare i64 @llvmir_fake_spoofed_helper()
define void @bad_llvmir_unknown() nounwind {
entry:
  %v = call i64 @llvmir_fake_spoofed_helper()
  ret void
}
' , metaSuffix
		symbol: 'bad_llvmir_unknown'
		failsContaining: 'forbidden external symbol: llvmir_fake_spoofed_helper'.

	"4. Known llvmir_ helper with wrong prototype must be rejected even in extern_c mode"
	self
		assertCompilePrimitiveIR: '
declare void @llvmir_prim_fail_for()
define void @bad_llvmir_proto() nounwind {
entry:
  call void @llvmir_prim_fail_for()
  ret void
}
' , metaSuffix
		symbol: 'bad_llvmir_proto'
		failsContaining: 'llvmir_prim_fail_for'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testExternCCAbiTypeAttributeAndVariadicPromotionHardening [

	| metaSuffix mod fn entry failBlk runBlk b bufOop fmtOop blen flen bptr fptr bnull fnull anyNull n sh res unit outBuf fmtBytes written |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	metaSuffix := '!llvmir.orc.extern_c = !{!0}' , String lf , '!0 = !{i32 1}' , String lf.

	"1. Non-C calling convention"
	self
		assertCompilePrimitiveIR: '
declare fastcc i32 @ext_fastcc_fn(i32)
define void @m5_cc() nounwind {
entry:
  %v = call fastcc i32 @ext_fastcc_fn(i32 1)
  ret void
}
' , metaSuffix
		symbol: 'm5_cc'
		failsContaining: 'calling convention'.

	"2. Forbidden C-ABI return and parameter types (i1, i128, struct by value, vector)"
	self
		assertCompilePrimitiveIR: '
declare i1 @ext_i1_ret(i32)
define void @m5_i1_ret() nounwind {
entry:
  %v = call i1 @ext_i1_ret(i32 1)
  ret void
}
' , metaSuffix
		symbol: 'm5_i1_ret'
		failsContaining: 'return type'.

	self
		assertCompilePrimitiveIR: '
declare i32 @ext_i128_arg(i128)
define void @m5_i128() nounwind {
entry:
  %v = call i32 @ext_i128_arg(i128 1)
  ret void
}
' , metaSuffix
		symbol: 'm5_i128'
		failsContaining: 'parameter'.

	self
		assertCompilePrimitiveIR: '
declare { i64, i64 } @ext_struct_ret(i64)
define void @m5_struct() nounwind {
entry:
  %v = call { i64, i64 } @ext_struct_ret(i64 1)
  ret void
}
' , metaSuffix
		symbol: 'm5_struct'
		failsContaining: 'return type'.

	self
		assertCompilePrimitiveIR: '
declare void @ext_vec_arg(<2 x double>)
define void @m5_vec() nounwind {
entry:
  ret void
}
' , metaSuffix
		symbol: 'm5_vec'
		failsContaining: 'parameter'.

	"3. ABI-altering attributes (byval, sret, inreg)"
	self
		assertCompilePrimitiveIR: '
declare void @ext_byval_fn(ptr byval(i64))
define void @m5_byval() nounwind {
entry:
  %p = alloca i64, align 8
  call void @ext_byval_fn(ptr byval(i64) %p)
  ret void
}
' , metaSuffix
		symbol: 'm5_byval'
		failsContaining: 'attribute'.

	self
		assertCompilePrimitiveIR: '
declare void @ext_sret_fn(ptr sret(i64))
define void @m5_sret() nounwind {
entry:
  %p = alloca i64, align 8
  call void @ext_sret_fn(ptr sret(i64) %p)
  ret void
}
' , metaSuffix
		symbol: 'm5_sret'
		failsContaining: 'attribute'.

	self
		assertCompilePrimitiveIR: '
declare i32 @ext_inreg_fn(i32 inreg)
define void @m5_inreg() nounwind {
entry:
  %v = call i32 @ext_inreg_fn(i32 inreg 7)
  ret void
}
' , metaSuffix
		symbol: 'm5_inreg'
		failsContaining: 'attribute'.

	"4. i8 and i16 return/parameter types require signext or zeroext"
	self
		assertCompilePrimitiveIR: '
declare i8 @ext_i8_ret_noext(i32)
define void @m5_i8_ret() nounwind {
entry:
  %v = call i8 @ext_i8_ret_noext(i32 1)
  ret void
}
' , metaSuffix
		symbol: 'm5_i8_ret'
		failsContaining: 'signext or zeroext'.

	self
		assertCompilePrimitiveIR: '
declare i32 @ext_i16_arg_noext(i16)
define void @m5_i16_arg() nounwind {
entry:
  %v = call i32 @ext_i16_arg_noext(i16 5)
  ret void
}
' , metaSuffix
		symbol: 'm5_i16_arg'
		failsContaining: 'signext or zeroext'.

	"5. Unpromoted variadic trailing arguments (float, i8, i16, i1) must be rejected"
	self
		assertCompilePrimitiveIR: '
declare i32 @snprintf(ptr, i64, ptr, ...)
define void @m5_var_float() nounwind {
entry:
  %b = alloca [16 x i8], align 1
  %v = call i32 (ptr, i64, ptr, ...) @snprintf(ptr %b, i64 16, ptr %b, float 1.5)
  ret void
}
' , metaSuffix
		symbol: 'm5_var_float'
		failsContaining: 'variadic'.

	self
		assertCompilePrimitiveIR: '
declare i32 @snprintf(ptr, i64, ptr, ...)
define void @m5_var_i8() nounwind {
entry:
  %b = alloca [16 x i8], align 1
  %v = call i32 (ptr, i64, ptr, ...) @snprintf(ptr %b, i64 16, ptr %b, i8 signext 65)
  ret void
}
' , metaSuffix
		symbol: 'm5_var_i8'
		failsContaining: 'variadic'.

	self
		assertCompilePrimitiveIR: '
declare i32 @snprintf(ptr, i64, ptr, ...)
define void @m5_var_i16() nounwind {
entry:
  %b = alloca [16 x i8], align 1
  %v = call i32 (ptr, i64, ptr, ...) @snprintf(ptr %b, i64 16, ptr %b, i16 zeroext 7)
  ret void
}
' , metaSuffix
		symbol: 'm5_var_i16'
		failsContaining: 'variadic'.

	self
		assertCompilePrimitiveIR: '
declare i32 @snprintf(ptr, i64, ptr, ...)
define void @m5_var_i1() nounwind {
entry:
  %b = alloca [16 x i8], align 1
  %v = call i32 (ptr, i64, ptr, ...) @snprintf(ptr %b, i64 16, ptr %b, i1 true)
  ret void
}
' , metaSuffix
		symbol: 'm5_var_i1'
		failsContaining: 'variadic'.

	"6. Positive end-to-end: LLVMModule>>enableExternalCFunctions + declareVariadicFunction: + LLVMIRBuilder>>callVariadic: executing host snprintf"
	mod := LLVMModule named: 'ws1_snprintf_e2e'.
	mod enableExternalCFunctions.
	mod
		declareVariadicFunction: 'snprintf'
		returnType: LLVMType i32
		paramTypes: {
				LLVMType ptr.
				LLVMType i64.
				LLVMType ptr }.
	mod
		declareFunction: 'llvmir_prim_stack_value'
		returnType: LLVMType i64
		paramTypes: { LLVMType i64 }.
	mod
		declareFunction: 'llvmir_prim_bytes_data'
		returnType: LLVMType ptr
		paramTypes: {
				LLVMType i64.
				LLVMType ptr }.
	mod
		declareFunction: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		paramTypes: {
				LLVMType i64.
				LLVMType i64 }.
	mod
		declareFunction: 'llvmir_prim_fail_for'
		returnType: LLVMType void
		paramTypes: { LLVMType i64 }.

	fn := mod
		      defineFunction: 'prim_snprintf_demo'
		      returnType: LLVMType void
		      paramTypes: #(  )
		      paramNames: #(  ).
	entry := fn appendBlock: 'entry'.
	runBlk := fn appendBlock: 'run'.
	failBlk := fn appendBlock: 'fail'.
	b := LLVMIRBuilder new
		     positionAtEnd: entry;
		     yourself.
	fmtOop := b
		          call: 'llvmir_prim_stack_value'
		          returnType: LLVMType i64
		          args: { (LLVMValue i64: 0) }.
	bufOop := b
		          call: 'llvmir_prim_stack_value'
		          returnType: LLVMType i64
		          args: { (LLVMValue i64: 1) }.
	blen := b alloca: LLVMType i64 align: 8.
	flen := b alloca: LLVMType i64 align: 8.
	bptr := b
		        call: 'llvmir_prim_bytes_data'
		        returnType: LLVMType ptr
		        args: { bufOop. blen }.
	fptr := b
		        call: 'llvmir_prim_bytes_data'
		        returnType: LLVMType ptr
		        args: { fmtOop. flen }.
	bnull := b icmp: #eq lhs: bptr rhs: LLVMValue nullPtr.
	fnull := b icmp: #eq lhs: fptr rhs: LLVMValue nullPtr.
	anyNull := b or: bnull and: fnull.
	b condBr: anyNull then: failBlk else: runBlk.

	b positionAtEnd: runBlk.
	n := b
		     callVariadic: 'snprintf'
		     fixedParamTypes: {
				     LLVMType ptr.
				     LLVMType i64.
				     LLVMType ptr }
		     returnType: LLVMType i32
		     args: {
				     bptr.
				     (LLVMValue i64: 64).
				     fptr.
				     (LLVMValue i32: 42).
				     (LLVMValue f64: 3.25) }
		     name: 'written'.
	res := b sext: n to: LLVMType i64.
	sh := b shl: res by: (LLVMValue i64: 3).
	res := b or: sh and: (LLVMValue i64: 1).
	b
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: {
				(LLVMValue i64: 4).
				res }.
	b retVoid.

	b positionAtEnd: failBlk.
	b
		call: 'llvmir_prim_fail_for'
		returnType: LLVMType void
		args: { (LLVMValue i64: 3) }.
	b retVoid.

	unit := engine
		        compilePrimitiveIR: mod printIR
		        symbol: 'prim_snprintf_demo'
		        name: 'ws1_snprintf_unit'
		        optLevel: 2.
	createdUnits add: unit.

	outBuf := ByteArray new: 64.
	fmtBytes := 'k=%d,x=%.2f' utf8Encoded , #[ 0 ].
	written := engine invokePrimitiveUnit: unit with: outBuf with: fmtBytes.
	self assert: written equals: 11.
	self assert: (outBuf copyFrom: 1 to: 11) utf8Decoded equals: 'k=42,x=3.25'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testMissingExternalSymbolReportsExactSymbolNameViaErrorReporter [

	| okIr unit |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	self
		assertCompilePrimitiveIR: '
declare i64 @definitely_missing_c_symbol_ws1_42(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @missing_sym_probe() nounwind {
entry:
  %v = call i64 @definitely_missing_c_symbol_ws1_42(i64 1)
  %sh = shl i64 %v, 3
  %res = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %res)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'
		symbol: 'missing_sym_probe'
		failsContaining: 'definitely_missing_c_symbol_ws1_42'.

	"Subsequent valid compilation must succeed cleanly with zero leftover ExecutionSession error state"
	okIr := '
declare i32 @abs(i32)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @abs_after_missing() nounwind {
entry:
  %a = call i32 @abs(i32 -19)
  %a64 = sext i32 %a to i64
  %sh = shl i64 %a64, 3
  %res = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %res)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
	unit := engine
		        compilePrimitiveIR: okIr
		        symbol: 'abs_after_missing'
		        name: 'ws1_abs_after_missing'
		        optLevel: 1.
	createdUnits add: unit.
	self assert: (engine invokePrimitiveUnit: unit) equals: 19
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testRegisterUpdateUnregisterExternalSymbolAndShadowingProtection [

	| probeIr probeUnit addrBuf toupperAddrInt tolowerAddrBytes callCustomIr callToupperIr u1 u2 uShadow uHost |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	"Discover live process addresses of C toupper & tolower via an extern_c probe unit"
	probeIr := '
declare i32 @toupper(i32)
declare i32 @tolower(i32)
declare i64 @llvmir_prim_stack_value(i64)
declare ptr @llvmir_prim_bytes_data(i64, ptr)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @grab_ctype_addrs() nounwind {
entry:
  %ba_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %len = alloca i64, align 8
  %ptr = call ptr @llvmir_prim_bytes_data(i64 %ba_oop, ptr %len)
  %null = icmp eq ptr %ptr, null
  br i1 %null, label %fail, label %ok
ok:
  %a1 = ptrtoint ptr @toupper to i64
  %a2 = ptrtoint ptr @tolower to i64
  store i64 %a1, ptr %ptr, align 1
  %p2 = getelementptr i8, ptr %ptr, i64 8
  store i64 %a2, ptr %p2, align 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %ba_oop)
  ret void
fail:
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
	probeUnit := engine
		             compilePrimitiveIR: probeIr
		             symbol: 'grab_ctype_addrs'
		             name: 'ws1_ctype_probe'
		             optLevel: 1.
	createdUnits add: probeUnit.
	addrBuf := ByteArray new: 16.
	engine invokePrimitiveUnit: probeUnit with: addrBuf.
	toupperAddrInt := addrBuf unsignedLongLongAt: 1.
	tolowerAddrBytes := addrBuf copyFrom: 9 to: 16.
	self assert: toupperAddrInt > 0.

	"1. Reject forbidden / built-in / malformed symbol registrations (H6)"
	#( 'sin' 'cos' 'memcpy' 'llvmir_prim_true_obj' 'llvmir_fake' '__pharo_orc_internal' '' ) do: [ :badSym |
		self
			should: [ engine registerExternalSymbol: badSym address: toupperAddrInt ]
			raise: LLVMOrcError ].
	self
		should: [
			engine
				registerExternalSymbol: (String with: (Character value: 1)) , 'foo'
				address: toupperAddrInt ]
		raise: LLVMOrcError.
	self
		should: [ engine registerExternalSymbol: 'ws1_custom_case_fn' address: -1 ]
		raise: LLVMOrcError.

	"2. Register ws1_custom_case_fn -> toupper (64-bit Integer)"
	self assert: (engine registerExternalSymbol: 'ws1_custom_case_fn' address: toupperAddrInt).

	"Non-extern_c modules still reject ws1_custom_case_fn"
	self
		assertCompilePrimitiveIR: '
declare i32 @ws1_custom_case_fn(i32)
define void @no_optin() nounwind {
entry:
  %v = call i32 @ws1_custom_case_fn(i32 97)
  ret void
}
'
		symbol: 'no_optin'
		failsContaining: 'forbidden external symbol: ws1_custom_case_fn'.

	callCustomIr := '
declare i32 @ws1_custom_case_fn(i32)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @invoke_custom_case() nounwind {
entry:
  %r1 = call i32 @ws1_custom_case_fn(i32 97)
  %r2 = call i32 @ws1_custom_case_fn(i32 65)
  %r1_64 = sext i32 %r1 to i64
  %r2_64 = sext i32 %r2 to i64
  %m = mul i64 %r1_64, 1000
  %sum = add i64 %m, %r2_64
  %sh = shl i64 %sum, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
	u1 := engine
		      compilePrimitiveIR: callCustomIr
		      symbol: 'invoke_custom_case'
		      name: 'ws1_custom_v1'
		      optLevel: 1.
	createdUnits add: u1.
	self assert: (engine invokePrimitiveUnit: u1) equals: 65065.

	"3. Update ws1_custom_case_fn -> tolower (8-byte ByteArray) cleanly via ResourceTracker::remove()"
	self assert: (engine registerExternalSymbol: 'ws1_custom_case_fn' address: tolowerAddrBytes).
	u2 := engine
		      compilePrimitiveIR: callCustomIr
		      symbol: 'invoke_custom_case'
		      name: 'ws1_custom_v2'
		      optLevel: 1.
	createdUnits add: u2.
	self assert: (engine invokePrimitiveUnit: u2) equals: 97097.

	"4. Custom extern dylib overrides host process dylib (register toupper -> tolower, then unregister)"
	callToupperIr := '
declare i32 @toupper(i32)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @invoke_toupper_65() nounwind {
entry:
  %r = call i32 @toupper(i32 65)
  %r64 = sext i32 %r to i64
  %sh = shl i64 %r64, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
	self assert: (engine registerExternalSymbol: 'toupper' address: tolowerAddrBytes).
	uShadow := engine
		           compilePrimitiveIR: callToupperIr
		           symbol: 'invoke_toupper_65'
		           name: 'ws1_toupper_shadowed'
		           optLevel: 1.
	createdUnits add: uShadow.
	self assert: (engine invokePrimitiveUnit: uShadow) equals: 97.

	self assert: (engine unregisterExternalSymbol: 'toupper').
	uHost := engine
		         compilePrimitiveIR: callToupperIr
		         symbol: 'invoke_toupper_65'
		         name: 'ws1_toupper_host'
		         optLevel: 1.
	createdUnits add: uHost.
	self assert: (engine invokePrimitiveUnit: uHost) equals: 65.

	"5. Unregister ws1_custom_case_fn (via unregisterExternalSymbol:, nil, and 0) removes symbol from lookup"
	self assert: (engine unregisterExternalSymbol: 'ws1_custom_case_fn').
	self assert: (engine registerExternalSymbol: 'ws1_custom_case_fn' address: nil).
	self assert: (engine registerExternalSymbol: 'ws1_custom_case_fn' address: 0).
	self
		assertCompilePrimitiveIR: callCustomIr
		symbol: 'invoke_custom_case'
		failsContaining: 'ws1_custom_case_fn'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testLoadLibraryRtldLocalDeduplicationAndExactLinkOrderPriority [

	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	self withSharedLibraryFixturesDo: [ :libAPath :libBPath |
		| absIr atolIr prioIr libAOnlyIr rtldProbeIr grab333Ir cstr42 uHostAbs uPrio1 uAtolShadow uRtld uLibAOnly uPrio2 uPrioDedup uGrab addrBuf uCustomPrio uAfterUnreg |
		"1. nil and empty string are valid no-ops (H7)"
		self assert: (engine loadLibrary: nil).
		self assert: (engine loadLibrary: '').

		"2. Missing library path and embedded NUL byte fail cleanly with LLVMOrcError"
		self
			should: [ engine loadLibrary: '/definitely/nonexistent/lib_ws1_missing_xyz.so' ]
			raise: LLVMOrcError.
		self
			should: [
				engine loadLibrary:
					'bad' , (String with: (Character value: 0)) , 'path.so' ]
			raise: LLVMOrcError.

		absIr := '
declare i32 @abs(i32)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @call_abs_probe() nounwind {
entry:
  %v = call i32 @abs(i32 -42)
  %v64 = sext i32 %v to i64
  %sh = shl i64 %v64, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
		atolIr := '
declare i64 @atol(ptr)
declare i64 @llvmir_prim_stack_value(i64)
declare ptr @llvmir_prim_bytes_data(i64, ptr)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @call_atol_probe() nounwind {
entry:
  %ba = call i64 @llvmir_prim_stack_value(i64 0)
  %len = alloca i64, align 8
  %p = call ptr @llvmir_prim_bytes_data(i64 %ba, ptr %len)
  %null = icmp eq ptr %p, null
  br i1 %null, label %fail, label %ok
ok:
  %v = call i64 @atol(ptr %p)
  %sh = shl i64 %v, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %oop)
  ret void
fail:
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
		cstr42 := '42' utf8Encoded , #[ 0 ].
		prioIr := '
declare i64 @ws1_priority_sym()
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @call_prio_probe() nounwind {
entry:
  %v = call i64 @ws1_priority_sym()
  %sh = shl i64 %v, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.

		"3. Host process libc abs(-42) == 42 resolves via __pharo_host_process"
		uHostAbs := engine
			            compilePrimitiveIR: absIr
			            symbol: 'call_abs_probe'
			            name: 'ws1_abs_host'
			            optLevel: 1.
		createdUnits add: uHostAbs.
		self assert: (engine invokePrimitiveUnit: uHostAbs) equals: 42.

		"4. Load libA: resolves ws1_priority_sym -> 111 and overrides host libc labs(-42) -> 6958"
		self assert: (engine loadLibrary: libAPath).

		"Non-extern_c unit still cannot call ws1_priority_sym"
		self
			assertCompilePrimitiveIR: '
declare i64 @ws1_priority_sym()
define void @no_extern_c_lib() nounwind {
entry:
  %v = call i64 @ws1_priority_sym()
  ret void
}
'
			symbol: 'no_extern_c_lib'
			failsContaining: 'forbidden external symbol: ws1_priority_sym'.

		uPrio1 := engine
			          compilePrimitiveIR: prioIr
			          symbol: 'call_prio_probe'
			          name: 'ws1_prio_a'
			          optLevel: 1.
		createdUnits add: uPrio1.
		self assert: (engine invokePrimitiveUnit: uPrio1) equals: 111.

		uAtolShadow := engine
			               compilePrimitiveIR: atolIr
			               symbol: 'call_atol_probe'
			               name: 'ws1_atol_liba'
			               optLevel: 0.
		createdUnits add: uAtolShadow.
		self assert: (engine invokePrimitiveUnit: uAtolShadow with: cstr42) equals: 6958.

		"5. Load libB: newest-first link order resolves ws1_priority_sym -> 222, libA stays RTLD_LOCAL (not in RTLD_DEFAULT) and still resolves ws1_only_in_lib_a"
		self assert: (engine loadLibrary: libBPath).

		rtldProbeIr := '
declare i64 @ws1_is_lib_a_in_rtld_default()
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @check_rtld_local() nounwind {
entry:
  %v = call i64 @ws1_is_lib_a_in_rtld_default()
  %sh = shl i64 %v, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
		uRtld := engine
			         compilePrimitiveIR: rtldProbeIr
			         symbol: 'check_rtld_local'
			         name: 'ws1_rtld_local_check'
			         optLevel: 1.
		createdUnits add: uRtld.
		self assert: (engine invokePrimitiveUnit: uRtld) equals: 0.

		uPrio2 := engine
			          compilePrimitiveIR: prioIr
			          symbol: 'call_prio_probe'
			          name: 'ws1_prio_b'
			          optLevel: 1.
		createdUnits add: uPrio2.
		self assert: (engine invokePrimitiveUnit: uPrio2) equals: 222.

		libAOnlyIr := '
declare i64 @ws1_only_in_lib_a(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @call_lib_a_only() nounwind {
entry:
  %v = call i64 @ws1_only_in_lib_a(i64 23)
  %sh = shl i64 %v, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
		uLibAOnly := engine
			             compilePrimitiveIR: libAOnlyIr
			             symbol: 'call_lib_a_only'
			             name: 'ws1_lib_a_fallback'
			             optLevel: 1.
		createdUnits add: uLibAOnly.
		self assert: (engine invokePrimitiveUnit: uLibAOnly) equals: 1023.

		"6. Reloading libA deduplicates handle and promotes libA back to newest-first (111)"
		self assert: (engine loadLibrary: libAPath).
		uPrioDedup := engine
			              compilePrimitiveIR: prioIr
			              symbol: 'call_prio_probe'
			              name: 'ws1_prio_a_repromoted'
			              optLevel: 1.
		createdUnits add: uPrioDedup.
		self assert: (engine invokePrimitiveUnit: uPrioDedup) equals: 111.

		"7. Custom extern dylib outranks all loaded libraries (333 > 111 > 222)"
		grab333Ir := '
declare i64 @ws1_custom_target_333()
declare i64 @llvmir_prim_stack_value(i64)
declare ptr @llvmir_prim_bytes_data(i64, ptr)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @grab_333_addr() nounwind {
entry:
  %ba = call i64 @llvmir_prim_stack_value(i64 0)
  %len = alloca i64, align 8
  %p = call ptr @llvmir_prim_bytes_data(i64 %ba, ptr %len)
  %null = icmp eq ptr %p, null
  br i1 %null, label %fail, label %ok
ok:
  %a = ptrtoint ptr @ws1_custom_target_333 to i64
  store i64 %a, ptr %p, align 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %ba)
  ret void
fail:
  call void @llvmir_prim_fail_for(i64 3)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'.
		uGrab := engine
			         compilePrimitiveIR: grab333Ir
			         symbol: 'grab_333_addr'
			         name: 'ws1_grab_333'
			         optLevel: 1.
		createdUnits add: uGrab.
		addrBuf := ByteArray new: 8.
		engine invokePrimitiveUnit: uGrab with: addrBuf.

		self assert: (engine registerExternalSymbol: 'ws1_priority_sym' address: addrBuf).
		uCustomPrio := engine
			               compilePrimitiveIR: prioIr
			               symbol: 'call_prio_probe'
			               name: 'ws1_prio_custom_333'
			               optLevel: 1.
		createdUnits add: uCustomPrio.
		self assert: (engine invokePrimitiveUnit: uCustomPrio) equals: 333.

		self assert: (engine unregisterExternalSymbol: 'ws1_priority_sym').
		uAfterUnreg := engine
			               compilePrimitiveIR: prioIr
			               symbol: 'call_prio_probe'
			               name: 'ws1_prio_after_unreg'
			               optLevel: 1.
		createdUnits add: uAfterUnreg.
		self assert: (engine invokePrimitiveUnit: uAfterUnreg) equals: 111 ]
]

{ #category : 'private' }
LLVMOrcExternCAndMathTest >> withSharedLibraryFixturesDo: aTwoArgBlock [

	| envDir prebuiltA prebuiltB tmpDir srcA srcB outA outB rc |
	envDir := [ OSEnvironment current at: 'PHARO_ORC_TEST_LIB_DIR' ifAbsent: [ '' ] ]
		          on: Error
		          do: [ '' ].
	envDir isNotEmpty ifTrue: [
		prebuiltA := envDir asFileReference / 'liborc_ws1_a.so'.
		prebuiltB := envDir asFileReference / 'liborc_ws1_b.so'.
		(prebuiltA exists and: [ prebuiltB exists ]) ifTrue: [
			^ aTwoArgBlock value: prebuiltA fullName value: prebuiltB fullName ] ].
	tmpDir := FileLocator temp / ('llvm_orc_ws1_fixtures_' , LibC uniqueInstance getpid asString).
	outA := tmpDir / 'liborc_ws1_a.so'.
	outB := tmpDir / 'liborc_ws1_b.so'.
	(outA exists and: [ outB exists ]) ifFalse: [
		tmpDir ensureCreateDirectory.
		srcA := tmpDir / 'liborc_ws1_a.c'.
		srcB := tmpDir / 'liborc_ws1_b.c'.
		srcA writeStreamDo: [ :s |
			s nextPutAll:
				'#include <stdint.h>
int64_t ws1_priority_sym(void) { return 111; }
int64_t ws1_only_in_lib_a(int64_t x) { return x + 1000; }
int16_t ws1_narrow_ext_probe(int8_t a, uint16_t b) { return (int16_t)((int32_t)a + (int32_t)b - 65000); }
long atol(const char *s) { (void)s; return 6958L; }
' ].
		srcB writeStreamDo: [ :s |
			s nextPutAll:
				'#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <dlfcn.h>
#include <stdint.h>
int64_t ws1_priority_sym(void) { return 222; }
int64_t ws1_custom_target_333(void) { return 333; }
int64_t ws1_is_lib_a_in_rtld_default(void) { return dlsym(RTLD_DEFAULT, "ws1_only_in_lib_a") != 0 ? 1 : 0; }
' ].
		rc := LibC runCommand:
			      'cc -shared -fPIC "' , srcA fullName , '" -o "' , outA fullName
			      , '" && cc -shared -fPIC "' , srcB fullName , '" -o "' , outB fullName , '" -ldl'.
		rc = 0 ifFalse: [ self skip: 'No C compiler for the test libraries' ] ].
	^ aTwoArgBlock value: outA fullName value: outB fullName
]

{ #category : 'private' }
LLVMOrcExternCAndMathTest >> assertCompilePrimitiveIR: anIRString symbol: symbolString failsContaining: expectedSubstring [

	| caught |
	caught := nil.
	[
		| unit |
		unit := engine
			        compilePrimitiveIR: anIRString
			        symbol: symbolString
			        name: 'ws1_expect_fail_' , symbolString
			        optLevel: 0.
		createdUnits add: unit ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil description: 'Expected LLVMOrcError containing: ' , expectedSubstring.
	self
		assert: ((caught messageText ifNil: [ '' ]) asLowercase includesSubstring: expectedSubstring asLowercase)
		description: 'Expected "' , expectedSubstring , '" in: ' , (caught messageText ifNil: [ '' ])
]

{ #category : 'private' }
LLVMOrcExternCAndMathTest >> ws1MockNamedOverride0ArgOnFallback: aBlock [

	<primitive: 'ws1MockNamedPrim0' module: 'Ws1MockH3OverrideMod'>
	^ aBlock value
]

{ #category : 'private' }
LLVMOrcExternCAndMathTest >> ws1MockNamedOverride2Arg: a with: b [

	<primitive: 'ws1MockNamedPrim2' module: 'Ws1MockH3OverrideMod'>
	^ -902
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testInvokePrimitiveUnitIsolatesScopeAcrossNestedAndConcurrentNamedPrimitiveOverrides [

	| tfCallbackCls runnerCls sint64 ov1 ov2 outerUnit fallbackCount mode res0Same res2Same res0Proc2 res2Proc2 proc2Err outerSameRes outerProc2Res |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	tfCallbackCls := Smalltalk globals at: #TFCallback ifAbsent: [ self skip: 'TFCallback is not in this image' ].
	runnerCls := Smalltalk globals at: #TFSameThreadRunner ifAbsent: [ self skip: 'TFSameThreadRunner is not in this image' ].
	sint64 := (Smalltalk globals at: #TFBasicType ifAbsent: [ self skip: 'TFBasicType is not in this image' ]) sint64.

	"1-arg named primitive override (nItems = 2, DIFFERENT pop count from outer invokePrimitiveUnit:with: which has nItems = 3)"
	ov1 := engine
		       installNamedPrimitive: 'ws1MockNamedPrim0'
		       module: 'Ws1MockH3OverrideMod'
		       ir: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @h3_ov_diff_arity() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 2, i64 617)
  ret void
}
'
		       symbol: 'h3_ov_diff_arity'
		       optLevel: 1.

	"2-arg named primitive override (nItems = 3, IDENTICAL pop count to outer invokePrimitiveUnit:with:!)"
	ov2 := engine
		       installNamedPrimitive: 'ws1MockNamedPrim2'
		       module: 'Ws1MockH3OverrideMod'
		       ir: '
declare i64 @llvmir_prim_stack_value(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @h3_ov_same_arity() nounwind {
entry:
  %b_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %a_oop = call i64 @llvmir_prim_stack_value(i64 1)
  %a = ashr i64 %a_oop, 3
  %b = ashr i64 %b_oop, 3
  %sum = add i64 %a, %b
  %sh = shl i64 %sum, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %oop)
  ret void
}
'
		       symbol: 'h3_ov_same_arity'
		       optLevel: 1.

	[
		| cb |
		fallbackCount := 0.
		mode := #sameProcess.
		res0Same := nil.
		res2Same := nil.
		res0Proc2 := nil.
		res2Proc2 := nil.
		proc2Err := nil.

		cb := tfCallbackCls
			      forCallback: [ :argVal |
				      mode == #sameProcess
					      ifTrue: [
						      res2Same := self ws1MockNamedOverride2Arg: 10 with: 20.
						      res0Same := self ws1MockNamedOverride0ArgOnFallback: [
							                  fallbackCount := fallbackCount + 1.
							                  -901 ].
						      argVal + res2Same + res0Same ]
					      ifFalse: [
						      | doneSem |
						      doneSem := Semaphore new.
						      [
							      [
								      res2Proc2 := self ws1MockNamedOverride2Arg: 40 with: 50.
								      res0Proc2 := self ws1MockNamedOverride0ArgOnFallback: [
									                   fallbackCount := fallbackCount + 1.
									                   -901 ] ]
								      on: Error
								      do: [ :ex | proc2Err := ex ].
							      doneSem signal ] forkAt: Processor activePriority.
						      doneSem wait.
						      argVal + (res2Proc2 ifNil: [ 0 ]) + (res0Proc2 ifNil: [ 0 ]) ] ]
			      parameters: { sint64 }
			      returnType: sint64
			      runner: runnerCls uniqueInstance.

		self assert: (engine
				 registerExternalSymbol: 'ws1_h3_scope_cb'
				 address: cb tfPointerAddress).

		outerUnit := engine
			             compilePrimitiveIR: '
declare i64 @ws1_h3_scope_cb(i64)
declare i64 @llvmir_prim_stack_value(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)

define void @h3_outer_prim() nounwind {
entry:
  %a_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %a = ashr i64 %a_oop, 3
  %r = call i64 @ws1_h3_scope_cb(i64 %a)
  %sh = shl i64 %r, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %oop)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'
			             symbol: 'h3_outer_prim'
			             name: 'ws1_h3_outer_prim'
			             optLevel: 2.
		createdUnits add: outerUnit.

		"(i) Same-process nested registered primitive overrides (both identical pop-count 3 and different pop-count 2)"
		mode := #sameProcess.
		outerSameRes := engine invokePrimitiveUnit: outerUnit with: 5.
		self assert: fallbackCount equals: 0.
		self assert: res2Same equals: 30.
		self assert: res0Same equals: 77.
		self assert: outerSameRes equals: 112.

		"(ii) Two-process switch inside callback: P2 invokes registered primitive overrides before signaling P1"
		mode := #twoProcess.
		outerProc2Res := engine invokePrimitiveUnit: outerUnit with: 6.
		self assert: proc2Err isNil.
		self assert: fallbackCount equals: 0.
		self assert: res2Proc2 equals: 90.
		self assert: res0Proc2 equals: 77.
		self assert: outerProc2Res equals: 173 ]
		ensure: [
			[ ov1 revert ] on: Error do: [ :ignore | ].
			[ ov2 revert ] on: Error do: [ :ignore | ] ]
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testWritableBytesDataRejectsReadOnlyByteArrayAndNonByteArrayClasses [

	| ir unit mut empty ro sym str largeInt extAddr caught |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	ir := '
declare i64 @llvmir_prim_stack_value(i64)
declare ptr @llvmir_prim_writable_bytes_data(i64, ptr)
declare void @llvmir_prim_pop_then_push(i64, i64)
declare void @llvmir_prim_fail_for(i64)

define void @writable_bytes_probe() nounwind {
entry:
  %arg_oop = call i64 @llvmir_prim_stack_value(i64 0)
  %len_slot = alloca i64, align 8
  store i64 -1, ptr %len_slot, align 8
  %ptr = call ptr @llvmir_prim_writable_bytes_data(i64 %arg_oop, ptr %len_slot)
  %is_null = icmp eq ptr %ptr, null
  br i1 %is_null, label %fail_ro, label %check_write
check_write:
  %len = load i64, ptr %len_slot, align 8
  %has_byte = icmp sgt i64 %len, 0
  br i1 %has_byte, label %do_write, label %done
do_write:
  store i8 90, ptr %ptr, align 1
  br label %done
done:
  %sh = shl i64 %len, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %oop)
  ret void
fail_ro:
  call void @llvmir_prim_fail_for(i64 8)
  ret void
}
'.
	unit := engine
		        compilePrimitiveIR: ir
		        symbol: 'writable_bytes_probe'
		        name: 'ws1_writable_bytes_probe'
		        optLevel: 2.
	createdUnits add: unit.

	mut := #[ 1 2 3 4 ] copy.
	self assert: (engine invokePrimitiveUnit: unit with: mut) equals: 4.
	self assert: mut equals: #[ 90 2 3 4 ].

	empty := ByteArray new.
	self assert: (engine invokePrimitiveUnit: unit with: empty) equals: 0.

	ro := #[ 10 20 30 ] copy.
	ro beReadOnlyObject.
	self assert: ro isReadOnlyObject.
	caught := nil.
	[ engine invokePrimitiveUnit: unit with: ro ]
		on: LLVMOrcError
		do: [ :ex | caught := ex ].
	self assert: caught notNil.
	self assert: caught errorCode equals: #'no modification'.
	self assert: ro equals: #[ 10 20 30 ].

	sym := #ws1ImmutableSymbolCanary.
	str := 'mutableStringCanary' copy.
	largeInt := 1 bitShift: 100.
	extAddr := ExternalAddress new.
	{ sym. str. 42. largeInt. extAddr } do: [ :badArg |
		self
			should: [ engine invokePrimitiveUnit: unit with: badArg ]
			raise: LLVMOrcError ].
	self assert: sym asString equals: 'ws1ImmutableSymbolCanary'.
	self assert: str equals: 'mutableStringCanary'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testAllowsUnnamedPrivateAndInternalGlobalsWhileRejectingUnnamedExternalsAndControlChars [

	| ir unit |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	ir := '
@0 = private unnamed_addr constant [4 x i8] c"hi\0A\00", align 1
@1 = internal global i64 40, align 8

declare void @llvmir_prim_pop_then_push(i64, i64)

define void @unnamed_globals_probe() nounwind {
entry:
  %c0 = load i8, ptr @0, align 1
  %p1 = getelementptr inbounds i8, ptr @0, i64 1
  %c1 = load i8, ptr %p1, align 1
  %g1 = load i64, ptr @1, align 8
  %z0 = zext i8 %c0 to i64
  %z1 = zext i8 %c1 to i64
  %s0 = add i64 %z0, %z1
  %sum = add i64 %s0, %g1
  %sh = shl i64 %sum, 3
  %oop = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 2, i64 %oop)
  ret void
}
'.
	unit := engine
		        compilePrimitiveIR: ir
		        symbol: 'unnamed_globals_probe'
		        name: 'ws1_unnamed_globals_probe'
		        optLevel: 2.
	createdUnits add: unit.
	self assert: (engine invokePrimitiveUnit: unit) equals: 249.

	"Unnamed external declaration must still be rejected"
	self
		assertCompilePrimitiveIR: '
@0 = external global i64
define void @bad_unnamed_ext_gv() nounwind {
entry:
  %v = load i64, ptr @0, align 8
  ret void
}
'
		symbol: 'bad_unnamed_ext_gv'
		failsContaining: 'name must not be empty'.

	"Unnamed non-local global definition must still be rejected"
	self
		assertCompilePrimitiveIR: '
@0 = global i64 7
define void @bad_unnamed_ext_linkage_gv() nounwind {
entry:
  %v = load i64, ptr @0, align 8
  ret void
}
'
		symbol: 'bad_unnamed_ext_linkage_gv'
		failsContaining: 'name must not be empty'.

	"Control characters in named globals must still be rejected"
	self
		assertCompilePrimitiveIR: '
@"\01sneaky" = private constant i64 7
define void @bad_ctrl_char_gv() nounwind {
entry:
  %v = load i64, ptr @"\01sneaky", align 8
  ret void
}
'
		symbol: 'bad_ctrl_char_gv'
		failsContaining: 'control character'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testLookupLivePrimitiveUnitNeverEchoesStaleLastErrorOnOutOfBoundsOrRetiredHandle [

	| unit sessionBits oobHandle badGenHandle seedStaleError checkHandle |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	unit := engine
		        compilePrimitiveIR: '
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @l7_ok_prim() nounwind {
entry:
  call void @llvmir_prim_pop_then_push(i64 2, i64 337)
  ret void
}
'
		        symbol: 'l7_ok_prim'
		        name: 'ws1_l7_ok_prim'
		        optLevel: 1.
	createdUnits add: unit.
	sessionBits := (unit handle bitShift: -44) bitAnd: 16r3FFF.
	oobHandle := (sessionBits bitShift: 44)
		             bitOr: ((1 bitShift: 28) bitOr: ((16rFFFFFE bitShift: 4) bitOr: 1)).
	badGenHandle := unit handle bitXor: (1 bitShift: 28).

	seedStaleError := [
		                  self
			                  assertCompilePrimitiveIR: '
declare void @stale_canary_sym_l7_999()
define void @seed_err() nounwind {
entry:
  call void @stale_canary_sym_l7_999()
  ret void
}
'
			                  symbol: 'seed_err'
			                  failsContaining: 'stale_canary_sym_l7_999' ].

	checkHandle := [ :badHandle |
		               | caughtInvoke caughtReg |
		               seedStaleError value.
		               caughtInvoke := nil.
		               [ engine primitiveInvokePrimitiveUnit: badHandle ]
			               on: LLVMOrcError
			               do: [ :ex | caughtInvoke := ex ].
		               self assert: caughtInvoke notNil.
		               self deny: (caughtInvoke pluginMessage includesSubstring: 'stale_canary_sym_l7_999').
		               self assert: (caughtInvoke pluginMessage includesSubstring: 'invalid or retired primitive unitHandle').

		               seedStaleError value.
		               caughtReg := nil.
		               [
			               engine
				               primitiveRegisterNamedPrimitive: badHandle
				               module: 'Ws1MockL7Mod'
				               name: 'ws1MockL7Prim' ]
			               on: LLVMOrcError
			               do: [ :ex | caughtReg := ex ].
		               self assert: caughtReg notNil.
		               self deny: (caughtReg pluginMessage includesSubstring: 'stale_canary_sym_l7_999').
		               self assert: (caughtReg pluginMessage includesSubstring: 'invalid or retired primitive unitHandle') ].

	checkHandle value: oobHandle.
	checkHandle value: badGenHandle.
	engine retireCodeUnit: unit.
	checkHandle value: unit handle
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testCompileObjectEmitsValidRelocatableObjectBytesAndRejectsInvalidIR [

	| ir hostTriple bytesDefault bytesNil bytesExplicit isElf isMachO invalidErr inlineAsmErr instrAsmErr unsupportedErr hugeIR hugeErr disabledErr |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	self assert: engine isCompileObjectSupported.

	ir := '
define double @average(double %x, double %y) nounwind {
entry:
  %s = fadd double %x, %y
  %r = fmul double %s, 5.000000e-01
  ret double %r
}
'.
	hostTriple := (engine info at: #hostTriple) asString.
	bytesDefault := engine compileObjectIR: ir triple: '' optLevel: 2.
	bytesNil := engine compileObjectIR: ir optLevel: 0.
	bytesExplicit := engine compileObjectIR: ir triple: hostTriple optLevel: 3.

	{ bytesDefault. bytesNil. bytesExplicit } do: [ :objBytes |
		self assert: (objBytes isKindOf: ByteArray).
		self assert: objBytes size > 64.
		isElf := (objBytes copyFrom: 1 to: 4) = #[ 16r7F 16r45 16r4C 16r46 ].
		isMachO := (objBytes copyFrom: 1 to: 4) = #[ 16rCF 16rFA 16rED 16rFE ].
		self assert: (isElf or: [ isMachO ]) ].

	"1. Invalid textual IR fails cleanly with descriptive LLVMOrcError"
	invalidErr := nil.
	[ engine compileObjectIR: 'define double @broken( {' optLevel: 2 ]
		on: LLVMOrcError
		do: [ :ex | invalidErr := ex ].
	self assert: invalidErr notNil.
	self assert: invalidErr errorCode equals: #'bad argument'.
	self assert: invalidErr pluginMessage isNotEmpty.

	"2. Module-level and instruction-level inline assembly are rejected"
	inlineAsmErr := nil.
	[ engine compileObjectIR: 'module asm "nop"' , String lf , ir optLevel: 1 ]
		on: LLVMOrcError
		do: [ :ex | inlineAsmErr := ex ].
	self assert: inlineAsmErr notNil.
	self assert: (inlineAsmErr pluginMessage asLowercase includesSubstring: 'inline assembly').

	instrAsmErr := nil.
	[
		engine
			compileObjectIR: 'define void @f() nounwind { entry: call void asm "nop", ""() ret void }'
			optLevel: 1 ]
		on: LLVMOrcError
		do: [ :ex | instrAsmErr := ex ].
	self assert: instrAsmErr notNil.
	self assert: (instrAsmErr pluginMessage asLowercase includesSubstring: 'inline assembly').

	"3. Unregistered / unknown target triple fails with #'unsupported operation' so callers can fall back to llc"
	unsupportedErr := nil.
	[ engine compileObjectIR: ir triple: 'notarealarch999-unknown-none' optLevel: 2 ]
		on: LLVMOrcError
		do: [ :ex | unsupportedErr := ex ].
	self assert: unsupportedErr notNil.
	self assert: unsupportedErr errorCode equals: #'unsupported operation'.
	self assert: (unsupportedErr pluginMessage includesSubstring: 'not registered in host LLVMOrcPlugin').

	"4. Non-String / empty IR, invalid triple type, and out-of-range optLevel fail cleanly"
	self should: [ engine compileObjectIR: '' optLevel: 2 ] raise: LLVMOrcError.
	self should: [ engine compileObjectIR: nil optLevel: 2 ] raise: LLVMOrcError.
	self should: [ engine compileObjectIR: 12345 optLevel: 2 ] raise: LLVMOrcError.
	self should: [ engine compileObjectIR: ir triple: 12345 optLevel: 2 ] raise: LLVMOrcError.
	self should: [ engine compileObjectIR: ir optLevel: -1 ] raise: LLVMOrcError.
	self should: [ engine compileObjectIR: ir optLevel: 4 ] raise: LLVMOrcError.
	self should: [ engine compileObjectIR: ir optLevel: 'two' ] raise: LLVMOrcError.

	"5. > 4 MB IR is rejected before parsing"
	hugeIR := ir , (String new: 4 * 1024 * 1024 + 16 withAll: Character space).
	hugeErr := nil.
	[ engine compileObjectIR: hugeIR optLevel: 0 ]
		on: LLVMOrcError
		do: [ :ex | hugeErr := ex ].
	self assert: hugeErr notNil.
	self assert: (hugeErr pluginMessage includesSubstring: '4 MB').

	"6. Disabled plugin rejects compileObjectIR: with #'no modification'"
	engine disable.
	[
		disabledErr := nil.
		[ engine compileObjectIR: ir optLevel: 1 ]
			on: LLVMOrcError
			do: [ :ex | disabledErr := ex ].
		self assert: disabledErr notNil.
		self assert: disabledErr errorCode equals: #'no modification' ]
		ensure: [ engine enable ]
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testDwarfDebugMetadataBuilderEmitsValidDebugInfoAcceptedByOrcAtO0AndO3 [

	| mod fileId fileIdDup cuId cuIdDup dblTyId subTyId spId fn entryBlk b loc10 loc10Dup loc11 xSlot tmpSlot paramVarId localVarId sum prod primFn pEntry pOk pFail pb outOop outPtr resVal bits64 trueOop ir objBytes objAscii |
	mod := LLVMModule named: 'dwarf_builder_test'.
	fileId := mod addDwarfFileNamed: 'calc_"test".ks' directory: '/tmp/kal_dir'.
	fileIdDup := mod addDwarfFileNamed: 'calc_"test".ks' directory: '/tmp/kal_dir'.
	self assert: fileId equals: fileIdDup.

	cuId := mod
		        enableDwarfCompileUnitFileId: fileId
		        producer: 'llvm.st DWARF test'
		        isOptimized: false.
	cuIdDup := mod
		           enableDwarfCompileUnitFileId: fileId
		           producer: 'llvm.st DWARF test'
		           isOptimized: false.
	self assert: cuId equals: cuIdDup.
	self
		assert: (mod namedMetadata detect: [ :a | a key = 'llvm.dbg.cu' ]) value size
		equals: 1.
	self
		assert: (mod namedMetadata detect: [ :a | a key = 'llvm.module.flags' ]) value size
		equals: 2.

	dblTyId := mod ensureDwarfDoubleType.
	self
		assert: dblTyId
		equals: (mod ensureDwarfBasicTypeNamed: 'double' sizeBits: 64 encoding: 'DW_ATE_float').
	subTyId := mod addDwarfSubroutineTypeIds: { dblTyId. dblTyId }.
	spId := mod
		        addDwarfSubprogramNamed: 'linear_step'
		        linkageName: 'kal.fn.linear_step'
		        fileId: fileId
		        line: 10
		        typeId: subTyId
		        unitId: cuId
		        isLocal: true
		        isOptimized: false.

	fn := mod
		      defineFunction: 'kal.fn.linear_step'
		      returnType: LLVMType double
		      paramTypes: { LLVMType double }
		      paramNames: #( 'x' ).
	fn linkage: 'internal'.
	fn debugSubprogramId: spId.
	self assert: fn debugSubprogramId equals: spId.

	entryBlk := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new
		     positionAtEnd: entryBlk;
		     yourself.
	loc10 := mod ensureDwarfLocationLine: 10 column: 5 scopeId: spId.
	loc10Dup := mod ensureDwarfLocationLine: 10 column: 5 scopeId: spId.
	self assert: loc10 equals: loc10Dup.
	loc11 := mod ensureDwarfLocationLine: 11 column: 9 scopeId: spId.

	b currentDebugLocationId: loc10.
	xSlot := b entryAlloca: LLVMType double name: 'x' align: 8.
	tmpSlot := b entryAlloca: LLVMType double name: 'tmp' align: 8.
	paramVarId := mod
		              addDwarfLocalVariableNamed: 'x'
		              argIndex: 1
		              scopeId: spId
		              fileId: fileId
		              line: 10
		              typeId: dblTyId.
	localVarId := mod
		              addDwarfLocalVariableNamed: 'tmp'
		              argIndex: nil
		              scopeId: spId
		              fileId: fileId
		              line: 11
		              typeId: dblTyId.
	b dbgDeclareAlloca: xSlot variableId: paramVarId locationId: loc10.
	b store: (fn argumentAt: 1) to: xSlot align: 8.

	b currentDebugLocationId: loc11.
	b dbgDeclareAlloca: tmpSlot variableId: localVarId locationId: loc11.
	sum := b
		       fadd: (b load: LLVMType double from: xSlot align: 8)
		       and: (LLVMValue f64: 1.0).
	b store: sum to: tmpSlot align: 8.
	prod := b
		        fmul: (b load: LLVMType double from: tmpSlot align: 8)
		        and: (LLVMValue f64: 2.0).
	b ret: prod.
	b clearDebugLocation.

	"Add a small ABI v3 primitive wrapper (without !dbg) to execute @kal.fn.linear_step(20.0) == 42.0 via ORC"
	mod declareFunction: 'llvmir_prim_arg_count' returnType: LLVMType i64 paramTypes: #(  ).
	mod declareFunction: 'llvmir_prim_stack_value' returnType: LLVMType i64 paramTypes: { LLVMType i64 }.
	mod
		declareFunction: 'llvmir_prim_writable_bytes_data'
		returnType: LLVMType ptr
		paramTypes: { LLVMType i64. LLVMType ptr }.
	mod declareFunction: 'llvmir_prim_true_obj' returnType: LLVMType i64 paramTypes: #(  ).
	mod
		declareFunction: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		paramTypes: { LLVMType i64. LLVMType i64 }.
	mod declareFunction: 'llvmir_prim_fail_for' returnType: LLVMType void paramTypes: { LLVMType i64 }.

	primFn := mod
		          defineFunction: 'dwarf_prim_entry'
		          returnType: LLVMType void
		          paramTypes: #(  )
		          paramNames: #(  ).
	pEntry := primFn appendBlock: 'entry'.
	pOk := primFn appendBlock: 'ok'.
	pFail := primFn appendBlock: 'fail'.
	pb := LLVMIRBuilder new positionAtEnd: pEntry; yourself.
	pb
		condBr: (pb
				 icmp: #eq
				 lhs: (pb call: 'llvmir_prim_arg_count' returnType: LLVMType i64 args: #(  ))
				 rhs: (LLVMValue i64: 2))
		then: pOk
		else: pFail.
	pb positionAtEnd: pOk.
	resVal := pb
		          call: 'kal.fn.linear_step'
		          returnType: LLVMType double
		          args: { (LLVMValue f64: 20.0) }.
	outOop := pb call: 'llvmir_prim_stack_value' returnType: LLVMType i64 args: { (LLVMValue i64: 0) }.
	outPtr := pb
		          call: 'llvmir_prim_writable_bytes_data'
		          returnType: LLVMType ptr
		          args: { outOop. LLVMValue nullPtr }.
	bits64 := pb bitcast: resVal to: LLVMType i64.
	pb store: bits64 to: outPtr align: 8.
	trueOop := pb call: 'llvmir_prim_true_obj' returnType: LLVMType i64 args: #(  ).
	pb call: 'llvmir_prim_pop_then_push' returnType: LLVMType void args: { (LLVMValue i64: 3). trueOop }.
	pb retVoid.
	pb positionAtEnd: pFail.
	pb call: 'llvmir_prim_fail_for' returnType: LLVMType void args: { (LLVMValue i64: 3) }.
	pb retVoid.

	ir := mod printIR.
	self assert: (ir includesSubstring: 'define internal double @kal.fn.linear_step(double %x) nounwind !dbg !' , spId asString , ' {').
	self assert: (ir includesSubstring: '!DIFile(filename: "calc_\22test\22.ks", directory: "/tmp/kal_dir")').
	self assert: (ir includesSubstring: 'distinct !DICompileUnit(').
	self assert: (ir includesSubstring: '!DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)').
	self assert: (ir includesSubstring: '!DISubroutineType(types: !{!' , dblTyId asString , ', !' , dblTyId asString , '})').
	self assert: (ir includesSubstring: 'distinct !DISubprogram(name: "linear_step", linkageName: "kal.fn.linear_step"').
	self assert: (ir includesSubstring: '!DILocalVariable(name: "x", arg: 1, scope: !' , spId asString).
	self assert: (ir includesSubstring: '!DILocalVariable(name: "tmp", scope: !' , spId asString).
	self assert: (ir includesSubstring: 'declare void @llvm.dbg.declare(metadata, metadata, metadata)').
	self assert: (ir includesSubstring: 'call void @llvm.dbg.declare(metadata ptr %x.0, metadata !' , paramVarId asString , ', metadata !DIExpression()), !dbg !' , loc10 asString).

	"Prologue entryAlloca instructions MUST NOT carry !dbg, while body instructions DO carry !dbg"
	self assert: ((entryBlk instructions select: [ :ins | ins includesSubstring: '= alloca double' ])
			 allSatisfy: [ :ins | (ins includesSubstring: '!dbg') not ]).
	self assert: ((entryBlk instructions reject: [ :ins | ins includesSubstring: '= alloca double' ])
			 allSatisfy: [ :ins | ins includesSubstring: ', !dbg !' ]).

	engine isAvailable ifFalse: [ ^ self ].

	"Execute through LLVMOrcEngine at both -O0 and -O3"
	#( 0 3 ) do: [ :opt |
		| unit outBuf |
		outBuf := ByteArray new: 8.
		unit := engine
			        compilePrimitiveIR: ir
			        symbol: 'dwarf_prim_entry'
			        name: 'ws2_dwarf_test_o' , opt asString
			        optLevel: opt.
		createdUnits add: unit.
		engine invokePrimitiveUnit: unit with: outBuf.
		self assert: (outBuf doubleAt: 1) equals: 42.0 ].

	"Emit relocatable .o at -O0 and verify real DWARF .debug_info / .debug_line sections are present"
	objBytes := engine compileObjectIR: ir optLevel: 0.
	objAscii := String new: objBytes size streamContents: [ :s |
		            objBytes do: [ :byte |
			            s nextPut: ((byte between: 32 and: 126)
					             ifTrue: [ Character value: byte ]
					             ifFalse: [ $. ]) ] ].
	self assert: ((objAscii includesSubstring: 'debug_info') or: [
			 objAscii includesSubstring: '__debug_info' ]).
	self assert: ((objAscii includesSubstring: 'debug_line') or: [
			 objAscii includesSubstring: '__debug_line' ])
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testCompileObjectEnforcesTypeAndConstructBoundsWhileAllowingExternalCSymbols [

	| assertBad validExternIR validBytes validMatrixIR matrixBytes |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	assertBad := [ :badIR :expectedSubstring |
		             | caught |
		             caught := nil.
		             [ engine compileObjectIR: badIR optLevel: 1 ]
			             on: LLVMOrcError
			             do: [ :ex | caught := ex ].
		             self
			             assert: caught notNil
			             description: 'Expected compileObjectIR: to reject: ' , badIR.
		             self assert: caught errorCode equals: #'bad argument'.
		             self
			             assert: (caught pluginMessage asLowercase includesSubstring: expectedSubstring asLowercase)
			             description: 'Expected message containing ' , expectedSubstring printString
				             , ' but got: ' , caught pluginMessage printString ].

	"1. Non-String byte objects (ByteArray, LargePositiveInteger) must be rejected for IR and triple"
	self
		should: [ engine compileObjectIR: 'define void @f() { ret void }' asByteArray optLevel: 1 ]
		raise: LLVMOrcError.
	self
		should: [ engine compileObjectIR: (1 bitShift: 80) optLevel: 1 ]
		raise: LLVMOrcError.
	self
		should: [
			engine
				compileObjectIR: 'define void @f() { ret void }'
				triple: 'x86_64-unknown-linux-gnu' asByteArray
				optLevel: 1 ]
		raise: LLVMOrcError.
	self
		should: [
			engine
				compileObjectIR: 'define void @f() { ret void }'
				triple: (1 bitShift: 80)
				optLevel: 1 ]
		raise: LLVMOrcError.

	"2. Control characters in target triple or embedded NUL in IR source must be rejected"
	self
		should: [
			engine
				compileObjectIR: 'define void @f() { ret void }'
				triple: 'x86_64' , (String with: Character lf)
				optLevel: 1 ]
		raise: LLVMOrcError.
	self
		should: [
			engine
				compileObjectIR: 'define void @f() { ret void }' , (String with: Character null)
				optLevel: 1 ]
		raise: LLVMOrcError.

	"3. Non-standard / huge integer bit-widths (e.g. i1024, i24, i8388608 codegen bomb) must be rejected before TargetMachine"
	assertBad
		value: 'define i1024 @wide_int(i1024 %x) nounwind { entry: %r = mul i1024 %x, %x ret i1024 %r }'
		value: 'integer bit width'.
	assertBad
		value: 'define i24 @odd_int(i24 %x) nounwind { entry: ret i24 %x }'
		value: 'integer bit width'.
	assertBad
		value: 'define i8388608 @bomb(i8388608 %x) nounwind { entry: ret i8388608 %x }'
		value: 'integer bit width'.

	"4. Scalable vectors, >512-bit non-matrix vectors, >16384-bit vectors, and unsupported FP types must be rejected"
	assertBad
		value: 'define <vscale x 4 x i32> @bad_scalable(<vscale x 4 x i32> %v) nounwind { entry: ret <vscale x 4 x i32> %v }'
		value: 'scalable vector'.
	assertBad
		value: 'define void @bad_wide_vec(ptr %p) nounwind { entry: %v = load <32 x i64>, ptr %p, align 8 ret void }'
		value: 'vector'.
	assertBad
		value: 'define void @bad_huge_vec(ptr %p) nounwind { entry: %v = fadd <512 x double> zeroinitializer, zeroinitializer ret void }'
		value: 'vector'.
	assertBad
		value: 'define fp128 @bad_fp128(fp128 %x) nounwind { entry: ret fp128 %x }'
		value: 'unsupported llvm type'.

	"5. GlobalIFunc, GlobalAlias, thread_local, ctors/dtors, explicit sections, naked attribute, and control-char symbols must be rejected"
	assertBad
		value: 'define void @aliasee() nounwind { entry: ret void }' , String lf
			, '@bad_alias = alias void (), ptr @aliasee'
		value: 'globalalias'.
	assertBad
		value: 'define ptr @resolver() nounwind { entry: ret ptr null }' , String lf
			, '@bad_ifunc = ifunc void (), ptr @resolver'
		value: 'globalifunc'.
	assertBad
		value: '@tls_gv = thread_local global i64 0, align 8' , String lf
			, 'define i64 @read_tls() nounwind { entry: %v = load i64, ptr @tls_gv, align 8 ret i64 %v }'
		value: 'thread-local'.
	assertBad
		value: '@llvm.global_ctors = appending global [1 x { i32, ptr, ptr }] zeroinitializer'
		value: 'forbidden global'.
	assertBad
		value: '@sec_gv = global i64 1, section "custom_bad_sec", align 8'
		value: 'section'.
	assertBad
		value: 'define void @sec_fn() section "custom_bad_fn_sec" nounwind { entry: ret void }'
		value: 'section'.
	assertBad
		value: 'define void @naked_fn() naked nounwind { entry: ret void }'
		value: 'attribute'.
	assertBad
		value: 'define void @"\07ctrl_fn"() nounwind { entry: ret void }'
		value: 'control character'.
	assertBad
		value: '@"\1Fctrl_gv" = global i64 0, align 8'
		value: 'control character'.

	"6. Positive check: general .o compilation MUST allow arbitrary external C functions (fixed & variadic), external globals, unnamed private constants, and valid <=16x16 @llvm.matrix.* ops"
	validExternIR := '
@ext_counter = external global i64, align 8
@0 = private unnamed_addr constant [6 x i8] c"%.1f\0A\00", align 1
declare double @putchard(double)
declare double @printd(double)
declare i32 @printf(ptr, ...)

define double @standalone_io(double %x) nounwind "no-builtins" {
entry:
  %c = load i64, ptr @ext_counter, align 8
  %c1 = add i64 %c, 1
  store i64 %c1, ptr @ext_counter, align 8
  %p1 = call double @putchard(double 6.500000e+01)
  %p2 = call double @printd(double %x)
  %fmt = call i32 (ptr, ...) @printf(ptr @0, double %x)
  ret double %x
}
'.
	validBytes := engine compileObjectIR: validExternIR optLevel: 2.
	self assert: (validBytes isKindOf: ByteArray).
	self assert: validBytes size > 64.

	validMatrixIR := '
declare <16 x double> @llvm.matrix.multiply.v16f64.v16f64.v16f64(<16 x double>, <16 x double>, i32 immarg, i32 immarg, i32 immarg)
declare <16 x double> @llvm.matrix.column.major.load.v16f64.i64(ptr nocapture, i64, i1 immarg, i32 immarg, i32 immarg)
declare void @llvm.matrix.column.major.store.v16f64.i64(<16 x double>, ptr nocapture writeonly, i64, i1 immarg, i32 immarg, i32 immarg)

define void @mat4_mul_obj(ptr %a, ptr %b, ptr %c) nounwind {
entry:
  %va = call <16 x double> @llvm.matrix.column.major.load.v16f64.i64(ptr %a, i64 4, i1 false, i32 4, i32 4)
  %vb = call <16 x double> @llvm.matrix.column.major.load.v16f64.i64(ptr %b, i64 4, i1 false, i32 4, i32 4)
  %vc = call <16 x double> @llvm.matrix.multiply.v16f64.v16f64.v16f64(<16 x double> %va, <16 x double> %vb, i32 4, i32 4, i32 4)
  call void @llvm.matrix.column.major.store.v16f64.i64(<16 x double> %vc, ptr %c, i64 4, i1 false, i32 4, i32 4)
  ret void
}
'.
	matrixBytes := engine compileObjectIR: validMatrixIR optLevel: 2.
	self assert: (matrixBytes isKindOf: ByteArray).
	self assert: matrixBytes size > 64
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testDwarfMetadataClampsZeroCoordinatesEmptyFilenamesAndEmitsLexicalBlocks [

	| mod emptyFileId specialFileId cuId dblId subTyId spId lex1 lex2 locZero locNeg fn bb b s1 s2 v1 v2 ir obj0 obj3 |
	mod := LLVMModule named: 'dwarf_clamp_and_lex_test'.
	emptyFileId := mod addDwarfFileNamed: '' directory: ''.
	specialFileId := mod
		                 addDwarfFileNamed: 'my "quoted" \ file.ks'
		                 directory: '/tmp/dir "with" \ spaces'.
	self deny: emptyFileId equals: specialFileId.

	cuId := mod
		        enableDwarfCompileUnitFileId: specialFileId
		        producer: 'llvm.st DWARF hardening'
		        isOptimized: false.
	dblId := mod ensureDwarfDoubleType.
	subTyId := mod addDwarfSubroutineTypeIds: { dblId. dblId }.
	spId := mod
		        addDwarfSubprogramNamed: 'shadow_fn'
		        linkageName: 'shadow_fn'
		        fileId: specialFileId
		        line: 0
		        typeId: subTyId
		        unitId: cuId
		        isLocal: false
		        isOptimized: false.

	"Two lexical blocks at the exact same coordinates must get distinct metadata IDs"
	lex1 := mod
		        addDwarfLexicalBlockScopeId: spId
		        fileId: specialFileId
		        line: 0
		        column: 0.
	lex2 := mod
		        addDwarfLexicalBlockScopeId: lex1
		        fileId: specialFileId
		        line: -5
		        column: nil.
	self deny: lex1 equals: lex2.

	"0, negative, and nil line/column coordinates must clamp to 1..1 and deduplicate"
	locZero := mod ensureDwarfLocationLine: 0 column: 0 scopeId: lex1.
	locNeg := mod ensureDwarfLocationLine: -4 column: nil scopeId: lex1.
	self assert: locZero equals: locNeg.

	fn := mod
		      defineFunction: 'shadow_fn'
		      returnType: LLVMType double
		      paramTypes: { LLVMType double }
		      paramNames: #( 'x' ).
	fn debugSubprogramId: spId.
	bb := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new positionAtEnd: bb; yourself.
	s1 := b entryAlloca: LLVMType double name: 'a' align: 8.
	s2 := b entryAlloca: LLVMType double name: 'a' align: 8.
	v1 := mod
		      addDwarfLocalVariableNamed: 'a'
		      argIndex: nil
		      scopeId: lex1
		      fileId: specialFileId
		      line: 0
		      typeId: dblId.
	v2 := mod
		      addDwarfLocalVariableNamed: 'a'
		      argIndex: nil
		      scopeId: lex2
		      fileId: specialFileId
		      line: 0
		      typeId: dblId.
	b dbgDeclareAlloca: s1 variableId: v1 locationId: locZero.
	b currentDebugLocationId: locZero.
	b store: (fn argumentAt: 1) to: s1 align: 8.
	b
		dbgDeclareAlloca: s2
		variableId: v2
		locationId: (mod ensureDwarfLocationLine: 1 column: 1 scopeId: lex2).
	b currentDebugLocationId: (mod ensureDwarfLocationLine: 1 column: 1 scopeId: lex2).
	b store: (b fadd: (b load: LLVMType double from: s1 align: 8) and: (LLVMValue f64: 1.0)) to: s2 align: 8.
	b ret: (b load: LLVMType double from: s2 align: 8).
	b clearDebugLocation.

	ir := mod printIR.
	self assert: (ir includesSubstring: '!DIFile(filename: "module.ks", directory: ".")').
	self assert: (ir includesSubstring:
			 '!DIFile(filename: "my \22quoted\22 \5C file.ks", directory: "/tmp/dir \22with\22 \5C spaces")').
	self assert: (ir includesSubstring:
			 'distinct !DILexicalBlock(scope: !' , spId asString , ', file: !'
			 , specialFileId asString , ', line: 1, column: 1)').
	self assert: (ir includesSubstring:
			 'distinct !DILexicalBlock(scope: !' , lex1 asString , ', file: !'
			 , specialFileId asString , ', line: 1, column: 1)').
	self assert: (ir includesSubstring:
			 '!DILocation(line: 1, column: 1, scope: !' , lex1 asString , ')').
	self deny: (ir includesSubstring: 'line: 0').
	self deny: (ir includesSubstring: 'column: 0').

	engine isAvailable ifFalse: [ ^ self ].
	obj0 := engine compileObjectIR: ir optLevel: 0.
	obj3 := engine compileObjectIR: ir optLevel: 3.
	self assert: obj0 size > 64.
	self assert: obj3 size > 64
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testCompileObjectRejectsMismatchedBinaryFormatsUsesPortableBaselineCpuForExplicitTripleAndCapsGlobalAllocSize [

	| baseIR dwarfMod fileId cuId dblId subTyId spId fn bb b dwarfIR fpIR hostTriple hostFeatures assertBadIR objdumpCandidates objdumpBin libC shellQuote |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	baseIR := 'define double @f(double %x) nounwind { entry: ret double %x }'.

	dwarfMod := LLVMModule named: 'h1_dwarf_probe'.
	fileId := dwarfMod addDwarfFileNamed: 'h1_probe.ks' directory: '/tmp'.
	cuId := dwarfMod
		        enableDwarfCompileUnitFileId: fileId
		        producer: 'llvm.st H-1 probe'
		        isOptimized: true.
	dblId := dwarfMod ensureDwarfDoubleType.
	subTyId := dwarfMod addDwarfSubroutineTypeIds: { dblId. dblId }.
	spId := dwarfMod
		        addDwarfSubprogramNamed: 'f'
		        linkageName: 'f'
		        fileId: fileId
		        line: 1
		        typeId: subTyId
		        unitId: cuId
		        isLocal: false
		        isOptimized: true.
	fn := dwarfMod
		      defineFunction: 'f'
		      returnType: LLVMType double
		      paramTypes: { LLVMType double }
		      paramNames: #( 'x' ).
	fn debugSubprogramId: spId.
	bb := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new positionAtEnd: bb; yourself.
	b currentDebugLocationId: (dwarfMod ensureDwarfLocationLine: 1 column: 1 scopeId: spId).
	b ret: (fn argumentAt: 1).
	b clearDebugLocation.
	dwarfIR := dwarfMod printIR.

	"1. L-5: Reject gc strategy, target-cpu / target-features attributes, and >64MB globals / >16MB allocas with PrimErrBadArgument"
	assertBadIR := [ :badObjIR :badPrimIR |
		               | caughtObj caughtPrim |
		               caughtObj := nil.
		               [ engine compileObjectIR: badObjIR optLevel: 2 ]
			               on: LLVMOrcError
			               do: [ :ex | caughtObj := ex ].
		               self
			               assert: caughtObj notNil
			               description: 'Expected compileObjectIR: to reject: ' , badObjIR.
		               self assert: caughtObj errorCode equals: #'bad argument'.

		               caughtPrim := nil.
		               [
			               engine
				               compilePrimitiveIR: badPrimIR
				               symbol: 'p'
				               name: 'l5_prim_probe'
				               optLevel: 1 ]
			               on: LLVMOrcError
			               do: [ :ex | caughtPrim := ex ].
		               self
			               assert: caughtPrim notNil
			               description: 'Expected compilePrimitiveIR: to reject: ' , badPrimIR.
		               self assert: caughtPrim errorCode equals: #'bad argument' ].

	assertBadIR
		value: 'define void @g() gc "nonsense" nounwind { entry: ret void }'
		value: 'define void @p() gc "nonsense" nounwind { entry: ret void }'.
	assertBadIR
		value: 'define void @g() gc "shadow-stack" nounwind { entry: ret void }'
		value: 'define void @p() gc "shadow-stack" nounwind { entry: ret void }'.
	assertBadIR
		value: 'define void @g() "target-cpu"="nonsense" nounwind { entry: ret void }'
		value: 'define void @p() "target-cpu"="nonsense" nounwind { entry: ret void }'.
	assertBadIR
		value: 'define void @g() "target-features"="+nonsense" nounwind { entry: ret void }'
		value: 'define void @p() "target-features"="+nonsense" nounwind { entry: ret void }'.
	assertBadIR
		value: 'define void @g() #0 { entry: ret void }' , String lf
			, 'attributes #0 = { nounwind "target-cpu"="skylake-avx512" }'
		value: 'define void @p() #0 { entry: ret void }' , String lf
			, 'attributes #0 = { nounwind "target-features"="+avx512f" }'.
	assertBadIR
		value: 'declare void @ext_cpu() "target-cpu"="nonsense"' , String lf
			, 'define void @g() nounwind { entry: ret void }'
		value: 'declare void @llvmir_prim_fail_for(i64) "target-features"="+nonsense"' , String lf
			, 'define void @p() nounwind { entry: call void @llvmir_prim_fail_for(i64 1) ret void }'.
	assertBadIR
		value: '@huge = internal global [5000000000 x double] zeroinitializer' , String lf
			, 'define double @g() nounwind { entry: %v = load double, ptr @huge, align 8 ret double %v }'
		value: '@huge = internal global [5000000000 x double] zeroinitializer' , String lf
			, 'define void @p() nounwind { entry: ret void }'.
	assertBadIR
		value: '@g1 = internal global [5242880 x double] zeroinitializer' , String lf
			, '@g2 = internal global [5242880 x double] zeroinitializer' , String lf
			, 'define void @g() nounwind { entry: ret void }'
		value: '@g1 = internal global [5242880 x double] zeroinitializer' , String lf
			, '@g2 = internal global [5242880 x double] zeroinitializer' , String lf
			, 'define void @p() nounwind { entry: ret void }'.
	assertBadIR
		value: '@ovf = internal global [288230376151711744 x double] zeroinitializer' , String lf
			, 'define void @g() nounwind { entry: ret void }'
		value: '@ovf = internal global [288230376151711744 x double] zeroinitializer' , String lf
			, 'define void @p() nounwind { entry: ret void }'.
	assertBadIR
		value: 'define void @g(ptr %out) nounwind { entry: %a = alloca [20000000 x double], align 8 store double 1.0, ptr %a, align 8 ret void }'
		value: 'define void @p() nounwind { entry: %a = alloca [20000000 x double], align 8 ret void }'.
	assertBadIR
		value: 'define void @g(i64 %n) nounwind { entry: %a = alloca double, i64 %n, align 8 ret void }'
		value: 'define void @p() nounwind { entry: %a = alloca double, i64 20000000, align 8 ret void }'.

	self assert: (engine compileObjectIR: baseIR optLevel: 2) size > 64.

	"2. M-1: Explicit portable triple uses generic baseline CPU (0 AVX instructions), whereas empty/nil #host triple preserves native host CPU tuning"
	hostTriple := (engine info at: #hostTriple) asString.
	hostFeatures := (engine info at: #hostFeatures ifAbsent: [ '' ]) asString.
	fpIR := '
define double @fp_kernel(double %a, double %b, double %c, double %d) nounwind {
entry:
  %s = fadd double %a, %b
  %p = fmul double %s, %c
  %q = fsub double %p, %d
  %r = fdiv double %q, %a
  ret double %r
}
'.
	(hostTriple beginsWith: 'x86_64') ifTrue: [
		| linuxPortable darwinPortable hostNative |
		linuxPortable := engine
			                 compileObjectIR: fpIR
			                 triple: 'x86_64-unknown-linux-gnu'
			                 optLevel: 2.
		darwinPortable := engine
			                  compileObjectIR: fpIR
			                  triple: 'x86_64-apple-darwin'
			                  optLevel: 2.
		hostNative := engine
			              compileObjectIR: fpIR
			              triple: ''
			              optLevel: 2.
		self assert: linuxPortable size > 64.
		self assert: darwinPortable size > 64.
		self assert: hostNative size > 64.
		{ linuxPortable. darwinPortable } do: [ :portableObj |
			#( #[ 16rF2 16r0F 16r58 ] #[ 16rF2 16r0F 16r59 ] #[ 16rF2 16r0F 16r5C ] #[ 16rF2 16r0F 16r5E ] )
				do: [ :sse2Seq |
					self assert: ((1 to: portableObj size - 2) anySatisfy: [ :idx |
							 (portableObj at: idx) = (sse2Seq at: 1) and: [
								 (portableObj at: idx + 1) = (sse2Seq at: 2) and: [
									 (portableObj at: idx + 2) = (sse2Seq at: 3) ] ] ]) ] ].

		objdumpCandidates := OrderedCollection new.
		[ objdumpCandidates add: FileLocator home / '.local' / 'opt' / 'llvm' / 'bin' / 'llvm-objdump' ]
			on: Error
			do: [ :ignore | ].
		objdumpCandidates
			add: '/opt/homebrew/opt/llvm/bin/llvm-objdump' asFileReference;
			add: '/usr/local/opt/llvm/bin/llvm-objdump' asFileReference;
			add: '/usr/bin/llvm-objdump' asFileReference.
		objdumpBin := objdumpCandidates
			              detect: [ :ref | ref notNil and: [ ref exists ] ]
			              ifNone: [ nil ].
		libC := Smalltalk globals at: #LibC ifAbsent: [ nil ].
		shellQuote := [ :s | '''' , (s asString copyReplaceAll: '''' with: '''\''''') , '''' ].
		(objdumpBin notNil and: [ libC notNil ]) ifTrue: [
			| tmpDir disasmOf linuxAsm darwinAsm hostAsm |
			tmpDir := FileLocator temp / ('orc_m1_disasm_' , UUID new asString36).
			tmpDir ensureCreateDirectory.
			[
				disasmOf := [ :bytes :fname |
					            | oRef txtRef rc |
					            oRef := tmpDir / fname.
					            txtRef := tmpDir / (fname , '.txt').
					            oRef binaryWriteStreamDo: [ :s | s nextPutAll: bytes ].
					            rc := libC uniqueInstance system:
						                  (shellQuote value: objdumpBin fullName) , ' -d '
						                  , (shellQuote value: oRef fullName) , ' > '
						                  , (shellQuote value: txtRef fullName).
					            self assert: rc equals: 0.
					            txtRef contents ].
				linuxAsm := disasmOf value: linuxPortable value: 'linux_portable.o'.
				darwinAsm := disasmOf value: darwinPortable value: 'darwin_portable.o'.
				hostAsm := disasmOf value: hostNative value: 'host_native.o'.

				{ linuxAsm. darwinAsm } do: [ :asm |
					self deny: (asm includesSubstring: 'vaddsd').
					self deny: (asm includesSubstring: 'vmulsd').
					self deny: (asm includesSubstring: 'vsubsd').
					self deny: (asm includesSubstring: 'vdivsd').
					self assert: (asm includesSubstring: 'addsd').
					self assert: (asm includesSubstring: 'mulsd').
					self assert: (asm includesSubstring: 'subsd').
					self assert: (asm includesSubstring: 'divsd') ].

				(hostFeatures includesSubstring: '+avx') ifTrue: [
					self assert: (hostAsm includesSubstring: 'vaddsd').
					self assert: (hostAsm includesSubstring: 'vmulsd') ] ]
				ensure: [ [ tmpDir ensureDeleteAll ] on: Error do: [ :ignore | ] ] ] ].

	"3. H-1: Reject all mismatched/unsupported binary formats (including with DWARF debug info) with PrimErrUnsupported without crashing or poisoning ORC"
	(hostTriple beginsWith: 'x86_64') ifTrue: [
		| badTriples elfBytes machoBytes coffMsvcBytes coffUefiBytes |
		badTriples := #(
			              'x86_64-unknown-linux-wasm'
			              'x86_64-unknown-linux-xcoff'
			              'x86_64-unknown-linux-goff'
			              'x86_64-unknown-linux-spirv'
			              'x86_64-unknown-linux-coff'
			              'x86_64-unknown-linux-macho'
			              'x86_64-apple-darwin-elf'
			              'x86_64-pc-windows-elf'
			              'i686-unknown-linux-gnu'
			              'aarch64-unknown-linux-gnu'
			              'wasm64-unknown-unknown' ).
		badTriples do: [ :badTriple |
			{ baseIR. dwarfIR } do: [ :probeIR |
				| caught okAfter |
				caught := nil.
				[ engine compileObjectIR: probeIR triple: badTriple optLevel: 2 ]
					on: LLVMOrcError
					do: [ :ex | caught := ex ].
				self
					assert: caught notNil
					description: 'Expected PrimErrUnsupported for triple ' , badTriple.
				self assert: caught errorCode equals: #'unsupported operation'.
				okAfter := engine
					           compileObjectIR: dwarfIR
					           triple: 'x86_64-unknown-linux-gnu'
					           optLevel: 2.
				self assert: okAfter size > 64 ] ].

		{ baseIR. dwarfIR } do: [ :probeIR |
			elfBytes := engine
				            compileObjectIR: probeIR
				            triple: 'x86_64-unknown-linux-gnu'
				            optLevel: 2.
			self assert: (elfBytes copyFrom: 1 to: 6) equals: #[ 16r7F 16r45 16r4C 16r46 2 1 ].

			machoBytes := engine
				              compileObjectIR: probeIR
				              triple: 'x86_64-apple-darwin'
				              optLevel: 2.
			self assert: (machoBytes unsignedLongAt: 1) equals: 16rFEEDFACF.

			coffMsvcBytes := engine
				                 compileObjectIR: probeIR
				                 triple: 'x86_64-pc-windows-msvc'
				                 optLevel: 2.
			self assert: (coffMsvcBytes unsignedShortAt: 1) equals: 16r8664.

			coffUefiBytes := engine
				                 compileObjectIR: probeIR
				                 triple: 'x86_64-unknown-uefi'
				                 optLevel: 2.
			self assert: (coffUefiBytes unsignedShortAt: 1) equals: 16r8664 ] ]
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testDwarfLocationEmitsZeroColumnAbove65535AndCompilesCleanly [

	| mod fileId cuId dblId subTyId spId locNil locZero loc1 locMax loc65536 loc70000 lex70000 fn bb b slot varId primFn pbb pb ir unit obj0 obj2 |
	mod := LLVMModule named: 'dwarf_col_overflow_test'.
	fileId := mod addDwarfFileNamed: 'long_line.ks' directory: '/tmp'.
	cuId := mod
		        enableDwarfCompileUnitFileId: fileId
		        producer: 'llvm.st L-2 test'
		        isOptimized: false.
	dblId := mod ensureDwarfDoubleType.
	subTyId := mod addDwarfSubroutineTypeIds: { dblId. dblId }.
	spId := mod
		        addDwarfSubprogramNamed: 'long_line_fn'
		        linkageName: 'long_line_fn'
		        fileId: fileId
		        line: 3
		        typeId: subTyId
		        unitId: cuId
		        isLocal: false
		        isOptimized: false.

	"1. nil / <= 0 clamps to 1; 1..65535 stays exact; > 65535 emits DWARF sentinel column: 0"
	locNil := mod ensureDwarfLocationLine: 3 column: nil scopeId: spId.
	locZero := mod ensureDwarfLocationLine: 3 column: 0 scopeId: spId.
	loc1 := mod ensureDwarfLocationLine: 3 column: 1 scopeId: spId.
	self assert: locNil equals: loc1.
	self assert: locZero equals: loc1.

	locMax := mod ensureDwarfLocationLine: 3 column: 65535 scopeId: spId.
	loc65536 := mod ensureDwarfLocationLine: 3 column: 65536 scopeId: spId.
	loc70000 := mod ensureDwarfLocationLine: 3 column: 70000 scopeId: spId.
	self deny: locMax equals: loc1.
	self deny: locMax equals: loc70000.
	self assert: loc65536 equals: loc70000.

	lex70000 := mod
		            addDwarfLexicalBlockScopeId: spId
		            fileId: fileId
		            line: 3
		            column: 70000.

	fn := mod
		      defineFunction: 'long_line_fn'
		      returnType: LLVMType double
		      paramTypes: { LLVMType double }
		      paramNames: #( 'x' ).
	fn debugSubprogramId: spId.
	bb := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new positionAtEnd: bb; yourself.
	slot := b entryAlloca: LLVMType double name: 'v' align: 8.
	varId := mod
		         addDwarfLocalVariableNamed: 'v'
		         argIndex: nil
		         scopeId: lex70000
		         fileId: fileId
		         line: 3
		         typeId: dblId.
	b
		dbgDeclareAlloca: slot
		variableId: varId
		locationId: (mod ensureDwarfLocationLine: 3 column: 70000 scopeId: lex70000).
	b currentDebugLocationId: locMax.
	b store: (fn argumentAt: 1) to: slot align: 8.
	b currentDebugLocationId: loc70000.
	b ret: (b fadd: (b load: LLVMType double from: slot align: 8) and: (LLVMValue f64: 2.0)).
	b clearDebugLocation.

	mod
		declareFunction: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		paramTypes: { LLVMType i64. LLVMType i64 }.
	primFn := mod
		          defineFunction: 'long_line_prim'
		          returnType: LLVMType void
		          paramTypes: #(  )
		          paramNames: #(  ).
	pbb := primFn appendBlock: 'entry'.
	pb := LLVMIRBuilder new positionAtEnd: pbb; yourself.
	pb
		call: 'long_line_fn'
		returnType: LLVMType double
		args: { (LLVMValue f64: 40.0) }
		name: 'ignored'.
	pb
		call: 'llvmir_prim_pop_then_push'
		returnType: LLVMType void
		args: { (LLVMValue i64: 2). (LLVMValue i64: 337) }.
	pb retVoid.

	ir := mod printIR.
	self assert: (ir includesSubstring:
			 '!DILocation(line: 3, column: 1, scope: !' , spId asString , ')').
	self assert: (ir includesSubstring:
			 '!DILocation(line: 3, column: 65535, scope: !' , spId asString , ')').
	self assert: (ir includesSubstring:
			 '!DILocation(line: 3, column: 0, scope: !' , spId asString , ')').
	self assert: (ir includesSubstring:
			 'distinct !DILexicalBlock(scope: !' , spId asString , ', file: !'
			 , fileId asString , ', line: 3, column: 0)').
	self deny: (ir includesSubstring: 'column: 65536').
	self deny: (ir includesSubstring: 'column: 70000').

	engine isAvailable ifFalse: [ ^ self ].
	unit := engine
		        compilePrimitiveIR: ir
		        symbol: 'long_line_prim'
		        name: 'l2_dwarf_col70000_prim'
		        optLevel: 0.
	createdUnits add: unit.
	self assert: (engine invokePrimitiveUnit: unit) equals: 42.

	obj0 := engine compileObjectIR: ir optLevel: 0.
	obj2 := engine compileObjectIR: ir optLevel: 2.
	self assert: obj0 size > 64.
	self assert: obj2 size > 64
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testCompileObjectRejectsInvalidOsEnvironmentsAndEmitsSmallCodeModelTextSection [

	| extCallIR dwarfMod fileId cuId dblId subTyId spId fn bb b sinVal dwarfExtCallIR elf64SectionNames hostTriple hostFeatures archPrefix |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].

	extCallIR := '
declare double @sin(double)

define double @ext_caller(double %x) nounwind {
entry:
  %s = call double @sin(double %x)
  %r = fadd double %s, 1.0
  ret double %r
}
'.

	dwarfMod := LLVMModule named: 'turn7_obj_probe'.
	dwarfMod
		declareFunction: 'sin'
		returnType: LLVMType double
		paramTypes: { LLVMType double }.
	fileId := dwarfMod addDwarfFileNamed: 'turn7_probe.ks' directory: '/tmp'.
	cuId := dwarfMod
		        enableDwarfCompileUnitFileId: fileId
		        producer: 'llvm.st Turn 7 probe'
		        isOptimized: true.
	dblId := dwarfMod ensureDwarfDoubleType.
	subTyId := dwarfMod addDwarfSubroutineTypeIds: { dblId. dblId }.
	spId := dwarfMod
		        addDwarfSubprogramNamed: 'ext_caller'
		        linkageName: 'ext_caller'
		        fileId: fileId
		        line: 1
		        typeId: subTyId
		        unitId: cuId
		        isLocal: false
		        isOptimized: true.
	fn := dwarfMod
		      defineFunction: 'ext_caller'
		      returnType: LLVMType double
		      paramTypes: { LLVMType double }
		      paramNames: #( 'x' ).
	fn debugSubprogramId: spId.
	bb := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new positionAtEnd: bb; yourself.
	b currentDebugLocationId:
		(dwarfMod ensureDwarfLocationLine: 1 column: 1 scopeId: spId).
	sinVal := b
		          call: 'sin'
		          returnType: LLVMType double
		          args: { (fn argumentAt: 1) }
		          name: 's'.
	b ret: (b fadd: sinVal and: (LLVMValue f64: 1.0)).
	b clearDebugLocation.
	dwarfExtCallIR := dwarfMod printIR.

	elf64SectionNames := [ :bytes |
		                     | shoff shentsize shnum shstrndx shstrHdr strOff strSize names |
		                     self
			                     assert: (bytes copyFrom: 1 to: 6)
			                     equals: #[ 16r7F 16r45 16r4C 16r46 2 1 ].
		                     shoff := bytes unsignedLongLongAt: 41.
		                     shentsize := bytes unsignedShortAt: 59.
		                     shnum := bytes unsignedShortAt: 61.
		                     shstrndx := bytes unsignedShortAt: 63.
		                     self assert: shoff > 0.
		                     self assert: shentsize >= 64.
		                     self assert: shstrndx < shnum.
		                     shstrHdr := shoff + (shstrndx * shentsize).
		                     strOff := bytes unsignedLongLongAt: shstrHdr + 25.
		                     strSize := bytes unsignedLongLongAt: shstrHdr + 33.
		                     names := OrderedCollection new: shnum.
		                     0 to: shnum - 1 do: [ :idx |
			                     | hdr nameOff pos lim secName |
			                     hdr := shoff + (idx * shentsize).
			                     nameOff := bytes unsignedLongAt: hdr + 1.
			                     pos := strOff + nameOff + 1.
			                     lim := strOff + strSize.
			                     secName := String streamContents: [ :s |
				                                [ pos <= lim and: [ (bytes at: pos) ~= 0 ] ]
					                                whileTrue: [
						                                s nextPut: (Character value: (bytes at: pos)).
						                                pos := pos + 1 ] ].
			                     names add: secName ].
		                     names asArray ].

	hostTriple := (engine info at: #hostTriple) asString.
	hostFeatures := (engine info at: #hostFeatures ifAbsent: [ '' ]) asString.

	(hostTriple beginsWith: 'x86_64') ifTrue: [
		| linuxObj linuxSecs x32Obj x32DwarfObj badTriples coffTriples elfTriples machoTriples fpIR hostFpObj portableFpObj |
		"1. M-2: Default Small code model emits .text (never .ltext) for both #host (nil / '') and explicit ELF64 triples"
		(hostTriple asLowercase includesSubstring: 'linux') ifTrue: [
			{ nil. '' } do: [ :hostSpec |
				| hostObj hostSecs |
				hostObj := engine
					           compileObjectIR: extCallIR
					           triple: hostSpec
					           optLevel: 2.
				hostSecs := elf64SectionNames value: hostObj.
				self
					assert: (hostSecs includes: '.text')
					description: 'Expected .text section in #host ELF64 object, got: '
						, hostSecs printString.
				self
					deny: (hostSecs includes: '.ltext')
					description: 'Unexpected Large code model .ltext section in #host ELF64 object: '
						, hostSecs printString.
				self deny: (hostSecs anySatisfy: [ :sec | sec beginsWith: '.lrodata' ]) ] ].

		linuxObj := engine
			            compileObjectIR: extCallIR
			            triple: 'x86_64-unknown-linux-gnu'
			            optLevel: 2.
		linuxSecs := elf64SectionNames value: linuxObj.
		self
			assert: (linuxSecs includes: '.text')
			description: 'Expected .text section in x86_64-unknown-linux-gnu ELF64 object, got: '
				, linuxSecs printString.
		self
			deny: (linuxSecs includes: '.ltext')
			description: 'Unexpected Large code model .ltext section in x86_64-unknown-linux-gnu ELF64 object: '
				, linuxSecs printString.
		self deny: (linuxSecs anySatisfy: [ :sec | sec beginsWith: '.lrodata' ]).

		"Verify #host keeps native CPU features (e.g. AVX VEX encoding) while explicit triple stays baseline SSE2"
		fpIR := '
define double @fp_probe(double %a, double %b) nounwind {
entry:
  %s = fadd double %a, %b
  %p = fmul double %s, %a
  ret double %p
}
'.
		hostFpObj := engine compileObjectIR: fpIR triple: nil optLevel: 2.
		portableFpObj := engine
			                 compileObjectIR: fpIR
			                 triple: 'x86_64-unknown-linux-gnu'
			                 optLevel: 2.
		self assert: ((1 to: portableFpObj size - 2) anySatisfy: [ :i |
				 (portableFpObj at: i) = 16rF2 and: [
					 (portableFpObj at: i + 1) = 16r0F and: [
						 (portableFpObj at: i + 2) = 16r58 ] ] ]).
		(hostFeatures includesSubstring: '+avx') ifTrue: [
			self deny: ((1 to: hostFpObj size - 2) anySatisfy: [ :i |
					 (hostFpObj at: i) = 16rF2 and: [
						 (hostFpObj at: i + 1) = 16r0F and: [
							 (hostFpObj at: i + 2) = 16r58 ] ] ]) ].

		"2. M-2: External function call on x86_64-unknown-linux-gnux32 compiles cleanly to ELF32 without X86ISD::CALL fatal error"
		x32Obj := engine
			          compileObjectIR: extCallIR
			          triple: 'x86_64-unknown-linux-gnux32'
			          optLevel: 2.
		x32DwarfObj := engine
			               compileObjectIR: dwarfExtCallIR
			               triple: 'x86_64-unknown-linux-gnux32'
			               optLevel: 0.
		self
			assert: (x32Obj copyFrom: 1 to: 6)
			equals: #[ 16r7F 16r45 16r4C 16r46 1 1 ].
		self
			assert: (x32DwarfObj copyFrom: 1 to: 6)
			equals: #[ 16r7F 16r45 16r4C 16r46 1 1 ].
		self assert: engine isAvailable.

		"3. H-1: Invalid OS + Environment combinations are rejected cleanly with #'unsupported operation' without crashing or poisoning ORC"
		badTriples := #(
			              'x86_64-unknown-windows-macabi'
			              'x86_64-unknown-windows-simulator'
			              'x86_64-pc-windows-android'
			              'x86_64-pc-windows-musl'
			              'x86_64-pc-windows-eabi'
			              'x86_64-uefi-macabi'
			              'x86_64-unknown-uefi-simulator'
			              'x86_64-apple-darwin-msvc'
			              'x86_64-apple-macos11.0-android'
			              'x86_64-unknown-linux-macabi'
			              'x86_64-unknown-linux-simulator'
			              'x86_64-unknown-linux-msvc'
			              'x86_64-unknown-linux-msvcelf'
			              'x86_64-unknown-linux-code16'
			              'x86_64-unknown-shadermodel'
			              'x86_64-unknown-shadermodel9.9'
			              'x86_64-unknown-vulkan'
			              'x86_64-unknown-elfiamcu'
			              'x86_64-unknown-linux-pixel'
			              'x86_64-unknown-firmware'
			              'x86_64-apple-firmware-elf'
			              'x86_64-pc-windows-foo'
			              'x86_64-unknown-cygwin-macabi'
			              'x86_64-unknown-windows-msvc-macabi'
			              'x86_64-unknown-windows-msvc-dxcontainer' ).
		badTriples do: [ :badTriple |
			{ extCallIR. dwarfExtCallIR } do: [ :probeIR |
				| caught |
				caught := nil.
				[ engine compileObjectIR: probeIR triple: badTriple optLevel: 2 ]
					on: LLVMOrcError
					do: [ :ex | caught := ex ].
				self
					assert: caught notNil
					description: 'Expected PrimErrUnsupported for invalid triple ' , badTriple.
				self assert: caught errorCode equals: #'unsupported operation'.
				self assert: engine isAvailable ] ].

		"4. Valid COFF, ELF, and Mach-O OS + Environment triples all compile external-call + DWARF IR cleanly"
		coffTriples := #(
			               'x86_64-pc-windows-msvc'
			               'x86_64-w64-windows-gnu'
			               'x86_64-pc-windows-cygnus'
			               'x86_64-pc-windows-itanium'
			               'x86_64-pc-windows-coreclr'
			               'x86_64-pc-win32'
			               'x86_64-pc-cygwin'
			               'x86_64-unknown-uefi' ).
		coffTriples do: [ :triple |
			{ extCallIR. dwarfExtCallIR } do: [ :probeIR |
				| bytes |
				bytes := engine compileObjectIR: probeIR triple: triple optLevel: 2.
				self assert: bytes size > 64.
				self assert: (bytes unsignedShortAt: 1) equals: 16r8664 ] ].

		elfTriples := #(
			              'x86_64-unknown-linux-gnu'
			              'x86_64-unknown-linux-musl'
			              'x86_64-unknown-freebsd' ).
		elfTriples do: [ :triple |
			{ extCallIR. dwarfExtCallIR } do: [ :probeIR |
				| bytes secs |
				bytes := engine compileObjectIR: probeIR triple: triple optLevel: 2.
				secs := elf64SectionNames value: bytes.
				self assert: (secs includes: '.text').
				self deny: (secs includes: '.ltext') ] ].

		machoTriples := #(
			                'x86_64-apple-darwin'
			                'x86_64-apple-ios-simulator'
			                'x86_64-apple-ios-macabi' ).
		machoTriples do: [ :triple |
			{ extCallIR. dwarfExtCallIR } do: [ :probeIR |
				| bytes |
				bytes := engine compileObjectIR: probeIR triple: triple optLevel: 2.
				self assert: bytes size > 64.
				self assert: (bytes unsignedLongAt: 1) equals: 16rFEEDFACF ] ] ].

	((hostTriple beginsWith: 'aarch64') or: [ hostTriple beginsWith: 'arm64' ])
		ifTrue: [
			| aarchElfSecs |
			archPrefix := 'aarch64'.
			aarchElfSecs := elf64SectionNames value: (engine
					                 compileObjectIR: extCallIR
					                 triple: archPrefix , '-unknown-linux-gnu'
					                 optLevel: 2).
			self assert: (aarchElfSecs includes: '.text').
			self deny: (aarchElfSecs includes: '.ltext').
			#(
				'-unknown-windows-macabi'
				'-unknown-windows-simulator'
				'-pc-windows-android'
				'-apple-darwin-msvc'
				'-unknown-linux-macabi'
				'-unknown-linux-msvc'
				'-unknown-shadermodel'
				'-unknown-vulkan' ) do: [ :suffix |
				| caught |
				caught := nil.
				[
					engine
						compileObjectIR: dwarfExtCallIR
						triple: archPrefix , suffix
						optLevel: 2 ]
					on: LLVMOrcError
					do: [ :ex | caught := ex ].
				self assert: caught notNil.
				self assert: caught errorCode equals: #'unsupported operation'.
				self assert: engine isAvailable ].
			#(
				'-pc-windows-msvc'
				'-unknown-linux-gnu'
				'-apple-darwin'
				'-apple-ios-simulator'
				'-apple-ios-macabi' ) do: [ :suffix |
				self assert: (engine
						 compileObjectIR: dwarfExtCallIR
						 triple: archPrefix , suffix
						 optLevel: 2) size > 64 ] ]
]

{ #category : 'private' }
LLVMOrcExternCAndMathTest >> registerCallback: aBlock [
	"Register aBlock, a one-argument block from Integer to Integer, as the C function ws1_block_cb. Answer the callback: keep it while units may call it."

	| tfCallbackCls runnerCls sint64 cb |
	tfCallbackCls := Smalltalk globals at: #TFCallback ifAbsent: [ self skip: 'TFCallback is not in this image' ].
	runnerCls := Smalltalk globals at: #TFSameThreadRunner ifAbsent: [ self skip: 'TFSameThreadRunner is not in this image' ].
	sint64 := (Smalltalk globals at: #TFBasicType ifAbsent: [ self skip: 'TFBasicType is not in this image' ]) sint64.
	cb := tfCallbackCls
		      forCallback: aBlock
		      parameters: { sint64 }
		      returnType: sint64
		      runner: runnerCls uniqueInstance.
	self assert: (engine registerExternalSymbol: 'ws1_block_cb' address: cb tfPointerAddress).
	^ cb
]

{ #category : 'private' }
LLVMOrcExternCAndMathTest >> compileExternCPrimitive: bodyString declarations: declarationsString optLevel: anInteger [
	"Answer a unit for a primitive of one argument, %oop in bodyString. The body ends by itself or branches to %exit with the Integer %r to answer."

	| unit |
	unit := engine
		        compilePrimitiveIR: declarationsString , '
declare i64 @llvmir_prim_stack_value(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @ws1_prim() nounwind {
entry:
  %oop = call i64 @llvmir_prim_stack_value(i64 0)
  %a = ashr i64 %oop, 3
' , bodyString , '
  %sh = shl i64 %r, 3
  %res = or i64 %sh, 1
  call void @llvmir_prim_pop_then_push(i64 3, i64 %res)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'
		        symbol: 'ws1_prim'
		        name: 'ws1_prim'
		        optLevel: anInteger.
	createdUnits add: unit.
	^ unit
]

{ #category : 'private' }
LLVMOrcExternCAndMathTest >> popThenCallBackUnit [
	"Answer a unit that first answers its argument and then calls ws1_block_cb."

	| unit |
	unit := engine
		        compilePrimitiveIR: '
declare i64 @ws1_block_cb(i64)
declare i64 @llvmir_prim_stack_value(i64)
declare void @llvmir_prim_pop_then_push(i64, i64)
define void @ws1_pop_then_call() nounwind {
entry:
  %oop = call i64 @llvmir_prim_stack_value(i64 0)
  call void @llvmir_prim_pop_then_push(i64 3, i64 %oop)
  %r = call i64 @ws1_block_cb(i64 1)
  ret void
}
!llvmir.orc.extern_c = !{!0}
!0 = !{i32 1}
'
		        symbol: 'ws1_pop_then_call'
		        name: 'ws1_pop_then_call'
		        optLevel: 2.
	createdUnits add: unit.
	^ unit
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testInvokedUnitResultSurvivesGarbageCollectionInCallback [

	| cb unit |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	cb := self registerCallback: [ :x |
		      Smalltalk garbageCollectMost.
		      (1 to: 2000) collect: [ :i | i printString ].
		      3 timesRepeat: [ Smalltalk garbageCollect ].
		      (1 to: 2000) collect: [ :i | Array new: i \\ 50 ].
		      x ].
	unit := self popThenCallBackUnit.
	1 to: 3 do: [ :i |
		| arg res |
		arg := Array with: i printString with: 3.5e100 + i.
		res := engine invokePrimitiveUnit: unit with: arg.
		self assert: res identicalTo: arg.
		self assert: res equals: (Array with: i printString with: 3.5e100 + i) ].
	self assert: cb isNotNil
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testManyNestedInvokedUnitsKeepTheirResults [
	"More than the 25 entries of the remap buffer, where the results were kept."

	| cb unit depth results |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	depth := 0.
	results := OrderedCollection new.
	cb := self registerCallback: [ :x |
		      depth := depth + 1.
		      depth < 40
			      ifTrue: [
				      | arg |
				      arg := Array with: depth printString.
				      results add: arg -> (engine invokePrimitiveUnit: unit with: arg) ]
			      ifFalse: [ Smalltalk garbageCollect ].
		      x ].
	unit := self popThenCallBackUnit.
	self assert: (engine invokePrimitiveUnit: unit with: #( outer )) equals: #( outer ).
	self assert: results size equals: 39.
	results do: [ :each | self assert: each value identicalTo: each key ].
	self assert: cb isNotNil
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testPluginIsNotUnloadedWhileAUnitRuns [

	| cb unit refused |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	refused := false.
	cb := self registerCallback: [ :x |
		      [ Smalltalk vm unloadModule: 'LLVMOrcPlugin' ]
			      on: Error
			      do: [ :ex | refused := true ].
		      x + 1 ].
	unit := self
		        compileExternCPrimitive: '%r = call i64 @ws1_block_cb(i64 %a)'
		        declarations: 'declare i64 @ws1_block_cb(i64)'
		        optLevel: 2.
	self assert: (engine invokePrimitiveUnit: unit with: 41) equals: 42.
	self assert: refused.
	self assert: (engine invokePrimitiveUnit: unit with: 42) equals: 43.
	self assert: cb isNotNil
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testFailureOfAnInvokedUnitDoesNotShowTheMessageOfAHandledFailure [

	| cb unit text |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	cb := self registerCallback: [ :x |
		      [ engine compilePrimitiveIR: 'ws1 nested garbage' symbol: 'x' name: 'x' optLevel: 0 ]
			      on: LLVMOrcError
			      do: [ :ex | ex return: nil ].
		      x ].
	unit := self
		        compileExternCPrimitive: '%r = call i64 @ws1_block_cb(i64 %a)
  call void @llvmir_prim_fail_for(i64 4)
  ret void
dead:'
		        declarations: 'declare i64 @ws1_block_cb(i64)
declare void @llvmir_prim_fail_for(i64)'
		        optLevel: 2.
	text := [
	        engine invokePrimitiveUnit: unit with: 1.
	        '' ]
		        on: LLVMOrcError
		        do: [ :ex | ex messageText ].
	self assert: text isNotEmpty.
	self deny: (text includesSubstring: 'expected top-level entity').
	self assert: cb isNotNil
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testCodeGeneratorLibcallsResolveWithoutBeingAllowlisted [
	"LLVM adds calls that the IR does not mention: 128-bit arithmetic of the compiler runtime, strlen for a loop."

	| unit |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	#( 0 2 ) do: [ :opt |
		unit := self
			        compileExternCPrimitive: '  %x = sext i64 %a to i128
  %y = mul i128 %x, 1000000000000
  %z = add i128 %x, 3
  %q1 = sdiv i128 %y, %z
  %q2 = udiv i128 %y, %z
  %q3 = srem i128 %y, %z
  %q4 = urem i128 %y, %z
  %s1 = add i128 %q1, %q2
  %s2 = add i128 %q3, %q4
  %s3 = add i128 %s1, %s2
  %d = sitofp i128 %s3 to double
  %i = fptosi double %d to i128
  %e = uitofp i128 %i to float
  %j = fptoui float %e to i128
  %k = sub i128 %j, %j
  %l = add i128 %i, %k
  %r = trunc i128 %l to i64'
			        declarations: ''
			        optLevel: opt.
		"y = 7e12, z = 10"
		self assert: (engine invokePrimitiveUnit: unit with: 7) equals: 2 * 700000000000 ].
	unit := self
		        compileExternCPrimitive: '  %d = call ptr @llvmir_prim_bytes_data(i64 %oop, ptr null)
  br label %loop
loop:
  %r = phi i64 [ 0, %entry ], [ %n, %loop ]
  %g = getelementptr inbounds i8, ptr %d, i64 %r
  %c = load i8, ptr %g
  %n = add nuw nsw i64 %r, 1
  %z = icmp eq i8 %c, 0
  br i1 %z, label %done, label %loop
done:'
		        declarations: 'declare ptr @llvmir_prim_bytes_data(i64, ptr)'
		        optLevel: 2.
	self assert: (engine invokePrimitiveUnit: unit with: #[ 65 66 67 0 1 2 ]) equals: 3.
	self
		assertCompilePrimitiveIR: 'declare i64 @strlen(ptr)
define void @uses_strlen(ptr %p) { %r = call i64 @strlen(ptr %p) ret void }'
		symbol: 'uses_strlen'
		failsContaining: 'forbidden external symbol: strlen'
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testRegisteredSymbolReplacesALibraryFunctionAtEveryOptLevel [
	"LLVM folded labs(-5) from optLevel 1 on."

	| cb unit |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	cb := self registerCallback: [ :x | 100 + x ].
	self assert: (engine registerExternalSymbol: 'labs' address: cb tfPointerAddress).
	0 to: 3 do: [ :opt |
		unit := self
			        compileExternCPrimitive: '%r = call i64 @labs(i64 %a)'
			        declarations: 'declare i64 @labs(i64)'
			        optLevel: opt.
		self assert: (engine invokePrimitiveUnit: unit with: -5) equals: 95.
		unit := self
			        compileExternCPrimitive: '%r = call i64 @labs(i64 -7)'
			        declarations: 'declare i64 @labs(i64)'
			        optLevel: opt.
		self assert: (engine invokePrimitiveUnit: unit with: 0) equals: 93 ].
	engine unregisterExternalSymbol: 'labs'.
	unit := self
		        compileExternCPrimitive: '%r = call i64 @labs(i64 %a)'
		        declarations: 'declare i64 @labs(i64)'
		        optLevel: 2.
	self assert: (engine invokePrimitiveUnit: unit with: -5) equals: 5.
	self assert: cb isNotNil
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testLibraryPathsWithAccentsAndRebuiltLibraries [
	"The path is UTF-8 in C, also for a WideString. A library that was replaced on the disk cannot be loaded again under the same name."

	| dir text |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	self withSharedLibraryFixturesDo: [ :pathA :pathB |
		dir := FileLocator temp / ('llvm_orc_ws1_' , UUID new asString36).
		dir ensureCreateDirectory.
		[
		{
			(String with: (Character value: 232)).
			(String with: (Character value: 955)) } do: [ :name |
			| lib |
			lib := dir / (name , '.so').
			pathA asFileReference copyTo: lib.
			self assert: (engine loadLibrary: lib fullName).
			self assert: (engine loadLibrary: lib fullName) ].
		pathA asFileReference copyTo: dir / 'again.so'.
		self assert: (engine loadLibrary: (dir / 'again.so') fullName).
		(dir / 'again.so') delete.
		pathB asFileReference copyTo: dir / 'again.so'.
		text := [
		        engine loadLibrary: (dir / 'again.so') fullName.
		        '' ]
			        on: LLVMOrcError
			        do: [ :ex | ex messageText ].
		self assert: (text includesSubstring: 'changed after it was loaded').
		pathB asFileReference copyTo: dir / 'again2.so'.
		self assert: (engine loadLibrary: (dir / 'again2.so') fullName) ] ensure: [ dir deleteAll ] ]
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testConstructsThatAreFatalInLLVMAreRejectedBeforeCodeGeneration [
	"Each of them ended the VM or poisoned the plugin, on this or another target."

	| fine |
	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	{
		('define internal cc 11 void @h() { ret void }
define void @f() { call cc 11 void @h() ret void }' -> 'calling convention 11').
		('define void @h() { ret void }
define void @f() { call void @h() [ "cfguardtarget"(ptr null) ] ret void }' -> 'operand bundle').
		('define void @h() { ret void }
define void @f() { call void @h() [ "gc-live"() ] ret void }' -> 'operand bundle').
		('define void @f() "instrument-function-entry"="g" { ret void }' -> 'function attribute').
		('define void @f() "function-instrument"="xray-always" { ret void }' -> 'function attribute').
		('define void @f() { ret void }
!llvm.linker.options = !{!0}
!0 = !{i32 1}' -> 'named metadata').
		('define void @f() { ret void }
!llvm.module.flags = !{!0}
!0 = !{i32 1, !"Objective-C Image Info Section", !"bad"}' -> 'module flag').
		('define void @f() !pcsections !0 { ret void }
!0 = !{!"sec"}' -> 'metadata attached').
		('@g = internal global <16 x i1> zeroinitializer
define void @f() { %v = load atomic <16 x i1>, ptr @g seq_cst, align 16 ret void }' -> 'atomic access').
		('define void @f() { store i8 0, ptr addrspace(257) null ret void }' -> 'address space 257').
		('define void @h() { ret void }
@g = internal constant i64 ptrtoint (ptr dso_local_equivalent @h to i64)
define void @f() { %v = load i64, ptr @g ret void }' -> 'dso_local_equivalent').
		('$c = comdat largest
@c = global i32 1, comdat
define void @f() { ret void }' -> 'COMDAT') } do: [ :each |
		self
			assertCompilePrimitiveIR: each key
			symbol: 'f'
			failsContaining: each value.
		[
		engine compileObjectIR: each key triple: 'x86_64-unknown-linux-gnu' optLevel: 0.
		self fail: 'accepted: ' , each value ]
			on: LLVMOrcError
			do: [ :ex |
				((ex messageText includesSubstring: 'target') and: [
					 ex messageText includesSubstring: 'not registered' ]) ifFalse: [
					self assert: (ex messageText includesSubstring: each value) ] ] ].
	fine := engine
		        compilePrimitiveIR: 'declare void @llvm.assume(i1)
define internal fastcc i64 @h(ptr %p) #0 {
  call void @llvm.assume(i1 true) [ "align"(ptr %p, i64 8), "dereferenceable"(ptr %p, i64 8) ]
  %v = load i64, ptr %p
  ret i64 %v
}
define void @f() { %s = alloca i64
  store i64 7, ptr %s
  %v = call fastcc i64 @h(ptr %s)
  ret void
}
attributes #0 = { mustprogress noinline nounwind willreturn uwtable "frame-pointer"="all" "no-trapping-math"="true" }
!llvm.ident = !{!0}
!0 = !{!"test"}'
		        symbol: 'f'
		        name: 'ws1_fine'
		        optLevel: 2.
	createdUnits add: fine.
	self assert: engine isEnabled
]

{ #category : 'tests' }
LLVMOrcExternCAndMathTest >> testDwarfBuildersClampLinesAbove32Bits [

	| mod fileId cuId dblId subTyId ids huge |
	huge := 16r100000000.
	mod := LLVMModule named: 'dwarf_line_clamp_test'.
	fileId := mod addDwarfFileNamed: 'a.ks' directory: '/tmp'.
	cuId := mod enableDwarfCompileUnitFileId: fileId producer: 'llvm.st' isOptimized: false.
	dblId := mod ensureDwarfDoubleType.
	subTyId := mod addDwarfSubroutineTypeIds: { dblId }.
	ids := OrderedCollection new.
	ids add: (mod
			 addDwarfSubprogramNamed: 'line_fn'
			 linkageName: 'line_fn'
			 fileId: fileId
			 line: huge
			 typeId: subTyId
			 unitId: cuId
			 isLocal: false
			 isOptimized: false).
	ids add: (mod
			 addDwarfLocalVariableNamed: 'v'
			 argIndex: nil
			 scopeId: ids first
			 fileId: fileId
			 line: huge
			 typeId: dblId).
	ids add: (mod addDwarfLexicalBlockScopeId: ids first fileId: fileId line: huge column: 1).
	ids add: (mod ensureDwarfLocationLine: huge column: 1 scopeId: ids first).
	ids do: [ :id |
		self assert: ((mod metadataNodes at: id + 1) includesSubstring: 'ine: 4294967295') ].

	engine isAvailable ifFalse: [ self skip: 'LLVMOrcPlugin is not loaded in this VM' ].
	self
		assert: (engine
				 compileObjectIR: mod printIR , String lf , 'define double @line_fn() { ret double 1.0 }'
				 optLevel: 0) size > 64
]

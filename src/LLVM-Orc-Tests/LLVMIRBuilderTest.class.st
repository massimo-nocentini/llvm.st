"
I verify the pure-Smalltalk `LLVM-IR` builder/printer, `LLVMTargetLayout`, `LLVMSistaDecoder`, `LLVMAOTFrameModel`, `LLVMAOTSliceLowering`, and `LLVMOrcEngine` graceful fallback/session handling.

I have zero VM plugin dependencies and run on stock Pharo 12-15, native LLVM-IR VMs, and WebAssembly VMs.
"
Class {
	#name : 'LLVMIRBuilderTest',
	#superclass : 'TestCase',
	#category : 'LLVM-Orc-Tests',
	#package : 'LLVM-Orc-Tests'
}

{ #category : 'helpers' }
LLVMIRBuilderTest >> buildSampleModule [

	| mod fn b entry loop exit aArg nArg iPhi sumPhi nextI nextSum cond |
	mod := LLVMModule named: 'sample_mod'.
	fn := mod
		      defineFunction: 'sample_sum'
		      returnType: LLVMType i64
		      paramTypes: {
				      LLVMType i64.
				      LLVMType i64 }
		      paramNames: #( 'a' 'n' ).
	aArg := fn argumentAt: 1.
	nArg := fn argumentAt: 2.
	entry := fn appendBlock: 'entry'.
	loop := fn appendBlock: 'loop'.
	exit := fn appendBlock: 'exit'.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	b br: loop.

	b positionAtEnd: loop.
	iPhi := b
		        phi: LLVMType i64
		        incoming: {
				        (LLVMValue i64: 0) -> entry.
				        (LLVMValue register: 'next_i' type: LLVMType i64) -> loop }.
	sumPhi := b
		          phi: LLVMType i64
		          incoming: {
				          aArg -> entry.
				          (LLVMValue register: 'next_s' type: LLVMType i64) -> loop }.
	nextI := b add: iPhi and: (LLVMValue i64: 1).
	nextSum := b add: sumPhi and: nextI.
	cond := b icmp: #slt lhs: nextI rhs: nArg.
	b condBr: cond then: loop else: exit.

	b positionAtEnd: exit.
	b ret: nextSum.

	mod
		addAotEntryNamed: 'aot_sumTo'
		headerOopHex: '0x8000000000200011'
		fnv1a64Hex: '0x123456789abcdef0'
		bcLen: 24.
	^ mod
]

{ #category : 'helpers' }
LLVMIRBuilderTest >> compileMethod: sourceString on: aClass [

	^ aClass compiler
		  source: sourceString;
		  compile
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testBuilderArithmeticOverflowAndSelect [

	| mod fn entry b x y addV subV mulV divV andV orV xorV shlV ashrV lshrV sadd ssub smul ev0 ev1 cmp sel ir |
	mod := LLVMModule named: 'arith_test'.
	fn := mod
		      defineFunction: 'arith_ops'
		      returnType: LLVMType i64
		      paramTypes: {
				      LLVMType i64.
				      LLVMType i64 }
		      paramNames: #( 'x' 'y' ).
	x := fn argumentNamed: 'x'.
	y := fn argumentNamed: 'y'.
	entry := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new.
	b positionAtEnd: entry.

	addV := b add: x and: y.
	subV := b sub: addV and: y.
	mulV := b mul: subV and: (LLVMValue i64: 3).
	divV := b sdiv: mulV and: (LLVMValue i64: 2).
	andV := b and: divV and: (LLVMValue i64: 255).
	orV := b or: andV and: (LLVMValue i64: 1).
	xorV := b xor: orV and: (LLVMValue i64: 2).
	shlV := b shl: xorV by: (LLVMValue i64: 3).
	ashrV := b ashr: shlV by: (LLVMValue i64: 1).
	lshrV := b lshr: ashrV by: (LLVMValue i64: 1).
	sadd := b saddWithOverflow: lshrV and: y.
	ssub := b ssubWithOverflow: lshrV and: y.
	smul := b smulWithOverflow: lshrV and: y.
	ev0 := b extractValue: sadd index: 0.
	ev1 := b extractValue: sadd index: 1.
	cmp := b icmp: #eq lhs: (b extractValue: ssub index: 0) rhs: (b extractValue: smul index: 0).
	sel := b select: (b or: ev1 and: cmp) then: ev0 else: lshrV.
	b ret: sel.

	ir := mod printIR.
	self assert: (ir includesSubstring: 'declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)').
	self assert: (ir includesSubstring: 'declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)').
	self assert: (ir includesSubstring: 'declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)').
	self assert: (ir includesSubstring: '= extractvalue { i64, i1 }').
	self assert: (ir includesSubstring: '= select i1 ').
	self assert: (ir includesSubstring: '= sdiv i64 ').
	self assert: (ir includesSubstring: '= ashr i64 ').
	self assert: (ir includesSubstring: '= lshr i64 ')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testBuilderMemoryGepCastsPhiSwitchAndCalls [

	| mod fn entry bb1 bb2 defBlk b pArg slot pByte pStruct stTy ld1 ld2 iVal pVal zVal sVal tVal callRes ir |
	mod := LLVMModule named: 'mem_test'.
	mod
		declareFunction: 'ext_helper'
		returnType: LLVMType i64
		paramTypes: {
				LLVMType ptr.
				LLVMType i32 }.
	fn := mod
		      defineFunction: 'mem_ops'
		      returnType: LLVMType i64
		      paramTypes: { LLVMType ptr }
		      paramNames: #( 'p' ).
	pArg := fn argumentAt: 1.
	entry := fn appendBlock: 'entry'.
	bb1 := fn appendBlock: 'case1'.
	bb2 := fn appendBlock: 'case2'.
	defBlk := fn appendBlock: 'def'.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	slot := b alloca: LLVMType i64 name: 'tmp' align: 8.
	b store: (LLVMValue i64: 42) to: slot align: 8.
	ld1 := b load: LLVMType i64 from: slot align: 8.
	ld2 := b loadVolatile: LLVMType i64 from: slot align: 8.
	pByte := b gepI8: pArg offset: 16.
	stTy := LLVMType struct: {
			        LLVMType i64.
			        LLVMType i32 }.
	pStruct := b gepStruct: stTy ptr: pByte indices: #( 0 1 ).
	iVal := b ptrToInt: pStruct type: LLVMType i64.
	pVal := b intToPtr: iVal type: LLVMType ptr.
	tVal := b trunc: ld1 to: LLVMType i32.
	zVal := b zext: tVal to: LLVMType i64.
	sVal := b sext: tVal to: LLVMType i64.
	callRes := b
		           call: 'ext_helper'
		           returnType: LLVMType i64
		           args: {
				           pVal.
				           tVal }.
	b
		switch: tVal
		default: defBlk
		cases: {
				1 -> bb1.
				2 -> bb2 }.

	b positionAtEnd: bb1.
	b ret: (b add: zVal and: callRes).

	b positionAtEnd: bb2.
	b ret: (b add: sVal and: ld2).

	b positionAtEnd: defBlk.
	b ret: (LLVMValue i64: 0).

	ir := mod printIR.
	self assert: (ir includesSubstring: '%tmp = alloca i64, align 8').
	self assert: (ir includesSubstring: 'load volatile i64, ptr %tmp, align 8').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %p, i64 16').
	self assert: (ir includesSubstring: 'getelementptr inbounds { i64, i32 }, ptr ').
	self assert: (ir includesSubstring: 'ptrtoint ptr ').
	self assert: (ir includesSubstring: 'inttoptr i64 ').
	self assert: (ir includesSubstring: 'call i64 @ext_helper(ptr ').
	self assert: (ir includesSubstring: 'switch i32 ')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testFrameModelOffsets [

	"No args: local temp 0 at -40, local temp 1 at -48"
	self assert: (LLVMAOTFrameModel tempFpOffset: 0 numArgs: 0) equals: -40.
	self assert: (LLVMAOTFrameModel tempFpOffset: 1 numArgs: 0) equals: -48.
	self assert: (LLVMAOTFrameModel spBaseFpOffsetForNumArgs: 0 numTemps: 2) equals: -48.

	"1 arg, 3 temps total (2 locals): arg0 at +16, local0 at -40, local1 at -48"
	self assert: (LLVMAOTFrameModel tempFpOffset: 0 numArgs: 1) equals: 16.
	self assert: (LLVMAOTFrameModel tempFpOffset: 1 numArgs: 1) equals: -40.
	self assert: (LLVMAOTFrameModel tempFpOffset: 2 numArgs: 1) equals: -48.
	self assert: (LLVMAOTFrameModel spBaseFpOffsetForNumArgs: 1 numTemps: 3) equals: -48.

	"2 args, 2 temps total (0 locals): arg0 at +24, arg1 at +16, spBase at -32"
	self assert: (LLVMAOTFrameModel tempFpOffset: 0 numArgs: 2) equals: 24.
	self assert: (LLVMAOTFrameModel tempFpOffset: 1 numArgs: 2) equals: 16.
	self assert: (LLVMAOTFrameModel spBaseFpOffsetForNumArgs: 2 numTemps: 2) equals: -32.

	self assert: (LLVMAOTFrameModel stackSlotOffsetFromSpBase: 0) equals: -8.
	self assert: (LLVMAOTFrameModel stackSlotOffsetFromSpBase: 2) equals: -24.
	self assert: (LLVMAOTFrameModel literalByteOffset: 0) equals: 16.
	self assert: (LLVMAOTFrameModel literalByteOffset: 3) equals: 40.
	self assert: (LLVMAOTFrameModel ivarByteOffset: 0) equals: 8.
	self assert: LLVMAOTFrameModel foxIFrameHasContextByteOffset equals: -22
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testModuleMetadataAndDeterministicPrinting [

	| ir1 ir2 |
	ir1 := self buildSampleModule printIR.
	ir2 := self buildSampleModule printIR.
	self assert: ir1 equals: ir2.
	self assert: (ir1 includesSubstring: '!llvmir.aot.entries = !{!0}').
	self assert:
		(ir1 includesSubstring:
			 '!0 = !{!"aot_sumTo", !"0x8000000000200011", !"0x123456789abcdef0", i32 24}')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testOrcEngineGracefulAvailabilityAndSessionReset [

	| engine unit installed priorUnit cls cm badAbiInts validLiveInts validLiveLayout |
	self assert: (LLVMOrcUnsupportedMethod inheritsFrom: LLVMOrcError).

	engine := LLVMOrcEngine new.
	[
		| avail |
		avail := engine isAvailable.
		self assert: (avail == true or: [ avail == false ]).
		self assert: (engine instVarNamed: #cachedAvailable) equals: avail.
		self assert: (engine instVarNamed: #cachedSession) identicalTo: Smalltalk session.

		cls := Object newAnonymousSubclass.
		cm := self compileMethod: 'one ^ 1' on: cls.
		unit := LLVMOrcCodeUnit
			        engine: engine
			        handle: 123
			        name: 'synthetic'
			        optLevel: 2.
		installed := LLVMOrcInstalledMethod
			             engine: engine
			             unit: unit
			             slotHandle: 456
			             method: cm
			             entryIndex: 0
			             flags: 4
			             artifact: nil.
		unit addInstalledMethod: installed.
		(engine instVarNamed: #activeUnits) at: unit handle put: unit.
		(engine instVarNamed: #installedBySlot) at: installed slotHandle put: installed.

		self assert: unit isValid.
		self assert: installed isValid.
		self assert: engine activeUnits size equals: 1.
		self assert: engine installedMethods size equals: 1.

		"Simulate VM session restart: all tracked units/slots retire and cached availability resets."
		engine startUp: true.
		self assert: engine installedMethods isEmpty.
		self assert: engine activeUnits isEmpty.
		self assert: (engine instVarNamed: #cachedAvailable) isNil.
		self assert: (engine instVarNamed: #cachedSession) isNil.
		self deny: unit isValid.
		self assert: unit isRetired.
		self deny: installed isValid.
		self assert: installed isRetired.

		"Fast short-circuit: announcements with no installed ORC methods must not probe primitives."
		engine onMethodChanged: nil.
		engine onClassRemoved: nil.
		self assert: (engine instVarNamed: #cachedAvailable) isNil.

		"An untracked unit created in a prior session reports isValid = false and isRetired = true."
		priorUnit := LLVMOrcCodeUnit
			             engine: engine
			             handle: 789
			             name: 'prior_session'
			             optLevel: 2.
		priorUnit instVarNamed: #session put: Object new.
		self deny: priorUnit isValid.
		self assert: priorUnit isRetired.

		"LLVMTargetLayout ABI version and live layoutHash validation."
		badAbiInts := #( 99 8 1 1 16r1234 512 48 64
		                 40 0 16 8 24 48
		                 192 200 208 216 224
		                 416 424 432
		                 440 444 448 456 460 464
		                 280 468 16rFFFFFFFF
		                 7 64 ).
		self
			should: [ LLVMTargetLayout fromPrimitiveResult: { badAbiInts. #(  ) } ]
			raise: LLVMOrcError.
		self
			should: [ LLVMTargetLayout defaultOffline validateLiveLayout ]
			raise: LLVMOrcError.
		validLiveInts := badAbiInts copy.
		validLiveInts at: 1 put: LLVMTargetLayout expectedAbiVersion.
		validLiveLayout := LLVMTargetLayout fromPrimitiveResult: { validLiveInts. #(  ) }.
		self assert: validLiveLayout validateLiveLayout identicalTo: validLiveLayout.

		"When LLVMOrcPlugin is unavailable, compileIR: must fail cleanly with LLVMOrcError (no MNU)."
		LLVMOrcEngine isAvailable ifFalse: [
			self
				should: [ engine compileIR: 'define void @f() { ret void }' name: 'f' optLevel: 0 ]
				raise: LLVMOrcError ] ]
		ensure: [ engine uninstallSystemHooks ]
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testSistaDecoderSumToAndExtensions [

	| cls cm dec extDec |
	cls := Object newAnonymousSubclass.
	cm := self compileMethod: 'sumTo: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s' on: cls.
	dec := LLVMSistaDecoder decodeMethod: cm.
	self assert: dec hasBackwardJump.
	self assert: dec osrPCs first equals: 0.
	self assert: dec osrPCs size >= 2.
	self assert: (dec depthAtPc: 0) equals: 0.
	self assert: dec maxStackDepth >= 2.

	"Verify extB + pushInt (232) and returnTop (92): extB=-1 (255), op 232 arg 250 => -6"
	extDec := LLVMSistaDecoder decodeBytecodes: #[ 225 255 232 250 92 ].
	self assert: extDec instructions size equals: 2.
	self assert: extDec instructions first hasExtB.
	self assert: extDec instructions first extB equals: -1.
	self assert: extDec instructions first operand equals: 250.
	self assert: extDec instructions first byteLength equals: 4.
	self assert: extDec maxStackDepth equals: 1
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testSliceLoweringForceBailOptions [

	| cls cm artGlobal artPc irGlobal irPc |
	cls := Object newAnonymousSubclass.
	cm := self compileMethod: 'addOne: x ^ x + 1' on: cls.

	artGlobal := LLVMAOTSliceLowering new
		             forceBailSupport: true;
		             lowerMethod: cm.
	irGlobal := artGlobal irString.
	self assert: (irGlobal includesSubstring: '@llvmir_aot_force_bail = external global i32, align 4').
	self assert: (irGlobal includesSubstring: 'load volatile i32, ptr @llvmir_aot_force_bail, align 4').

	artPc := LLVMAOTSliceLowering new
		         forceBailAtPC: 0;
		         lowerMethod: cm.
	irPc := artPc irString.
	self deny: (irPc includesSubstring: '@llvmir_aot_force_bail').
	self assert: (irPc includesSubstring: 'br label %bail_pc_0')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testSliceLoweringRejectsUnsupportedMethods [

	| cls closureCm tcCm |
	cls := Object newAnonymousSubclass.

	"Primitive method"
	self
		should: [ LLVMAOTSliceLowering lowerMethod: (SmallInteger >> #+) ]
		raise: LLVMOrcUnsupportedMethod.

	"Non-CompiledMethod"
	self
		should: [ LLVMAOTSliceLowering lowerMethod: 42 ]
		raise: LLVMOrcUnsupportedMethod.

	"Closure allocation"
	closureCm := self compileMethod: 'withBlock: x ^ [ :y | y + 1 ] value: x' on: cls.
	self
		should: [ LLVMAOTSliceLowering lowerMethod: closureCm ]
		raise: LLVMOrcUnsupportedMethod.

	"thisContext"
	tcCm := self compileMethod: 'myCtx ^ thisContext' on: cls.
	self
		should: [ LLVMAOTSliceLowering lowerMethod: tcCm ]
		raise: LLVMOrcUnsupportedMethod
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testSliceLoweringSendsAndReturns [

	| cls cm art ir |
	cls := Object newAnonymousSubclass.
	cm := self compileMethod: 'callHelper: x ^ (self helperMethod: x) + 1' on: cls.
	art := LLVMAOTSliceLowering lowerMethod: cm.
	ir := art irString.

	self assert: art flags equals: 4.
	self assert: (ir includesSubstring: 'declare i32 @llvmir_rt_aot_send_miss(ptr, ptr, ptr, ptr, i64, i64, i32, i32, i32)').
	self assert: (ir includesSubstring: 'call i32 @llvmir_rt_aot_send_miss(').
	self assert: (ir includesSubstring: 'call void @llvmir_rt_return(').
	self assert: (ir includesSubstring: '!llvmir.aot.entries = !{!0}')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testSliceLoweringSumToIR [

	| cls cm art art2 ir elig expectedSig expectedMeta |
	cls := Object newAnonymousSubclass.
	cm := self compileMethod: 'sumTo: n
	| s i |
	s := 0.
	i := 1.
	[ i <= n ] whileTrue: [
		s := s + i.
		i := i + 1 ].
	^ s' on: cls.
	elig := LLVMAOTEligibility check: cm.
	art := LLVMAOTSliceLowering lowerMethod: cm.
	art2 := LLVMAOTSliceLowering lowerMethod: cm.
	ir := art irString.

	self assert: ir equals: art2 irString.
	self assert: art fnv1a64 equals: elig contentHash.
	self assert: art fnv1a64Hex equals: elig contentHashHex.
	self assert: art flags equals: 7.
	self assert: art module functions first blocks first name equals: 'entry'.

	expectedSig := 'define i64 @' , art functionName
	               , '(ptr %vm, ptr %sp, ptr %fp, i64 %method, i32 %dpc) nounwind'.
	self assert: (ir includesSubstring: expectedSig).
	self assert: (ir includesSubstring: '@llvm.sadd.with.overflow.i64').
	self assert: (ir includesSubstring: 'load volatile ptr, ptr ').
	self assert: (ir includesSubstring: 'call i32 @llvmir_rt_aot_events(').
	self assert: (ir includesSubstring: 'call void @llvmir_rt_return(').
	self assert: (ir includesSubstring: 'switch i32 ').
	self assert: (ir includesSubstring: '!llvmir.aot.entries = !{!0}').
	expectedMeta := '!0 = !{!"' , art functionName , '", !"' , art headerOopHex , '", !"'
	                , art fnv1a64Hex , '", i32 ' , art bytecodeSize asString , '}'.
	self assert: (ir includesSubstring: expectedMeta)
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testTargetLayoutFromPrimitiveResultAndOfflineDefaults [

	| layout |
	layout := LLVMTargetLayout defaultOffline.
	self assert: layout abiVersion equals: 1.
	self assert: layout ptrSize equals: 8.
	self assert: layout hasJit.
	self assert: layout hasAot.
	self assert: layout offNilObj equals: 0.
	self assert: layout offTrueObj equals: 8.
	self assert: layout offFalseObj equals: 16.
	self assert: layout offStackLimitPtr equals: 40.
	self assert: layout offOutIp equals: 192.
	self assert: layout offOutSp equals: 200.
	self assert: layout offOutFp equals: 208.
	self assert: layout offOutMethod equals: 216.
	self assert: layout offOutTos equals: 224.
	self assert: layout offAotOutEntry equals: 416.
	self assert: layout offAotEpochPtr equals: 424.
	self assert: layout offAotOutPc equals: 432.
	self assert: layout aotBailoutSentinel equals: 7.
	self assert: layout aotMaxDepth equals: 64.
	self assert: layout offAotInt32ArrayClassIdx equals: 16rFFFFFFFF.
	self
		assert: LLVMTargetLayout defaultNativeX86_64NoJIT offAotInt32ArrayClassIdx
		equals: 16rFFFFFFFF.
	self assert: (layout hasSymbol: 'llvmir_rt_aot_events').
	self assert: (layout hasSymbol: 'llvmir_rt_aot_send_miss').
	self assert: (layout hasSymbol: 'llvmir_rt_return')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testTypesIRStringAndEquality [

	| st fnTy vecTy arrTy |
	self assert: LLVMType void irString equals: 'void'.
	self assert: LLVMType i1 irString equals: 'i1'.
	self assert: LLVMType i8 irString equals: 'i8'.
	self assert: LLVMType i16 irString equals: 'i16'.
	self assert: LLVMType i32 irString equals: 'i32'.
	self assert: LLVMType i64 irString equals: 'i64'.
	self assert: LLVMType float irString equals: 'float'.
	self assert: LLVMType double irString equals: 'double'.
	self assert: LLVMType ptr irString equals: 'ptr'.

	vecTy := LLVMType vector: 4 of: LLVMType i64.
	self assert: vecTy irString equals: '<4 x i64>'.
	arrTy := LLVMType array: 16 of: LLVMType i8.
	self assert: arrTy irString equals: '[16 x i8]'.
	st := LLVMType struct: {
			      LLVMType i64.
			      LLVMType i1 }.
	self assert: st irString equals: '{ i64, i1 }'.
	self assert: (st fieldTypeAt: 0) equals: LLVMType i64.
	self assert: (st fieldTypeAt: 1) equals: LLVMType i1.
	fnTy := LLVMType
		        functionReturning: LLVMType i64
		        params: {
				        LLVMType ptr.
				        LLVMType i32 }.
	self assert: fnTy irString equals: 'i64 (ptr, i32)'
]

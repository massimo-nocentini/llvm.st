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
LLVMIRBuilderTest >> buildWave1CoverageModule [
	"Construct a complete, SSA-valid LLVM 23 module exercising all Wave 1 IR builder extensions for verification with LLVM opt."

	| mod |
	mod := LLVMModule named: 'wave1_coverage'.
	mod targetTriple: 'x86_64-unknown-linux-gnu'.
	self emitWave1IntOpsOn: mod.
	self emitWave1FpOpsOn: mod.
	self emitWave1VecOpsOn: mod.
	^ mod
]

{ #category : 'helpers' }
LLVMIRBuilderTest >> emitWave1FpOpsOn: mod [

	| fn b d f iv entry faddV fsubV fmulV fdivV fnegV sq fab fm extF s2f u2f trF f2s f2u fpCmpList allFpCmp selF |
	fn := mod
		      defineFunction: 'wave1_fp_ops'
		      returnType: LLVMType double
		      paramTypes: {
				      LLVMType double.
				      LLVMType float.
				      LLVMType i64 }
		      paramNames: #( 'd' 'f' 'iv' ).
	d := fn argumentAt: 1.
	f := fn argumentAt: 2.
	iv := fn argumentAt: 3.
	entry := fn appendBlock: 'entry'.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	faddV := b fadd: d and: (LLVMValue f64: 3.141592653589793).
	fsubV := b fsub: faddV and: (LLVMValue f64: -0.0).
	fmulV := b fmul: fsubV and: (LLVMValue f64: 0.5).
	fdivV := b fdiv: fmulV and: (LLVMValue f64: 1.0).
	fnegV := b fneg: fdivV.
	sq := b sqrtF64: fnegV.
	fab := b fabsF64: fdivV.
	fm := b fmaF64: sq mul: fab add: (LLVMValue f64Bits: 16r3FF0000000000000).
	extF := b fpext: (b fadd: f and: (LLVMValue f32: 3.141592653589793)) to: LLVMType double.
	s2f := b sitofp: iv to: LLVMType double.
	u2f := b uitofp: iv to: LLVMType float.
	trF := b fptrunc: s2f to: LLVMType float.
	f2s := b fptosi: extF to: LLVMType i64.
	f2u := b fptoui: (b fadd: u2f and: trF) to: LLVMType i32.
	fpCmpList := #( oeq one olt ole ogt oge ord uno ueq une ult ule ugt uge ) collect: [ :pred |
		             b fcmp: pred lhs: fm rhs: extF ].
	allFpCmp := fpCmpList first.
	2 to: fpCmpList size do: [ :idx |
		allFpCmp := b and: allFpCmp and: (fpCmpList at: idx) ].
	selF := b
		        select: allFpCmp
		        then: (b add: (b zext: f2u to: LLVMType i64) and: f2s)
		        else: iv.
	b ret: (b fadd: fm and: (b sitofp: selF to: LLVMType double))
]

{ #category : 'helpers' }
LLVMIRBuilderTest >> emitWave1IntOpsOn: mod [

	| fn b x y pFn entry loopBlk loopLatch exitBlk bwMd loopMd divU remU remS uadd usub negX nswAdd nswSub nuwAdd sminV smaxV uminV umaxV fshlV fshrV indRes cmpExp condLoop |
	fn := mod
		      defineFunction: 'wave1_int_loop'
		      returnType: LLVMType i64
		      paramTypes: {
				      LLVMType i64.
				      LLVMType i64.
				      LLVMType ptr }
		      paramNames: #( 'n' 'm' 'cb' ).
	x := fn argumentAt: 1.
	y := fn argumentAt: 2.
	pFn := fn argumentAt: 3.
	entry := fn appendBlock: 'entry'.
	loopBlk := fn appendBlock: 'loop'.
	loopLatch := fn appendBlock: 'latch'.
	exitBlk := fn appendBlock: 'exit'.

	bwMd := mod addBranchWeightsLikely: 2000 unlikely: 1.
	loopMd := mod addLoopMetadataUnroll: 4 vectorize: true.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	divU := b udiv: x and: (LLVMValue i64: 3).
	remU := b urem: divU and: (LLVMValue i64: 5).
	remS := b srem: remU and: (LLVMValue i64: 7).
	uadd := b uaddWithOverflow: remS and: y.
	usub := b usubWithOverflow: (b extractValue: uadd index: 0) and: (LLVMValue i64: 1).
	negX := b neg: (b extractValue: usub index: 0).
	nswAdd := b addNsw: negX and: x.
	nswSub := b subNsw: nswAdd and: y.
	nuwAdd := b addNuw: nswSub and: (LLVMValue i64: 2).
	sminV := b smin: nuwAdd and: x.
	smaxV := b smax: sminV and: y.
	uminV := b umin: smaxV and: (LLVMValue i64: 100).
	umaxV := b umax: uminV and: (LLVMValue i64: 1).
	fshlV := b fshl: umaxV low: x shift: (LLVMValue i64: 4).
	fshrV := b fshr: fshlV low: y shift: (LLVMValue i64: 4).
	indRes := b
		          callIndirect: pFn
		          returnType: LLVMType i64
		          paramTypes: {
				          LLVMType i64.
				          LLVMType i64 }
		          args: {
				          fshrV.
				          y }.
	b
		callIndirect: pFn
		returnType: LLVMType void
		paramTypes: { LLVMType i64 }
		args: { indRes }.
	cmpExp := b expectI1: (b icmp: #sgt lhs: x rhs: (LLVMValue i64: 0)) expected: true.
	b condBr: cmpExp then: loopBlk else: exitBlk branchWeights: bwMd.

	b positionAtEnd: loopBlk.
	condLoop := b icmp: #slt lhs: indRes rhs: x.
	b condBr: condLoop then: loopLatch else: exitBlk loopMetadata: loopMd.

	b positionAtEnd: loopLatch.
	b br: loopBlk loopMetadata: loopMd.

	b positionAtEnd: exitBlk.
	b ret: (b add: indRes and: (LLVMValue i64: 0))
]

{ #category : 'helpers' }
LLVMIRBuilderTest >> emitWave1VecOpsOn: mod [

	| fn b pArr v4f v4i v2d entry gepF gepD insV extV shufV shufZero vrF vrF2 vrI |
	fn := mod
		      defineFunction: 'wave1_vec_ops'
		      returnType: LLVMType double
		      paramTypes: {
				      LLVMType ptr.
				      (LLVMType vector: LLVMType float length: 4).
				      (LLVMType vector: LLVMType i32 length: 4).
				      (LLVMType vector: LLVMType double length: 2) }
		      paramNames: #( 'p' 'vf' 'vi' 'vd' ).
	pArr := fn argumentAt: 1.
	v4f := fn argumentAt: 2.
	v4i := fn argumentAt: 3.
	v2d := fn argumentAt: 4.
	entry := fn appendBlock: 'entry'.

	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	gepF := b gepTyped: LLVMType float ptr: pArr index: 2.
	gepD := b gepTyped: LLVMType double ptr: pArr index: (LLVMValue i64: 1).
	insV := b insertElement: v4f value: (b load: LLVMType float from: gepF align: 4) index: 0.
	extV := b extractElement: insV index: 1.
	shufV := b
		         shuffleVector: insV
		         with: (LLVMValue poison: (LLVMType vector: LLVMType float length: 4))
		         mask: #( 0 1 2 3 ).
	shufZero := b
		            shuffleVector: shufV
		            with: (LLVMValue undef: (LLVMType vector: LLVMType float length: 4))
		            mask: (LLVMValue zeroInitializer: (LLVMType vector: LLVMType i32 length: 4)).
	vrF := b vectorReduceFAdd: shufZero start: extV.
	vrF2 := b vectorReduceFAdd: v2d start: (b load: LLVMType double from: gepD align: 8).
	vrI := b vectorReduceAdd: v4i.
	b ret: (b
			 fadd: vrF2
			 and: (b
					  fadd: (b fpext: vrF to: LLVMType double)
					  and: (b sitofp: vrI to: LLVMType double)))
]

{ #category : 'helpers' }
LLVMIRBuilderTest >> compileMethod: sourceString on: aClass [

	^ aClass compiler
		  source: sourceString;
		  compile
]

{ #category : 'helpers' }
LLVMIRBuilderTest >> linesOf: aFunction [
	"The blocks, each with its name and its instructions."

	^ (aFunction blocks flatCollect: [ :each | { each name , ':' } , each instructions ]) asArray
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testBranchWithItsBlocks [
	"The inner branch ends in a block of its own, and the outer one goes on from there."

	| fn |
	fn := (LLVMModule named: 'm') defineFunction: 'f' returnType: LLVMType void paramTypes: { LLVMType i1. LLVMType ptr } do: [ :b :function |
		      | condition store |
		      condition := function argumentAt: 1.
		      store := [ :number | b store: (LLVMValue i32: number) to: (function argumentAt: 2) align: 4 ].
		      b if: condition then: [
			      b if: condition then: [ store value: 1 ].
			      store value: 2 ].
		      b retVoid ].
	self assert: (self linesOf: fn) equals: #( 'entry:' 'br i1 %p1, label %then, label %next'
		   'then:' 'br i1 %p1, label %then.0, label %next.1'
		   'next:' 'ret void'
		   'then.0:' 'store i32 1, ptr %p2, align 4' 'br label %next.1'
		   'next.1:' 'store i32 2, ptr %p2, align 4' 'br label %next' )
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
LLVMIRBuilderTest >> testDefineFunctionWithItsBuilder [

	| mod fn |
	mod := LLVMModule named: 'm'.
	fn := mod
		      defineFunction: 'sum'
		      returnType: LLVMType i64
		      paramTypes: { LLVMType i64. LLVMType i64 }
		      do: [ :b :function | b ret: (b add: (function argumentAt: 1) and: (function argumentAt: 2)) ].
	self assert: fn name equals: 'sum'.
	self assert: fn attributes equals: 'nounwind'.
	self assert: (fn argumentAt: 2) typedOperand equals: 'i64 %p2'.
	self assert: (self linesOf: fn) equals: #( 'entry:' '%add.0 = add i64 %p1, %p2' 'ret i64 %add.0' ).
	mod defineFunction: 'nothing' returnType: LLVMType void paramTypes: {  } do: [ :b | b retVoid ].
	self assert: (mod functions collect: [ :each | each name ]) asArray equals: #( 'sum' 'nothing' )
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
LLVMIRBuilderTest >> testFunctionFindsTheDefinitionOfAValue [
	"In any block, and not that of a value whose name only starts the same."

	| fn builder slot |
	fn := (LLVMModule named: 'm') defineFunction: 'f' returnType: LLVMType void paramTypes: { LLVMType i32 } paramNames: #( 'n' ).
	builder := LLVMIRBuilder new.
	builder positionAtEnd: (fn appendBlock: 'entry').
	builder alloca: LLVMType i64 name: 'slot2' align: 8.
	builder positionAtEnd: (fn appendBlock: 'next').
	slot := builder alloca: LLVMType i32 name: 'slot' align: 4.
	self assert: (fn definitionOf: slot) equals: 'alloca i32, align 4'.
	self assert: (fn definitionOf: (fn argumentAt: 1)) equals: ''
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testFunctionHasCallWithAText [
	"The name is a prefix, and both must be in the same instruction of any block."

	| fn |
	fn := (LLVMModule named: 'm') defineFunction: 'f' returnType: LLVMType void paramTypes: {  } paramNames: {  }.
	(fn appendBlock: 'entry') addInstruction: 'call void @other(i1 false)'.
	(fn appendBlock: 'next') addInstruction: 'call void @llvm.coro.end(ptr null, i1 true)'.
	self assert: (fn hasCall: 'llvm.coro.end(' with: ', i1 true)').
	self assert: (fn hasCall: 'llvm.coro' with: '').
	self deny: (fn hasCall: 'llvm.coro(' with: '').
	self deny: (fn hasCall: 'llvm.coro.end(' with: 'i1 false')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testLoopWithBasicBlocksInside [
	"The inner loop ends in a block of its own, and the outer one goes back from there."

	| fn |
	fn := (LLVMModule named: 'm') defineFunction: 'nested' returnType: LLVMType void paramTypes: { LLVMType i1 } do: [ :b :function |
		      | again |
		      again := [ function argumentAt: 1 ].
		      b
			      while: again do: [ b while: again do: [  ] ];
			      retVoid ].
	self assert: (self linesOf: fn) equals: #( 'entry:' 'br label %loop'
		   'loop:' 'br i1 %p1, label %body, label %done'
		   'body:' 'br label %loop.0'
		   'done:' 'ret void'
		   'loop.0:' 'br i1 %p1, label %body.1, label %done.2'
		   'body.1:' 'br label %loop.0'
		   'done.2:' 'br label %loop' )
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testLoopWithItsBlocks [

	| fn |
	fn := (LLVMModule named: 'm') defineFunction: 'count' returnType: LLVMType void paramTypes: { LLVMType ptr } do: [ :b :function |
		      | cell value |
		      cell := function argumentAt: 1.
		      b
			      while: [
				      value := b load: LLVMType i32 from: cell align: 4.
				      b icmp: #slt lhs: value rhs: (LLVMValue i32: 3) ]
			      do: [ b store: (b add: value and: (LLVMValue i32: 1)) to: cell align: 4 ];
			      retVoid ].
	self assert: (self linesOf: fn) equals: #( 'entry:' 'br label %loop'
		   'loop:' '%ld.0 = load i32, ptr %p1, align 4' '%cmp.1 = icmp slt i32 %ld.0, 3' 'br i1 %cmp.1, label %body, label %done'
		   'body:' '%add.2 = add i32 %ld.0, 1' 'store i32 %add.2, ptr %p1, align 4' 'br label %loop'
		   'done:' 'ret void' )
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
LLVMIRBuilderTest >> testPrintLine [

	| mod fn |
	mod := LLVMModule named: 'm'.
	fn := mod defineFunction: 'show' returnType: LLVMType void paramTypes: { LLVMType i32 } do: [ :b :function |
		      | n |
		      n := function argumentAt: 1.
		      b
			      printLine: 'start' with: {  };
			      printLine: 'main: %d, %d' with: { n. b add: n and: n };
			      printLine: 'start' with: {  };
			      retVoid ].
	self assert: mod globals asArray equals: #( '@text.start = private constant [7 x i8] c"start\0A\00"'
		   '@text.maindd = private constant [14 x i8] c"main: %d, %d\0A\00"' ).
	self assert: (self linesOf: fn) equals: #( 'entry:' '%call.0 = call i32 (ptr, ...) @printf(ptr @text.start)'
		   '%add.1 = add i32 %p1, %p1'
		   '%call.2 = call i32 (ptr, ...) @printf(ptr @text.maindd, i32 %p1, i32 %add.1)'
		   '%call.3 = call i32 (ptr, ...) @printf(ptr @text.start)' 'ret void' ).
	self assert: mod declarations asArray equals: #( 'declare i32 @printf(ptr, ...)' )
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testPrintLineOfOtherCharacters [

	| mod |
	mod := LLVMModule named: 'm'.
	mod defineFunction: 'show' returnType: LLVMType void paramTypes: {  } do: [ :b |
		b
			printLine: '"x" ' , (Character value: 233) asString with: {  };
			retVoid ].
	self assert: mod globals first equals: '@text.x = private constant [8 x i8] c"\22x\22 \C3\A9\0A\00"'
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testPrintLineShowsABooleanAsANumber [

	| fn |
	fn := (LLVMModule named: 'm') defineFunction: 'show' returnType: LLVMType void paramTypes: { LLVMType i1. LLVMType i32 } do: [ :b :function |
		      b
			      printLine: '%d %d' with: { function argumentAt: 1. function argumentAt: 2 };
			      retVoid ].
	self assert: (self linesOf: fn) equals: #( 'entry:' '%zext.0 = zext i1 %p1 to i32'
		   '%call.1 = call i32 (ptr, ...) @printf(ptr @text.dd, i32 %zext.0, i32 %p2)' 'ret void' )
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testPrintLineWithoutValues [

	| module fn |
	module := LLVMModule named: 'm'.
	fn := module defineFunction: 'f' returnType: LLVMType void paramTypes: {  } do: [ :b |
		      b
			      printLine: 'main: end';
			      retVoid ].
	self assert: (self linesOf: fn) equals: #( 'entry:' '%call.0 = call i32 (ptr, ...) @printf(ptr @text.mainend)' 'ret void' ).
	self assert: (module printIR includesSubstring: 'c"main: end\0A\00"')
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

	| cls supported cvarName cvarCls cvarPopCm cvarStoreCm closureCm compiledBlock hugeSource hugeCm superCm dirBytes dirCm tcCm tcArt closureArt |
	cls := Object newAnonymousSubclass.

	"Opcodes 93, 94, 241, 244 remain outside the lowering slice"
	supported := LLVMAOTSliceLowering supportedSliceOpcodes.
	#( 93 94 241 244 ) do: [ :op |
		self deny: (supported includes: op) ].
	#( #[ 93 ] #[ 80 94 ] #[ 80 241 0 88 ] #[ 80 244 0 92 ] ) do: [ :bc |
		self
			should: [ LLVMSistaDecoder decodeBytecodes: bc ]
			raise: LLVMOrcUnsupportedMethod ].

	cvarName := #LLVMIRBuilderTmpClassVarFixture.
	(Smalltalk globals at: cvarName ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cvarCls := (Object << cvarName
		            sharedVariables: #( #Counter );
		            package: 'LLVM-Orc-Tests-Temp') install.
	[
		cvarPopCm := self compileMethod: 'bump Counter := 1. ^ Counter' on: cvarCls.
		self
			should: [ LLVMAOTSliceLowering lowerMethod: cvarPopCm ]
			raise: LLVMOrcUnsupportedMethod.
		cvarStoreCm := self compileMethod: 'storeCounter: v ^ Counter := v' on: cvarCls.
		self
			should: [ LLVMAOTSliceLowering lowerMethod: cvarStoreCm ]
			raise: LLVMOrcUnsupportedMethod ]
		ensure: [
			(Smalltalk globals at: cvarName ifAbsent: [ nil ]) == cvarCls ifTrue: [
				cvarCls removeFromSystem ] ].

	"Primitive method"
	self
		should: [ LLVMAOTSliceLowering lowerMethod: (SmallInteger >> #+) ]
		raise: LLVMOrcUnsupportedMethod.

	"Standalone CompiledBlock"
	closureCm := self
		             compileMethod: 'withClosure: x | y | y := x + 1. ^ [ :z | z + y ] value: 2'
		             on: cls.
	compiledBlock := closureCm literals detect: [ :lit |
		                 (lit respondsTo: #isCompiledBlock) and: [ lit isCompiledBlock ] ].
	self
		should: [ LLVMAOTSliceLowering lowerMethod: compiledBlock ]
		raise: LLVMOrcUnsupportedMethod.

	"Non-CompiledMethod"
	self
		should: [ LLVMAOTSliceLowering lowerMethod: 42 ]
		raise: LLVMOrcUnsupportedMethod.

	"Oversized bytecode (> 1024 B)"
	hugeSource := String streamContents: [ :s |
		              s
			              nextPutAll: 'huge: x'; cr;
			              nextPutAll: '	| a |'; cr;
			              nextPutAll: '	a := x.'; cr.
		              270 timesRepeat: [ s nextPutAll: '	a := a + 1.'; cr ].
		              s nextPutAll: '	^ a' ].
	hugeCm := self compileMethod: hugeSource on: cls.
	self assert: hugeCm endPC - hugeCm initialPC + 1 > 1024.
	self
		should: [ LLVMAOTSliceLowering lowerMethod: hugeCm ]
		raise: LLVMOrcUnsupportedMethod.

	"Opcode 235 with extB = 64 (directedSuperclassSend)"
	self
		should: [ LLVMSistaDecoder decodeBytecodes: #[ 76 225 64 235 0 92 ] ]
		raise: LLVMOrcUnsupportedMethod.
	superCm := self compileMethod: 'callSuper ^ super yourself' on: cls.
	dirBytes := #[ 76 225 64 235 0 92 ].
	dirCm := CompiledMethod basicNew: dirBytes size + 5 header: superCm header.
	1 to: superCm numLiterals do: [ :i | dirCm literalAt: i put: (superCm literalAt: i) ].
	dirBytes withIndexDo: [ :b :i | dirCm at: dirCm initialPC + i - 1 put: b ].
	1 to: 5 do: [ :i | dirCm at: dirCm initialPC + dirBytes size + i - 1 put: 0 ].
	self
		should: [ LLVMAOTSliceLowering lowerMethod: dirCm ]
		raise: LLVMOrcUnsupportedMethod.

	"thisContext (82) and pushFullClosure: (249) now lower cleanly"
	tcCm := self compileMethod: 'myCtx ^ thisContext' on: cls.
	self assert: ((LLVMSistaDecoder decodeMethod: tcCm) instructions anySatisfy: [ :ins |
			 ins opcode = 82 ]).
	tcArt := LLVMAOTSliceLowering lowerMethod: tcCm.
	self assert: (tcArt irString includesSubstring: 'tc_push').
	self assert: (tcArt irString includesSubstring: '!llvmir.aot.entries = !{').

	self assert: ((LLVMSistaDecoder decodeMethod: closureCm) instructions anySatisfy: [ :ins |
			 ins opcode = 249 ]).
	closureArt := LLVMAOTSliceLowering lowerMethod: closureCm.
	self assert: (closureArt irString includesSubstring: 'fc_alloc').
	self assert: (closureArt irString includesSubstring: '!llvmir.aot.entries = !{')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testSliceLoweringSendsAndReturns [

	| cls cm art ir |
	cls := Object newAnonymousSubclass.
	cm := self compileMethod: 'callHelper: x ^ (self helperMethod: x) + 1' on: cls.
	art := LLVMAOTSliceLowering lowerMethod: cm.
	ir := art irString.

	self assert: art flags equals: 4.
	self assert:
		(ir includesSubstring:
			 'declare preserve_mostcc i32 @llvmir_rt_aot_send_miss(ptr, ptr, ptr, ptr, i64, i64, i32, i32, i32) cold noinline nounwind').
	self assert: (ir includesSubstring: 'define internal i64 @orc_send_probe(').
	self assert: (ir includesSubstring: 'call i64 @orc_send_probe(').
	self assert: (ir includesSubstring: 'call preserve_mostcc i32 @llvmir_rt_aot_send_miss(').
	self assert: (ir includesSubstring: 'getelementptr inbounds i8, ptr %fp, i64 -22').
	self assert: (ir includesSubstring: 'load ptr, ptr %fp, align 8').
	self assert: (ir includesSubstring: 'icmp ne ptr %').
	self assert: (ir includesSubstring: 'br i1 %').
	self assert: (ir includesSubstring: 'label %ret_fast, label %ret_slow').
	self assert: (ir includesSubstring: 'call void @llvmir_rt_return(').
	self assert: (ir includesSubstring: '!llvmir.aot.entries = !{').
	self assert: (ir includesSubstring: art functionName).
	self assert: (ir includesSubstring: art headerOopHex).
	self assert: (ir includesSubstring: art fnv1a64Hex)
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
	               , '(ptr noalias nonnull align 64 dereferenceable('
	               , LLVMTargetLayout defaultOffline hotStateSize asString
	               , ') noundef %vm, ptr nonnull align 8 noundef %sp, ptr nonnull align 8 noundef %fp, i64 noundef %method, i32 noundef %dpc) nounwind'.
	self assert: (ir includesSubstring: expectedSig).
	self assert: (ir includesSubstring: '@llvm.sadd.with.overflow.i64').
	self assert: (ir includesSubstring: 'load volatile ptr, ptr ').
	self assert: (ir includesSubstring: 'call preserve_mostcc i32 @llvmir_rt_aot_events(').
	self assert: (ir includesSubstring: 'call void @llvmir_rt_return(').
	self assert: (ir includesSubstring: 'switch i32 ').
	self assert: (ir includesSubstring: '!llvmir.aot.entries = !{!').
	expectedMeta := ' = !{!"' , art functionName , '", !"' , art headerOopHex , '", !"'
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
LLVMIRBuilderTest >> testTwoTextsWithTheSameLettersStayApart [

	| mod fn |
	mod := LLVMModule named: 'm'.
	fn := mod defineFunction: 'show' returnType: LLVMType void paramTypes: {  } do: [ :b |
		      #( 'a b' 'ab' 'ab!' 'ab' 'a b' ) do: [ :each | b printLine: each with: {  } ].
		      b retVoid ].
	self assert: mod globals asArray equals: #( '@text.ab = private constant [5 x i8] c"a b\0A\00"' '@text.ab.2 = private constant [4 x i8] c"ab\0A\00"'
		   '@text.ab.3 = private constant [5 x i8] c"ab!\0A\00"' ).
	self
		assert: ((self linesOf: fn) allButFirst allButLast collect: [ :each | each copyAfterLast: $@ ]) asArray
		equals: #( 'text.ab)' 'text.ab.2)' 'text.ab.3)' 'text.ab.2)' 'text.ab)' )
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

{ #category : 'tests' }
LLVMIRBuilderTest >> testBuilderExtendedIntegerAndFloatingPointOps [

	| ir |
	ir := self buildWave1CoverageModule printIR.
	self assert: (ir includesSubstring: '= udiv i64 ').
	self assert: (ir includesSubstring: '= urem i64 ').
	self assert: (ir includesSubstring: '= srem i64 ').
	self assert: (ir includesSubstring: 'declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)').
	self assert: (ir includesSubstring: 'declare { i64, i1 } @llvm.usub.with.overflow.i64(i64, i64)').
	self assert: (ir includesSubstring: '= sub i64 0, ').
	self assert: (ir includesSubstring: '= add nsw i64 ').
	self assert: (ir includesSubstring: '= sub nsw i64 ').
	self assert: (ir includesSubstring: '= add nuw i64 ').
	self assert: (ir includesSubstring: '= fadd double ').
	self assert: (ir includesSubstring: '= fsub double ').
	self assert: (ir includesSubstring: '= fmul double ').
	self assert: (ir includesSubstring: '= fdiv double ').
	self assert: (ir includesSubstring: '= fneg double ').
	#( oeq one olt ole ogt oge ord uno ueq une ult ule ugt uge ) do: [ :pred |
		self assert: (ir includesSubstring: '= fcmp ' , pred asString , ' double ') ].
	self assert: (ir includesSubstring: '= sitofp i64 ').
	self assert: (ir includesSubstring: '= uitofp i64 ').
	self assert: (ir includesSubstring: '= fptosi double ').
	self assert: (ir includesSubstring: '= fptoui float ').
	self assert: (ir includesSubstring: '= fpext float ').
	self assert: (ir includesSubstring: '= fptrunc double ')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testBuilderVectorTypedMemoryIntrinsicsMetadataAndIndirectCalls [

	| ir fmod fn2 b2 e2 ir2 |
	ir := self buildWave1CoverageModule printIR.
	self assert: (ir includesSubstring: 'getelementptr inbounds float, ptr %p, i64 2').
	self assert: (ir includesSubstring: 'getelementptr inbounds double, ptr %p, i64 1').
	self assert: (ir includesSubstring: '= insertelement <4 x float> ').
	self assert: (ir includesSubstring: '= extractelement <4 x float> ').
	self assert: (ir includesSubstring: '= shufflevector <4 x float> ').
	self assert: (ir includesSubstring: '<4 x float> poison, <4 x i32> <i32 0, i32 1, i32 2, i32 3>').
	self assert: (ir includesSubstring: '<4 x float> undef, <4 x i32> zeroinitializer').
	self assert: (ir includesSubstring: 'declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)').
	self assert: (ir includesSubstring: 'declare float @llvm.vector.reduce.fadd.v4f32(float, <4 x float>)').
	self assert: (ir includesSubstring: 'declare double @llvm.vector.reduce.fadd.v2f64(double, <2 x double>)').
	self assert: (ir includesSubstring: 'declare double @llvm.sqrt.f64(double)').
	self assert: (ir includesSubstring: 'declare double @llvm.fabs.f64(double)').
	self assert: (ir includesSubstring: 'declare double @llvm.fma.f64(double, double, double)').
	self assert: (ir includesSubstring: 'declare i64 @llvm.smin.i64(i64, i64)').
	self assert: (ir includesSubstring: 'declare i64 @llvm.smax.i64(i64, i64)').
	self assert: (ir includesSubstring: 'declare i64 @llvm.umin.i64(i64, i64)').
	self assert: (ir includesSubstring: 'declare i64 @llvm.umax.i64(i64, i64)').
	self assert: (ir includesSubstring: 'declare i64 @llvm.fshl.i64(i64, i64, i64)').
	self assert: (ir includesSubstring: 'declare i64 @llvm.fshr.i64(i64, i64, i64)').
	self assert: (ir includesSubstring: 'declare i1 @llvm.expect.i1(i1, i1)').
	self assert: (ir includesSubstring: 'call i64 (i64, i64) %cb(').
	self assert: (ir includesSubstring: 'call void (i64) %cb(').
	self assert: (ir includesSubstring: ', !prof !0').
	self assert: (ir includesSubstring: ', !llvm.loop !3').
	self assert: (ir includesSubstring: '!0 = !{!"branch_weights", i32 2000, i32 1}').
	self assert: (ir includesSubstring: '!1 = !{!"llvm.loop.unroll.count", i32 4}').
	self assert: (ir includesSubstring: '!2 = !{!"llvm.loop.vectorize.enable"}').
	self assert: (ir includesSubstring: '!3 = distinct !{!3, !1, !2}').

	"Verify default IEEE -0.0 identity on vectorReduceFAdd:start: (float & double)"
	fmod := LLVMModule named: 'vec_neg_zero'.
	fn2 := fmod
		       defineFunction: 'reduce_neg_zero'
		       returnType: LLVMType double
		       paramTypes: {
				       (LLVMType vector: LLVMType float length: 4).
				       (LLVMType vector: LLVMType double length: 2) }
		       paramNames: #( 'vf' 'vd' ).
	e2 := fn2 appendBlock: 'entry'.
	b2 := LLVMIRBuilder new.
	b2 positionAtEnd: e2.
	b2 ret: (b2
			 fadd: (b2 fpext: (b2 vectorReduceFAdd: (fn2 argumentAt: 1) start: nil) to: LLVMType double)
			 and: (b2 vectorReduceFAdd: (fn2 argumentAt: 2) start: nil)).
	ir2 := fmod printIR.
	self assert: (ir2 includesSubstring: 'call float @llvm.vector.reduce.fadd.v4f32(float 0x8000000000000000, <4 x float> %vf)').
	self assert: (ir2 includesSubstring: 'call double @llvm.vector.reduce.fadd.v2f64(double 0x8000000000000000, <2 x double> %vd)')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testContextCollisionAvoidanceAndIREscaping [

	| mod fn b entry dupSlot1 dupSlot2 a0 a1 b0 names ir modEsc fnEsc bEsc blkEsc |
	mod := LLVMModule named: 'ctx_test'.
	fn := mod
		      defineFunction: 'collide_fn'
		      returnType: LLVMType i64
		      paramTypes: { LLVMType i64 }
		      paramNames: #( 'entry' ).
	entry := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new.
	b positionAtEnd: entry.
	dupSlot1 := b alloca: LLVMType i64 name: 'tmp' align: 8.
	dupSlot2 := b alloca: LLVMType i64 name: 'tmp' align: 8.
	a0 := b add: (fn argumentAt: 1) and: (LLVMValue i64: 1) name: 'v1'.
	1 to: 11 do: [ :i |
		b0 := b add: a0 and: (LLVMValue i64: i) name: 'v' ].
	a1 := b alloca: LLVMType i64 name: 'entry' align: 8.
	b ret: b0.

	names := {
		         (fn argumentAt: 1) name.
		         entry name.
		         dupSlot1 name.
		         dupSlot2 name.
		         a0 name.
		         b0 name.
		         a1 name }.
	self assert: names asSet size equals: names size.
	self assert: dupSlot1 name equals: 'tmp'.
	self assert: dupSlot2 name equals: 'tmp.0'.
	self assert: a0 name equals: 'v1.1'.
	self deny: entry name equals: (fn argumentAt: 1) name.
	self deny: a1 name equals: (fn argumentAt: 1) name.
	self deny: a1 name equals: entry name.

	"Verify module/function/label/metadata escaping prevents newline/quote injection."
	modEsc := LLVMModule named: 'bad''mod' , (String with: Character lf) , 'injected'.
	modEsc targetTriple: 'x86_64"weird\triple'.
	fnEsc := modEsc
		         defineFunction: 'odd:fn "1"' , (String with: Character lf)
		         returnType: LLVMType i64
		         paramTypes: { LLVMType i64 }
		         paramNames: #( 'arg 0' ).
	blkEsc := fnEsc appendBlock: 'lbl:0 "x"'.
	b positionAtEnd: blkEsc.
	b ret: (fnEsc argumentAt: 1).
	modEsc
		addAotEntryNamed: 'odd:fn "1"' , (String with: Character lf)
		headerOopHex: '0x8000000000200011'
		fnv1a64Hex: '0x123456789abcdef0'
		bcLen: 12.
	ir := modEsc printIR.
	self assert: (ir includesSubstring: '; ModuleID = ''bad\27mod\0Ainjected''').
	self assert: (ir includesSubstring: 'target triple = "x86_64\22weird\5Ctriple"').
	self assert: (ir includesSubstring: 'define i64 @"odd:fn \221\22\0A"(i64 %"arg 0")').
	self assert: (ir includesSubstring: '"lbl:0 \22x\22":').
	self assert: (ir includesSubstring: '!"odd:fn \221\22\0A"')
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testFloatAndConstantValueFormatting [

	self assert: (LLVMValue f64: 1.0) irOperand equals: '0x3FF0000000000000'.
	self assert: (LLVMValue f64: -0.0) irOperand equals: '0x8000000000000000'.
	self assert: (LLVMValue f64: 0.5) irOperand equals: '0x3FE0000000000000'.
	self assert: (LLVMValue f64: 3.141592653589793) irOperand equals: '0x400921FB54442D18'.
	self assert: (LLVMValue f64: Float infinity) irOperand equals: '0x7FF0000000000000'.
	self assert: (LLVMValue f64: Float negativeInfinity) irOperand equals: '0xFFF0000000000000'.
	self
		assert: (LLVMValue f64Bits: 16r400921FB54442D18)
		equals: (LLVMValue f64: 3.141592653589793).

	self assert: (LLVMValue f32: 1.0) typedOperand equals: 'float 0x3FF0000000000000'.
	self assert: (LLVMValue f32: -0.0) typedOperand equals: 'float 0x8000000000000000'.
	self assert: (LLVMValue f32: 0.5) typedOperand equals: 'float 0x3FE0000000000000'.
	self
		assert: (LLVMValue f32: 3.141592653589793) typedOperand
		equals: 'float 0x400921FB60000000'.
	self
		assert: (LLVMValue f32: Float infinity) typedOperand
		equals: 'float 0x7FF0000000000000'.
	self
		assert: (LLVMValue f32: 1.0e-45) typedOperand
		equals: 'float 0x36A0000000000000'.

	self
		assert: (LLVMValue zeroInitializer: (LLVMType vector: LLVMType float length: 4)) typedOperand
		equals: '<4 x float> zeroinitializer'.
	self
		assert: (LLVMValue undef: (LLVMType vector: LLVMType i32 length: 4)) typedOperand
		equals: '<4 x i32> undef'.
	self
		assert: (LLVMValue poison: (LLVMType vector: LLVMType double length: 2)) typedOperand
		equals: '<2 x double> poison'.
	self assert: (LLVMValue i16: -5) typedOperand equals: 'i16 -5'.
	self assert: (LLVMValue i8: 255) typedOperand equals: 'i8 255'
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testTargetLayoutHotStateOffsetsAndValidation [

	| jitLayout noJitLayout badPtrInts badAotInts |
	jitLayout := LLVMTargetLayout defaultNativeX86_64WithJIT.
	noJitLayout := LLVMTargetLayout defaultNativeX86_64NoJIT.

	"Fixed 0..292 offsets matching spur64_types.h"
	self assert: jitLayout offSpecialSelectorsOop equals: 56.
	self assert: jitLayout offFreeStartPtr equals: 64.
	self assert: jitLayout offScavengeThreshPtr equals: 72.
	self assert: jitLayout offArgumentCountPtr equals: 80.
	self assert: jitLayout offSpaceMaskToUse equals: 88.
	self assert: jitLayout offOldSpaceMask equals: 96.
	self assert: jitLayout offNewSpaceMask equals: 104.
	self assert: jitLayout offNewSpaceStart equals: 112.
	self assert: jitLayout offPermSpaceStart equals: 120.
	self assert: jitLayout offPrimFullClosureValue equals: 128.
	self assert: jitLayout offPrimClass equals: 136.
	self assert: jitLayout offPrimIdentical equals: 144.
	self assert: jitLayout offPrimNew equals: 152.
	self assert: jitLayout offPrimAt equals: 160.
	self assert: jitLayout offPrimStringAt equals: 168.
	self assert: jitLayout offPrimAtPut equals: 176.
	self assert: jitLayout offPrimStringAtPut equals: 184.
	self assert: jitLayout offPointHeader equals: 232.
	self assert: jitLayout offPrimMakePoint equals: 240.
	self assert: jitLayout offPrimSize equals: 248.
	self assert: jitLayout offPrimNewWithArg equals: 256.
	self assert: jitLayout offPrimIdHash equals: 264.
	self assert: jitLayout offPrimFullClosureValueNoCS equals: 272.
	self assert: jitLayout offAssocClassIdx equals: 284.
	self assert: jitLayout offCleanClosureClassIdx equals: 288.

	"Tail offsets derived from offAotSelFlagsPtr (468 with JIT, 348 without JIT)"
	self assert: jitLayout offPrimBitXor equals: 472.
	self assert: jitLayout offPrimAsFloat equals: 480.
	self assert: jitLayout offPrimSmallFloatSqrt equals: 488.
	self assert: jitLayout offPrimIntegerAt equals: 496.
	self assert: jitLayout offPrimIntegerAtPut equals: 504.

	self assert: noJitLayout offPrimBitXor equals: 352.
	self assert: noJitLayout offPrimAsFloat equals: 360.
	self assert: noJitLayout offPrimSmallFloatSqrt equals: 368.
	self assert: noJitLayout offPrimIntegerAt equals: 376.
	self assert: noJitLayout offPrimIntegerAtPut equals: 384.

	"FNV-1a struct hash matches llvmir_orc_abi.h LLVMIRVMLayoutInfo"
	self assert: jitLayout hotStateSize equals: 520.
	self assert: noJitLayout hotStateSize equals: 400.
	self assert: jitLayout computedLayoutHash equals: 5303477605429629362.
	self assert: noJitLayout computedLayoutHash equals: 13451777481058789818.

	"validateLiveLayout rejects non-64-bit ptrSize and hasAot = false"
	badPtrInts := #( 1 4 1 1 16r1234 520 48 64
	                 40 0 16 8 24 48
	                 192 200 208 216 224
	                 416 424 432
	                 440 444 448 456 460 464
	                 280 468 16rFFFFFFFF
	                 7 64 ).
	self
		should: [ (LLVMTargetLayout fromPrimitiveResult: { badPtrInts. #(  ) }) validateLiveLayout ]
		raise: LLVMOrcError.

	badAotInts := badPtrInts copy.
	badAotInts at: 2 put: 8.
	badAotInts at: 4 put: 0.
	self
		should: [ (LLVMTargetLayout fromPrimitiveResult: { badAotInts. #(  ) }) validateLiveLayout ]
		raise: LLVMOrcError
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testTypesExtendedPredicatesAndOrder [

	| vecF4 vecD2 vecI8 vecI32 arrI16 |
	self assert: LLVMType float isFloat.
	self deny: LLVMType float isDouble.
	self assert: LLVMType float isFloatingPoint.
	self assert: LLVMType double isDouble.
	self deny: LLVMType double isFloat.
	self assert: LLVMType double isFloatingPoint.
	self deny: LLVMType i16 isFloat.
	self deny: LLVMType i16 isDouble.

	vecF4 := LLVMType vector: LLVMType float length: 4.
	vecD2 := LLVMType vector: LLVMType double length: 2.
	vecI8 := LLVMType vector: LLVMType i8 length: 16.
	vecI32 := LLVMType vector: LLVMType i32 length: 4.
	arrI16 := LLVMType array: LLVMType i16 length: 8.

	self assert: vecF4 isVector.
	self assert: vecF4 irString equals: '<4 x float>'.
	self assert: vecF4 elementType equals: LLVMType float.
	self assert: vecF4 vectorLength equals: 4.
	self assert: vecD2 irString equals: '<2 x double>'.
	self assert: vecD2 elementType equals: LLVMType double.
	self assert: vecD2 vectorLength equals: 2.
	self assert: vecI8 irString equals: '<16 x i8>'.
	self assert: vecI32 irString equals: '<4 x i32>'.

	self assert: arrI16 isArray.
	self assert: arrI16 irString equals: '[8 x i16]'.
	self assert: arrI16 elementType equals: LLVMType i16.
	self assert: arrI16 vectorLength isNil
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testFastMathFlagsValidationRejectsPoisonUBFlags [
	"Wave 2A L1: LLVMIRBuilder fast-math allowlist permits only reassoc/contract/arcp/afn and strictly rejects fast/nnan/ninf/nsz poison-UB flags."

	| mod fn entry b x y r1 r2 r3 ir |
	mod := LLVMModule named: 'fmf_val_test'.
	fn := mod
		      defineFunction: 'fmf_ops'
		      returnType: LLVMType double
		      paramTypes: { LLVMType double. LLVMType double }
		      paramNames: #( 'x' 'y' ).
	x := fn argumentAt: 1.
	y := fn argumentAt: 2.
	entry := fn appendBlock: 'entry'.
	b := LLVMIRBuilder new.
	b positionAtEnd: entry.

	r1 := b fadd: x and: y fastMath: nil.
	r2 := b fmul: r1 and: y fastMath: 'reassoc contract reassoc'.
	r3 := b fdiv: r2 and: y fastMath: 'reassoc contract arcp afn'.
	b ret: (b fsub: r3 and: x fastMath: '').

	ir := mod printIR.
	self assert: (ir includesSubstring: '= fadd double %x, %y').
	self assert: (ir includesSubstring: '= fmul reassoc contract double ').
	self assert: (ir includesSubstring: '= fdiv reassoc contract arcp afn double ').
	self assert: (ir includesSubstring: '= fsub double ').

	#( 'fast' 'nnan' 'ninf' 'nsz' 'reassoc fast' 'contract nnan' 'reassoc ninf' 'contract nsz' 'bogus' ) do: [ :badFlags |
		self
			should: [ b fadd: x and: y fastMath: badFlags ]
			raise: Error ].
	self
		should: [ b fadd: x and: y fastMath: 42 ]
		raise: Error
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testMaskedLoadStoreAndSimdPragmas [

	| mod fn b p m vecTy loaded ir cls cm hints |
	mod := LLVMModule named: 'masked_simd_test'.
	vecTy := LLVMType vector: LLVMType i8 length: 16.
	fn := mod
		      defineFunction: 'masked_copy'
		      returnType: LLVMType void
		      paramTypes: {
				      LLVMType ptr.
				      (LLVMType vector: LLVMType i1 length: 16) }
		      paramNames: #( 'p' 'mask' ).
	p := fn argumentAt: 1.
	m := fn argumentAt: 2.
	b := LLVMIRBuilder new.
	b positionAtEnd: (fn appendBlock: 'entry').
	loaded := b maskedLoad: p type: vecTy align: 1 mask: m passThru: nil.
	b maskedStore: p value: loaded align: 1 mask: m.
	b retVoid.
	ir := mod printIR.
	self assert: (ir includesSubstring: 'declare <16 x i8> @llvm.masked.load.v16i8.p0(ptr, <16 x i1>, <16 x i8>)').
	self assert: (ir includesSubstring: 'declare void @llvm.masked.store.v16i8.p0(<16 x i8>, ptr, <16 x i1>)').
	self assert: (ir includesSubstring: '@llvm.masked.load.v16i8.p0(ptr align 1 %p').
	self assert: (ir includesSubstring: '@llvm.masked.store.v16i8.p0(<16 x i8> %mload').

	cls := Object newAnonymousSubclass.
	cm := LLVMCompiler
		      compile: 'simdKernel
	<simd: #v16u8>
	<llvmIntrinsic: #shufflevector>
	<llvmIntrinsic: #maskedTail>
	^ 1'
		      in: cls.
	hints := LLVMAOTPragmaPlugin aotHintsForMethod: cm.
	self assert: (hints at: #simd) equals: #v16u8.
	self assert: (hints at: #intrinsics) equals: #( #shufflevector #maskedTail ).
	self
		should: [
			LLVMCompiler
				compile: 'badSimd
	<simd: #v99u8>
	^ 1'
				in: cls ]
		raise: Error
]

{ #category : 'tests' }
LLVMIRBuilderTest >> testFrontendPerfPackInboundsNuwDisjointNoWrapAndUsubSat64 [

	| mod fn b p x y i32Val g1 g2 g3 g4 gNeg1 gNeg2 sh1 sh2 sh3 sub1 or1 us1 us2 ir mod32 fn32 b32 p32 |
	mod := LLVMModule named: 'perf_pack_builder_test'.
	fn := mod
		      defineFunction: 'perf_pack_ops'
		      returnType: LLVMType i64
		      paramTypes: {
				      LLVMType ptr.
				      LLVMType i64.
				      LLVMType i64.
				      LLVMType i32 }
		      paramNames: #( 'p' 'x' 'y' 'w' ).
	p := fn argumentAt: 1.
	x := fn argumentAt: 2.
	y := fn argumentAt: 3.
	i32Val := fn argumentAt: 4.
	b := LLVMIRBuilder new.
	b positionAtEnd: (fn appendBlock: 'entry').

	g1 := b gepI8InboundsNuw: p offset: 8.
	g2 := b gepI8InboundsNuw: g1 offset: x.
	g3 := b gepTypedInboundsNuw: LLVMType i32 ptr: g2 index: 0.
	g4 := b gepTypedInboundsNuw: LLVMType double ptr: g3 index: y.
	gNeg1 := b gepI8: p offset: -8.
	gNeg2 := b gepTyped: LLVMType i64 ptr: gNeg1 index: -1.

	sh1 := b shlNuwNsw: x by: (LLVMValue i64: 3).
	sh2 := b shlNuw: y by: (LLVMValue i64: 1).
	sh3 := b shlNsw: sh1 by: (LLVMValue i64: 1).
	sub1 := b subNuwNsw: sh2 and: (LLVMValue i64: 0).
	or1 := b orDisjoint: sh3 and: (LLVMValue i64: 1).
	us1 := b usubSat64: or1 and: sub1.
	us2 := b usubSat64: us1 and: (LLVMValue i64: 7).
	b store: us2 to: g4 align: 8.
	b ret: (b ptrToInt: gNeg2 type: LLVMType i64).

	ir := mod printIR.
	self assert: (ir includesSubstring: '= getelementptr inbounds nuw i8, ptr %p, i64 8').
	self assert: (ir includesSubstring: '= getelementptr inbounds nuw i8, ptr ' , g1 irOperand , ', i64 %x').
	self assert: (ir includesSubstring: '= getelementptr inbounds nuw i32, ptr ' , g2 irOperand , ', i64 0').
	self assert: (ir includesSubstring: '= getelementptr inbounds nuw double, ptr ' , g3 irOperand , ', i64 %y').
	self assert: (ir includesSubstring: '= getelementptr inbounds i8, ptr %p, i64 -8').
	self assert: (ir includesSubstring: '= getelementptr inbounds i64, ptr ' , gNeg1 irOperand , ', i64 -1').
	self assert: (ir includesSubstring: '= shl nuw nsw i64 %x, 3').
	self assert: (ir includesSubstring: '= shl nuw i64 %y, 1').
	self assert: (ir includesSubstring: '= shl nsw i64 ').
	self assert: (ir includesSubstring: '= sub nuw nsw i64 ').
	self assert: (ir includesSubstring: '= or disjoint i64 ').
	self assert: (ir includesSubstring: 'declare i64 @llvm.usub.sat.i64(i64, i64)').
	self assert: (ir includesSubstring: '= call i64 @llvm.usub.sat.i64(i64 ').
	self assert: (mod declarations select: [ :d | d includesSubstring: '@llvm.usub.sat.i64' ]) size equals: 1.

	"Strict operand & negative-offset validation"
	self should: [ b gepI8InboundsNuw: nil offset: 8 ] raise: Error.
	self should: [ b gepI8InboundsNuw: x offset: 8 ] raise: Error.
	self should: [ b gepI8InboundsNuw: p offset: -1 ] raise: Error.
	self should: [ b gepI8InboundsNuw: p offset: (LLVMValue i64: -8) ] raise: Error.
	self should: [ b gepI8InboundsNuw: p offset: (LLVMValue f64: 1.0) ] raise: Error.
	self should: [ b gepTypedInboundsNuw: nil ptr: p index: 0 ] raise: Error.
	self should: [ b gepTypedInboundsNuw: LLVMType i32 ptr: x index: 0 ] raise: Error.
	self should: [ b gepTypedInboundsNuw: LLVMType i32 ptr: p index: -1 ] raise: Error.
	self should: [ b gepTypedInboundsNuw: LLVMType i32 ptr: p index: (LLVMValue i64: -1) ] raise: Error.
	self should: [ b orDisjoint: x and: i32Val ] raise: Error.
	self should: [ b orDisjoint: (LLVMValue f64: 1.0) and: (LLVMValue f64: 2.0) ] raise: Error.
	self should: [ b orDisjoint: p and: p ] raise: Error.
	self should: [ b usubSat64: i32Val and: x ] raise: Error.
	self should: [ b usubSat64: x and: i32Val ] raise: Error.
	self should: [ b usubSat64: nil and: x ] raise: Error.

	"address32 mode compatibility"
	mod32 := LLVMModule named: 'perf_pack_addr32'.
	fn32 := mod32
		        defineFunction: 'addr32_gep'
		        returnType: LLVMType ptr
		        paramTypes: { LLVMType ptr. LLVMType i64 }
		        paramNames: #( 'p' 'idx' ).
	p32 := fn32 argumentAt: 1.
	b32 := LLVMIRBuilder new
		       address32: true;
		       yourself.
	b32 positionAtEnd: (fn32 appendBlock: 'entry').
	b32 ret: (b32 gepTypedInboundsNuw: LLVMType i32 ptr: (b32 gepI8InboundsNuw: p32 offset: 8) index: (fn32 argumentAt: 2)).
	self assert: (mod32 printIR includesSubstring: 'getelementptr inbounds nuw i8, ptr %p, i64 8').
	self should: [ b32 gepI8InboundsNuw: p32 offset: -4 ] raise: Error
]

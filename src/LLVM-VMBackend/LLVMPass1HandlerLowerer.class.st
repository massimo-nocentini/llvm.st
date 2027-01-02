"
CFG-aware Pass 1 native threaded-interpreter bytecode handler lowerer for Pharo Spur64.

Lowers a single canonical LLVM IR bytecode function (`LLVMCanonicalFunction`) from
`canonical.ll` into a specialized State-0 (`s0`) or State-1 (`s1`) `ghccc` + `musttail`
handler (`@vm_h_<opcode>_<bc_name>_s{0,1}`), porting `emit_dispatch`, `emit_tail_call`,
and `lower_handler` from the former Python tool `lower_pass1.py`.
"
Class {
	#name : 'LLVMPass1HandlerLowerer',
	#superclass : 'LLVMNativeFunctionLowerer',
	#instVars : [
		'handlerName',
		'immVal',
		'opcode',
		'jit'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'emitting' }
LLVMPass1HandlerLowerer class >> emitDispatchInto: outLines tg: tg ip: ipVar sp: spVar fp: fpVar tos: tosVar method: mVar outTos: outTosInteger [

	| tbl b b64 slot fn res tosArg |
	tbl := outTosInteger = 1
		       ifTrue: [ '@vm_dispatch_s1' ]
		       ifFalse: [ '@vm_dispatch_s0' ].
	b := tg next: 'bc'.
	b64 := tg next: 'bcidx'.
	slot := tg next: 'slot'.
	fn := tg next: 'fn'.
	res := tg next: 'res'.
	outLines add: '  ' , b , ' = load i8, ptr ' , ipVar , ', align 1'.
	outLines add: '  ' , b64 , ' = zext i8 ' , b , ' to i64'.
	outLines add: '  ' , slot , ' = getelementptr inbounds [256 x ptr], ptr ' , tbl , ', i64 0, i64 ' , b64.
	outLines add: '  ' , fn , ' = load ptr, ptr ' , slot , ', align 8'.
	tosArg := outTosInteger = 1
		          ifTrue: [ tosVar ]
		          ifFalse: [ 'poison' ].
	outLines add:
		'  ' , res , ' = musttail call ghccc i64 ' , fn , '(ptr %vm, ptr ' , ipVar , ', ptr ' , spVar
		, ', ptr ' , fpVar , ', i64 ' , tosArg , ', i64 ' , mVar , ')'.
	outLines add: '  ret i64 ' , res
]

{ #category : 'emitting' }
LLVMPass1HandlerLowerer class >> emitTailCallInto: outLines tg: tg target: targetString ip: ipVar sp: spVar fp: fpVar tos: tosVar method: mVar [

	| res |
	res := tg next: 'tc'.
	outLines add:
		'  ' , res , ' = musttail call ghccc i64 ' , targetString , '(ptr %vm, ptr ' , ipVar , ', ptr '
		, spVar , ', ptr ' , fpVar , ', i64 ' , tosVar , ', i64 ' , mVar , ')'.
	outLines add: '  ret i64 ' , res
]

{ #category : 'lowering' }
LLVMPass1HandlerLowerer class >> lowerHandlerNamed: fnName function: aCanonicalFunction profMap: aProfDictionary inTos: inTosInteger immVal: immValInteger opcode: opcodeInteger jit: jitBoolean [

	^ self new
		  handlerName: fnName;
		  canonicalFunction: aCanonicalFunction;
		  profMap: aProfDictionary;
		  inTos: inTosInteger;
		  immVal: immValInteger;
		  opcode: opcodeInteger;
		  jit: jitBoolean;
		  lower
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitBranchTargetDelta: deltaExpr length: blenString hint: hintString [

	| d64 step ipNew |
	d64 := tg next: 'd64'.
	step := tg next: 'step'.
	ipNew := tg next: hintString.
	bLines add: '  ' , d64 , ' = sext i32 ' , deltaExpr , ' to i64'.
	bLines add: '  ' , step , ' = add i64 ' , d64 , ', ' , blenString.
	bLines add: '  ' , ipNew , ' = getelementptr inbounds i8, ptr %ip, i64 ' , step.
	^ ipNew
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitCallerIpArgs: args lengthAt: anInteger [

	^ self emitLastByteIp: (args at: anInteger) hint: 'cip'
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitCurIp [

	^ '%ip'
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitDispatchIp: ipVar [
	"Go on at ipVar with the present stack."

	self
		emitDispatchIp: ipVar
		sp: curSp
		fp: '%fp'
		tos: curTos
		method: '%method'
		outTos: (hasTos
				 ifTrue: [ 1 ]
				 ifFalse: [ 0 ])
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitDispatchIp: ipVar sp: spVar fp: fpVar tos: tosVar method: mVar outTos: outTosInteger [

	self class
		emitDispatchInto: bLines
		tg: tg
		ip: ipVar
		sp: spVar
		fp: fpVar
		tos: tosVar
		method: mVar
		outTos: outTosInteger
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitEmptyTosDispatchIp: ipVar sp: spVar [

	self
		emitDispatchIp: ipVar
		sp: spVar
		fp: '%fp'
		tos: '0'
		method: '%method'
		outTos: 0
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitFallthroughArgs: args sp: spVar [

	| ipNext |
	ipNext := tg next: 'ipf'.
	bLines add: '  ' , ipNext , ' = getelementptr inbounds i8, ptr %ip, i64 ' , args third.
	self emitEmptyTosDispatchIp: ipNext sp: spVar
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitLastByteIp: blenString hint: hintString [
	"The ip of the last byte of a bytecode of blenString bytes."

	| ipNew |
	blenString = '1' ifTrue: [ ^ '%ip' ].
	ipNew := tg next: hintString.
	bLines add:
		'  ' , ipNew , ' = getelementptr inbounds i8, ptr %ip, i64 '
		, (blenString asInteger - 1) printString.
	^ ipNew
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitTailCallTarget: targetString ip: ipVar sp: spVar fp: fpVar tos: tosVar method: mVar [

	self class
		emitTailCallInto: bLines
		tg: tg
		target: targetString
		ip: ipVar
		sp: spVar
		fp: fpVar
		tos: tosVar
		method: mVar
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitTakenBranchArgs: args sp: spVar [

	self
		emitEmptyTosDispatchIp:
			(self emitBranchTargetDelta: args second length: args third hint: 'ipt')
		sp: spVar
]

{ #category : 'private - emitting' }
LLVMPass1HandlerLowerer >> emitThunk: aString ip: ipVar sp: spVar tos: tosVar [

	self
		emitTailCallTarget: '@llvmir_' , aString
		ip: ipVar
		sp: spVar
		fp: '%fp'
		tos: tosVar
		method: '%method'
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> handlerName: aString [

	handlerName := aString
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> immVal: anInteger [

	immVal := anInteger
]

{ #category : 'initialization' }
LLVMPass1HandlerLowerer >> initialize [

	super initialize.
	immVal := 0.
	opcode := 0.
	jit := false.
	terminatingSet := LLVMHotStateOffsets pass1TerminatingIntrinsics
]

{ #category : 'private' }
LLVMPass1HandlerLowerer >> isAllDigits: aString [

	^ aString isNotEmpty and: [ aString allSatisfy: [ :c | c isDigit ] ]
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> jit: aBoolean [

	jit := aBoolean
]

{ #category : 'lowering' }
LLVMPass1HandlerLowerer >> lower [

	| out |
	out := self lowerBlocksWithPrefix: 'h_' , opcode printString , '_s' , inTos printString , '_'.
	out addFirst:
		'define internal ghccc i64 @' , handlerName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.
	out add: '}'.
	^ String lf join: out
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerBranchBackRelArgs: args [

	| d64 step ipNext limP lim hitEv lEv lGo spChk |
	d64 := tg next: 'd64'.
	step := tg next: 'step'.
	ipNext := tg next: 'ipn'.
	limP := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offStackLimP into: bLines.
	lim := tg next: 'lim'.
	hitEv := tg next: 'hev'.
	lEv := tg label: 'ev'.
	lGo := tg label: 'go'.
	bLines add: '  ' , d64 , ' = sext i32 ' , args first , ' to i64'.
	bLines add: '  ' , step , ' = add i64 ' , d64 , ', ' , args second.
	bLines add: '  ' , ipNext , ' = getelementptr inbounds i8, ptr %ip, i64 ' , step.
	bLines add: '  ' , lim , ' = load volatile ptr, ptr ' , limP , ', align 8'.
	hasTos
		ifTrue: [
			spChk := tg next: 'spchk'.
			bLines add: '  ' , spChk , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
			bLines add: '  ' , hitEv , ' = icmp ult ptr ' , spChk , ', ' , lim ]
		ifFalse: [ bLines add: '  ' , hitEv , ' = icmp ult ptr ' , curSp , ', ' , lim ].
	bLines add: '  br i1 ' , hitEv , ', label %' , lEv , ', label %' , lGo , ', !prof !1'.
	bLines add: lEv , ':'.
	self
		emitThunk: 'thunk_events'
		ip: ipNext
		sp: (self emitSpillTos: 'spfl')
		tos: '0'.
	bLines add: lGo , ':'.
	self emitDispatchIp: ipNext
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerNeedsWriteBarrierDst: dst args: args [

	| rcvrV hdrV valV vtag vptr lChk lDone prevLbl permS isPerm smask omask nmask nstart rm vm cOld cNew cNs hrem cUnrem a1 a2 a3 need need32 |
	rcvrV := args first.
	hdrV := args second.
	valV := args third.
	vtag := tg next: 'wbvt'.
	vptr := tg next: 'wbvp'.
	lChk := tg label: 'wbchk'.
	lDone := tg label: 'wbdone'.
	prevLbl := curExitLbl.
	bLines add: '  ' , vtag , ' = and i64 ' , valV , ', 7'.
	bLines add: '  ' , vptr , ' = icmp eq i64 ' , vtag , ', 0'.
	bLines add: '  br i1 ' , vptr , ', label %' , lChk , ', label %' , lDone , ', !prof !1'.
	bLines add: lChk , ':'.
	permS := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offPermStart into: bLines.
	isPerm := tg next: 'wbperm'.
	smask := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offSpaceMask into: bLines.
	omask := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offOldMask into: bLines.
	nmask := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offNewMask into: bLines.
	nstart := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offNewStart into: bLines.
	rm := tg next: 'wbrm'.
	vm := tg next: 'wbvm'.
	cOld := tg next: 'wbold'.
	cNew := tg next: 'wbnew'.
	cNs := tg next: 'wbns'.
	hrem := tg next: 'wbhr'.
	cUnrem := tg next: 'wbur'.
	a1 := tg next: 'wba1'.
	a2 := tg next: 'wba2'.
	a3 := tg next: 'wba3'.
	need := tg next: 'wbneed'.
	need32 := tg next: 'wbn32'.
	bLines add: '  ' , isPerm , ' = icmp uge i64 ' , rcvrV , ', ' , permS.
	bLines add: '  ' , rm , ' = and i64 ' , rcvrV , ', ' , smask.
	bLines add: '  ' , cOld , ' = icmp eq i64 ' , rm , ', ' , omask.
	bLines add: '  ' , vm , ' = and i64 ' , valV , ', ' , smask.
	bLines add: '  ' , cNew , ' = icmp eq i64 ' , vm , ', ' , nmask.
	bLines add: '  ' , cNs , ' = icmp uge i64 ' , valV , ', ' , nstart.
	bLines add: '  ' , hrem , ' = and i32 ' , hdrV , ', 536870912'.
	bLines add: '  ' , cUnrem , ' = icmp eq i32 ' , hrem , ', 0'.
	bLines add: '  ' , a1 , ' = and i1 ' , cOld , ', ' , cNew.
	bLines add: '  ' , a2 , ' = and i1 ' , a1 , ', ' , cNs.
	bLines add: '  ' , a3 , ' = and i1 ' , a2 , ', ' , cUnrem.
	bLines add: '  ' , need , ' = or i1 ' , isPerm , ', ' , a3.
	bLines add: '  ' , need32 , ' = zext i1 ' , need , ' to i32'.
	bLines add: '  br label %' , lDone.
	bLines add: lDone , ':'.
	bLines add: '  ' , dst , ' = phi i32 [ 0, %' , prevLbl , ' ], [ ' , need32 , ', %' , lChk , ' ]'.
	curExitLbl := lDone
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerReturnIsMethod: isMethodRet retVal: retVal [

	| flp fl cfp lFast lSlowBlk lSlowBase isBase sh na na64 na8 spOff newSp cipp cip newIp cmp newM |
	flp := tg next: 'flp'.
	fl := tg next: 'fl'.
	tg next: 'cfpp'.
	cfp := tg next: 'cfp'.
	lFast := tg label: 'rfast'.
	lSlowBlk := tg label: 'rsblk'.
	lSlowBase := tg label: 'rsbase'.
	bLines add: '  ' , flp , ' = getelementptr inbounds i8, ptr %fp, i64 -24'.
	bLines add: '  ' , fl , ' = load i32, ptr ' , flp , ', align 4'.
	bLines add: '  ' , cfp , ' = load ptr, ptr %fp, align 8'.
	isMethodRet ifTrue: [
		| isBlk lChkBase |
		isBlk := tg next: 'isblk'.
		bLines add: '  ' , isBlk , ' = icmp uge i32 ' , fl , ', 16777216'.
		lChkBase := tg label: 'rcbase'.
		bLines add: '  br i1 ' , isBlk , ', label %' , lSlowBlk , ', label %' , lChkBase , ', !prof !1'.
		bLines add: lSlowBlk , ':'.
		self
			emitThunk: 'thunk_return'
			ip: '%ip'
			sp: (self emitSpillTos: 'spfl')
			tos: retVal.
		bLines add: lChkBase , ':' ].
	isBase := tg next: 'isbase'.
	bLines add: '  ' , isBase , ' = icmp eq ptr ' , cfp , ', null'.
	bLines add: '  br i1 ' , isBase , ', label %' , lSlowBase , ', label %' , lFast , ', !prof !1'.
	bLines add: lSlowBase , ':'.
	self
		emitThunk: 'thunk_caller_return'
		ip: '%ip'
		sp: (self emitSpillTos: 'spfl2')
		tos: retVal.
	bLines add: lFast , ':'.
	sh := tg next: 'sh'.
	na := tg next: 'na'.
	na64 := tg next: 'na64'.
	na8 := tg next: 'na8'.
	spOff := tg next: 'spoff'.
	newSp := tg next: 'nsp'.
	cipp := tg next: 'cipp'.
	cip := tg next: 'cip'.
	newIp := tg next: 'nip'.
	cmp := tg next: 'cmp'.
	newM := tg next: 'nm'.
	bLines add: '  ' , sh , ' = lshr i32 ' , fl , ', 8'.
	bLines add: '  ' , na , ' = and i32 ' , sh , ', 255'.
	bLines add: '  ' , na64 , ' = zext i32 ' , na , ' to i64'.
	bLines add: '  ' , na8 , ' = shl i64 ' , na64 , ', 3'.
	bLines add: '  ' , spOff , ' = add i64 ' , na8 , ', 24'.
	bLines add: '  ' , newSp , ' = getelementptr inbounds i8, ptr %fp, i64 ' , spOff.
	bLines add: '  ' , cipp , ' = getelementptr inbounds i8, ptr %fp, i64 8'.
	bLines add: '  ' , cip , ' = load ptr, ptr ' , cipp , ', align 8'.
	bLines add: '  ' , newIp , ' = getelementptr inbounds i8, ptr ' , cip , ', i64 1'.
	bLines add: '  ' , cmp , ' = getelementptr inbounds i8, ptr ' , cfp , ', i64 -8'.
	bLines add: '  ' , newM , ' = load i64, ptr ' , cmp , ', align 8'.
	jit
		ifTrue: [
			self
				emitTailCallTarget: '@llvmir_jit_resume_s1'
				ip: newIp
				sp: newSp
				fp: cfp
				tos: retVal
				method: newM ]
		ifFalse: [
			self
				emitDispatchIp: newIp
				sp: newSp
				fp: cfp
				tos: retVal
				method: newM
				outTos: 1 ]
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> opcode: anInteger [

	opcode := anInteger
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> tryLowerOwnReturningIntrinsic: name dst: dst args: args [

	name = 'vm_imm_slot' ifTrue: [
		bLines add: '  ' , dst , ' = add i32 ' , immVal printString , ', 0'.
		^ true ].
	name = 'vm_imm_u8' ifTrue: [
		| p bv |
		p := tg next: 'ip'.
		bv := tg next: 'b'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %ip, i64 ' , args first.
		bLines add: '  ' , bv , ' = load i8, ptr ' , p , ', align 1'.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_imm_i8' ifTrue: [
		| p bv |
		p := tg next: 'ip'.
		bv := tg next: 'b'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %ip, i64 ' , args first.
		bLines add: '  ' , bv , ' = load i8, ptr ' , p , ', align 1'.
		bLines add: '  ' , dst , ' = sext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_get_temp' ifTrue: [
		| cval addr |
		cval := (self isAllDigits: args first)
			        ifTrue: [ args first asInteger ]
			        ifFalse: [ nil ].
		addr := self emitTempAddrFor: args first constIdx: cval.
		bLines add: '  ' , dst , ' = load i64, ptr ' , addr , ', align 8'.
		^ true ].
	name = 'vm_try_fuse_push_one_add' ifTrue: [
		hasTos
			ifTrue: [
				| p1 nb eq96 eq97 hit nb32 |
				p1 := tg next: 'fip'.
				nb := tg next: 'fnb'.
				eq96 := tg next: 'feq96'.
				eq97 := tg next: 'feq97'.
				hit := tg next: 'fhit'.
				nb32 := tg next: 'fnb32'.
				bLines add: '  ' , p1 , ' = getelementptr inbounds i8, ptr %ip, i64 1'.
				bLines add: '  ' , nb , ' = load i8, ptr ' , p1 , ', align 1'.
				bLines add: '  ' , eq96 , ' = icmp eq i8 ' , nb , ', 96'.
				bLines add: '  ' , eq97 , ' = icmp eq i8 ' , nb , ', 97'.
				bLines add: '  ' , hit , ' = or i1 ' , eq96 , ', ' , eq97.
				bLines add: '  ' , nb32 , ' = zext i8 ' , nb , ' to i32'.
				bLines add: '  ' , dst , ' = select i1 ' , hit , ', i32 ' , nb32 , ', i32 0' ]
			ifFalse: [ bLines add: '  ' , dst , ' = add i32 0, 0' ].
		^ true ].
	name = 'vm_peek_next_op' ifTrue: [
		| p1 nb |
		p1 := tg next: 'pip'.
		nb := tg next: 'pnb'.
		bLines add: '  ' , p1 , ' = getelementptr inbounds i8, ptr %ip, i64 1'.
		bLines add: '  ' , nb , ' = load i8, ptr ' , p1 , ', align 1'.
		bLines add: '  ' , dst , ' = zext i8 ' , nb , ' to i32'.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> tryLowerOwnTerminatingIntrinsic: name args: args [

	name = 'vm_dispatch_next' ifTrue: [
		| blenV ipNext |
		blenV := args first.
		(blenV beginsWith: '%') ifTrue: [
			| blen64 |
			blen64 := tg next: 'bl64'.
			bLines add: '  ' , blen64 , ' = zext i32 ' , blenV , ' to i64'.
			blenV := blen64 ].
		ipNext := tg next: 'ipn'.
		bLines add: '  ' , ipNext , ' = getelementptr inbounds i8, ptr %ip, i64 ' , blenV.
		self emitDispatchIp: ipNext.
		^ true ].
	name = 'vm_branch_rel' ifTrue: [
		self emitDispatchIp: (self emitBranchTargetDelta: args first length: args second hint: 'ipn').
		^ true ].
	name = 'vm_branch_back_rel' ifTrue: [
		self lowerBranchBackRelArgs: args.
		^ true ].
	name = 'vm_cmp_branch_or_push' ifTrue: [
		| cond32 cmpIp isT lT lF |
		self assertConsistent: hasTos not description: 'vm_cmp_branch_or_push requires flushed stack'.
		cond32 := args first.
		cmpIp := self emitLastByteIp: args second hint: 'cmpip'.
		isT := tg next: 'cmpt'.
		lT := tg label: 'ct'.
		lF := tg label: 'cf'.
		bLines add: '  ' , isT , ' = icmp ne i32 ' , cond32 , ', 0'.
		bLines add: '  br i1 ' , isT , ', label %' , lT , ', label %' , lF.
		bLines add: lT , ':'.
		self emitThunk: 'cmp_true' ip: cmpIp tos: 'poison'.
		bLines add: lF , ':'.
		self emitThunk: 'cmp_false' ip: cmpIp tos: 'poison'.
		^ true ].
	name = 'vm_return_method' ifTrue: [
		self lowerReturnIsMethod: true retVal: args first.
		^ true ].
	name = 'vm_return_block' ifTrue: [
		self lowerReturnIsMethod: false retVal: args first.
		^ true ].
	name = 'vm_cold_marry_this_context' ifTrue: [
		self emitFlush.
		self emitThunk: 'thunk_marry_this_context' ip: '%ip' tos: '0'.
		^ true ].
	name = 'vm_cold_marry_for_closure' ifTrue: [
		| nc64 |
		self emitFlush.
		nc64 := tg next: 'nc64'.
		bLines add: '  ' , nc64 , ' = zext i32 ' , args first , ' to i64'.
		self emitThunk: 'thunk_marry_for_closure' ip: '%ip' tos: nc64.
		^ true ].
	name = 'vm_cold_context_ivar' ifTrue: [
		| i64 |
		self emitFlush.
		i64 := tg next: 'ci64'.
		bLines add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64'.
		self emitThunk: 'thunk_context_ivar' ip: '%ip' tos: i64.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> tryLowerOwnVoidIntrinsic: name args: args [

	name = 'vm_set_temp' ifTrue: [
		| cval addr |
		cval := (self isAllDigits: args first)
			        ifTrue: [ args first asInteger ]
			        ifFalse: [ nil ].
		addr := self emitTempAddrFor: args first constIdx: cval.
		bLines add: '  store i64 ' , args second , ', ptr ' , addr , ', align 8'.
		^ true ].
	^ false
]

{ #category : 'private - cfg' }
LLVMPass1HandlerLowerer >> unitName [

	^ handlerName
]

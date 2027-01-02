"
What the native Pass 1 handlers and the Pass 2 stencils lower alike: the stack with its top in the tos register,
the reads of the frame, of the method and of the hot state, memory access, the eden allocation and the at cache.
"
Class {
	#name : 'LLVMNativeFunctionLowerer',
	#superclass : 'LLVMCanonicalFunctionLowerer',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitCallerIpArgs: args lengthAt: anInteger [
	"The ip of the last byte of the bytecode, which the return increments. Its length is in args."

	^ self subclassResponsibility
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitCurIp [
	"The ip of the bytecode."

	^ self subclassResponsibility
]

{ #category : 'private - stack' }
LLVMNativeFunctionLowerer >> emitDrop: countInteger [

	| rem spNew |
	rem := countInteger.
	(hasTos and: [ rem > 0 ]) ifTrue: [
		hasTos := false.
		curTos := '0'.
		rem := rem - 1 ].
	rem > 0 ifTrue: [
		spNew := tg next: 'sp'.
		bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , rem printString.
		curSp := spNew ]
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitFallthroughArgs: args sp: spVar [
	"Go on after a conditional branch with arguments args that is not taken, with an empty tos register."

	^ self subclassResponsibility
]

{ #category : 'private - stack' }
LLVMNativeFunctionLowerer >> emitFlush [

	| spNew |
	hasTos ifFalse: [ ^ self ].
	spNew := tg next: 'sp'.
	bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
	bLines add: '  store i64 ' , curTos , ', ptr ' , spNew , ', align 8'.
	curSp := spNew.
	hasTos := false.
	curTos := '0'
]

{ #category : 'private - memory' }
LLVMNativeFunctionLowerer >> emitMemPtrOop: oopV offset: offV [

	| bp ep |
	bp := tg next: 'bp'.
	ep := tg next: 'ep'.
	bLines add: '  ' , bp , ' = inttoptr i64 ' , oopV , ' to ptr'.
	bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , offV.
	^ ep
]

{ #category : 'private - stack' }
LLVMNativeFunctionLowerer >> emitPop: dst [

	| spNew |
	hasTos
		ifTrue: [
			bLines add: '  ' , dst , ' = add i64 ' , curTos , ', 0'.
			hasTos := false.
			curTos := '0' ]
		ifFalse: [
			bLines add: '  ' , dst , ' = load i64, ptr ' , curSp , ', align 8'.
			spNew := tg next: 'sp'.
			bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1'.
			curSp := spNew ]
]

{ #category : 'private - stack' }
LLVMNativeFunctionLowerer >> emitPush: valString [

	| spNew |
	hasTos ifTrue: [
		spNew := tg next: 'sp'.
		bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
		bLines add: '  store i64 ' , curTos , ', ptr ' , spNew , ', align 8'.
		curSp := spNew ].
	curTos := valString.
	hasTos := true
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitSpWithoutTop: hintString [
	"The sp after dropping the top, which takes no step when the top is in tos. The state does not change."

	| spNew |
	hasTos ifTrue: [ ^ curSp ].
	spNew := tg next: hintString.
	bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1'.
	^ spNew
]

{ #category : 'private - memory' }
LLVMNativeFunctionLowerer >> emitSpecialSelectorSlot: idxExpr offset: anInteger [

	"The special selectors array holds a selector and its number of arguments for each index."

	| sels spP i64 i16 off ep |
	sels := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offSplSels into: bLines.
	spP := tg next: 'splp'.
	i64 := tg next: 'spli'.
	i16 := tg next: 'spl16'.
	off := tg next: 'sploff'.
	ep := tg next: 'splep'.
	bLines add: '  ' , spP , ' = inttoptr i64 ' , sels , ' to ptr'.
	bLines add: '  ' , i64 , ' = zext i32 ' , idxExpr , ' to i64'.
	bLines add: '  ' , i16 , ' = shl i64 ' , i64 , ', 4'.
	bLines add: '  ' , off , ' = add i64 ' , i16 , ', ' , anInteger printString.
	bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , spP , ', i64 ' , off.
	^ ep
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitSpillTos: hintString [
	"Store tos on the stack for a side exit and answer the sp to leave with. The state does not change."

	| spNew |
	hasTos ifFalse: [ ^ curSp ].
	spNew := tg next: hintString.
	bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
	bLines add: '  store i64 ' , curTos , ', ptr ' , spNew , ', align 8'.
	^ spNew
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitStateThunk: aString [
	"Leave the bytecode, with nothing done, to the thunk for the present state of the tos register."

	| ip |
	ip := self emitCurIp.
	hasTos
		ifTrue: [ self emitThunk: aString , '_s1' ip: ip tos: curTos ]
		ifFalse: [ self emitThunk: aString , '_s0' ip: ip tos: '0' ]
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitStoreArgumentCount: nargsExpr [

	| acp na64 |
	acp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offArgcP into: bLines.
	na64 := tg next: 'na64'.
	bLines add: '  ' , na64 , ' = zext i32 ' , nargsExpr , ' to i64'.
	bLines add: '  store i64 ' , na64 , ', ptr ' , acp , ', align 8'
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitTakenBranchArgs: args sp: spVar [
	"Take a conditional branch with arguments args, with an empty tos register."

	^ self subclassResponsibility
]

{ #category : 'private - stack' }
LLVMNativeFunctionLowerer >> emitTempAddrFor: idxExpr constIdx: constIdxOrNil [
	"Compute frame slot address for argument/temporary `idxExpr` (`constIdxOrNil` when constant integer)."

	| pNa na8 na32 idxVal isArg na64 idx64 diff diff8 offArg offTmp offSel addr |
	pNa := tg next: 'pna'.
	na8 := tg next: 'na8'.
	na32 := tg next: 'na32'.
	bLines add: '  ' , pNa , ' = getelementptr inbounds i8, ptr %fp, i64 -23'.
	bLines add: '  ' , na8 , ' = load i8, ptr ' , pNa , ', align 1'.
	bLines add: '  ' , na32 , ' = zext i8 ' , na8 , ' to i32'.
	idxVal := constIdxOrNil
		          ifNotNil: [ constIdxOrNil printString ]
		          ifNil: [ idxExpr ].
	isArg := tg next: 'isarg'.
	na64 := tg next: 'na64'.
	idx64 := tg next: 'i64'.
	diff := tg next: 'diff'.
	diff8 := tg next: 'diff8'.
	offArg := tg next: 'offa'.
	offTmp := tg next: 'offt'.
	offSel := tg next: 'offs'.
	addr := tg next: 'taddr'.
	bLines add: '  ' , isArg , ' = icmp ult i32 ' , idxVal , ', ' , na32.
	bLines add: '  ' , na64 , ' = zext i32 ' , na32 , ' to i64'.
	constIdxOrNil
		ifNotNil: [ bLines add: '  ' , diff , ' = sub i64 ' , na64 , ', ' , constIdxOrNil printString ]
		ifNil: [
			bLines add: '  ' , idx64 , ' = zext i32 ' , idxExpr , ' to i64'.
			bLines add: '  ' , diff , ' = sub i64 ' , na64 , ', ' , idx64 ].
	bLines add: '  ' , diff8 , ' = shl i64 ' , diff , ', 3'.
	bLines add: '  ' , offArg , ' = add i64 ' , diff8 , ', 8'.
	bLines add: '  ' , offTmp , ' = add i64 ' , diff8 , ', -40'.
	bLines add: '  ' , offSel , ' = select i1 ' , isArg , ', i64 ' , offArg , ', i64 ' , offTmp.
	bLines add: '  ' , addr , ' = getelementptr inbounds i8, ptr %fp, i64 ' , offSel.
	^ addr
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitThunk: aString ip: ipVar sp: spVar tos: tosVar [
	"Tail call the shared code named aString."

	^ self subclassResponsibility
]

{ #category : 'private - emitting' }
LLVMNativeFunctionLowerer >> emitThunk: aString ip: ipVar tos: tosVar [

	self emitThunk: aString ip: ipVar sp: curSp tos: tosVar
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> lowerAllocEdenTryDst: dst args: args [

	| bytesV headV fsp stp fs st nfs chk ok lOk lDone prevLbl |
	bytesV := args first.
	headV := args second.
	fsp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offFreeStartP into: bLines.
	stp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offScavThrP into: bLines.
	fs := tg next: 'fs'.
	st := tg next: 'st'.
	nfs := tg next: 'nfs'.
	chk := tg next: 'chk'.
	ok := tg next: 'ok'.
	lOk := tg label: 'allocok'.
	lDone := tg label: 'allocdone'.
	prevLbl := curExitLbl.
	bLines add: '  ' , fs , ' = load i64, ptr ' , fsp , ', align 8'.
	bLines add: '  ' , st , ' = load i64, ptr ' , stp , ', align 8'.
	bLines add: '  ' , nfs , ' = add i64 ' , fs , ', ' , bytesV.
	headV ~= '0'
		ifTrue: [ bLines add: '  ' , chk , ' = add i64 ' , nfs , ', ' , headV ]
		ifFalse: [ chk := nfs ].
	bLines add: '  ' , ok , ' = icmp ule i64 ' , chk , ', ' , st.
	bLines add: '  br i1 ' , ok , ', label %' , lOk , ', label %' , lDone , ', !prof !0'.
	bLines add: lOk , ':'.
	bLines add: '  store i64 ' , nfs , ', ptr ' , fsp , ', align 8'.
	bLines add: '  br label %' , lDone.
	bLines add: lDone , ':'.
	bLines add: '  ' , dst , ' = phi i64 [ ' , fs , ', %' , lOk , ' ], [ 0, %' , prevLbl , ' ]'.
	curExitLbl := lDone
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> lowerAtCacheEntryDst: dst args: args [

	| rcvrV isPutS acBase rsh ix boff boff2 |
	rcvrV := args first.
	isPutS := args second.
	acBase := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offAc into: bLines.
	rsh := tg next: 'acsh'.
	ix := tg next: 'acix'.
	boff := tg next: 'acbo'.
	bLines add: '  ' , rsh , ' = lshr i64 ' , rcvrV , ', 1'.
	bLines add: '  ' , ix , ' = and i64 ' , rsh , ', 252'.
	bLines add: '  ' , boff , ' = shl i64 ' , ix , ', 3'.
	isPutS = '1'
		ifTrue: [
			boff2 := tg next: 'acbo2'.
			bLines add: '  ' , boff2 , ' = add i64 ' , boff , ', 2048'.
			bLines add: '  ' , dst , ' = getelementptr inbounds i8, ptr ' , acBase , ', i64 ' , boff2 ]
		ifFalse: [
			bLines add: '  ' , dst , ' = getelementptr inbounds i8, ptr ' , acBase , ', i64 ' , boff ]
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> lowerBranchIfBoolean: isTrueBranch args: args [

	| cond wantOff otherOff wantV otherV eqWant lTake lChk2 lFall lMbb eqOther |
	cond := args first.
	wantOff := isTrueBranch
		           ifTrue: [ LLVMHotStateOffsets offTrue ]
		           ifFalse: [ LLVMHotStateOffsets offFalse ].
	otherOff := isTrueBranch
		            ifTrue: [ LLVMHotStateOffsets offFalse ]
		            ifFalse: [ LLVMHotStateOffsets offTrue ].
	wantV := tg emitLoadVmFieldType: 'i64' offset: wantOff into: bLines.
	otherV := tg emitLoadVmFieldType: 'i64' offset: otherOff into: bLines.
	eqWant := tg next: 'eqw'.
	lTake := tg label: 'take'.
	lChk2 := tg label: 'chk2'.
	lFall := tg label: 'fall'.
	lMbb := tg label: 'mbb'.
	bLines add: '  ' , eqWant , ' = icmp eq i64 ' , cond , ', ' , wantV.
	bLines add: '  br i1 ' , eqWant , ', label %' , lTake , ', label %' , lChk2.
	bLines add: lTake , ':'.
	self emitTakenBranchArgs: args sp: (self emitSpWithoutTop: 'spdrop').

	bLines add: lChk2 , ':'.
	eqOther := tg next: 'eqo'.
	bLines add: '  ' , eqOther , ' = icmp eq i64 ' , cond , ', ' , otherV.
	bLines add: '  br i1 ' , eqOther , ', label %' , lFall , ', label %' , lMbb , ', !prof !0'.
	bLines add: lFall , ':'.
	self emitFallthroughArgs: args sp: (self emitSpWithoutTop: 'spdrop2').

	"Neither true nor false: #mustBeBoolean, with the stack untouched."
	bLines add: lMbb , ':'.
	self emitStateThunk: 'thunk_generic'
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> lowerNeedsWriteBarrierDst: dst args: args [

	^ self subclassResponsibility
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> lowerReturningIntrinsic: name dst: dst args: args [

	(self tryLowerFrameOrStackIntrinsic: name dst: dst args: args) ifTrue: [ ^ self ].
	(self tryLowerVmOrMemIntrinsic: name dst: dst args: args) ifTrue: [ ^ self ].
	(self tryLowerOwnReturningIntrinsic: name dst: dst args: args) ifTrue: [ ^ self ].
	((self tryLowerOwnTerminatingIntrinsic: name args: args) or: [
		 self tryLowerSharedTerminatingIntrinsic: name args: args ]) ifTrue: [
		terminated := true.
		^ self ].
	self error: 'Unhandled returning intrinsic in ' , self unitName , ': ' , name
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> lowerVoidIntrinsic: name args: args [

	(self tryLowerSharedVoidIntrinsic: name args: args) ifTrue: [ ^ self ].
	(self tryLowerOwnVoidIntrinsic: name args: args) ifTrue: [ ^ self ].
	self error: 'Unhandled void intrinsic in ' , self unitName , ': ' , name
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> tryLowerFrameOrStackIntrinsic: name dst: dst args: args [

	name = 'vm_stack_pop' ifTrue: [
		self emitPop: dst.
		^ true ].
	name = 'vm_stack_peek' ifTrue: [
		| depth |
		depth := args first asInteger.
		(hasTos and: [ depth = 0 ])
			ifTrue: [ bLines add: '  ' , dst , ' = add i64 ' , curTos , ', 0' ]
			ifFalse: [
				| memDepth p |
				memDepth := hasTos
					            ifTrue: [ depth - 1 ]
					            ifFalse: [ depth ].
				p := tg next: 'pk'.
				bLines add:
					'  ' , p , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , memDepth printString.
				bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8' ].
		^ true ].
	name = 'vm_stack_peek_dyn' ifTrue: [
		| idx64 p |
		self assertConsistent: hasTos not description: 'vm_stack_peek_dyn requires flushed stack'.
		idx64 := tg next: 'pkd'.
		p := tg next: 'pkp'.
		bLines add: '  ' , idx64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , p , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , idx64.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ true ].
	name = 'vm_get_receiver' ifTrue: [
		| p |
		p := tg next: 'rp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 -32'.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ true ].
	name = 'vm_get_method' ifTrue: [
		bLines add: '  ' , dst , ' = add i64 %method, 0'.
		^ true ].
	name = 'vm_read_method_header' ifTrue: [
		| mp hp |
		mp := tg next: 'mptr'.
		hp := tg next: 'mhp'.
		bLines add: '  ' , mp , ' = inttoptr i64 %method to ptr'.
		bLines add: '  ' , hp , ' = getelementptr inbounds i8, ptr ' , mp , ', i64 8'.
		bLines add: '  ' , dst , ' = load i64, ptr ' , hp , ', align 8'.
		^ true ].
	name = 'vm_read_literal' ifTrue: [
		| mp idx64 off off16 lp |
		mp := tg next: 'mptr'.
		idx64 := tg next: 'lidx'.
		off := tg next: 'loff'.
		off16 := tg next: 'loff16'.
		lp := tg next: 'lp'.
		bLines add: '  ' , mp , ' = inttoptr i64 %method to ptr'.
		bLines add: '  ' , idx64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , off , ' = shl i64 ' , idx64 , ', 3'.
		bLines add: '  ' , off16 , ' = add i64 ' , off , ', 16'.
		bLines add: '  ' , lp , ' = getelementptr inbounds i8, ptr ' , mp , ', i64 ' , off16.
		bLines add: '  ' , dst , ' = load i64, ptr ' , lp , ', align 8'.
		^ true ].
	name = 'vm_get_temp_dyn' ifTrue: [
		| addr |
		addr := self emitTempAddrFor: args first constIdx: nil.
		bLines add: '  ' , dst , ' = load i64, ptr ' , addr , ', align 8'.
		^ true ].
	name = 'vm_frame_has_context' ifTrue: [
		| p bv |
		p := tg next: 'hcp'.
		bv := tg next: 'hcb'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 -22'.
		bLines add: '  ' , bv , ' = load i8, ptr ' , p , ', align 1'.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_frame_context' ifTrue: [
		| p |
		p := tg next: 'ctxp'.
		bLines add: '  ' , p , ' = getelementptr inbounds i8, ptr %fp, i64 -16'.
		bLines add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8'.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> tryLowerOwnReturningIntrinsic: name dst: dst args: args [
	"Lower an intrinsic that the two passes lower differently. Answer whether name was one."

	^ self subclassResponsibility
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> tryLowerOwnTerminatingIntrinsic: name args: args [
	"Lower an intrinsic that ends the handler or stencil, in the way of this pass. Answer whether name was one."

	^ self subclassResponsibility
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> tryLowerOwnVoidIntrinsic: name args: args [
	"Lower an intrinsic that the two passes lower differently. Answer whether name was one."

	^ self subclassResponsibility
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> tryLowerSharedTerminatingIntrinsic: name args: args [

	name = 'vm_branch_if_true' ifTrue: [
		self lowerBranchIfBoolean: true args: args.
		^ true ].
	name = 'vm_branch_if_false' ifTrue: [
		self lowerBranchIfBoolean: false args: args.
		^ true ].
	name = 'vm_send_selector' ifTrue: [
		| callerIp |
		self emitFlush.
		callerIp := self emitCallerIpArgs: args lengthAt: 3.
		(#( '0' '1' '2' ) includes: args second)
			ifTrue: [ self emitThunk: 'send_' , args second ip: callerIp tos: args first ]
			ifFalse: [
				self emitStoreArgumentCount: args second.
				self emitThunk: 'send_dyn' ip: callerIp tos: args first ].
		^ true ].
	name = 'vm_send_super' ifTrue: [
		| callerIp stp st64 |
		self emitFlush.
		callerIp := self emitCallerIpArgs: args lengthAt: 4.
		self emitStoreArgumentCount: args third.
		stp := tg next: 'stgp'.
		st64 := tg next: 'stg64'.
		bLines add:
			'  ' , stp , ' = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offOutTos printString.
		bLines add: '  ' , st64 , ' = zext i32 ' , args second , ' to i64'.
		bLines add: '  store i64 ' , st64 , ', ptr ' , stp , ', align 8'.
		self emitThunk: 'send_super' ip: callerIp tos: args first.
		^ true ].
	name = 'vm_send_closure_value' ifTrue: [
		self emitFlush.
		self
			emitThunk: 'closure_' , args first
			ip: (self emitCallerIpArgs: #( '1' ) lengthAt: 1)
			tos: '0'.
		^ true ].
	name = 'vm_cold_generic' ifTrue: [
		self emitStateThunk: 'thunk_generic'.
		^ true ].
	name = 'vm_cold_arith_mixed' ifTrue: [
		self emitStateThunk: 'thunk_arith_mixed'.
		^ true ].
	name = 'vm_cold_float_box' ifTrue: [
		| ip bits |
		self assertConsistent: hasTos not description: 'vm_cold_float_box requires flushed stack'.
		ip := self emitCurIp.
		bits := tg next: 'fbits'.
		bLines add: '  ' , bits , ' = bitcast double ' , args first , ' to i64'.
		self emitThunk: 'thunk_float_box' ip: ip tos: bits.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> tryLowerSharedVoidIntrinsic: name args: args [

	name = 'vm_stack_push' ifTrue: [
		self emitPush: args first.
		^ true ].
	name = 'vm_stack_replace_top' ifTrue: [
		hasTos
			ifTrue: [ curTos := args first ]
			ifFalse: [
				| spNew |
				spNew := tg next: 'sp'.
				bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1'.
				curSp := spNew.
				curTos := args first.
				hasTos := true ].
		^ true ].
	name = 'vm_stack_drop' ifTrue: [
		self emitDrop: args first asInteger.
		^ true ].
	name = 'vm_stack_drop_dyn' ifTrue: [
		| cnt64 spNew |
		self assertConsistent: hasTos not description: 'vm_stack_drop_dyn requires flushed stack'.
		cnt64 := tg next: 'drpc'.
		spNew := tg next: 'sp'.
		bLines add: '  ' , cnt64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , cnt64.
		curSp := spNew.
		^ true ].
	name = 'vm_stack_flush' ifTrue: [
		self emitFlush.
		^ true ].
	name = 'vm_set_temp_dyn' ifTrue: [
		| addr |
		addr := self emitTempAddrFor: args first constIdx: nil.
		bLines add: '  store i64 ' , args second , ', ptr ' , addr , ', align 8'.
		^ true ].
	name = 'vm_mem_stq' ifTrue: [
		| ep |
		ep := self emitMemPtrOop: args first offset: args second.
		bLines add: '  store i64 ' , args third , ', ptr ' , ep , ', align 8'.
		^ true ].
	name = 'vm_mem_stb' ifTrue: [
		| ep b8 |
		ep := self emitMemPtrOop: args first offset: args second.
		b8 := tg next: 'b8'.
		bLines add: '  ' , b8 , ' = trunc i32 ' , args third , ' to i8'.
		bLines add: '  store i8 ' , b8 , ', ptr ' , ep , ', align 1'.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMNativeFunctionLowerer >> tryLowerVmOrMemIntrinsic: name dst: dst args: args [

	name = 'vm_nil' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offNil dst: dst into: bLines.
		^ true ].
	name = 'vm_true' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offTrue dst: dst into: bLines.
		^ true ].
	name = 'vm_false' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offFalse dst: dst into: bLines.
		^ true ].
	name = 'vm_hidden_roots' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offHiddenRoots dst: dst into: bLines.
		^ true ].
	name = 'vm_special_selector' ifTrue: [
		| ep |
		ep := self emitSpecialSelectorSlot: args first offset: 8.
		bLines add: '  ' , dst , ' = load i64, ptr ' , ep , ', align 8'.
		^ true ].
	name = 'vm_special_nargs' ifTrue: [
		| ep val sh |
		ep := self emitSpecialSelectorSlot: args first offset: 16.
		val := tg next: 'splv'.
		sh := tg next: 'splsh'.
		bLines add: '  ' , val , ' = load i64, ptr ' , ep , ', align 8'.
		bLines add: '  ' , sh , ' = lshr i64 ' , val , ', 3'.
		bLines add: '  ' , dst , ' = trunc i64 ' , sh , ' to i32'.
		^ true ].
	name = 'vm_at_cache_entry' ifTrue: [
		self lowerAtCacheEntryDst: dst args: args.
		^ true ].
	name = 'vm_needs_write_barrier' ifTrue: [
		self lowerNeedsWriteBarrierDst: dst args: args.
		^ true ].
	name = 'vm_point_header' ifTrue: [
		tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offPointHdr dst: dst into: bLines.
		^ true ].
	name = 'vm_alloc_eden_try' ifTrue: [
		self lowerAllocEdenTryDst: dst args: args.
		^ true ].
	name = 'vm_mem_ldq' ifTrue: [
		| ep |
		ep := self emitMemPtrOop: args first offset: args second.
		bLines add: '  ' , dst , ' = load i64, ptr ' , ep , ', align 8'.
		^ true ].
	name = 'vm_mem_ldw' ifTrue: [
		| ep |
		ep := self emitMemPtrOop: args first offset: args second.
		bLines add: '  ' , dst , ' = load i32, ptr ' , ep , ', align 4'.
		^ true ].
	name = 'vm_mem_ldbu' ifTrue: [
		| ep bv |
		ep := self emitMemPtrOop: args first offset: args second.
		bv := tg next: 'bv'.
		bLines add: '  ' , bv , ' = load i8, ptr ' , ep , ', align 1'.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_has_tos' ifTrue: [
		bLines add:
			'  ' , dst , ' = add i32 ' , (hasTos
				 ifTrue: [ '1' ]
				 ifFalse: [ '0' ]) , ', 0'.
		^ true ].
	^ false
]

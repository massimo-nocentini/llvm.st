"
CFG-aware Pass 1 native threaded-interpreter bytecode handler lowerer for Pharo Spur64.

Lowers a single canonical LLVM IR bytecode function (`LLVMCanonicalFunction`) from
`canonical.ll` into a specialized State-0 (`s0`) or State-1 (`s1`) `ghccc` + `musttail`
handler (`@vm_h_<opcode>_<bc_name>_s{0,1}`), porting `emit_dispatch`, `emit_tail_call`,
and `lower_handler` from the former Python tool `lower_pass1.py`.
"
Class {
	#name : 'LLVMPass1HandlerLowerer',
	#superclass : 'Object',
	#instVars : [
		'handlerName',
		'canonicalFunction',
		'profMap',
		'inTos',
		'immVal',
		'opcode',
		'jit',
		'prefix',
		'tg',
		'terminatingSet',
		'reachable',
		'blockInTos',
		'predsMap',
		'blockExitState',
		'blockSpPhi',
		'blockTosPhi',
		'emittedBlocks',
		'curSp',
		'curTos',
		'hasTos',
		'curExitLbl',
		'bLines',
		'terminated'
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

{ #category : 'private - cfg' }
LLVMPass1HandlerLowerer >> assertConsistent: aBoolean description: aString [

	aBoolean ifFalse: [ self error: handlerName , ': ' , aString ]
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> canonicalFunction: aCanonicalFunction [

	canonicalFunction := aCanonicalFunction
]

{ #category : 'private - cfg' }
LLVMPass1HandlerLowerer >> computeReachabilityAndTos [

	| blockMap entryLbl worklist |
	blockMap := canonicalFunction blockMap.
	entryLbl := canonicalFunction blocks first label.
	reachable := Set new.
	blockInTos := Dictionary new.
	blockInTos at: entryLbl put: inTos = 1.
	predsMap := Dictionary new.
	canonicalFunction blocks do: [ :b |
		predsMap at: b label put: OrderedCollection new ].

	worklist := OrderedCollection with: entryLbl.
	[ worklist isNotEmpty ] whileTrue: [
		| lbl |
		lbl := worklist removeFirst.
		(reachable includes: lbl) ifFalse: [
			| b succInfo succs outTos |
			reachable add: lbl.
			b := blockMap at: lbl.
			succInfo := LLVMCanonicalModule
				            blockSuccessorsForLines: b lines
				            terminatingSet: terminatingSet.
			succs := succInfo at: 2.
			outTos := LLVMCanonicalModule
				          simulateBlockTosForLines: b lines
				          inHasTos: (blockInTos at: lbl)
				          terminatingSet: terminatingSet.
			succs do: [ :s |
				| preds |
				preds := predsMap at: s.
				(preds includes: lbl) ifFalse: [ preds add: lbl ].
				(blockInTos includesKey: s)
					ifFalse: [ blockInTos at: s put: outTos ]
					ifTrue: [
						self
							assertConsistent: (blockInTos at: s) == outTos
							description: 'inconsistent TOS state at block ' , s , ': '
								, (blockInTos at: s) printString , ' vs ' , outTos printString ].
				(reachable includes: s) ifFalse: [ worklist add: s ] ] ] ]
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

{ #category : 'private - stack' }
LLVMPass1HandlerLowerer >> emitDrop: countInteger [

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

{ #category : 'private - stack' }
LLVMPass1HandlerLowerer >> emitFlush [

	| spNew |
	hasTos ifFalse: [ ^ self ].
	spNew := tg next: 'sp'.
	bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
	bLines add: '  store i64 ' , curTos , ', ptr ' , spNew , ', align 8'.
	curSp := spNew.
	hasTos := false.
	curTos := '0'
]

{ #category : 'private - stack' }
LLVMPass1HandlerLowerer >> emitPop: dst [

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
LLVMPass1HandlerLowerer >> emitPush: valString [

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

{ #category : 'private - stack' }
LLVMPass1HandlerLowerer >> emitTempAddrFor: idxExpr constIdx: constIdxOrNil [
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

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> handlerName: aString [

	handlerName := aString
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> immVal: anInteger [

	immVal := anInteger
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> inTos: anInteger [

	inTos := anInteger
]

{ #category : 'initialization' }
LLVMPass1HandlerLowerer >> initialize [

	super initialize.
	inTos := 0.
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

	| entryLbl orderedBlocks labelRemap out |
	prefix := 'h_' , opcode printString , '_s' , inTos printString , '_'.
	tg := LLVMTempNameGenerator prefix: prefix.
	self computeReachabilityAndTos.

	entryLbl := canonicalFunction blocks first label.
	orderedBlocks := canonicalFunction blocks select: [ :b | reachable includes: b label ].
	blockExitState := Dictionary new.
	blockSpPhi := Dictionary new.
	blockTosPhi := Dictionary new.
	emittedBlocks := OrderedCollection new.

	orderedBlocks do: [ :b | self lowerBlock: b entryLabel: entryLbl ].

	labelRemap := Dictionary new: blockExitState size.
	blockExitState keysAndValuesDo: [ :lbl :st |
		labelRemap at: prefix , lbl put: (st at: 4) ].

	out := OrderedCollection new.
	out add:
		'define internal ghccc i64 @' , handlerName
		, '(ptr %vm, ptr %ip, ptr %sp, ptr %fp, i64 %tos, i64 %method) nounwind {'.

	emittedBlocks do: [ :pair |
		| lbl lines livePreds spPlaceholder tosPlaceholder |
		lbl := pair at: 1.
		lines := pair at: 2.
		livePreds := (predsMap at: lbl) select: [ :p | reachable includes: p ].
		spPlaceholder := '__SP_PHI__' , lbl , '__'.
		tosPlaceholder := '__TOS_PHI__' , lbl , '__'.
		lines do: [ :line |
			| trimmed |
			trimmed := line trimBoth.
			trimmed = spPlaceholder
				ifTrue: [
					| pairs |
					pairs := ', ' join: (livePreds collect: [ :p |
							          | st |
							          st := blockExitState at: p.
							          '[ ' , (st at: 1) , ', %' , (st at: 4) , ' ]' ]).
					out add: '  ' , (blockSpPhi at: lbl) , ' = phi ptr ' , pairs ]
				ifFalse: [
					trimmed = tosPlaceholder
						ifTrue: [
							| pairs |
							pairs := ', ' join: (livePreds collect: [ :p |
									          | st |
									          st := blockExitState at: p.
									          '[ ' , (st at: 2) , ', %' , (st at: 4) , ' ]' ]).
							out add: '  ' , (blockTosPhi at: lbl) , ' = phi i64 ' , pairs ]
						ifFalse: [
							((line includesSubstring: ' = phi ') and: [
								 ((line includesSubstring: 'wbchk') or: [
									  line includesSubstring: 'allocok' ]) not ])
								ifTrue: [ out add: (self rewritePhiPairsIn: line labelRemap: labelRemap) ]
								ifFalse: [ out add: line ] ] ] ] ].
	out add: '}'.
	^ String lf join: out
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerAllocEdenTryDst: dst args: args [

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
LLVMPass1HandlerLowerer >> lowerAtCacheEntryDst: dst args: args [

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

{ #category : 'private - blocks' }
LLVMPass1HandlerLowerer >> lowerBlock: aBlock entryLabel: entryLbl [

	| lbl irLbl livePreds |
	lbl := aBlock label.
	irLbl := prefix , lbl.
	livePreds := (predsMap at: lbl) select: [ :p | reachable includes: p ].
	hasTos := blockInTos at: lbl.
	bLines := OrderedCollection with: irLbl , ':'.
	curExitLbl := irLbl.

	lbl = entryLbl
		ifTrue: [
			curSp := '%sp'.
			curTos := hasTos
				          ifTrue: [ '%tos' ]
				          ifFalse: [ '0' ] ]
		ifFalse: [
			(livePreds size = 1 and: [ blockExitState includesKey: livePreds first ])
				ifTrue: [
					| predSt |
					predSt := blockExitState at: livePreds first.
					curSp := predSt at: 1.
					curTos := predSt at: 2 ]
				ifFalse: [
					| spPhi |
					spPhi := tg next: 'spphi'.
					blockSpPhi at: lbl put: spPhi.
					bLines add: '  __SP_PHI__' , lbl , '__'.
					curSp := spPhi.
					hasTos
						ifTrue: [
							| tosPhi |
							tosPhi := tg next: 'tosphi'.
							blockTosPhi at: lbl put: tosPhi.
							bLines add: '  __TOS_PHI__' , lbl , '__'.
							curTos := tosPhi ]
						ifFalse: [ curTos := '0' ] ] ].

	terminated := false.
	aBlock lines do: [ :raw |
		terminated ifFalse: [ self lowerLine: raw ] ].

	blockExitState at: lbl put: { curSp. curTos. hasTos. curExitLbl }.
	emittedBlocks add: { lbl. bLines }
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerBranchBackRelArgs: args [

	| d64 step ipNext limP lim hitEv lEv lGo spChk spFl |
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
	hasTos
		ifTrue: [
			spFl := tg next: 'spfl'.
			bLines add: '  ' , spFl , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
			bLines add: '  store i64 ' , curTos , ', ptr ' , spFl , ', align 8'.
			self
				emitTailCallTarget: '@llvmir_thunk_events'
				ip: ipNext
				sp: spFl
				fp: '%fp'
				tos: '0'
				method: '%method' ]
		ifFalse: [
			self
				emitTailCallTarget: '@llvmir_thunk_events'
				ip: ipNext
				sp: curSp
				fp: '%fp'
				tos: '0'
				method: '%method' ].
	bLines add: lGo , ':'.
	self
		emitDispatchIp: ipNext
		sp: curSp
		fp: '%fp'
		tos: curTos
		method: '%method'
		outTos: (hasTos
				 ifTrue: [ 1 ]
				 ifFalse: [ 0 ]).
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerBranchIfBoolean: isTrueBranch args: args [

	| cond delta blen wantOff otherOff wantV otherV eqWant lTake lChk2 lFall lMbb spAfter d64 step ipT eqOther spAfter2 ipF |
	cond := args first.
	delta := args second.
	blen := args third.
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

	"Taken branch: drop 1, advance ip by blen + delta, dispatch S0"
	bLines add: lTake , ':'.
	spAfter := curSp.
	hasTos ifFalse: [
		spAfter := tg next: 'spdrop'.
		bLines add: '  ' , spAfter , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1' ].
	d64 := tg next: 'd64'.
	step := tg next: 'step'.
	ipT := tg next: 'ipt'.
	bLines add: '  ' , d64 , ' = sext i32 ' , delta , ' to i64'.
	bLines add: '  ' , step , ' = add i64 ' , d64 , ', ' , blen.
	bLines add: '  ' , ipT , ' = getelementptr inbounds i8, ptr %ip, i64 ' , step.
	self
		emitDispatchIp: ipT
		sp: spAfter
		fp: '%fp'
		tos: '0'
		method: '%method'
		outTos: 0.

	"Check other boolean (false/true) vs #mustBeBoolean"
	bLines add: lChk2 , ':'.
	eqOther := tg next: 'eqo'.
	bLines add: '  ' , eqOther , ' = icmp eq i64 ' , cond , ', ' , otherV.
	bLines add: '  br i1 ' , eqOther , ', label %' , lFall , ', label %' , lMbb , ', !prof !0'.
	bLines add: lFall , ':'.
	spAfter2 := curSp.
	hasTos ifFalse: [
		spAfter2 := tg next: 'spdrop2'.
		bLines add: '  ' , spAfter2 , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 1' ].
	ipF := tg next: 'ipf'.
	bLines add: '  ' , ipF , ' = getelementptr inbounds i8, ptr %ip, i64 ' , blen.
	self
		emitDispatchIp: ipF
		sp: spAfter2
		fp: '%fp'
		tos: '0'
		method: '%method'
		outTos: 0.

	"Non-boolean: stack untouched -> cold generic"
	bLines add: lMbb , ':'.
	hasTos
		ifTrue: [
			self
				emitTailCallTarget: '@llvmir_thunk_generic_s1'
				ip: '%ip'
				sp: curSp
				fp: '%fp'
				tos: curTos
				method: '%method' ]
		ifFalse: [
			self
				emitTailCallTarget: '@llvmir_thunk_generic_s0'
				ip: '%ip'
				sp: curSp
				fp: '%fp'
				tos: '0'
				method: '%method' ].
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerCallRetDst: dst name: name args: args [

	(self lowerCallRetFrameOrStackDst: dst name: name args: args) ifTrue: [ ^ self ].
	(self lowerCallRetVmOrMemDst: dst name: name args: args) ifTrue: [ ^ self ].
	(self lowerTerminatingIntrinsicNamed: name args: args) ifTrue: [ ^ self ].
	self error: 'Unhandled returning intrinsic in ' , handlerName , ': ' , name
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerCallRetFrameOrStackDst: dst name: name args: args [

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
	name = 'vm_get_temp' ifTrue: [
		| cval addr |
		cval := (self isAllDigits: args first)
			        ifTrue: [ args first asInteger ]
			        ifFalse: [ nil ].
		addr := self emitTempAddrFor: args first constIdx: cval.
		bLines add: '  ' , dst , ' = load i64, ptr ' , addr , ', align 8'.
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
LLVMPass1HandlerLowerer >> lowerCallRetVmOrMemDst: dst name: name args: args [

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
		| sels spP i64 i16 off ep |
		sels := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offSplSels into: bLines.
		spP := tg next: 'splp'.
		i64 := tg next: 'spli'.
		i16 := tg next: 'spl16'.
		off := tg next: 'sploff'.
		ep := tg next: 'splep'.
		bLines add: '  ' , spP , ' = inttoptr i64 ' , sels , ' to ptr'.
		bLines add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , i16 , ' = shl i64 ' , i64 , ', 4'.
		bLines add: '  ' , off , ' = add i64 ' , i16 , ', 8'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , spP , ', i64 ' , off.
		bLines add: '  ' , dst , ' = load i64, ptr ' , ep , ', align 8'.
		^ true ].
	name = 'vm_special_nargs' ifTrue: [
		| sels spP i64 i16 off ep val sh |
		sels := tg emitLoadVmFieldType: 'i64' offset: LLVMHotStateOffsets offSplSels into: bLines.
		spP := tg next: 'splp'.
		i64 := tg next: 'spli'.
		i16 := tg next: 'spl16'.
		off := tg next: 'sploff'.
		ep := tg next: 'splep'.
		val := tg next: 'splv'.
		sh := tg next: 'splsh'.
		bLines add: '  ' , spP , ' = inttoptr i64 ' , sels , ' to ptr'.
		bLines add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , i16 , ' = shl i64 ' , i64 , ', 4'.
		bLines add: '  ' , off , ' = add i64 ' , i16 , ', 16'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , spP , ', i64 ' , off.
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
		| bp ep |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , dst , ' = load i64, ptr ' , ep , ', align 8'.
		^ true ].
	name = 'vm_mem_ldw' ifTrue: [
		| bp ep |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , dst , ' = load i32, ptr ' , ep , ', align 4'.
		^ true ].
	name = 'vm_mem_ldbu' ifTrue: [
		| bp ep bv |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bv := tg next: 'bv'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , bv , ' = load i8, ptr ' , ep , ', align 1'.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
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
	name = 'vm_has_tos' ifTrue: [
		bLines add:
			'  ' , dst , ' = add i32 ' , (hasTos
				 ifTrue: [ '1' ]
				 ifFalse: [ '0' ]) , ', 0'.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerCallVoidName: name args: args [

	name = 'vm_stack_push' ifTrue: [
		self emitPush: args first.
		^ self ].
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
		^ self ].
	name = 'vm_stack_drop' ifTrue: [
		self emitDrop: args first asInteger.
		^ self ].
	name = 'vm_stack_drop_dyn' ifTrue: [
		| cnt64 spNew |
		self assertConsistent: hasTos not description: 'vm_stack_drop_dyn requires flushed stack'.
		cnt64 := tg next: 'drpc'.
		spNew := tg next: 'sp'.
		bLines add: '  ' , cnt64 , ' = zext i32 ' , args first , ' to i64'.
		bLines add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , cnt64.
		curSp := spNew.
		^ self ].
	name = 'vm_stack_flush' ifTrue: [
		self emitFlush.
		^ self ].
	name = 'vm_set_temp' ifTrue: [
		| cval addr |
		cval := (self isAllDigits: args first)
			        ifTrue: [ args first asInteger ]
			        ifFalse: [ nil ].
		addr := self emitTempAddrFor: args first constIdx: cval.
		bLines add: '  store i64 ' , args second , ', ptr ' , addr , ', align 8'.
		^ self ].
	name = 'vm_set_temp_dyn' ifTrue: [
		| addr |
		addr := self emitTempAddrFor: args first constIdx: nil.
		bLines add: '  store i64 ' , args second , ', ptr ' , addr , ', align 8'.
		^ self ].
	name = 'vm_mem_stq' ifTrue: [
		| bp ep |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  store i64 ' , args third , ', ptr ' , ep , ', align 8'.
		^ self ].
	name = 'vm_mem_stb' ifTrue: [
		| bp ep b8 |
		bp := tg next: 'bp'.
		ep := tg next: 'ep'.
		b8 := tg next: 'b8'.
		bLines add: '  ' , bp , ' = inttoptr i64 ' , args first , ' to ptr'.
		bLines add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , bp , ', i64 ' , args second.
		bLines add: '  ' , b8 , ' = trunc i32 ' , args third , ' to i8'.
		bLines add: '  store i8 ' , b8 , ', ptr ' , ep , ', align 1'.
		^ self ].
	self error: 'Unhandled void intrinsic in ' , handlerName , ': ' , name
]

{ #category : 'private - blocks' }
LLVMPass1HandlerLowerer >> lowerLine: rawLine [

	| ln mRet mVoid |
	ln := LLVMCanonicalModule cleanIrLine: rawLine prefix: prefix profMap: profMap.
	mRet := LLVMCanonicalModule parseCallRetLine: ln.
	mRet ifNotNil: [
		self
			lowerCallRetDst: (mRet at: 1)
			name: (mRet at: 3)
			args: (LLVMCanonicalModule parseArgs: (mRet at: 4)).
		^ self ].
	mVoid := LLVMCanonicalModule parseCallVoidLine: ln.
	mVoid ifNotNil: [
		self
			lowerCallVoidName: (mVoid at: 1)
			args: (LLVMCanonicalModule parseArgs: (mVoid at: 2)).
		^ self ].
	bLines add: ln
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
		hasTos
			ifTrue: [
				| spFl |
				spFl := tg next: 'spfl'.
				bLines add: '  ' , spFl , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
				bLines add: '  store i64 ' , curTos , ', ptr ' , spFl , ', align 8'.
				self
					emitTailCallTarget: '@llvmir_thunk_return'
					ip: '%ip'
					sp: spFl
					fp: '%fp'
					tos: retVal
					method: '%method' ]
			ifFalse: [
				self
					emitTailCallTarget: '@llvmir_thunk_return'
					ip: '%ip'
					sp: curSp
					fp: '%fp'
					tos: retVal
					method: '%method' ].
		bLines add: lChkBase , ':' ].
	isBase := tg next: 'isbase'.
	bLines add: '  ' , isBase , ' = icmp eq ptr ' , cfp , ', null'.
	bLines add: '  br i1 ' , isBase , ', label %' , lSlowBase , ', label %' , lFast , ', !prof !1'.
	bLines add: lSlowBase , ':'.
	hasTos
		ifTrue: [
			| spFl2 |
			spFl2 := tg next: 'spfl2'.
			bLines add: '  ' , spFl2 , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 -1'.
			bLines add: '  store i64 ' , curTos , ', ptr ' , spFl2 , ', align 8'.
			self
				emitTailCallTarget: '@llvmir_thunk_caller_return'
				ip: '%ip'
				sp: spFl2
				fp: '%fp'
				tos: retVal
				method: '%method' ]
		ifFalse: [
			self
				emitTailCallTarget: '@llvmir_thunk_caller_return'
				ip: '%ip'
				sp: curSp
				fp: '%fp'
				tos: retVal
				method: '%method' ].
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
				outTos: 1 ].
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass1HandlerLowerer >> lowerTerminatingIntrinsicNamed: name args: args [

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
		self
			emitDispatchIp: ipNext
			sp: curSp
			fp: '%fp'
			tos: curTos
			method: '%method'
			outTos: (hasTos
					 ifTrue: [ 1 ]
					 ifFalse: [ 0 ]).
		terminated := true.
		^ true ].
	name = 'vm_branch_rel' ifTrue: [
		| d64 step ipNext |
		d64 := tg next: 'd64'.
		step := tg next: 'step'.
		ipNext := tg next: 'ipn'.
		bLines add: '  ' , d64 , ' = sext i32 ' , args first , ' to i64'.
		bLines add: '  ' , step , ' = add i64 ' , d64 , ', ' , args second.
		bLines add: '  ' , ipNext , ' = getelementptr inbounds i8, ptr %ip, i64 ' , step.
		self
			emitDispatchIp: ipNext
			sp: curSp
			fp: '%fp'
			tos: curTos
			method: '%method'
			outTos: (hasTos
					 ifTrue: [ 1 ]
					 ifFalse: [ 0 ]).
		terminated := true.
		^ true ].
	name = 'vm_branch_back_rel' ifTrue: [
		self lowerBranchBackRelArgs: args.
		^ true ].
	name = 'vm_branch_if_true' ifTrue: [
		self lowerBranchIfBoolean: true args: args.
		^ true ].
	name = 'vm_branch_if_false' ifTrue: [
		self lowerBranchIfBoolean: false args: args.
		^ true ].
	name = 'vm_cmp_branch_or_push' ifTrue: [
		| cond32 blenS cmpIp isT lT lF |
		cond32 := args first.
		blenS := args second.
		cmpIp := '%ip'.
		blenS ~= '1' ifTrue: [
			cmpIp := tg next: 'cmpip'.
			bLines add:
				'  ' , cmpIp , ' = getelementptr inbounds i8, ptr %ip, i64 '
				, (blenS asInteger - 1) printString ].
		isT := tg next: 'cmpt'.
		lT := tg label: 'ct'.
		lF := tg label: 'cf'.
		bLines add: '  ' , isT , ' = icmp ne i32 ' , cond32 , ', 0'.
		bLines add: '  br i1 ' , isT , ', label %' , lT , ', label %' , lF.
		bLines add: lT , ':'.
		self
			emitTailCallTarget: '@llvmir_cmp_true'
			ip: cmpIp
			sp: curSp
			fp: '%fp'
			tos: 'poison'
			method: '%method'.
		bLines add: lF , ':'.
		self
			emitTailCallTarget: '@llvmir_cmp_false'
			ip: cmpIp
			sp: curSp
			fp: '%fp'
			tos: 'poison'
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_send_selector' ifTrue: [
		| selV nargsS blenS callerIp |
		selV := args first.
		nargsS := args second.
		blenS := args third.
		self emitFlush.
		callerIp := '%ip'.
		blenS ~= '1' ifTrue: [
			callerIp := tg next: 'cip'.
			bLines add:
				'  ' , callerIp , ' = getelementptr inbounds i8, ptr %ip, i64 '
				, (blenS asInteger - 1) printString ].
		(#( '0' '1' '2' ) includes: nargsS)
			ifTrue: [
				self
					emitTailCallTarget: '@llvmir_send_' , nargsS
					ip: callerIp
					sp: curSp
					fp: '%fp'
					tos: selV
					method: '%method' ]
			ifFalse: [
				| acp na64 |
				acp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offArgcP into: bLines.
				na64 := tg next: 'na64'.
				bLines add: '  ' , na64 , ' = zext i32 ' , nargsS , ' to i64'.
				bLines add: '  store i64 ' , na64 , ', ptr ' , acp , ', align 8'.
				self
					emitTailCallTarget: '@llvmir_send_dyn'
					ip: callerIp
					sp: curSp
					fp: '%fp'
					tos: selV
					method: '%method' ].
		terminated := true.
		^ true ].
	name = 'vm_send_super' ifTrue: [
		| selV supTag nargsS blenS callerIp acp na64 stp st64 |
		selV := args first.
		supTag := args second.
		nargsS := args third.
		blenS := args fourth.
		self emitFlush.
		callerIp := '%ip'.
		blenS ~= '1' ifTrue: [
			callerIp := tg next: 'cip'.
			bLines add:
				'  ' , callerIp , ' = getelementptr inbounds i8, ptr %ip, i64 '
				, (blenS asInteger - 1) printString ].
		acp := tg emitLoadVmFieldType: 'ptr' offset: LLVMHotStateOffsets offArgcP into: bLines.
		na64 := tg next: 'na64'.
		bLines add: '  ' , na64 , ' = zext i32 ' , nargsS , ' to i64'.
		bLines add: '  store i64 ' , na64 , ', ptr ' , acp , ', align 8'.
		stp := tg next: 'stgp'.
		st64 := tg next: 'stg64'.
		bLines add:
			'  ' , stp , ' = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offOutTos printString.
		bLines add: '  ' , st64 , ' = zext i32 ' , supTag , ' to i64'.
		bLines add: '  store i64 ' , st64 , ', ptr ' , stp , ', align 8'.
		self
			emitTailCallTarget: '@llvmir_send_super'
			ip: callerIp
			sp: curSp
			fp: '%fp'
			tos: selV
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_send_closure_value' ifTrue: [
		self emitFlush.
		self
			emitTailCallTarget: '@llvmir_closure_' , args first
			ip: '%ip'
			sp: curSp
			fp: '%fp'
			tos: '0'
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_return_method' ifTrue: [
		self lowerReturnIsMethod: true retVal: args first.
		^ true ].
	name = 'vm_return_block' ifTrue: [
		self lowerReturnIsMethod: false retVal: args first.
		^ true ].
	name = 'vm_cold_generic' ifTrue: [
		hasTos
			ifTrue: [
				self
					emitTailCallTarget: '@llvmir_thunk_generic_s1'
					ip: '%ip'
					sp: curSp
					fp: '%fp'
					tos: curTos
					method: '%method' ]
			ifFalse: [
				self
					emitTailCallTarget: '@llvmir_thunk_generic_s0'
					ip: '%ip'
					sp: curSp
					fp: '%fp'
					tos: '0'
					method: '%method' ].
		terminated := true.
		^ true ].
	name = 'vm_cold_arith_mixed' ifTrue: [
		hasTos
			ifTrue: [
				self
					emitTailCallTarget: '@llvmir_thunk_arith_mixed_s1'
					ip: '%ip'
					sp: curSp
					fp: '%fp'
					tos: curTos
					method: '%method' ]
			ifFalse: [
				self
					emitTailCallTarget: '@llvmir_thunk_arith_mixed_s0'
					ip: '%ip'
					sp: curSp
					fp: '%fp'
					tos: '0'
					method: '%method' ].
		terminated := true.
		^ true ].
	name = 'vm_cold_float_box' ifTrue: [
		| bits |
		self assertConsistent: hasTos not description: 'vm_cold_float_box expects stack dropped'.
		bits := tg next: 'fbits'.
		bLines add: '  ' , bits , ' = bitcast double ' , args first , ' to i64'.
		self
			emitTailCallTarget: '@llvmir_thunk_float_box'
			ip: '%ip'
			sp: curSp
			fp: '%fp'
			tos: bits
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_cold_marry_this_context' ifTrue: [
		self emitFlush.
		self
			emitTailCallTarget: '@llvmir_thunk_marry_this_context'
			ip: '%ip'
			sp: curSp
			fp: '%fp'
			tos: '0'
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_cold_marry_for_closure' ifTrue: [
		| nc64 |
		self emitFlush.
		nc64 := tg next: 'nc64'.
		bLines add: '  ' , nc64 , ' = zext i32 ' , args first , ' to i64'.
		self
			emitTailCallTarget: '@llvmir_thunk_marry_for_closure'
			ip: '%ip'
			sp: curSp
			fp: '%fp'
			tos: nc64
			method: '%method'.
		terminated := true.
		^ true ].
	name = 'vm_cold_context_ivar' ifTrue: [
		| i64 |
		self emitFlush.
		i64 := tg next: 'ci64'.
		bLines add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64'.
		self
			emitTailCallTarget: '@llvmir_thunk_context_ivar'
			ip: '%ip'
			sp: curSp
			fp: '%fp'
			tos: i64
			method: '%method'.
		terminated := true.
		^ true ].
	^ false
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> opcode: anInteger [

	opcode := anInteger
]

{ #category : 'accessing' }
LLVMPass1HandlerLowerer >> profMap: aDictionary [

	profMap := aDictionary
]

{ #category : 'private - blocks' }
LLVMPass1HandlerLowerer >> rewritePhiPairsIn: line labelRemap: labelRemap [
	"Rewrite `[ <val>, %<plbl> ]` occurrences in a phi instruction line through labelRemap."

	| n idx |
	n := line size.
	idx := 1.
	^ String streamContents: [ :s |
		  [ idx <= n ] whileTrue: [
			  | ch |
			  ch := line at: idx.
			  ch == $[
				  ifFalse: [
					  s nextPut: ch.
					  idx := idx + 1 ]
				  ifTrue: [
					  | rbr matched |
					  rbr := line indexOf: $] startingAt: idx + 1.
					  matched := false.
					  rbr > 0 ifTrue: [
						  | comma |
						  comma := line indexOf: $, startingAt: idx + 1.
						  (comma > 0 and: [ comma < rbr ]) ifTrue: [
							  | vStart val pStart pEnd trailIdx |
							  vStart := idx + 1.
							  [ vStart < comma and: [ (line at: vStart) isSeparator ] ] whileTrue: [
								  vStart := vStart + 1 ].
							  vStart < comma ifTrue: [
								  val := line copyFrom: vStart to: comma - 1.
								  (val includes: $]) ifFalse: [
									  pStart := comma + 1.
									  [ pStart < rbr and: [ (line at: pStart) isSeparator ] ] whileTrue: [
										  pStart := pStart + 1 ].
									  (pStart < rbr and: [ (line at: pStart) == $% ]) ifTrue: [
										  pEnd := pStart + 1.
										  [ pEnd < rbr and: [ LLVMCanonicalModule isIrIdentChar: (line at: pEnd) ] ]
											  whileTrue: [ pEnd := pEnd + 1 ].
										  pEnd > (pStart + 1) ifTrue: [
											  trailIdx := pEnd.
											  [ trailIdx < rbr and: [ (line at: trailIdx) isSeparator ] ]
												  whileTrue: [ trailIdx := trailIdx + 1 ].
											  trailIdx = rbr ifTrue: [
												  | plbl mapped |
												  plbl := line copyFrom: pStart + 1 to: pEnd - 1.
												  mapped := labelRemap at: plbl ifAbsent: [ plbl ].
												  s
													  nextPutAll: '[ ';
													  nextPutAll: val;
													  nextPutAll: ', %';
													  nextPutAll: mapped;
													  nextPutAll: ' ]'.
												  idx := rbr + 1.
												  matched := true ] ] ] ] ] ] ].
					  matched ifFalse: [
						  s nextPut: ch.
						  idx := idx + 1 ] ] ] ]
]

"
CFG-aware lowerer of a single canonical LLVM IR bytecode handler (`LLVMCanonicalFunction`)
or grouped opcode family into basic blocks inside `@llvmir_trampoline_run` for Pass 1
WebAssembly (`LLVMPass1WasmCompiler`).

Ports `lower_case_handler` from the former Python tool `lower_pass1_wasm.py` with 100% SSA,
CFG reachability, TOS `s0`/`s1` abstract stack simulation, `%fpb` (`%fp - 128`) positive
offset folding, `--address32` (`i32` vs `ptr`) address lowering, `pushOne+add` (`op81+96`)
State-1 superinstruction, and `phi` predecessor label remapping.
"
Class {
	#name : 'LLVMPass1WasmHandlerLowerer',
	#superclass : 'Object',
	#instVars : [
		'compiler',
		'tag',
		'canonicalFunction',
		'inTos',
		'slotSpec',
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

{ #category : 'private - cfg' }
LLVMPass1WasmHandlerLowerer >> assertConsistent: aBoolean description: aString [

	aBoolean ifFalse: [ self error: tag , ': ' , aString ]
]

{ #category : 'accessing' }
LLVMPass1WasmHandlerLowerer >> canonicalFunction: aCanonicalFunction [

	canonicalFunction := aCanonicalFunction
]

{ #category : 'accessing' }
LLVMPass1WasmHandlerLowerer >> compiler: anLLVMPass1WasmCompiler [

	compiler := anLLVMPass1WasmCompiler
]

{ #category : 'private - cfg' }
LLVMPass1WasmHandlerLowerer >> computeReachabilityAndTos [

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
							description: 'inconsistent TOS at ' , s , ': '
								, (blockInTos at: s) printString , ' vs ' , outTos printString ].
				(reachable includes: s) ifFalse: [ worklist add: s ] ] ] ]
]

{ #category : 'private - stack' }
LLVMPass1WasmHandlerLowerer >> emitDrop: countInteger [

	| rem |
	rem := countInteger.
	(hasTos and: [ rem > 0 ]) ifTrue: [
		hasTos := false.
		rem := rem - 1 ].
	rem > 0 ifTrue: [
		curSp := compiler
			         addrAddConst: curSp
			         delta: rem * 8
			         tg: tg
			         into: bLines ]
]

{ #category : 'private - stack' }
LLVMPass1WasmHandlerLowerer >> emitFlush [

	| spNew |
	hasTos ifFalse: [ ^ self ].
	spNew := compiler
		         addrAddConst: curSp
		         delta: -8
		         tg: tg
		         into: bLines.
	compiler
		addrStType: 'i64'
		value: curTos
		to: spNew
		offset: 0
		align: 8
		tg: tg
		into: bLines.
	curSp := spNew.
	hasTos := false
]

{ #category : 'private - memory' }
LLVMPass1WasmHandlerLowerer >> emitMemPtrOop: oopV offset: offV [
	"Build ptr for vm_mem_{ld,st}(oopV, offV), preserving non-negative const offsets."

	| b32 c a32 p0 ep o32 bp |
	compiler address32
		ifTrue: [
			b32 := tg next: 'mb32'.
			bLines add: '  ' , b32 , ' = trunc i64 ' , oopV , ' to i32'.
			(self isSignedDigits: offV) ifTrue: [
				c := offV asInteger.
				c >= 0 ifTrue: [
					^ compiler
						  addrToPtr: b32
						  offset: c
						  tg: tg
						  into: bLines ].
				a32 := tg next: 'ma32'.
				bLines add: '  ' , a32 , ' = add i32 ' , b32 , ', ' , c printString.
				^ compiler
					  addrToPtr: a32
					  offset: 0
					  tg: tg
					  into: bLines ].
			(slotSpec isInteger and: [
				 (tag beginsWith: 'op') and: [ (tag allButFirst: 2) asInteger < 16 ] ]) ifTrue: [
				p0 := compiler
					      addrToPtr: b32
					      offset: 0
					      tg: tg
					      into: bLines.
				ep := tg next: 'mep'.
				bLines add: '  ' , ep , ' = getelementptr i8, ptr ' , p0 , ', i64 ' , offV.
				^ ep ].
			o32 := tg next: 'mo32'.
			a32 := tg next: 'ma32'.
			bLines add: '  ' , o32 , ' = trunc i64 ' , offV , ' to i32'.
			bLines add: '  ' , a32 , ' = add i32 ' , b32 , ', ' , o32.
			^ compiler
				  addrToPtr: a32
				  offset: 0
				  tg: tg
				  into: bLines ]
		ifFalse: [
			bp := tg next: 'mbp'.
			ep := tg next: 'mep'.
			bLines add: '  ' , bp , ' = inttoptr i64 ' , oopV , ' to ptr'.
			bLines add: '  ' , ep , ' = getelementptr i8, ptr ' , bp , ', i64 ' , offV.
			^ ep ]
]

{ #category : 'private - stack' }
LLVMPass1WasmHandlerLowerer >> emitPop: dst [

	hasTos
		ifTrue: [
			bLines add: '  ' , dst , ' = add i64 ' , curTos , ', 0'.
			hasTos := false ]
		ifFalse: [
			compiler
				addrLdType: 'i64'
				from: curSp
				offset: 0
				align: 8
				dst: dst
				tg: tg
				into: bLines.
			curSp := compiler
				         addrAddConst: curSp
				         delta: 8
				         tg: tg
				         into: bLines ]
]

{ #category : 'private - stack' }
LLVMPass1WasmHandlerLowerer >> emitPush: valString [

	| spNew |
	hasTos ifTrue: [
		spNew := compiler
			         addrAddConst: curSp
			         delta: -8
			         tg: tg
			         into: bLines.
		compiler
			addrStType: 'i64'
			value: curTos
			to: spNew
			offset: 0
			align: 8
			tg: tg
			into: bLines.
		curSp := spNew ].
	curTos := valString.
	hasTos := true
]

{ #category : 'private - superinstructions' }
LLVMPass1WasmHandlerLowerer >> emitPushOneAddFusion [
	"Special superinstruction: pushOne (op 81) + add (op 96) in State 1."

	| p1Nb p1Is96 p1T1 p1Smi p1Go p1Lfast p1Lslow p1Ov p1Res p1Ovb p1Lok p1Nip |
	p1Nb := compiler
		        addrLdType: 'i8'
		        from: '%ip'
		        offset: 1
		        align: 1
		        tg: tg
		        into: bLines.
	p1Is96 := tg next: 'p1is96'.
	p1T1 := tg next: 'p1t1'.
	p1Smi := tg next: 'p1smi'.
	p1Go := tg next: 'p1go'.
	p1Lfast := tg label: 'p1_add'.
	p1Lslow := tg label: 'p1_norm'.
	bLines
		add: '  ' , p1Is96 , ' = icmp eq i8 ' , p1Nb , ', 96';
		add: '  ' , p1T1 , ' = and i64 %tos, 1';
		add: '  ' , p1Smi , ' = icmp ne i64 ' , p1T1 , ', 0';
		add: '  ' , p1Go , ' = and i1 ' , p1Is96 , ', ' , p1Smi;
		add: '  br i1 ' , p1Go , ', label %' , p1Lfast , ', label %' , p1Lslow;
		add: p1Lfast , ':'.
	p1Ov := tg next: 'p1ov'.
	p1Res := tg next: 'p1res'.
	p1Ovb := tg next: 'p1ovb'.
	p1Lok := tg label: 'p1_ok'.
	bLines
		add: '  ' , p1Ov , ' = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %tos, i64 8)';
		add: '  ' , p1Res , ' = extractvalue { i64, i1 } ' , p1Ov , ', 0';
		add: '  ' , p1Ovb , ' = extractvalue { i64, i1 } ' , p1Ov , ', 1';
		add: '  br i1 ' , p1Ovb , ', label %' , p1Lslow , ', label %' , p1Lok , ', !prof !1';
		add: p1Lok , ':'.
	p1Nip := compiler
		         addrAddConst: '%ip'
		         delta: 2
		         tg: tg
		         into: bLines.
	compiler
		emitFetchDispatchFrom: p1Lok
		ip: p1Nip
		sp: '%sp'
		fpb: '%fpb'
		tos: p1Res
		method: '%method'
		outTos: 1
		tg: tg
		into: bLines.
	bLines add: p1Lslow , ':'.
	curExitLbl := p1Lslow
]

{ #category : 'private - frame' }
LLVMPass1WasmHandlerLowerer >> emitTempBaseAndOffForIndexExpr: idxExpr constIndex: constIdxOrNil [
	"Answer { baseAddr . nonNegativeConstOff } for a frame temp/arg."

	| fpBias na8 na32 isArg idxVal constOff |
	fpBias := compiler fpBias.
	na8 := compiler
		       addrLdType: 'i8'
		       from: '%fpb'
		       offset: fpBias - 23
		       align: 1
		       tg: tg
		       into: bLines.
	na32 := tg next: 'na32'.
	isArg := tg next: 'isarg'.
	bLines add: '  ' , na32 , ' = zext i8 ' , na8 , ' to i32'.
	idxVal := constIdxOrNil
		          ifNotNil: [ constIdxOrNil printString ]
		          ifNil: [ idxExpr ].
	bLines add: '  ' , isArg , ' = icmp ult i32 ' , idxVal , ', ' , na32.
	(constIdxOrNil isNotNil and: [ constIdxOrNil <= 11 ])
		ifTrue: [
			constOff := fpBias - 40 - (8 * constIdxOrNil).
			compiler address32
				ifTrue: [
					| naB argAdd offV baseA |
					naB := tg next: 'nab'.
					argAdd := tg next: 'arga'.
					offV := tg next: 'offv'.
					baseA := tg next: 'tbase'.
					bLines
						add: '  ' , naB , ' = shl nuw nsw i32 ' , na32 , ', 3';
						add: '  ' , argAdd , ' = select i1 ' , isArg , ', i32 48, i32 0';
						add: '  ' , offV , ' = add nuw nsw i32 ' , naB , ', ' , argAdd;
						add: '  ' , baseA , ' = add i32 %fpb, ' , offV.
					^ { baseA. constOff } ]
				ifFalse: [
					| na64 naB argAdd offV baseP |
					na64 := tg next: 'na64'.
					naB := tg next: 'nab'.
					argAdd := tg next: 'arga'.
					offV := tg next: 'offv'.
					baseP := tg next: 'tbase'.
					bLines
						add: '  ' , na64 , ' = zext i32 ' , na32 , ' to i64';
						add: '  ' , naB , ' = shl nuw nsw i64 ' , na64 , ', 3';
						add: '  ' , argAdd , ' = select i1 ' , isArg , ', i64 48, i64 0';
						add: '  ' , offV , ' = add nuw nsw i64 ' , naB , ', ' , argAdd;
						add: '  ' , baseP , ' = getelementptr i8, ptr %fpb, i64 ' , offV.
					^ { baseP. constOff } ] ]
		ifFalse: [
			compiler address32
				ifTrue: [
					| diff diff8 argAdd offV baseA |
					diff := tg next: 'diff'.
					diff8 := tg next: 'diff8'.
					argAdd := tg next: 'arga'.
					offV := tg next: 'offv'.
					baseA := tg next: 'tbase'.
					bLines
						add: '  ' , diff , ' = sub i32 ' , na32 , ', ' , idxExpr;
						add: '  ' , diff8 , ' = shl i32 ' , diff , ', 3';
						add: '  ' , argAdd , ' = select i1 ' , isArg , ', i32 48, i32 0';
						add: '  ' , offV , ' = add i32 ' , diff8 , ', ' , argAdd;
						add: '  ' , baseA , ' = add i32 %fpb, ' , offV.
					^ { baseA. fpBias - 40 } ]
				ifFalse: [
					| na64 idx64 diff diff8 argAdd offV baseP |
					na64 := tg next: 'na64'.
					idx64 := tg next: 'i64'.
					diff := tg next: 'diff'.
					diff8 := tg next: 'diff8'.
					argAdd := tg next: 'arga'.
					offV := tg next: 'offv'.
					baseP := tg next: 'tbase'.
					bLines
						add: '  ' , na64 , ' = zext i32 ' , na32 , ' to i64';
						add: '  ' , idx64 , ' = zext i32 ' , idxExpr , ' to i64';
						add: '  ' , diff , ' = sub nsw i64 ' , na64 , ', ' , idx64;
						add: '  ' , diff8 , ' = shl nsw i64 ' , diff , ', 3';
						add: '  ' , argAdd , ' = select i1 ' , isArg , ', i64 48, i64 0';
						add: '  ' , offV , ' = add nsw i64 ' , diff8 , ', ' , argAdd;
						add: '  ' , baseP , ' = getelementptr i8, ptr %fpb, i64 ' , offV.
					^ { baseP. fpBias - 40 } ] ]
]

{ #category : 'accessing' }
LLVMPass1WasmHandlerLowerer >> inTos: anInteger [

	inTos := anInteger
]

{ #category : 'initialization' }
LLVMPass1WasmHandlerLowerer >> initialize [

	super initialize.
	inTos := 0.
	terminatingSet := LLVMHotStateOffsets pass1TerminatingIntrinsics
]

{ #category : 'private - parsing' }
LLVMPass1WasmHandlerLowerer >> isAsciiDigit: aChar [

	| code |
	code := aChar asciiValue.
	^ code >= 48 and: [ code <= 57 ]
]

{ #category : 'private - parsing' }
LLVMPass1WasmHandlerLowerer >> isSignedDigits: aString [

	| start n |
	n := aString size.
	n = 0 ifTrue: [ ^ false ].
	start := 1.
	[ start <= n and: [ (aString at: start) == $- ] ] whileTrue: [ start := start + 1 ].
	start > n ifTrue: [ ^ false ].
	start to: n do: [ :idx |
		(self isAsciiDigit: (aString at: idx)) ifFalse: [ ^ false ] ].
	^ true
]

{ #category : 'private - parsing' }
LLVMPass1WasmHandlerLowerer >> isUnsignedDigits: aString [

	| n |
	n := aString size.
	n = 0 ifTrue: [ ^ false ].
	1 to: n do: [ :idx |
		(self isAsciiDigit: (aString at: idx)) ifFalse: [ ^ false ] ].
	^ true
]

{ #category : 'lowering' }
LLVMPass1WasmHandlerLowerer >> lower [
	"Answer { entryLabelString . outLinesOrderedCollection }."

	| entryLbl orderedBlocks labelRemap outLines |
	prefix := 'h_' , tag , '_s' , inTos printString , '_'.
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

	outLines := OrderedCollection new.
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
					outLines add: '  ' , (blockSpPhi at: lbl) , ' = phi ' , compiler aty , ' ' , pairs ]
				ifFalse: [
					trimmed = tosPlaceholder
						ifTrue: [
							| pairs |
							pairs := ', ' join: (livePreds collect: [ :p |
									          | st |
									          st := blockExitState at: p.
									          '[ ' , (st at: 2) , ', %' , (st at: 4) , ' ]' ]).
							outLines add: '  ' , (blockTosPhi at: lbl) , ' = phi i64 ' , pairs ]
						ifFalse: [
							((line includesSubstring: ' = phi ') and: [
								 ((line includesSubstring: 'wbchk') or: [
									  line includesSubstring: 'allocok' ]) not ])
								ifTrue: [ outLines add: (self rewritePhiPairsIn: line labelRemap: labelRemap) ]
								ifFalse: [ outLines add: line ] ] ] ] ].

	^ {
		  (prefix , entryLbl).
		  outLines }
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerAllocEdenTryDst: dst args: args [

	| bytesV headV fsp stp fs st nfs chk ok lOk lDone prevLbl |
	bytesV := args first.
	headV := args second.
	fsp := compiler
		       emitLoadVmType: 'ptr'
		       offset: LLVMHotStateOffsets offFreeStartP
		       tg: tg
		       into: bLines.
	stp := compiler
		       emitLoadVmType: 'ptr'
		       offset: LLVMHotStateOffsets offScavThrP
		       tg: tg
		       into: bLines.
	fs := tg next: 'fs'.
	st := tg next: 'st'.
	nfs := tg next: 'nfs'.
	chk := tg next: 'chk'.
	ok := tg next: 'ok'.
	lOk := tg label: 'allocok'.
	lDone := tg label: 'allocdone'.
	prevLbl := curExitLbl.
	bLines
		add: '  ' , fs , ' = load i64, ptr ' , fsp , ', align 8';
		add: '  ' , st , ' = load i64, ptr ' , stp , ', align 8';
		add: '  ' , nfs , ' = add i64 ' , fs , ', ' , bytesV.
	headV ~= '0'
		ifTrue: [ bLines add: '  ' , chk , ' = add i64 ' , nfs , ', ' , headV ]
		ifFalse: [ chk := nfs ].
	bLines
		add: '  ' , ok , ' = icmp ule i64 ' , chk , ', ' , st;
		add: '  br i1 ' , ok , ', label %' , lOk , ', label %' , lDone , ', !prof !0';
		add: lOk , ':';
		add: '  store i64 ' , nfs , ', ptr ' , fsp , ', align 8';
		add: '  br label %' , lDone;
		add: lDone , ':';
		add: '  ' , dst , ' = phi i64 [ ' , fs , ', %' , lOk , ' ], [ 0, %' , prevLbl , ' ]'.
	curExitLbl := lDone
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerAtCacheEntryDst: dst args: args [

	| rcvrV isPutS acBase |
	rcvrV := args first.
	isPutS := args second.
	acBase := compiler
		          emitLoadVmAddrOffset: LLVMHotStateOffsets offAc
		          tg: tg
		          into: bLines.
	compiler address32
		ifTrue: [
			| r32 rsh ix boff a0 pRes |
			r32 := tg next: 'acr32'.
			rsh := tg next: 'acsh'.
			ix := tg next: 'acix'.
			boff := tg next: 'acbo'.
			bLines
				add: '  ' , r32 , ' = trunc i64 ' , rcvrV , ' to i32';
				add: '  ' , rsh , ' = lshr i32 ' , r32 , ', 1';
				add: '  ' , ix , ' = and i32 ' , rsh , ', 252';
				add: '  ' , boff , ' = shl nuw nsw i32 ' , ix , ', 3'.
			a0 := compiler
				      addrAddI32: acBase
				      delta: boff
				      tg: tg
				      into: bLines.
			pRes := compiler
				        addrToPtr: a0
				        offset: (isPutS = '1'
						         ifTrue: [ 2048 ]
						         ifFalse: [ 0 ])
				        tg: tg
				        into: bLines.
			bLines add: '  ' , dst , ' = getelementptr i8, ptr ' , pRes , ', i64 0' ]
		ifFalse: [
			| rsh ix boff p0 |
			rsh := tg next: 'acsh'.
			ix := tg next: 'acix'.
			boff := tg next: 'acbo'.
			bLines
				add: '  ' , rsh , ' = lshr i64 ' , rcvrV , ', 1';
				add: '  ' , ix , ' = and i64 ' , rsh , ', 252';
				add: '  ' , boff , ' = shl nuw nsw i64 ' , ix , ', 3'.
			isPutS = '1'
				ifTrue: [
					p0 := tg next: 'acp0'.
					bLines
						add: '  ' , p0 , ' = getelementptr inbounds i8, ptr ' , acBase , ', i64 ' , boff;
						add: '  ' , dst , ' = getelementptr inbounds i8, ptr ' , p0 , ', i64 2048' ]
				ifFalse: [
					bLines add:
						'  ' , dst , ' = getelementptr inbounds i8, ptr ' , acBase , ', i64 ' , boff ] ]
]

{ #category : 'private - cfg' }
LLVMPass1WasmHandlerLowerer >> lowerBlock: aBlock entryLabel: entryLbl [

	| lbl irLbl livePreds profMap |
	lbl := aBlock label.
	irLbl := prefix , lbl.
	livePreds := (predsMap at: lbl) select: [ :p | reachable includes: p ].
	hasTos := blockInTos at: lbl.

	bLines := OrderedCollection with: irLbl , ':'.
	curExitLbl := irLbl.

	lbl = entryLbl
		ifTrue: [
			curSp := '%sp'.
			curTos := '%tos' ]
		ifFalse: [
			(livePreds size = 1 and: [ blockExitState includesKey: livePreds first ])
				ifTrue: [
					| st |
					st := blockExitState at: livePreds first.
					curSp := st at: 1.
					curTos := st at: 2 ]
				ifFalse: [
					| spPhi tosPhi |
					spPhi := tg next: 'spphi'.
					blockSpPhi at: lbl put: spPhi.
					bLines add: '  __SP_PHI__' , lbl , '__'.
					curSp := spPhi.
					hasTos
						ifTrue: [
							tosPhi := tg next: 'tosphi'.
							blockTosPhi at: lbl put: tosPhi.
							bLines add: '  __TOS_PHI__' , lbl , '__'.
							curTos := tosPhi ]
						ifFalse: [ curTos := '%tos' ] ] ].

	(tag = 'op81' and: [ inTos = 1 and: [ lbl = entryLbl ] ]) ifTrue: [
		self emitPushOneAddFusion ].

	profMap := compiler canonicalModule profMap.
	terminated := false.
	aBlock lines do: [ :raw |
		terminated ifFalse: [
			| ln mRet mVoid |
			ln := LLVMCanonicalModule cleanIrLine: raw prefix: prefix profMap: profMap.
			mRet := LLVMCanonicalModule parseCallRetLine: ln.
			mVoid := mRet ifNil: [ LLVMCanonicalModule parseCallVoidLine: ln ].
			mRet
				ifNotNil: [
					self
						lowerReturningOrTerminatingIntrinsic: (mRet at: 3)
						dst: (mRet at: 1)
						args: (LLVMCanonicalModule parseArgs: (mRet at: 4)) ]
				ifNil: [
					mVoid
						ifNotNil: [
							self
								lowerVoidIntrinsic: (mVoid at: 1)
								args: (LLVMCanonicalModule parseArgs: (mVoid at: 2)) ]
						ifNil: [ bLines add: ln ] ] ] ].

	blockExitState at: lbl put: { curSp. curTos. hasTos. curExitLbl }.
	emittedBlocks add: { lbl. bLines }
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerBranchBackRelArgs: args [

	| ipNext hbC hbD hbDue hitEv lEv lGo lim ovf spFl |
	ipNext := self lowerRelativeStepDelta: args first blen: args second.
	hbC := tg next: 'hbc'.
	hbD := tg next: 'hbd'.
	hbDue := tg next: 'hbdue'.
	hitEv := tg next: 'hev'.
	lEv := tg label: 'ev'.
	lGo := tg label: 'go'.
	bLines
		add: '  ' , hbC , ' = load i32, ptr @ioHeartbeatPollCountdown, align 4';
		add: '  ' , hbD , ' = sub i32 ' , hbC , ', 1';
		add: '  store i32 ' , hbD , ', ptr @ioHeartbeatPollCountdown, align 4';
		add: '  ' , hbDue , ' = icmp slt i32 ' , hbD , ', 0'.
	lim := compiler
		       addrLdAddrFrom: '%vm_limp'
		       offset: 0
		       tg: tg
		       into: bLines.
	ovf := compiler
		       addrUlt: curSp
		       with: lim
		       tg: tg
		       into: bLines.
	bLines
		add: '  ' , hitEv , ' = or i1 ' , hbDue , ', ' , ovf;
		add: '  br i1 ' , hitEv , ', label %' , lEv , ', label %' , lGo , ', !prof !1';
		add: lEv , ':'.
	hasTos
		ifTrue: [
			spFl := compiler
				        addrAddConst: curSp
				        delta: -8
				        tg: tg
				        into: bLines.
			compiler
				addrStType: 'i64'
				value: curTos
				to: spFl
				offset: 0
				align: 8
				tg: tg
				into: bLines.
			compiler
				branchMerge: compiler mColdEvents
				from: lEv
				values: { ipNext. spFl. '%fpb'. '%method' }
				into: bLines ]
		ifFalse: [
			compiler
				branchMerge: compiler mColdEvents
				from: lEv
				values: { ipNext. curSp. '%fpb'. '%method' }
				into: bLines ].
	bLines add: lGo , ':'.
	compiler
		emitFetchDispatchFrom: lGo
		ip: ipNext
		sp: curSp
		fpb: '%fpb'
		tos: curTos
		method: '%method'
		outTos: (hasTos
				 ifTrue: [ 1 ]
				 ifFalse: [ 0 ])
		tg: tg
		into: bLines.
	curExitLbl := lGo.
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerBranchIfBoolean: isTrueBranch args: args [

	| cond delta blen wantV otherV eqWant lTake lChk2 lFall lMbb spAfter ipT eqOther spAfter2 ipF |
	cond := args first.
	delta := args second.
	blen := args third.
	wantV := isTrueBranch
		         ifTrue: [ '%vm_true' ]
		         ifFalse: [ '%vm_false' ].
	otherV := isTrueBranch
		          ifTrue: [ '%vm_false' ]
		          ifFalse: [ '%vm_true' ].
	eqWant := tg next: 'eqw'.
	lTake := tg label: 'take'.
	lChk2 := tg label: 'chk2'.
	lFall := tg label: 'fall'.
	lMbb := tg label: 'mbb'.
	bLines
		add: '  ' , eqWant , ' = icmp eq i64 ' , cond , ', ' , wantV;
		add: '  br i1 ' , eqWant , ', label %' , lTake , ', label %' , lChk2;
		add: lTake , ':'.
	spAfter := hasTos
		           ifTrue: [ curSp ]
		           ifFalse: [
			           compiler
				           addrAddConst: curSp
				           delta: 8
				           tg: tg
				           into: bLines ].
	ipT := self lowerRelativeStepDelta: delta blen: blen.
	compiler
		emitFetchDispatchFrom: lTake
		ip: ipT
		sp: spAfter
		fpb: '%fpb'
		tos: curTos
		method: '%method'
		outTos: 0
		tg: tg
		into: bLines.
	bLines add: lChk2 , ':'.
	eqOther := tg next: 'eqo'.
	bLines
		add: '  ' , eqOther , ' = icmp eq i64 ' , cond , ', ' , otherV;
		add: '  br i1 ' , eqOther , ', label %' , lFall , ', label %' , lMbb , ', !prof !0';
		add: lFall , ':'.
	spAfter2 := hasTos
		            ifTrue: [ curSp ]
		            ifFalse: [
			            compiler
				            addrAddConst: curSp
				            delta: 8
				            tg: tg
				            into: bLines ].
	ipF := compiler
		       addrAddConst: '%ip'
		       delta: blen asInteger
		       tg: tg
		       into: bLines.
	compiler
		emitFetchDispatchFrom: lFall
		ip: ipF
		sp: spAfter2
		fpb: '%fpb'
		tos: curTos
		method: '%method'
		outTos: 0
		tg: tg
		into: bLines.
	bLines add: lMbb , ':'.
	hasTos
		ifTrue: [
			compiler
				branchMerge: compiler mColdGenS1
				from: lMbb
				values: { '%ip'. curSp. '%fpb'. '%method'. curTos }
				into: bLines ]
		ifFalse: [
			compiler
				branchMerge: compiler mColdGenS0
				from: lMbb
				values: { '%ip'. curSp. '%fpb'. '%method' }
				into: bLines ].
	curExitLbl := lMbb.
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerNeedsWriteBarrierDst: dst args: args [

	| rcvrV hdrV valV vtag vptr lChk lDone prevLbl smask omask nmask nstart rm vm cOld cNew cNs hrem cUnrem a1 a2 a3 need32 |
	rcvrV := args first.
	hdrV := args second.
	valV := args third.
	vtag := tg next: 'wbvt'.
	vptr := tg next: 'wbvp'.
	lChk := tg label: 'wbchk'.
	lDone := tg label: 'wbdone'.
	prevLbl := curExitLbl.
	bLines
		add: '  ' , vtag , ' = and i64 ' , valV , ', 7';
		add: '  ' , vptr , ' = icmp eq i64 ' , vtag , ', 0';
		add: '  br i1 ' , vptr , ', label %' , lChk , ', label %' , lDone , ', !prof !1';
		add: lChk , ':'.
	smask := compiler
		         emitLoadVmType: 'i64'
		         offset: LLVMHotStateOffsets offSpaceMask
		         tg: tg
		         into: bLines.
	omask := compiler
		         emitLoadVmType: 'i64'
		         offset: LLVMHotStateOffsets offOldMask
		         tg: tg
		         into: bLines.
	nmask := compiler
		         emitLoadVmType: 'i64'
		         offset: LLVMHotStateOffsets offNewMask
		         tg: tg
		         into: bLines.
	nstart := compiler
		          emitLoadVmType: 'i64'
		          offset: LLVMHotStateOffsets offNewStart
		          tg: tg
		          into: bLines.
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
	need32 := tg next: 'wbn32'.
	bLines
		add: '  ' , rm , ' = and i64 ' , rcvrV , ', ' , smask;
		add: '  ' , cOld , ' = icmp eq i64 ' , rm , ', ' , omask;
		add: '  ' , vm , ' = and i64 ' , valV , ', ' , smask;
		add: '  ' , cNew , ' = icmp eq i64 ' , vm , ', ' , nmask;
		add: '  ' , cNs , ' = icmp uge i64 ' , valV , ', ' , nstart;
		add: '  ' , hrem , ' = and i32 ' , hdrV , ', 536870912';
		add: '  ' , cUnrem , ' = icmp eq i32 ' , hrem , ', 0';
		add: '  ' , a1 , ' = and i1 ' , cOld , ', ' , cNew;
		add: '  ' , a2 , ' = and i1 ' , a1 , ', ' , cNs;
		add: '  ' , a3 , ' = and i1 ' , a2 , ', ' , cUnrem.
	compiler address32
		ifTrue: [ bLines add: '  ' , need32 , ' = zext i1 ' , a3 , ' to i32' ]
		ifFalse: [
			| permS isPerm need |
			permS := compiler
				         emitLoadVmType: 'i64'
				         offset: LLVMHotStateOffsets offPermStart
				         tg: tg
				         into: bLines.
			isPerm := tg next: 'wbperm'.
			need := tg next: 'wbneed'.
			bLines
				add: '  ' , isPerm , ' = icmp uge i64 ' , rcvrV , ', ' , permS;
				add: '  ' , need , ' = or i1 ' , isPerm , ', ' , a3;
				add: '  ' , need32 , ' = zext i1 ' , need , ' to i32' ].
	bLines
		add: '  br label %' , lDone;
		add: lDone , ':';
		add: '  ' , dst , ' = phi i32 [ 0, %' , prevLbl , ' ], [ ' , need32 , ', %' , lChk , ' ]'.
	curExitLbl := lDone
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerRelativeStepDelta: deltaStr blen: blenStr [

	| step32 d64 step |
	compiler address32
		ifTrue: [
			step32 := tg next: 'step32'.
			bLines add: '  ' , step32 , ' = add i32 ' , deltaStr , ', ' , blenStr.
			^ compiler
				  addrAddI32: '%ip'
				  delta: step32
				  signed: true
				  tg: tg
				  into: bLines ]
		ifFalse: [
			d64 := tg next: 'd64'.
			step := tg next: 'step'.
			bLines
				add: '  ' , d64 , ' = sext i32 ' , deltaStr , ' to i64';
				add: '  ' , step , ' = add i64 ' , d64 , ', ' , blenStr.
			^ compiler
				  addrAddI64: '%ip'
				  delta: step
				  tg: tg
				  into: bLines ]
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerReturningFrameOrStackIntrinsic: name dst: dst args: args [

	name = 'vm_imm_slot' ifTrue: [
		slotSpec isInteger
			ifTrue: [ bLines add: '  ' , dst , ' = add i32 ' , slotSpec printString , ', 0' ]
			ifFalse: [
				slotSpec = 'mask15' ifTrue: [
					bLines add: '  ' , dst , ' = and i32 %bc, 15'.
					^ true ].
				slotSpec = 'mask31' ifTrue: [
					bLines add: '  ' , dst , ' = and i32 %bc, 31'.
					^ true ].
				slotSpec = 'mask7' ifTrue: [
					bLines add: '  ' , dst , ' = and i32 %bc, 7'.
					^ true ].
				slotSpec = 'sub96' ifTrue: [
					bLines add: '  ' , dst , ' = sub i32 %bc, ' , (inTos = 1
							 ifTrue: [ '352' ]
							 ifFalse: [ '96' ]).
					^ true ].
				self error: 'Unknown slot_spec: ' , slotSpec printString ].
		^ true ].
	name = 'vm_imm_u8' ifTrue: [
		| bv |
		bv := compiler
			      addrLdType: 'i8'
			      from: '%ip'
			      offset: args first asInteger
			      align: 1
			      tg: tg
			      into: bLines.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_imm_i8' ifTrue: [
		| bv |
		bv := compiler
			      addrLdType: 'i8'
			      from: '%ip'
			      offset: args first asInteger
			      align: 1
			      tg: tg
			      into: bLines.
		bLines add: '  ' , dst , ' = sext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_stack_pop' ifTrue: [
		self emitPop: dst.
		^ true ].
	name = 'vm_stack_peek' ifTrue: [
		| depth memDepth |
		depth := args first asInteger.
		(hasTos and: [ depth = 0 ])
			ifTrue: [ bLines add: '  ' , dst , ' = add i64 ' , curTos , ', 0' ]
			ifFalse: [
				memDepth := hasTos
					            ifTrue: [ depth - 1 ]
					            ifFalse: [ depth ].
				compiler
					addrLdType: 'i64'
					from: curSp
					offset: memDepth * 8
					align: 8
					dst: dst
					tg: tg
					into: bLines ].
		^ true ].
	name = 'vm_stack_peek_dyn' ifTrue: [
		self assertConsistent: hasTos not description: 'vm_stack_peek_dyn requires flushed stack'.
		compiler address32
			ifTrue: [
				| off32 pa |
				off32 := tg next: 'pko'.
				bLines add: '  ' , off32 , ' = shl i32 ' , args first , ', 3'.
				pa := compiler
					      addrAddI32: curSp
					      delta: off32
					      tg: tg
					      into: bLines.
				compiler
					addrLdType: 'i64'
					from: pa
					offset: 0
					align: 8
					dst: dst
					tg: tg
					into: bLines ]
			ifFalse: [
				| idx64 p |
				idx64 := tg next: 'pkd'.
				p := tg next: 'pkp'.
				bLines
					add: '  ' , idx64 , ' = zext i32 ' , args first , ' to i64';
					add: '  ' , p , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , idx64;
					add: '  ' , dst , ' = load i64, ptr ' , p , ', align 8' ].
		^ true ].
	name = 'vm_get_receiver' ifTrue: [
		compiler
			addrLdType: 'i64'
			from: '%fpb'
			offset: compiler fpBias - 32
			align: 8
			dst: dst
			tg: tg
			into: bLines.
		^ true ].
	name = 'vm_get_method' ifTrue: [
		bLines add: '  ' , dst , ' = add i64 %method, 0'.
		^ true ].
	name = 'vm_read_method_header' ifTrue: [
		| ma |
		ma := compiler oopToAddr: '%method' tg: tg into: bLines.
		compiler
			addrLdType: 'i64'
			from: ma
			offset: 8
			align: 8
			dst: dst
			tg: tg
			into: bLines.
		^ true ].
	name = 'vm_read_literal' ifTrue: [
		| ma |
		ma := compiler oopToAddr: '%method' tg: tg into: bLines.
		compiler address32
			ifTrue: [
				| off32 base |
				off32 := tg next: 'loff'.
				bLines add: '  ' , off32 , ' = shl i32 ' , args first , ', 3'.
				base := compiler
					        addrAddI32: ma
					        delta: off32
					        tg: tg
					        into: bLines.
				compiler
					addrLdType: 'i64'
					from: base
					offset: 16
					align: 8
					dst: dst
					tg: tg
					into: bLines ]
			ifFalse: [
				| idx64 off base lp |
				idx64 := tg next: 'lidx'.
				off := tg next: 'loff'.
				base := tg next: 'lbase'.
				lp := tg next: 'lp'.
				bLines
					add: '  ' , idx64 , ' = zext i32 ' , args first , ' to i64';
					add: '  ' , off , ' = shl nuw nsw i64 ' , idx64 , ', 3';
					add: '  ' , base , ' = getelementptr inbounds i8, ptr ' , ma , ', i64 ' , off;
					add: '  ' , lp , ' = getelementptr inbounds i8, ptr ' , base , ', i64 16';
					add: '  ' , dst , ' = load i64, ptr ' , lp , ', align 8' ].
		^ true ].
	name = 'vm_get_temp' ifTrue: [
		| pair constIdx |
		constIdx := ((self isUnsignedDigits: args first) not and: [ slotSpec isInteger ])
			            ifTrue: [ slotSpec ]
			            ifFalse: [
				            (self isUnsignedDigits: args first)
					            ifTrue: [ args first asInteger ]
					            ifFalse: [ nil ] ].
		pair := self emitTempBaseAndOffForIndexExpr: args first constIndex: constIdx.
		compiler
			addrLdType: 'i64'
			from: pair first
			offset: pair second
			align: 8
			dst: dst
			tg: tg
			into: bLines.
		^ true ].
	name = 'vm_get_temp_dyn' ifTrue: [
		| pair |
		pair := self emitTempBaseAndOffForIndexExpr: args first constIndex: nil.
		compiler
			addrLdType: 'i64'
			from: pair first
			offset: pair second
			align: 8
			dst: dst
			tg: tg
			into: bLines.
		^ true ].
	name = 'vm_frame_has_context' ifTrue: [
		| bv |
		bv := compiler
			      addrLdType: 'i8'
			      from: '%fpb'
			      offset: compiler fpBias - 22
			      align: 1
			      tg: tg
			      into: bLines.
		bLines add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_frame_context' ifTrue: [
		compiler
			addrLdType: 'i64'
			from: '%fpb'
			offset: compiler fpBias - 16
			align: 8
			dst: dst
			tg: tg
			into: bLines.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerReturningOrTerminatingIntrinsic: name dst: dst args: args [

	(self lowerReturningFrameOrStackIntrinsic: name dst: dst args: args) ifTrue: [ ^ self ].
	(self lowerReturningVmOrMemIntrinsic: name dst: dst args: args) ifTrue: [ ^ self ].
	(self tryLowerTerminatingIntrinsic: name args: args) ifTrue: [ ^ self ].
	self error: 'Unhandled returning intrinsic in ' , tag , ': ' , name
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerReturningVmOrMemIntrinsic: name dst: dst args: args [

	name = 'vm_nil' ifTrue: [
		bLines add: '  ' , dst , ' = add i64 %vm_nil, 0'.
		^ true ].
	name = 'vm_true' ifTrue: [
		bLines add: '  ' , dst , ' = add i64 %vm_true, 0'.
		^ true ].
	name = 'vm_false' ifTrue: [
		bLines add: '  ' , dst , ' = add i64 %vm_false, 0'.
		^ true ].
	name = 'vm_hidden_roots' ifTrue: [
		compiler
			emitLoadVmType: 'i64'
			offset: LLVMHotStateOffsets offHiddenRoots
			dst: dst
			tg: tg
			into: bLines.
		^ true ].
	name = 'vm_special_selector' ifTrue: [
		| sels |
		sels := compiler
			        emitLoadVmAddrOffset: LLVMHotStateOffsets offSplSels
			        tg: tg
			        into: bLines.
		compiler address32
			ifTrue: [
				| i16 base |
				i16 := tg next: 'spl16'.
				bLines add: '  ' , i16 , ' = shl i32 ' , args first , ', 4'.
				base := compiler
					        addrAddI32: sels
					        delta: i16
					        tg: tg
					        into: bLines.
				compiler
					addrLdType: 'i64'
					from: base
					offset: 8
					align: 8
					dst: dst
					tg: tg
					into: bLines ]
			ifFalse: [
				| i64 i16 base ep |
				i64 := tg next: 'spli'.
				i16 := tg next: 'spl16'.
				base := tg next: 'splb'.
				ep := tg next: 'splep'.
				bLines
					add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64';
					add: '  ' , i16 , ' = shl nuw nsw i64 ' , i64 , ', 4';
					add: '  ' , base , ' = getelementptr inbounds i8, ptr ' , sels , ', i64 ' , i16;
					add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , base , ', i64 8';
					add: '  ' , dst , ' = load i64, ptr ' , ep , ', align 8' ].
		^ true ].
	name = 'vm_special_nargs' ifTrue: [
		| sels val sh |
		sels := compiler
			        emitLoadVmAddrOffset: LLVMHotStateOffsets offSplSels
			        tg: tg
			        into: bLines.
		compiler address32
			ifTrue: [
				| i16 base |
				i16 := tg next: 'spl16'.
				bLines add: '  ' , i16 , ' = shl i32 ' , args first , ', 4'.
				base := compiler
					        addrAddI32: sels
					        delta: i16
					        tg: tg
					        into: bLines.
				val := compiler
					       addrLdType: 'i64'
					       from: base
					       offset: 16
					       align: 8
					       tg: tg
					       into: bLines ]
			ifFalse: [
				| i64 i16 base ep |
				i64 := tg next: 'spli'.
				i16 := tg next: 'spl16'.
				base := tg next: 'splb'.
				ep := tg next: 'splep'.
				val := tg next: 'splv'.
				bLines
					add: '  ' , i64 , ' = zext i32 ' , args first , ' to i64';
					add: '  ' , i16 , ' = shl nuw nsw i64 ' , i64 , ', 4';
					add: '  ' , base , ' = getelementptr inbounds i8, ptr ' , sels , ', i64 ' , i16;
					add: '  ' , ep , ' = getelementptr inbounds i8, ptr ' , base , ', i64 16';
					add: '  ' , val , ' = load i64, ptr ' , ep , ', align 8' ].
		sh := tg next: 'splsh'.
		bLines
			add: '  ' , sh , ' = lshr i64 ' , val , ', 3';
			add: '  ' , dst , ' = trunc i64 ' , sh , ' to i32'.
		^ true ].
	name = 'vm_at_cache_entry' ifTrue: [
		self lowerAtCacheEntryDst: dst args: args.
		^ true ].
	name = 'vm_needs_write_barrier' ifTrue: [
		self lowerNeedsWriteBarrierDst: dst args: args.
		^ true ].
	name = 'vm_point_header' ifTrue: [
		compiler
			emitLoadVmType: 'i64'
			offset: LLVMHotStateOffsets offPointHdr
			dst: dst
			tg: tg
			into: bLines.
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
		bLines
			add: '  ' , bv , ' = load i8, ptr ' , ep , ', align 1';
			add: '  ' , dst , ' = zext i8 ' , bv , ' to i32'.
		^ true ].
	name = 'vm_try_fuse_push_one_add' ifTrue: [
		hasTos
			ifTrue: [
				| nb eq96 eq97 hit nb32 |
				nb := compiler
					      addrLdType: 'i8'
					      from: '%ip'
					      offset: 1
					      align: 1
					      tg: tg
					      into: bLines.
				eq96 := tg next: 'feq96'.
				eq97 := tg next: 'feq97'.
				hit := tg next: 'fhit'.
				nb32 := tg next: 'fnb32'.
				bLines
					add: '  ' , eq96 , ' = icmp eq i8 ' , nb , ', 96';
					add: '  ' , eq97 , ' = icmp eq i8 ' , nb , ', 97';
					add: '  ' , hit , ' = or i1 ' , eq96 , ', ' , eq97;
					add: '  ' , nb32 , ' = zext i8 ' , nb , ' to i32';
					add: '  ' , dst , ' = select i1 ' , hit , ', i32 ' , nb32 , ', i32 0' ]
			ifFalse: [ bLines add: '  ' , dst , ' = add i32 0, 0' ].
		^ true ].
	name = 'vm_peek_next_op' ifTrue: [
		| nb |
		nb := compiler
			      addrLdType: 'i8'
			      from: '%ip'
			      offset: 1
			      align: 1
			      tg: tg
			      into: bLines.
		bLines add: '  ' , dst , ' = zext i8 ' , nb , ' to i32'.
		^ true ].
	name = 'vm_has_tos' ifTrue: [
		bLines add: '  ' , dst , ' = add i32 ' , (hasTos
				 ifTrue: [ '1' ]
				 ifFalse: [ '0' ]) , ', 0'.
		^ true ].
	^ false
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerSendClosureValueArgs: args [

	| nargsI rcvr rtag isPtr lChk lGo lSd ra rh rci isFcl0 pCcl ccl isCcl isFcl sels selv |
	nargsI := args first asInteger.
	self emitFlush.
	rcvr := compiler
		        addrLdType: 'i64'
		        from: curSp
		        offset: nargsI * 8
		        align: 8
		        tg: tg
		        into: bLines.
	rtag := tg next: 'cltag'.
	isPtr := tg next: 'clisptr'.
	lChk := tg label: 'clchk'.
	lGo := tg label: 'clgo'.
	lSd := tg label: 'clsd'.
	bLines
		add: '  ' , rtag , ' = and i64 ' , rcvr , ', 7';
		add: '  ' , isPtr , ' = icmp eq i64 ' , rtag , ', 0';
		add: '  br i1 ' , isPtr , ', label %' , lChk , ', label %' , lSd , ', !prof !0';
		add: lChk , ':'.
	ra := compiler oopToAddr: rcvr tg: tg into: bLines.
	rh := compiler
		      addrLdType: 'i32'
		      from: ra
		      offset: 0
		      align: 4
		      tg: tg
		      into: bLines.
	rci := tg next: 'clrci'.
	isFcl0 := tg next: 'clisfcl0'.
	pCcl := tg next: 'clpccl'.
	ccl := tg next: 'clccl'.
	isCcl := tg next: 'clisccl'.
	isFcl := tg next: 'clisfcl'.
	bLines
		add: '  ' , rci , ' = and i32 ' , rh , ', 4194303';
		add: '  ' , isFcl0 , ' = icmp eq i32 ' , rci , ', 38';
		add: '  ' , pCcl , ' = getelementptr inbounds i8, ptr %vm, i64 '
			, LLVMHotStateOffsets offCleanClCi printString;
		add: '  ' , ccl , ' = load i32, ptr ' , pCcl , ', align 4';
		add: '  ' , isCcl , ' = icmp eq i32 ' , rci , ', ' , ccl;
		add: '  ' , isFcl , ' = or i1 ' , isFcl0 , ', ' , isCcl;
		add: '  br i1 ' , isFcl , ', label %' , lGo , ', label %' , lSd , ', !prof !0';
		add: lGo , ':'.
	compiler
		branchMerge: compiler mClosure
		from: lGo
		values: {
				'%ip'.
				curSp.
				'%fpb'.
				'%method'.
				nargsI printString.
				rcvr.
				compiler nullAddr }
		into: bLines.
	bLines add: lSd , ':'.
	sels := compiler
		        emitLoadVmAddrOffset: LLVMHotStateOffsets offSplSels
		        tg: tg
		        into: bLines.
	selv := compiler
		        addrLdType: 'i64'
		        from: sels
		        offset: (nargsI = 1
				         ifTrue: [ 424 ]
				         ifFalse: [ 408 ])
		        align: 8
		        tg: tg
		        into: bLines.
	compiler
		branchMerge: compiler mSend
		from: lSd
		values: {
				'%ip'.
				curSp.
				'%fpb'.
				'%method'.
				selv.
				nargsI printString }
		into: bLines.
	curExitLbl := lSd.
	terminated := true
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> lowerVoidIntrinsic: name args: args [

	name = 'vm_stack_push' ifTrue: [
		self emitPush: args first.
		^ self ].
	name = 'vm_stack_replace_top' ifTrue: [
		hasTos
			ifTrue: [ curTos := args first ]
			ifFalse: [
				curSp := compiler
					         addrAddConst: curSp
					         delta: 8
					         tg: tg
					         into: bLines.
				curTos := args first.
				hasTos := true ].
		^ self ].
	name = 'vm_stack_drop' ifTrue: [
		self emitDrop: args first asInteger.
		^ self ].
	name = 'vm_stack_drop_dyn' ifTrue: [
		self assertConsistent: hasTos not description: 'vm_stack_drop_dyn requires flushed stack'.
		compiler address32
			ifTrue: [
				| c8 |
				c8 := tg next: 'drp8'.
				bLines add: '  ' , c8 , ' = shl i32 ' , args first , ', 3'.
				curSp := compiler
					         addrAddI32: curSp
					         delta: c8
					         tg: tg
					         into: bLines ]
			ifFalse: [
				| cnt64 spNew |
				cnt64 := tg next: 'drpc'.
				spNew := tg next: 'sp'.
				bLines
					add: '  ' , cnt64 , ' = zext i32 ' , args first , ' to i64';
					add: '  ' , spNew , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , cnt64.
				curSp := spNew ].
		^ self ].
	name = 'vm_stack_flush' ifTrue: [
		self emitFlush.
		^ self ].
	name = 'vm_set_temp' ifTrue: [
		| pair constIdx |
		constIdx := ((self isUnsignedDigits: args first) not and: [ slotSpec isInteger ])
			            ifTrue: [ slotSpec ]
			            ifFalse: [
				            (self isUnsignedDigits: args first)
					            ifTrue: [ args first asInteger ]
					            ifFalse: [ nil ] ].
		pair := self emitTempBaseAndOffForIndexExpr: args first constIndex: constIdx.
		compiler
			addrStType: 'i64'
			value: args second
			to: pair first
			offset: pair second
			align: 8
			tg: tg
			into: bLines.
		^ self ].
	name = 'vm_set_temp_dyn' ifTrue: [
		| pair |
		pair := self emitTempBaseAndOffForIndexExpr: args first constIndex: nil.
		compiler
			addrStType: 'i64'
			value: args second
			to: pair first
			offset: pair second
			align: 8
			tg: tg
			into: bLines.
		^ self ].
	name = 'vm_mem_stq' ifTrue: [
		| ep |
		ep := self emitMemPtrOop: args first offset: args second.
		bLines add: '  store i64 ' , args third , ', ptr ' , ep , ', align 8'.
		^ self ].
	name = 'vm_mem_stb' ifTrue: [
		| ep b8 |
		ep := self emitMemPtrOop: args first offset: args second.
		b8 := tg next: 'b8'.
		bLines
			add: '  ' , b8 , ' = trunc i32 ' , args third , ' to i8';
			add: '  store i8 ' , b8 , ', ptr ' , ep , ', align 1'.
		^ self ].
	self error: 'Unhandled void intrinsic in ' , tag , ': ' , name
]

{ #category : 'private - cfg' }
LLVMPass1WasmHandlerLowerer >> rewritePhiPairsIn: line labelRemap: labelRemap [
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
						  s nextPut: $[.
						  idx := idx + 1 ] ] ] ]
]

{ #category : 'accessing' }
LLVMPass1WasmHandlerLowerer >> slotSpec: anObject [

	slotSpec := anObject
]

{ #category : 'accessing' }
LLVMPass1WasmHandlerLowerer >> tag: aString [

	tag := aString
]

{ #category : 'private - intrinsics' }
LLVMPass1WasmHandlerLowerer >> tryLowerTerminatingIntrinsic: name args: args [

	name = 'vm_dispatch_next' ifTrue: [
		| blenV ipNext |
		blenV := args first.
		ipNext := (self isUnsignedDigits: blenV)
			          ifTrue: [
				          compiler
					          addrAddConst: '%ip'
					          delta: blenV asInteger
					          tg: tg
					          into: bLines ]
			          ifFalse: [
				          compiler
					          addrAddI32: '%ip'
					          delta: blenV
					          signed: false
					          tg: tg
					          into: bLines ].
		compiler
			emitFetchDispatchFrom: curExitLbl
			ip: ipNext
			sp: curSp
			fpb: '%fpb'
			tos: curTos
			method: '%method'
			outTos: (hasTos
					 ifTrue: [ 1 ]
					 ifFalse: [ 0 ])
			tg: tg
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_branch_rel' ifTrue: [
		| ipNext |
		ipNext := self lowerRelativeStepDelta: args first blen: args second.
		compiler
			emitFetchDispatchFrom: curExitLbl
			ip: ipNext
			sp: curSp
			fpb: '%fpb'
			tos: curTos
			method: '%method'
			outTos: (hasTos
					 ifTrue: [ 1 ]
					 ifFalse: [ 0 ])
			tg: tg
			into: bLines.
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
		| cond32 blenI cmpIp isT lT lF |
		cond32 := args first.
		blenI := args second asInteger.
		cmpIp := blenI ~= 1
			         ifTrue: [
				         compiler
					         addrAddConst: '%ip'
					         delta: blenI - 1
					         tg: tg
					         into: bLines ]
			         ifFalse: [ '%ip' ].
		isT := tg next: 'cmpt'.
		lT := tg label: 'ct'.
		lF := tg label: 'cf'.
		bLines
			add: '  ' , isT , ' = icmp ne i32 ' , cond32 , ', 0';
			add: '  br i1 ' , isT , ', label %' , lT , ', label %' , lF;
			add: lT , ':'.
		compiler
			branchMerge: compiler mCmpTrue
			from: lT
			values: { cmpIp. curSp. '%fpb'. '%method'. curTos }
			into: bLines.
		bLines add: lF , ':'.
		compiler
			branchMerge: compiler mCmpFalse
			from: lF
			values: { cmpIp. curSp. '%fpb'. '%method'. curTos }
			into: bLines.
		curExitLbl := lF.
		terminated := true.
		^ true ].
	name = 'vm_send_selector' ifTrue: [
		| selV nargsS blenS callerIp |
		selV := args first.
		nargsS := args second.
		blenS := args third.
		self emitFlush.
		callerIp := compiler
			            addrAddConst: '%ip'
			            delta: blenS asInteger - 1
			            tg: tg
			            into: bLines.
		compiler
			branchMerge: compiler mSend
			from: curExitLbl
			values: { callerIp. curSp. '%fpb'. '%method'. selV. nargsS }
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_send_super' ifTrue: [
		| selV supTag nargsS blenS callerIp rcvr |
		selV := args first.
		supTag := args second.
		nargsS := args third.
		blenS := args fourth.
		self emitFlush.
		callerIp := compiler
			            addrAddConst: '%ip'
			            delta: blenS asInteger - 1
			            tg: tg
			            into: bLines.
		compiler address32
			ifTrue: [
				| na8 rp |
				na8 := tg next: 'sna8'.
				bLines add: '  ' , na8 , ' = shl i32 ' , nargsS , ', 3'.
				rp := compiler
					      addrAddI32: curSp
					      delta: na8
					      tg: tg
					      into: bLines.
				rcvr := compiler
					        addrLdType: 'i64'
					        from: rp
					        offset: 0
					        align: 8
					        tg: tg
					        into: bLines ]
			ifFalse: [
				| na64 rp |
				na64 := tg next: 'sna64'.
				rp := tg next: 'srp'.
				rcvr := tg next: 'srcvr'.
				bLines
					add: '  ' , na64 , ' = zext i32 ' , nargsS , ' to i64';
					add: '  ' , rp , ' = getelementptr inbounds i64, ptr ' , curSp , ', i64 ' , na64;
					add: '  ' , rcvr , ' = load i64, ptr ' , rp , ', align 8' ].
		compiler
			branchMerge: compiler mSendTag
			from: curExitLbl
			values: { callerIp. curSp. '%fpb'. '%method'. selV. nargsS. rcvr. supTag }
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_send_closure_value' ifTrue: [
		self lowerSendClosureValueArgs: args.
		^ true ].
	name = 'vm_return_method' ifTrue: [
		compiler
			branchMerge: compiler mRetMethod
			from: curExitLbl
			values: {
					'%ip'.
					curSp.
					'%fpb'.
					'%method'.
					args first.
					(hasTos
						 ifTrue: [ 'true' ]
						 ifFalse: [ 'false' ]).
					curTos }
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_return_block' ifTrue: [
		compiler
			branchMerge: compiler mRetBlock
			from: curExitLbl
			values: {
					'%ip'.
					curSp.
					'%fpb'.
					'%method'.
					args first.
					(hasTos
						 ifTrue: [ 'true' ]
						 ifFalse: [ 'false' ]).
					curTos }
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_cold_generic' ifTrue: [
		hasTos
			ifTrue: [
				compiler
					branchMerge: compiler mColdGenS1
					from: curExitLbl
					values: { '%ip'. curSp. '%fpb'. '%method'. curTos }
					into: bLines ]
			ifFalse: [
				compiler
					branchMerge: compiler mColdGenS0
					from: curExitLbl
					values: { '%ip'. curSp. '%fpb'. '%method' }
					into: bLines ].
		terminated := true.
		^ true ].
	name = 'vm_cold_arith_mixed' ifTrue: [
		hasTos
			ifTrue: [
				compiler
					branchMerge: compiler mColdArithS1
					from: curExitLbl
					values: { '%ip'. curSp. '%fpb'. '%method'. curTos }
					into: bLines ]
			ifFalse: [
				compiler
					branchMerge: compiler mColdArithS0
					from: curExitLbl
					values: { '%ip'. curSp. '%fpb'. '%method' }
					into: bLines ].
		terminated := true.
		^ true ].
	name = 'vm_cold_float_box' ifTrue: [
		self assertConsistent: hasTos not description: 'vm_cold_float_box expects stack dropped'.
		compiler
			branchMerge: compiler mColdFbox
			from: curExitLbl
			values: { '%ip'. curSp. '%fpb'. '%method'. args first }
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_cold_marry_this_context' ifTrue: [
		self emitFlush.
		compiler
			branchMerge: compiler mColdMarryTc
			from: curExitLbl
			values: { '%ip'. curSp. '%fpb'. '%method' }
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_cold_marry_for_closure' ifTrue: [
		self emitFlush.
		compiler
			branchMerge: compiler mColdMarryCl
			from: curExitLbl
			values: { '%ip'. curSp. '%fpb'. '%method'. args first }
			into: bLines.
		terminated := true.
		^ true ].
	name = 'vm_cold_context_ivar' ifTrue: [
		self emitFlush.
		compiler
			branchMerge: compiler mColdCtxIvar
			from: curExitLbl
			values: { '%ip'. curSp. '%fpb'. '%method'. args first }
			into: bLines.
		terminated := true.
		^ true ].
	^ false
]

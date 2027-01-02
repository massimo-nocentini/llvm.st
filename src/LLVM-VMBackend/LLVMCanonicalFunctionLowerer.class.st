"
Lowers the blocks of a canonical bytecode function (`LLVMCanonicalFunction`), one after the other. It knows
what Pass 1 (native and WebAssembly) and Pass 2 have in common: which blocks are reachable, whether the top
of the stack is in the tos register at each block, and the phis of sp and tos where blocks meet.

A subclass lowers the `@vm_*` intrinsics. It keeps `curSp`, `curTos` and `hasTos` up to date, and `curExitLbl`
when it splits the block.
"
Class {
	#name : 'LLVMCanonicalFunctionLowerer',
	#superclass : 'Object',
	#instVars : [
		'canonicalFunction',
		'profMap',
		'inTos',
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
LLVMCanonicalFunctionLowerer >> addressType [
	"The type of the sp phis."

	^ 'ptr'
]

{ #category : 'private - cfg' }
LLVMCanonicalFunctionLowerer >> assertConsistent: aBoolean description: aString [

	aBoolean ifFalse: [ self error: self unitName , ': ' , aString ]
]

{ #category : 'accessing' }
LLVMCanonicalFunctionLowerer >> canonicalFunction: aCanonicalFunction [

	canonicalFunction := aCanonicalFunction
]

{ #category : 'private - cfg' }
LLVMCanonicalFunctionLowerer >> computeReachabilityAndTos [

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

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> emptyTos [
	"What stands for the tos register in a state that holds no value in it."

	^ '0'
]

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> enterBlock: lbl [
	"Start the lines of the block and set sp and tos to what its predecessors leave, by phis when they can differ.
	 The phis are placeholder lines until every predecessor is lowered."

	| livePreds |
	livePreds := self livePredecessorsOf: lbl.
	hasTos := blockInTos at: lbl.
	curExitLbl := prefix , lbl.
	bLines := OrderedCollection with: curExitLbl , ':'.
	curTos := self emptyTos.

	lbl = self entryLabel ifTrue: [
		curSp := '%sp'.
		hasTos ifTrue: [ curTos := '%tos' ].
		^ self ].
	(livePreds size = 1 and: [ blockExitState includesKey: livePreds first ]) ifTrue: [
		| predState |
		predState := blockExitState at: livePreds first.
		curSp := predState at: 1.
		curTos := predState at: 2.
		^ self ].
	curSp := tg next: 'spphi'.
	blockSpPhi at: lbl put: curSp.
	bLines add: '  ' , (self spPlaceholderOf: lbl).
	hasTos ifTrue: [
		curTos := tg next: 'tosphi'.
		blockTosPhi at: lbl put: curTos.
		bLines add: '  ' , (self tosPlaceholderOf: lbl) ]
]

{ #category : 'private - cfg' }
LLVMCanonicalFunctionLowerer >> entryLabel [

	^ canonicalFunction blocks first label
]

{ #category : 'accessing' }
LLVMCanonicalFunctionLowerer >> inTos: anInteger [

	inTos := anInteger
]

{ #category : 'initialization' }
LLVMCanonicalFunctionLowerer >> initialize [

	super initialize.
	inTos := 0
]

{ #category : 'private - cfg' }
LLVMCanonicalFunctionLowerer >> livePredecessorsOf: lbl [

	^ (predsMap at: lbl) select: [ :p | reachable includes: p ]
]

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> lowerBlock: aBlock [

	self enterBlock: aBlock label.
	terminated := false.
	aBlock lines do: [ :raw |
		terminated ifFalse: [ self lowerLine: raw ] ].
	blockExitState at: aBlock label put: { curSp. curTos. hasTos. curExitLbl }.
	emittedBlocks add: { aBlock label. bLines }
]

{ #category : 'lowering' }
LLVMCanonicalFunctionLowerer >> lowerBlocksWithPrefix: aString [
	"Lower the reachable blocks, with every name starting with aString, and answer their lines."

	prefix := aString.
	tg := LLVMTempNameGenerator prefix: prefix.
	self computeReachabilityAndTos.
	blockExitState := Dictionary new.
	blockSpPhi := Dictionary new.
	blockTosPhi := Dictionary new.
	emittedBlocks := OrderedCollection new.
	canonicalFunction blocks do: [ :b |
		(reachable includes: b label) ifTrue: [ self lowerBlock: b ] ].
	^ self resolvedLines
]

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> lowerLine: rawLine [

	| ln mRet mVoid |
	ln := LLVMCanonicalModule cleanIrLine: rawLine prefix: prefix profMap: profMap.
	mRet := LLVMCanonicalModule parseCallRetLine: ln.
	mRet ifNotNil: [
		self
			lowerReturningIntrinsic: (mRet at: 3)
			dst: (mRet at: 1)
			args: (LLVMCanonicalModule parseArgs: (mRet at: 4)).
		^ self ].
	mVoid := LLVMCanonicalModule parseCallVoidLine: ln.
	mVoid ifNotNil: [
		self
			lowerVoidIntrinsic: (mVoid at: 1)
			args: (LLVMCanonicalModule parseArgs: (mVoid at: 2)).
		^ self ].
	bLines add: ln
]

{ #category : 'private - intrinsics' }
LLVMCanonicalFunctionLowerer >> lowerReturningIntrinsic: name dst: dst args: args [

	^ self subclassResponsibility
]

{ #category : 'private - intrinsics' }
LLVMCanonicalFunctionLowerer >> lowerVoidIntrinsic: name args: args [

	^ self subclassResponsibility
]

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> phiNamed: phiName type: tyString block: lbl stateIndex: anInteger [
	"The phi of sp (stateIndex 1) or tos (stateIndex 2) over the exit states of the predecessors of the block."

	^ '  ' , phiName , ' = phi ' , tyString , ' '
	  , (', ' join: ((self livePredecessorsOf: lbl) collect: [ :p |
			   | state |
			   state := blockExitState at: p.
			   '[ ' , (state at: anInteger) , ', %' , (state at: 4) , ' ]' ]))
]

{ #category : 'accessing' }
LLVMCanonicalFunctionLowerer >> profMap: aDictionary [

	profMap := aDictionary
]

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> resolvedLines [
	"The lines of all blocks, with the phis over the blocks that now end their predecessors. The phis made
	 inside a block, by the write barrier and the allocation, already name the right labels."

	| labelRemap out |
	labelRemap := Dictionary new: blockExitState size.
	blockExitState keysAndValuesDo: [ :lbl :st |
		labelRemap at: prefix , lbl put: (st at: 4) ].
	out := OrderedCollection new.
	emittedBlocks do: [ :pair |
		| lbl spPlaceholder tosPlaceholder |
		lbl := pair at: 1.
		spPlaceholder := self spPlaceholderOf: lbl.
		tosPlaceholder := self tosPlaceholderOf: lbl.
		(pair at: 2) do: [ :line |
			| trimmed |
			trimmed := line trimBoth.
			out add: (trimmed = spPlaceholder
					 ifTrue: [ self phiNamed: (blockSpPhi at: lbl) type: self addressType block: lbl stateIndex: 1 ]
					 ifFalse: [
						 trimmed = tosPlaceholder
							 ifTrue: [ self phiNamed: (blockTosPhi at: lbl) type: 'i64' block: lbl stateIndex: 2 ]
							 ifFalse: [
								 ((line includesSubstring: ' = phi ') and: [
									  ((line includesSubstring: 'wbchk') or: [
										   line includesSubstring: 'allocok' ]) not ])
									 ifTrue: [ self rewritePhiPairsIn: line labelRemap: labelRemap ]
									 ifFalse: [ line ] ] ]) ] ].
	^ out
]

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> rewritePhiPairsIn: line labelRemap: labelRemap [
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

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> spPlaceholderOf: lbl [

	^ '__SP_PHI__' , lbl , '__'
]

{ #category : 'private - blocks' }
LLVMCanonicalFunctionLowerer >> tosPlaceholderOf: lbl [

	^ '__TOS_PHI__' , lbl , '__'
]

{ #category : 'private - cfg' }
LLVMCanonicalFunctionLowerer >> unitName [
	"The name of the function made, for error messages."

	^ self subclassResponsibility
]

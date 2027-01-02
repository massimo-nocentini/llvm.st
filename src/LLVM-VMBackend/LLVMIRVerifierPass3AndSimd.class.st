"
Pass 3 Offline Whole-Method AOT (`pass3-aot`, including iterative Tarjan SCC
cycle detection, direct/periodic safepoints, bounded `<= 256` strip-mined
inner vector loops, `%ext_b` i64 / `op_ret_top` / `scan_leaf` / `g_aot_epoch`
guards) and Stage 3 Single-Source SIMD Primitives (`simd-prims`, `.ll` +
`llvm-objdump -d` disassembly text + pure-Smalltalk ELF64 `.text` machine-code
SSE2/NEON vector verification) for `LLVMIRVerifier`.
"
Class {
	#name : 'LLVMIRVerifierPass3AndSimd',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> buildCfgFor: fn [

	| blocks succs |
	blocks := fn at: #blocks.
	succs := Dictionary new: blocks size * 2.
	(fn at: #blockOrder) do: [ :blk |
		| sList |
		sList := OrderedCollection new.
		(blocks at: blk) do: [ :pair |
			| ins |
			ins := pair second.
			((ins beginsWith: 'br ') or: [
				 (ins beginsWith: 'switch ') or: [
					 (ins beginsWith: 'i32 ') or: [ ins beginsWith: 'i64 ' ] ] ])
				ifTrue: [
					(self extractBranchLabelsIn: ins) do: [ :lbl |
						(blocks includesKey: lbl) ifTrue: [ sList add: lbl ] ] ] ].
		succs at: blk put: sList asArray ].
	^ succs
]

{ #category : 'private - pass3' }
LLVMIRVerifierPass3AndSimd class >> checkAotExecClosure: ec isWasm: isWasm errors: errors [

	| foundExtB blocks |
	foundExtB := false.
	blocks := ec at: #blocks.
	(ec at: #blockOrder) do: [ :blk |
		(blocks at: blk) do: [ :pair |
			| lineno ins ty1 ty2 |
			lineno := pair first.
			ins := pair second.
			ty1 := self matchPhiTypeForVar: '%ext_b' in: ins.
			ty1 ifNotNil: [
				foundExtB := true.
				ty1 = 'i64' ifFalse: [
					errors add:
						'L' , lineno printString
						, ' (@llvmir_aot_exec_closure): `%ext_b` must be `i64`, got `'
						, ty1 , '`' ] ].
			ty2 := self matchPhiTypeForVar: '%ext_b_next' in: ins.
			(ty2 notNil and: [ ty2 ~= 'i64' ]) ifTrue: [
				errors add:
					'L' , lineno printString
					, ' (@llvmir_aot_exec_closure): `%ext_b_next` must be `i64`, got `'
					, ty2 , '`' ].
			((blk = 'op_ext_b' or: [ blk = 'op_push_int_u8' ]) and: [
				 (ins includesSubstring: 'trunc ') and: [
					 (ins includesSubstring: '%ext_b') and: [
						 ins includesSubstring: ' to i32' ] ] ]) ifTrue: [
				errors add:
					'L' , lineno printString
					, ' (@llvmir_aot_exec_closure): forbidden truncation of `%ext_b` to `i32` in `'
					, blk , '`: ' , ins ] ] ].
	foundExtB ifFalse: [
		errors add:
			'L' , (ec at: #lineNo) printString
			, ': `@llvmir_aot_exec_closure` missing `%ext_b = phi i64` anchor' ].

	(blocks includesKey: 'op_ret_top')
		ifFalse: [
			errors add:
				'L' , (ec at: #lineNo) printString
				, ': `@llvmir_aot_exec_closure` missing `op_ret_top:` anchor block' ]
		ifTrue: [
			| rtInsns guardVar guardOk stop |
			rtInsns := blocks at: 'op_ret_top'.
			guardVar := nil.
			guardOk := false.
			stop := false.
			rtInsns do: [ :pair |
				stop ifFalse: [
					| lineno ins cmpVar |
					lineno := pair first.
					ins := pair second.
					((ins includesSubstring: 'getelementptr') and: [
						 (ins includesSubstring: '%estk') and: [ guardOk not ] ])
						ifTrue: [
							errors add:
								'L' , lineno printString
								, ' (@llvmir_aot_exec_closure): `op_ret_top` reads `%estk` before `%d == 0` guard'.
							stop := true ]
						ifFalse: [
							cmpVar := self matchRetTopCmpIn: ins.
							cmpVar
								ifNotNil: [ guardVar := cmpVar ]
								ifNil: [
									(guardVar notNil and: [
										 ins beginsWith:
											 'br i1 ' , guardVar , ', label %bail_generic,' ])
										ifTrue: [
											guardOk := true.
											stop := true ] ] ] ] ].
			guardOk ifFalse: [
				errors add:
					'L' , (ec at: #lineNo) printString
					, ': `@llvmir_aot_exec_closure` `op_ret_top:` missing `%d == 0 -> br label %bail_generic` guard' ] ].

	(blocks includesKey: 'ju_back') ifTrue: [
		| jbInsns limNeedle hasLim hasBail hasHb |
		jbInsns := blocks at: 'ju_back'.
		limNeedle := isWasm
			             ifTrue: [ 'load ptr,' ]
			             ifFalse: [ 'load volatile ptr,' ].
		hasLim := jbInsns anySatisfy: [ :p | p second includesSubstring: limNeedle ].
		hasBail := jbInsns anySatisfy: [ :p |
			           p second includesSubstring: 'label %bail_generic' ].
		hasHb := isWasm not or: [
			         jbInsns anySatisfy: [ :p |
				         p second includesSubstring: '@ioHeartbeatPollCountdown' ] ].
		(hasLim and: [ hasBail and: [ hasHb ] ]) ifFalse: [
			errors add:
				'L' , (ec at: #lineNo) printString
				, ': `@llvmir_aot_exec_closure` `ju_back:` missing stackLimit/heartbeat -> %bail_generic safepoint' ] ]
]

{ #category : 'private - pass3' }
LLVMIRVerifierPass3AndSimd class >> checkAotScanLeaf: sl errors: errors [

	| blocks chkInsns r93Var r94Var is252Var and25294Var retOk |
	blocks := sl at: #blocks.
	(blocks includesKey: 'ok_3_st_chk') ifFalse: [
		errors add:
			'L' , (sl at: #lineNo) printString
			, ': `@llvmir_aot_scan_leaf` missing `ok_3_st_chk:` anchor block'.
		^ self ].
	chkInsns := blocks at: 'ok_3_st_chk'.
	r93Var := nil.
	r94Var := nil.
	is252Var := nil.
	and25294Var := nil.
	retOk := false.
	chkInsns do: [ :pair |
		| ins |
		ins := pair second.
		(self matchIcmpEqI32Const: '93' anyLhsIn: ins) ifNotNil: [ :v |
			r93Var := v ].
		(self matchIcmpEqI32Const: '94' anyLhsIn: ins) ifNotNil: [ :v |
			r94Var := v ].
		(self matchIcmpEqI32Var: '%sop' const: '252' in: ins) ifNotNil: [ :v |
			is252Var := v ].
		(r94Var notNil and: [ is252Var notNil ]) ifTrue: [
			(self
				 matchBitwiseI1Op: 'and'
				 varA: is252Var
				 varB: r94Var
				 in: ins) ifNotNil: [ :v | and25294Var := v ] ].
		(r93Var notNil and: [ and25294Var notNil ]) ifTrue: [
			(self
				 matchBitwiseI1Op: 'or'
				 varA: r93Var
				 varB: and25294Var
				 in: ins) ifNotNil: [ :v | retOk := true ] ] ].
	retOk ifFalse: [
		errors add:
			'L' , (sl at: #lineNo) printString
			, ': `@llvmir_aot_scan_leaf` `ok_3_st_chk:` does not enforce (op==252 && next==94) || next==93 to reject (253, 94)' ]
]

{ #category : 'private - pass3' }
LLVMIRVerifierPass3AndSimd class >> checkEpochGuardInHelper: fn callPredicate: callPred callLabel: callLabel errors: errors [

	| epPtrs pEpVars epLoadsBefore epLoadsAfter seenCall compared |
	epPtrs := Set new.
	pEpVars := Set new.
	epLoadsBefore := OrderedCollection new.
	epLoadsAfter := OrderedCollection new.
	seenCall := false.
	compared := false.

	(fn at: #blockOrder) do: [ :blk |
		((fn at: #blocks) at: blk) do: [ :pair |
			| ins |
			ins := pair second.
			(callPred value: ins)
				ifTrue: [ seenCall := true ]
				ifFalse: [
					(self matchEpochGepIn: ins)
						ifNotNil: [ :gv | pEpVars add: gv ]
						ifNil: [
							(self matchTypedLoad: 'ptr' in: ins)
								ifNotNil: [ :lp |
									(pEpVars includes: lp second) ifTrue: [
										epPtrs add: lp first ] ]
								ifNil: [
									(self matchTypedLoad: 'i64' in: ins)
										ifNotNil: [ :li |
											(epPtrs includes: li second) ifTrue: [
												seenCall
													ifTrue: [ epLoadsAfter add: li first ]
													ifFalse: [ epLoadsBefore add: li first ] ] ]
										ifNil: [
											seenCall ifTrue: [
												(self matchIcmpEqI64VarsIn: ins) ifNotNil: [ :ab |
													| a b |
													a := ab first.
													b := ab second.
													(((epLoadsBefore includes: a) and: [
														  epLoadsAfter includes: b ]) or: [
														 (epLoadsBefore includes: b) and: [
															 epLoadsAfter includes: a ] ]) ifTrue: [
														compared := true ] ] ] ] ] ] ] ] ].

	seenCall ifFalse: [
		errors add:
			'L' , (fn at: #lineNo) printString , ': @' , (fn at: #name)
			, ' missing call to ' , callLabel.
		^ false ].
	(epLoadsBefore isEmpty or: [ epLoadsAfter isEmpty or: [ compared not ] ])
		ifTrue: [
			errors add:
				'L' , (fn at: #lineNo) printString , ': @' , (fn at: #name)
				, ' missing g_aot_epoch load-before/load-after + icmp eq i64 guard around '
				, callLabel.
			^ false ].
	^ true
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> extractBranchLabelsIn: ins [
	"Match `\blabel\s+%([A-Za-z0-9_.$]+)` across `ins`."

	| labels pos n hit |
	(ins includesSubstring: 'label') ifFalse: [ ^ #(  ) ].
	labels := OrderedCollection new.
	n := ins size.
	pos := 1.
	[
		hit := ins findString: 'label' startingAt: pos.
		hit > 0 ] whileTrue: [
		((hit = 1 or: [ (LLVMIRVerifier isWordChar: (ins at: hit - 1)) not ])
			 and: [ hit + 5 <= n and: [ (ins at: hit + 5) isSeparator ] ])
			ifTrue: [
				| p idPair |
				p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: hit + 5.
				(p < n and: [ (ins at: p) == $% ]) ifTrue: [
					idPair := LLVMIRVerifier extractIrIdentFrom: ins startingAt: p + 1.
					idPair ifNotNil: [ labels add: idPair first ] ] ].
		pos := hit + 5 ].
	^ labels asArray
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> findCyclesTarjanNodes: nodeSet succs: succs [
	"Iterative Tarjan SCC returning all nontrivial SCCs (size > 1 or self-loop)."

	| index indices lowlink onStack stack cycles orderedStarts |
	index := 0.
	indices := Dictionary new.
	lowlink := Dictionary new.
	onStack := Set new.
	stack := OrderedCollection new.
	cycles := OrderedCollection new.
	orderedStarts := nodeSet asArray sorted.

	orderedStarts do: [ :start |
		(indices includesKey: start) ifFalse: [
			| callStack |
			callStack := OrderedCollection with: { start. 1 }.
			indices at: start put: index.
			lowlink at: start put: index.
			index := index + 1.
			stack addLast: start.
			onStack add: start.

			[ callStack isNotEmpty ] whileTrue: [
				| frame v si nbrs |
				frame := callStack last.
				v := frame first.
				si := frame second.
				nbrs := (succs at: v ifAbsent: [ #(  ) ]) select: [ :w |
					        nodeSet includes: w ].
				si <= nbrs size
					ifTrue: [
						| w |
						callStack at: callStack size put: { v. si + 1 }.
						w := nbrs at: si.
						(indices includesKey: w)
							ifFalse: [
								indices at: w put: index.
								lowlink at: w put: index.
								index := index + 1.
								stack addLast: w.
								onStack add: w.
								callStack addLast: { w. 1 } ]
							ifTrue: [
								(onStack includes: w) ifTrue: [
									(indices at: w) < (lowlink at: v) ifTrue: [
										lowlink at: v put: (indices at: w) ] ] ] ]
					ifFalse: [
						callStack removeLast.
						callStack isNotEmpty ifTrue: [
							| parent |
							parent := callStack last first.
							(lowlink at: v) < (lowlink at: parent) ifTrue: [
								lowlink at: parent put: (lowlink at: v) ] ].
						(lowlink at: v) = (indices at: v) ifTrue: [
							| scc popping |
							scc := OrderedCollection new.
							popping := true.
							[ popping ] whileTrue: [
								| w |
								w := stack removeLast.
								onStack remove: w.
								scc add: w.
								w = v ifTrue: [ popping := false ] ].
							(scc size > 1 or: [
								 (succs at: v ifAbsent: [ #(  ) ]) includes: v ])
								ifTrue: [ cycles add: scc asArray ] ] ] ] ] ].
	^ cycles asArray
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> hasVecFastMathFlagIn: ins [
	"Reject forbidden fast-math flags in strip-mined inner vector loops.
	Allow ONLY `reassoc` and `contract` on FP binary arithmetic (`fadd`, `fsub`, `fmul`, `fdiv`), which cannot introduce NaN/Inf poison or break boundedness.
	Strictly reject `fast`, `nnan`, `ninf`, `nsz`, `arcp`, `afn` on all ops, and reject ALL fast-math flags on non-binary FP ops (`frem`, `fcmp`, `fneg`, `select`, `phi`, `call`, `fpext`, `fptrunc`)."

	| fpBinOps strictOps allFmfs allowedOnFpBin toks |
	fpBinOps := #( 'fadd' 'fsub' 'fmul' 'fdiv' ).
	strictOps := #( 'frem' 'fcmp' 'fneg' 'select' 'phi' 'call' 'fpext' 'fptrunc' ).
	allFmfs := #( 'fast' 'nnan' 'ninf' 'nsz' 'arcp' 'contract' 'afn' 'reassoc' ).
	allowedOnFpBin := #( 'reassoc' 'contract' ).
	toks := ins substrings.
	1 to: toks size - 1 do: [ :i |
		| tok isFpBin isStrict |
		tok := toks at: i.
		isFpBin := fpBinOps includes: tok.
		isStrict := isFpBin not and: [ strictOps includes: tok ].
		(isFpBin or: [ isStrict ]) ifTrue: [
			| j |
			j := i + 1.
			[
				j <= toks size and: [
					(allFmfs includes: (toks at: j)) and: [
						j + 1 > toks size or: [ (toks at: j + 1) ~= '=' ] ] ] ]
				whileTrue: [
					| fmf |
					fmf := toks at: j.
					(isStrict or: [ (allowedOnFpBin includes: fmf) not ]) ifTrue: [ ^ true ].
					j := j + 1 ] ] ].
	^ false
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> intraBytecodePrefixOf: blockName [
	"Match `^((?:v\d+_)?pc_\d+)_b_\d+$`. Answer prefix or nil."

	| bIdx tail prefix rest |
	bIdx := blockName findString: '_b_' startingAt: 1.
	bIdx <= 1 ifTrue: [ ^ nil ].
	"Find last `_b_` in case prefix had anything else"
	[
		| nxt |
		nxt := blockName findString: '_b_' startingAt: bIdx + 1.
		nxt > 0 ] whileTrue: [
		bIdx := blockName findString: '_b_' startingAt: bIdx + 1 ].
	tail := blockName copyFrom: bIdx + 3 to: blockName size.
	(tail isNotEmpty and: [ tail allSatisfy: #isDigit ]) ifFalse: [ ^ nil ].
	prefix := blockName copyFrom: 1 to: bIdx - 1.
	rest := prefix.
	(rest beginsWith: 'v') ifTrue: [
		| uIdx |
		uIdx := rest indexOf: $_.
		(uIdx > 2 and: [
			 (rest copyFrom: 2 to: uIdx - 1) allSatisfy: #isDigit ])
			ifFalse: [ ^ nil ].
		rest := rest copyFrom: uIdx + 1 to: rest size ].
	((rest beginsWith: 'pc_') and: [
		 rest size > 3 and: [
			 (rest copyFrom: 4 to: rest size) allSatisfy: #isDigit ] ])
		ifFalse: [ ^ nil ].
	^ prefix
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> isBoundedStripMinedInnerLoop: scc in: fn succs: succs preds: preds directSafepoints: directSp [

	| blk blkSuccs exits extPreds blocks insns outerBlk kVar knVar chunkVar hasInc outerInsns gtVar remVar hasSel exitBlk |
	scc size = 1 ifFalse: [ ^ false ].
	blk := scc first.
	blkSuccs := succs at: blk ifAbsent: [ #(  ) ].
	(blkSuccs includes: blk) ifFalse: [ ^ false ].
	exits := blkSuccs reject: [ :d | d = blk ].
	exits size = 1 ifFalse: [ ^ false ].
	extPreds := (preds at: blk ifAbsent: [ #(  ) ]) reject: [ :p | p = blk ].
	extPreds size = 1 ifFalse: [ ^ false ].

	blocks := fn at: #blocks.
	insns := (blocks at: blk) collect: [ :pair |
		         LLVMIRVerifier stripTrailingDbgMetadata: pair second ].
	insns do: [ :x |
		| padded |
		padded := ' ' , x , ' '.
		((padded includesSubstring: ' call ') or: [
			 (padded includesSubstring: ' volatile ') or: [
				 self hasVecFastMathFlagIn: x ] ]) ifTrue: [ ^ false ] ].

	outerBlk := extPreds first.
	kVar := nil.
	knVar := nil.
	insns do: [ :x |
		kVar ifNil: [
			(self
				 matchStripMinedPhiIn: x
				 outerBlock: outerBlk
				 innerBlock: blk) ifNotNil: [ :pair |
				kVar := pair first.
				knVar := pair second ] ] ].
	(kVar isNil or: [ knVar isNil ]) ifTrue: [ ^ false ].

	hasInc := insns anySatisfy: [ :x |
		          self
			          matchesAddNuwNswOneDst: knVar
			          src: kVar
			          in: x ].
	hasInc ifFalse: [ ^ false ].

	chunkVar := nil.
	insns do: [ :x |
		chunkVar ifNil: [
			chunkVar := self matchIcmpUltVar: knVar in: x ] ].
	chunkVar ifNil: [ ^ false ].

	outerInsns := (blocks at: outerBlk ifAbsent: [ #(  ) ]) collect: [ :pair |
		              LLVMIRVerifier stripTrailingDbgMetadata: pair second ].
	gtVar := nil.
	remVar := nil.
	outerInsns do: [ :x |
		gtVar ifNil: [
			(self matchIcmpUgt256In: x) ifNotNil: [ :pair |
				gtVar := pair first.
				remVar := pair second ] ] ].
	(gtVar isNil or: [ remVar isNil ]) ifTrue: [ ^ false ].

	hasSel := outerInsns anySatisfy: [ :x |
		          self
			          matchesSelect256Dst: chunkVar
			          cond: gtVar
			          rem: remVar
			          in: x ].
	hasSel ifFalse: [ ^ false ].

	exitBlk := exits first.
	(directSp includes: exitBlk) ifTrue: [ ^ true ].
	^ (succs at: exitBlk ifAbsent: [ #(  ) ]) anySatisfy: [ :d |
		  directSp includes: d ]
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> block: startBlk reachesAotEventsViaSmallFloatEncodeIn: blocks succs: succs excluding: originBlk [
	"Answer true if `startBlk` directly calls `@llvmir_rt_aot_events(` or reaches one strictly through SmallFloat64 tag-encoding blocks (`sf_fast*`, `sf_chkz*`, `sf_zero*`, `sf_ok*`) emitted before the safepoint spill."

	| visited queue |
	((blocks at: startBlk ifAbsent: [ #(  ) ]) anySatisfy: [ :p |
		 p second includesSubstring: '@llvmir_rt_aot_events(' ]) ifTrue: [ ^ true ].
	visited := Set with: originBlk with: startBlk.
	queue := OrderedCollection with: startBlk.
	[ queue isEmpty ] whileFalse: [
		| cur |
		cur := queue removeFirst.
		(succs at: cur ifAbsent: [ #(  ) ]) do: [ :nxt |
			((visited includes: nxt) not and: [
				 (nxt beginsWith: 'sf_fast') or: [
					 (nxt beginsWith: 'sf_chkz') or: [
						 (nxt beginsWith: 'sf_zero') or: [ nxt beginsWith: 'sf_ok' ] ] ] ]) ifTrue: [
				((blocks at: nxt ifAbsent: [ #(  ) ]) anySatisfy: [ :p |
					 p second includesSubstring: '@llvmir_rt_aot_events(' ]) ifTrue: [ ^ true ].
				visited add: nxt.
				queue addLast: nxt ] ] ].
	^ false
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> isDirectSafepointBlock: blk in: fn succs: succs isWasm: isWasm [

	| blocks insns hasLim hasHb |
	blocks := fn at: #blocks.
	insns := blocks at: blk ifAbsent: [ #(  ) ].
	isWasm
		ifTrue: [
			hasLim := insns anySatisfy: [ :p |
				          p second includesSubstring: 'load ptr, ptr %vm_limp' ].
			hasHb := insns anySatisfy: [ :p |
				         p second includesSubstring: '@ioHeartbeatPollCountdown' ].
			(hasLim and: [ hasHb ]) ifFalse: [ ^ false ] ]
		ifFalse: [
			hasLim := insns anySatisfy: [ :p |
				          p second includesSubstring:
					          'load volatile ptr, ptr %vm_limp' ].
			hasLim ifFalse: [ ^ false ] ].

	(succs at: blk ifAbsent: [ #(  ) ]) do: [ :dst |
		(dst = 'bail_generic' or: [ dst = 'pc_0_entry' ]) ifTrue: [ ^ true ].
		(self
			 block: dst
			 reachesAotEventsViaSmallFloatEncodeIn: blocks
			 succs: succs
			 excluding: blk) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'private - pass3 cfg' }
LLVMIRVerifierPass3AndSimd class >> isPeriodicSafepointGate: blk in: fn succs: succs directSafepoints: directSp [

	| insns hasMask256 |
	insns := ((fn at: #blocks) at: blk ifAbsent: [ #(  ) ]) collect: [ :p |
		         LLVMIRVerifier stripTrailingDbgMetadata: p second ].
	hasMask256 := insns anySatisfy: [ :x |
		              (x includesSubstring: 'and i64 ') and: [
			              (x endsWith: ', 255') or: [ x endsWith: ', 2040' ] ] ].
	hasMask256 ifFalse: [ ^ false ].
	^ (succs at: blk ifAbsent: [ #(  ) ]) anySatisfy: [ :dst |
		  directSp includes: dst ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchAotEventsCallIn: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*call\s+(?:preserve_mostcc\s+)?i32\s+@llvmir_rt_aot_events\(`. Answer result `%var` or nil."

	| assign rhs toks idx |
	(ins includesSubstring: '@llvmir_rt_aot_events(') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	rhs := assign second.
	toks := rhs substrings.
	(toks size >= 3 and: [ (toks at: 1) = 'call' ]) ifFalse: [ ^ nil ].
	idx := 2.
	(toks at: idx) = 'preserve_mostcc' ifTrue: [ idx := 3 ].
	(toks size >= (idx + 1) and: [
		 (toks at: idx) = 'i32' and: [
			 (toks at: idx + 1) beginsWith: '@llvmir_rt_aot_events(' ] ])
		ifFalse: [ ^ nil ].
	^ assign first
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchBitwiseI1Op: opWord varA: varA varB: varB in: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*<opWord>\s+i1\s+(?:varA,\s*varB|varB,\s*varA)\b`."

	| assign rhs toks a b |
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	rhs := assign second.
	toks := rhs substrings.
	(toks size >= 4 and: [
		 (toks at: 1) = opWord and: [ (toks at: 2) = 'i1' ] ]) ifFalse: [
		^ nil ].
	a := toks at: 3.
	(a endsWith: ',') ifFalse: [ ^ nil ].
	a := a copyFrom: 1 to: a size - 1.
	b := toks at: 4.
	(b endsWith: ',') ifTrue: [ b := b copyFrom: 1 to: b size - 1 ].
	^ ((a = varA and: [ b = varB ]) or: [ a = varB and: [ b = varA ] ])
		  ifTrue: [ assign first ]
		  ifFalse: [ nil ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchEpochGepIn: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*getelementptr\s+inbounds\s+i8,\s*ptr\s+%vm,\s*i64\s+(304|424)\b`."

	| assign toks off |
	((ins includesSubstring: 'getelementptr') and: [
		 (ins includesSubstring: '304') or: [ ins includesSubstring: '424' ] ])
		ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 7 and: [
		 (toks at: 1) = 'getelementptr' and: [
			 (toks at: 2) = 'inbounds' and: [
				 (toks at: 3) = 'i8,' and: [
					 (toks at: 4) = 'ptr' and: [
						 (toks at: 5) = '%vm,' and: [ (toks at: 6) = 'i64' ] ] ] ] ] ])
		ifFalse: [ ^ nil ].
	off := toks at: 7.
	(off endsWith: ',') ifTrue: [ off := off copyFrom: 1 to: off size - 1 ].
	^ (off = '304' or: [ off = '424' ])
		  ifTrue: [ assign first ]
		  ifFalse: [ nil ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchIcmpEqI32Const: constStr anyLhsIn: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*icmp\s+eq\s+i32\s+%[A-Za-z0-9_.$]+,\s*<constStr>\b`."

	| assign toks v c |
	(ins includesSubstring: 'icmp') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 5 and: [
		 (toks at: 1) = 'icmp' and: [
			 (toks at: 2) = 'eq' and: [ (toks at: 3) = 'i32' ] ] ]) ifFalse: [
		^ nil ].
	v := toks at: 4.
	((v beginsWith: '%') and: [ v endsWith: ',' ]) ifFalse: [ ^ nil ].
	c := toks at: 5.
	(c endsWith: ',') ifTrue: [ c := c copyFrom: 1 to: c size - 1 ].
	^ c = constStr
		  ifTrue: [ assign first ]
		  ifFalse: [ nil ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchIcmpEqI32Var: lhsVar const: constStr in: ins [

	| assign toks c |
	(ins includesSubstring: 'icmp') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 5 and: [
		 (toks at: 1) = 'icmp' and: [
			 (toks at: 2) = 'eq' and: [
				 (toks at: 3) = 'i32' and: [
					 (toks at: 4) = (lhsVar , ',') ] ] ] ]) ifFalse: [ ^ nil ].
	c := toks at: 5.
	(c endsWith: ',') ifTrue: [ c := c copyFrom: 1 to: c size - 1 ].
	^ c = constStr
		  ifTrue: [ assign first ]
		  ifFalse: [ nil ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchIcmpEqI64VarsIn: ins [
	"Match `^%[A-Za-z0-9_.$]+\s*=\s*icmp\s+eq\s+i64\s+(%[A-Za-z0-9_.$]+),\s*(%[A-Za-z0-9_.$]+)`.
	 Answer `{ varA . varB }` or nil."

	| assign toks a b |
	(ins includesSubstring: 'icmp') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 5 and: [
		 (toks at: 1) = 'icmp' and: [
			 (toks at: 2) = 'eq' and: [ (toks at: 3) = 'i64' ] ] ]) ifFalse: [
		^ nil ].
	a := toks at: 4.
	((a beginsWith: '%') and: [ a endsWith: ',' ]) ifFalse: [ ^ nil ].
	a := a copyFrom: 1 to: a size - 1.
	b := toks at: 5.
	(b endsWith: ',') ifTrue: [ b := b copyFrom: 1 to: b size - 1 ].
	(b beginsWith: '%') ifFalse: [ ^ nil ].
	^ { a. b }
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchIcmpUgt256In: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*icmp\s+ugt\s+i64\s+(%[A-Za-z0-9_.$]+),\s*256\b`.
	 Answer `{ gtVar . remVar }` or nil."

	| assign toks rem c |
	(ins includesSubstring: '256') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 5 and: [
		 (toks at: 1) = 'icmp' and: [
			 (toks at: 2) = 'ugt' and: [ (toks at: 3) = 'i64' ] ] ]) ifFalse: [
		^ nil ].
	rem := toks at: 4.
	((rem beginsWith: '%') and: [ rem endsWith: ',' ]) ifFalse: [ ^ nil ].
	rem := rem copyFrom: 1 to: rem size - 1.
	c := toks at: 5.
	(c endsWith: ',') ifTrue: [ c := c copyFrom: 1 to: c size - 1 ].
	^ c = '256'
		  ifTrue: [ { assign first. rem } ]
		  ifFalse: [ nil ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchIcmpUltVar: knVar in: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*icmp\s+ult\s+i64\s+<knVar>,\s*(%[A-Za-z0-9_.$]+)\b`.
	 Answer `chunkVar` or nil."

	| assign toks chunk |
	(ins includesSubstring: 'icmp') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 5 and: [
		 (toks at: 1) = 'icmp' and: [
			 (toks at: 2) = 'ult' and: [
				 (toks at: 3) = 'i64' and: [
					 (toks at: 4) = (knVar , ',') ] ] ] ]) ifFalse: [ ^ nil ].
	chunk := toks at: 5.
	(chunk endsWith: ',') ifTrue: [
		chunk := chunk copyFrom: 1 to: chunk size - 1 ].
	^ (chunk beginsWith: '%')
		  ifTrue: [ chunk ]
		  ifFalse: [ nil ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchPhiTypeForVar: targetVar in: ins [
	"Match `^<targetVar>\s*=\s*phi\s+(i\d+)\b`. Answer type string or nil."

	| assign toks ty |
	(ins beginsWith: targetVar) ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	(assign notNil and: [ assign first = targetVar ]) ifFalse: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 2 and: [ (toks at: 1) = 'phi' ]) ifFalse: [ ^ nil ].
	ty := toks at: 2.
	((ty beginsWith: 'i') and: [
		 ty size >= 2 and: [
			 (ty copyFrom: 2 to: ty size) allSatisfy: #isDigit ] ]) ifFalse: [
		^ nil ].
	^ ty
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchRetTopCmpIn: ins [

	^ self matchIcmpEqI32Var: '%d' const: '0' in: ins
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchStripMinedPhiIn: ins outerBlock: outerBlk innerBlock: innerBlk [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*phi\s+i64\s+\[\s*0,\s*%<outerBlk>\s*\],\s*\[\s*(%[A-Za-z0-9_.$]+),\s*%<innerBlk>\s*\]`.
	 Answer `{ kVar . knVar }` or nil."

	| assign rhs b1Open b1Close b2Open b2Close p1 p2 kn |
	(ins includesSubstring: 'phi') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	rhs := assign second.
	((rhs beginsWith: 'phi') and: [
		 rhs size > 3 and: [ (rhs at: 4) isSeparator ] ]) ifFalse: [ ^ nil ].
	rhs := (rhs copyFrom: 4 to: rhs size) trimLeft.
	((rhs beginsWith: 'i64') and: [
		 rhs size > 3 and: [ (rhs at: 4) isSeparator ] ]) ifFalse: [ ^ nil ].
	b1Open := rhs indexOf: $[ startingAt: 4.
	b1Close := b1Open > 0
		           ifTrue: [ rhs indexOf: $] startingAt: b1Open + 1 ]
		           ifFalse: [ 0 ].
	(b1Open > 0 and: [ b1Close > b1Open ]) ifFalse: [ ^ nil ].
	b2Open := rhs indexOf: $[ startingAt: b1Close + 1.
	b2Close := b2Open > 0
		           ifTrue: [ rhs indexOf: $] startingAt: b2Open + 1 ]
		           ifFalse: [ 0 ].
	(b2Open > 0 and: [ b2Close > b2Open ]) ifFalse: [ ^ nil ].
	p1 := ((rhs copyFrom: b1Open + 1 to: b1Close - 1) splitOn: $,)
		      collect: #trimBoth.
	p2 := ((rhs copyFrom: b2Open + 1 to: b2Close - 1) splitOn: $,)
		      collect: #trimBoth.
	(p1 size = 2 and: [
		 (p1 at: 1) = '0' and: [ (p1 at: 2) = ('%' , outerBlk) ] ]) ifFalse: [
		^ nil ].
	(p2 size = 2 and: [ (p2 at: 2) = ('%' , innerBlk) ]) ifFalse: [ ^ nil ].
	kn := p2 at: 1.
	(kn size > 1 and: [ kn first == $% ]) ifFalse: [ ^ nil ].
	^ { assign first. kn }
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchTypedLoad: tyWord in: ins [
	"Match `^(%[A-Za-z0-9_.$]+)\s*=\s*load\s+<tyWord>,\s*ptr\s+(%[A-Za-z0-9_.$]+)`.
	 Answer `{ dstVar . srcPtrVar }` or nil."

	| assign toks src |
	(ins includesSubstring: 'load') ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	assign ifNil: [ ^ nil ].
	toks := assign second substrings.
	(toks size >= 4 and: [
		 (toks at: 1) = 'load' and: [
			 (toks at: 2) = (tyWord , ',') and: [ (toks at: 3) = 'ptr' ] ] ])
		ifFalse: [ ^ nil ].
	src := toks at: 4.
	(src endsWith: ',') ifTrue: [ src := src copyFrom: 1 to: src size - 1 ].
	^ (src beginsWith: '%')
		  ifTrue: [ { assign first. src } ]
		  ifFalse: [ nil ]
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchesAddNuwNswOneDst: knVar src: kVar in: ins [

	| assign toks c |
	(ins beginsWith: knVar) ifFalse: [ ^ false ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	(assign notNil and: [ assign first = knVar ]) ifFalse: [ ^ false ].
	toks := assign second substrings.
	(toks size >= 6 and: [
		 (toks at: 1) = 'add' and: [
			 (toks at: 2) = 'nuw' and: [
				 (toks at: 3) = 'nsw' and: [
					 (toks at: 4) = 'i64' and: [
						 (toks at: 5) = (kVar , ',') ] ] ] ] ]) ifFalse: [ ^ false ].
	c := toks at: 6.
	(c endsWith: ',') ifTrue: [ c := c copyFrom: 1 to: c size - 1 ].
	^ c = '1'
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchesAotEventsResultCheckFor: rv in: ins [
	"Match `\bicmp\s+(?:ne|eq)\s+i32\s+<rv>,\s*0\b`."

	| toks c |
	((ins includesSubstring: 'icmp') and: [ ins includesSubstring: rv ])
		ifFalse: [ ^ false ].
	toks := ins substrings.
	1 to: toks size - 4 do: [ :i |
		((toks at: i) = 'icmp' and: [
			 ((toks at: i + 1) = 'ne' or: [ (toks at: i + 1) = 'eq' ])
				 and: [
					 (toks at: i + 2) = 'i32' and: [
						 (toks at: i + 3) = (rv , ',') ] ] ]) ifTrue: [
			c := toks at: i + 4.
			(c endsWith: ',') ifTrue: [ c := c copyFrom: 1 to: c size - 1 ].
			c = '0' ifTrue: [ ^ true ] ] ].
	^ false
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchesEntry0ZeroDpcCallIn: ins [
	"Match `,\s*i64\s+0,\s*i64\s+%method\)`."

	| pos hit |
	pos := 1.
	[
		hit := ins indexOf: $, startingAt: pos.
		hit > 0 ] whileTrue: [
		| p |
		p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: hit + 1.
		((ins copyFrom: p to: ((p + 2) min: ins size)) = 'i64' and: [
			 p + 3 <= ins size and: [ (ins at: p + 3) isSeparator ] ]) ifTrue: [
			p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 3.
			(p + 1 <= ins size and: [
				 (ins at: p) == $0 and: [ (ins at: p + 1) == $, ] ]) ifTrue: [
				p := LLVMIRVerifier skipSeparatorsIn: ins startingAt: p + 2.
				((ins copyFrom: p to: ((p + 2) min: ins size)) = 'i64' and: [
					 p + 3 <= ins size and: [ (ins at: p + 3) isSeparator ] ])
					ifTrue: [
						p := LLVMIRVerifier
							     skipSeparatorsIn: ins
							     startingAt: p + 3.
						((ins copyFrom: p to: ((p + 7) min: ins size))
						 = '%method)') ifTrue: [ ^ true ] ] ] ].
		pos := hit + 1 ].
	^ false
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchesRetDeclineSentinelIn: ins [
	"Match `^ret\s+i64\s+15\b`."

	| toks c |
	(ins beginsWith: 'ret') ifFalse: [ ^ false ].
	toks := ins substrings.
	(toks size >= 3 and: [ (toks at: 1) = 'ret' and: [ (toks at: 2) = 'i64' ] ])
		ifFalse: [ ^ false ].
	c := toks at: 3.
	(c endsWith: ',') ifTrue: [ c := c copyFrom: 1 to: c size - 1 ].
	^ c = '15'
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchesSelect256Dst: chunkVar cond: gtVar rem: remVar in: ins [

	| assign toks r |
	(ins beginsWith: chunkVar) ifFalse: [ ^ false ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	(assign notNil and: [ assign first = chunkVar ]) ifFalse: [ ^ false ].
	toks := assign second substrings.
	(toks size >= 7 and: [
		 (toks at: 1) = 'select' and: [
			 (toks at: 2) = 'i1' and: [
				 (toks at: 3) = (gtVar , ',') and: [
					 (toks at: 4) = 'i64' and: [
						 (toks at: 5) = '256,' and: [ (toks at: 6) = 'i64' ] ] ] ] ] ])
		ifFalse: [ ^ false ].
	r := toks at: 7.
	(r endsWith: ',') ifTrue: [ r := r copyFrom: 1 to: r size - 1 ].
	^ r = remVar
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> parseAotCountIn: gtxt [
	"Match `constant\s+i32\s+(\d+)\b`."

	| toks |
	toks := gtxt substrings.
	1 to: toks size - 2 do: [ :i |
		((toks at: i) = 'constant' and: [ (toks at: i + 1) = 'i32' ])
			ifTrue: [
				| d |
				d := toks at: i + 2.
				(d endsWith: ',') ifTrue: [ d := d copyFrom: 1 to: d size - 1 ].
				(d isNotEmpty and: [ d allSatisfy: #isDigit ]) ifTrue: [
					^ d asInteger ] ] ].
	^ nil
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> parseAotTableLengthIn: gtxt [
	"Match `\[(\d+)\s*x\s*%struct\.LLVMIRAotEntry\]`."

	| marker hit lb inner toks |
	marker := '%struct.LLVMIRAotEntry]'.
	hit := gtxt findString: marker startingAt: 1.
	hit <= 1 ifTrue: [ ^ nil ].
	lb := hit - 1.
	[ lb >= 1 and: [ (gtxt at: lb) ~~ $[ ] ] whileTrue: [ lb := lb - 1 ].
	lb < 1 ifTrue: [ ^ nil ].
	inner := gtxt copyFrom: lb + 1 to: hit - 1.
	toks := inner substrings.
	(toks size = 2 and: [
		 ((toks at: 1) allSatisfy: #isDigit) and: [ (toks at: 2) = 'x' ] ])
		ifFalse: [ ^ nil ].
	^ (toks at: 1) asInteger
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> scanForbiddenX64DisasmTokensIn: dis [
	"Scan disassembly text for non-baseline-SSE2 x86-64 instructions matching SIMD_FORBIDDEN_X64_INSNS."

	| bad exactWords |
	bad := Set new.
	exactWords := #(
		              'pshufb' 'palignr' 'pmulld' 'ptest' 'pminud' 'pmaxud'
		              'pblendvb' 'pcmpeqq' 'pextrd' 'pinsrd' 'roundps' 'roundpd'
		              'movddup' 'haddps' 'hsubps' 'lddqu' 'tzcnt' 'lzcnt'
		              'popcnt' 'blsi' 'blsr' 'bzhi' 'andn' ).
	dis linesDo: [ :line |
		| tabIdx |
		tabIdx := line indexOf: Character tab.
		tabIdx > 0 ifTrue: [
			| afterTab spEnd mn |
			afterTab := tabIdx + 1.
			spEnd := afterTab.
			[
				spEnd <= line size and: [
					LLVMIRVerifier isWordChar: (line at: spEnd) ] ]
				whileTrue: [ spEnd := spEnd + 1 ].
			mn := spEnd > afterTab
				      ifTrue: [ line copyFrom: afterTab to: spEnd - 1 ]
				      ifFalse: [ '' ].
			(mn size >= 2 and: [
				 mn first == $v and: [
					 (mn at: 2) isLowercase and: [
						 mn allSatisfy: [ :c | c isLowercase or: [ c isDigit ] ] ] ] ])
				ifTrue: [ bad add: mn ] ].
		(LLVMIRVerifier extractWordTokensFrom: line) do: [ :tok |
			(exactWords includes: tok) ifTrue: [ bad add: tok ].
			((tok beginsWith: 'pmovzx') and: [ tok size > 6 ]) ifTrue: [
				bad add: tok ].
			((tok beginsWith: 'pmovsx') and: [ tok size > 6 ]) ifTrue: [
				bad add: tok ].
			(((tok beginsWith: 'ymm') or: [ tok beginsWith: 'zmm' ]) and: [
				 tok size > 3 and: [
					 (tok copyFrom: 4 to: tok size) allSatisfy: #isDigit ] ])
				ifTrue: [ bad add: tok ].
			(tok size = 2 and: [
				 tok first == $k and: [
					 (tok at: 2) between: $0 and: $7 ] ]) ifTrue: [
				bad add: tok ] ] ].
	^ bad asArray sorted
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> hasVectorOfElement: elemIrName in: ins [
	"Answer true if `ins` mentions any fixed LLVM vector type `<N x elemIrName>` with integer `N >= 2`."

	| suffix pos hit |
	suffix := ' x ' , elemIrName , '>'.
	(ins includesSubstring: suffix) ifFalse: [ ^ false ].
	pos := 1.
	[
		hit := ins findString: suffix startingAt: pos.
		hit > 0 ] whileTrue: [
		| p digits |
		p := hit - 1.
		[ p >= 1 and: [ (ins at: p) isDigit ] ] whileTrue: [ p := p - 1 ].
		(p >= 1 and: [ p < (hit - 1) and: [ (ins at: p) == $< ] ]) ifTrue: [
			digits := (ins copyFrom: p + 1 to: hit - 1) asInteger.
			digits >= 2 ifTrue: [ ^ true ] ].
		pos := hit + suffix size ].
	^ false
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> simdExpectedExports [

	^ #(
		  'llvmir_simd_first_diff_u8'
		  'llvmir_simd_compare_bytes_collated'
		  'llvmir_simd_bytes_equal'
		  'llvmir_simd_index_of_byte'
		  'llvmir_simd_find_first_in_set'
		  'llvmir_simd_find_substring'
		  'llvmir_simd_copy_bytes_fwd'
		  'llvmir_simd_reverse_bytes'
		  'llvmir_simd_masked_copy_tail_u8'
		  'llvmir_simd_f32_add_array'
		  'llvmir_simd_f32_sub_array'
		  'llvmir_simd_f32_mul_array'
		  'llvmir_simd_f32_div_array'
		  'llvmir_simd_f32_has_zero'
		  'llvmir_simd_f32_add_scalar'
		  'llvmir_simd_f32_sub_scalar'
		  'llvmir_simd_f32_mul_scalar'
		  'llvmir_simd_f32_equal'
		  'llvmir_simd_f32_hash'
		  'llvmir_simd_f32_dot'
		  'llvmir_simd_f64_add_array'
		  'llvmir_simd_f64_dot'
		  'llvmir_simd_mat2x2_mul_f32'
		  'llvmir_simd_mat2x2_mul_f64'
		  'llvmir_simd_mat3x3_mul_f32'
		  'llvmir_simd_mat3x3_mul_f64'
		  'llvmir_simd_mat4x4_mul_f32'
		  'llvmir_simd_mat4x4_mul_f64'
		  'llvmir_simd_mat4x4_transpose_f32'
		  'llvmir_simd_mat4x4_transpose_f64'
		  'llvmir_simd_mat4x4_vec_mul_f32'
		  'llvmir_simd_mat4x4_vec_mul_f64'
		  'llvmir_simd_mat_transpose_f32'
		  'llvmir_simd_mat_transpose_f64'
		  'llvmir_simd_gemm_f32'
		  'llvmir_simd_gemm_f64'
		  'llvmir_simd_bitblt_fill_u32'
		  'llvmir_simd_bitblt_copy_u32'
		  'llvmir_simd_bitblt_blend34_u32'
		  'llvmir_simd_m23_transform_point'
		  'llvmir_simd_m23_transform_rect'
		  'llvmir_simd_m23_compose'
		  'llvmir_simd_li_cmp_u32'
		  'llvmir_simd_li_add_u32'
		  'llvmir_simd_li_sub_u32'
		  'llvmir_simd_li_mul_u32'
		  'llvmir_simd_li_bitand_u32'
		  'llvmir_simd_li_bitor_u32'
		  'llvmir_simd_li_bitxor_u32'
		  'llvmir_simd_u32_sum'
		  'llvmir_simd_u32_min'
		  'llvmir_simd_u32_max'
		  'llvmir_simd_u32_axpy'
		  'llvmir_simd_u32_bitand'
		  'llvmir_simd_u32_bitor'
		  'llvmir_simd_u32_bitxor'
		  'llvmir_simd_u32_ctpop'
		  'llvmir_simd_u32_hash'
		  'llvmir_simd_i32_sum'
		  'llvmir_simd_i32_min'
		  'llvmir_simd_i32_max'
		  'llvmir_simd_i32_axpy'
		  'llvmir_simd_f64_sum'
		  'llvmir_simd_f64_min'
		  'llvmir_simd_f64_max'
		  'llvmir_simd_f64_axpy'
		  'llvmir_simd_f64_hash'
	  )
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> simdPerFnVecReq [

	| d |
	d := Dictionary new: 48.
	d
		at: 'llvmir_simd_first_diff_u8' put: 'i8';
		at: 'llvmir_simd_bytes_equal' put: 'i8';
		at: 'llvmir_simd_index_of_byte' put: 'i8';
		at: 'llvmir_simd_find_first_in_set' put: 'i8';
		at: 'llvmir_simd_find_substring' put: 'i8';
		at: 'llvmir_simd_copy_bytes_fwd' put: 'i8';
		at: 'llvmir_simd_reverse_bytes' put: 'i8';
		at: 'llvmir_simd_f32_add_array' put: 'f32';
		at: 'llvmir_simd_f32_sub_array' put: 'f32';
		at: 'llvmir_simd_f32_mul_array' put: 'f32';
		at: 'llvmir_simd_f32_div_array' put: 'f32';
		at: 'llvmir_simd_f32_has_zero' put: 'f32';
		at: 'llvmir_simd_f32_add_scalar' put: 'f64';
		at: 'llvmir_simd_f32_sub_scalar' put: 'f64';
		at: 'llvmir_simd_f32_mul_scalar' put: 'f64';
		at: 'llvmir_simd_f32_equal' put: 'f32';
		at: 'llvmir_simd_f32_hash' put: 'i32';
		at: 'llvmir_simd_f32_dot' put: 'f32';
		at: 'llvmir_simd_f64_add_array' put: 'f64';
		at: 'llvmir_simd_f64_dot' put: 'f64';
		at: 'llvmir_simd_mat2x2_mul_f32' put: 'f32';
		at: 'llvmir_simd_mat2x2_mul_f64' put: 'f64';
		at: 'llvmir_simd_mat3x3_mul_f32' put: 'f32';
		at: 'llvmir_simd_mat3x3_mul_f64' put: 'f64';
		at: 'llvmir_simd_mat4x4_mul_f32' put: 'f32';
		at: 'llvmir_simd_mat4x4_mul_f64' put: 'f64';
		at: 'llvmir_simd_mat4x4_transpose_f32' put: 'f32';
		at: 'llvmir_simd_mat4x4_transpose_f64' put: 'f64';
		at: 'llvmir_simd_mat4x4_vec_mul_f32' put: 'f32';
		at: 'llvmir_simd_mat4x4_vec_mul_f64' put: 'f64';
		at: 'llvmir_simd_mat_transpose_f32' put: 'f32';
		at: 'llvmir_simd_mat_transpose_f64' put: 'f64';
		at: 'llvmir_simd_gemm_f32' put: 'f32';
		at: 'llvmir_simd_gemm_f64' put: 'f64';
		at: 'llvmir_simd_bitblt_fill_u32' put: 'i32';
		at: 'llvmir_simd_bitblt_copy_u32' put: 'i32';
		at: 'llvmir_simd_bitblt_blend34_u32' put: 'i32';
		at: 'llvmir_simd_m23_transform_point' put: 'f64';
		at: 'llvmir_simd_m23_transform_rect' put: 'f64';
		at: 'llvmir_simd_m23_compose' put: 'f64';
		at: 'llvmir_simd_li_cmp_u32' put: 'i32';
		at: 'llvmir_simd_li_bitand_u32' put: 'i32';
		at: 'llvmir_simd_li_bitor_u32' put: 'i32';
		at: 'llvmir_simd_li_bitxor_u32' put: 'i32';
		at: 'llvmir_simd_u32_sum' put: 'i32';
		at: 'llvmir_simd_u32_min' put: 'i32';
		at: 'llvmir_simd_u32_max' put: 'i32';
		at: 'llvmir_simd_u32_axpy' put: 'i32';
		at: 'llvmir_simd_u32_bitand' put: 'i32';
		at: 'llvmir_simd_u32_bitor' put: 'i32';
		at: 'llvmir_simd_u32_bitxor' put: 'i32';
		at: 'llvmir_simd_u32_ctpop' put: 'i32';
		at: 'llvmir_simd_u32_hash' put: 'i32';
		at: 'llvmir_simd_i32_sum' put: 'i32';
		at: 'llvmir_simd_i32_min' put: 'i32';
		at: 'llvmir_simd_i32_max' put: 'i32';
		at: 'llvmir_simd_i32_axpy' put: 'i32';
		at: 'llvmir_simd_f64_sum' put: 'f64';
		at: 'llvmir_simd_f64_min' put: 'f64';
		at: 'llvmir_simd_f64_max' put: 'f64';
		at: 'llvmir_simd_f64_axpy' put: 'f64';
		at: 'llvmir_simd_f64_hash' put: 'i32'.
	^ d
]

{ #category : 'private - pass3' }
LLVMIRVerifierPass3AndSimd class >> aotColdHelperNames [
	"The exact 7 AOT-only cold runtime helpers eligible for preserve_mostcc on native Clang builds."

	^ #( 'llvmir_rt_aot_events' 'llvmir_rt_aot_prim' 'llvmir_rt_aot_send_miss'
	     'llvmir_rt_aot_tierup_jit' 'llvmir_aot_verify_ksel'
	     'llvmir_aot_try_adopt_word_ci' 'llvmir_aot_is_bitxor_sel' )
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> extractAotHelperCcFromPrefix: prefix [

	(LLVMIRVerifier containsWord: 'preserve_mostcc' in: prefix) ifTrue: [
		^ 'preserve_mostcc' ].
	^ LLVMIRVerifier extractCcFromPrefix: prefix
]

{ #category : 'private - pass3 matchers' }
LLVMIRVerifierPass3AndSimd class >> matchDirectCallCalleeAndCcIn: ins [
	"If `ins` is a direct `call` (with optional tail/musttail/notail prefix) to `@name(...)`, answer `{ name . ccString }`, else nil."

	| assign rhs headToks firstWord callPos lparen callHead atPos idPair afterId ccPrefix |
	(ins includesSubstring: 'call') ifFalse: [ ^ nil ].
	(ins includes: $@) ifFalse: [ ^ nil ].
	assign := LLVMIRVerifier parseLhsAssignIn: ins.
	rhs := assign
		       ifNotNil: [ assign second ]
		       ifNil: [ ins ].
	lparen := rhs indexOf: $(.
	lparen <= 1 ifTrue: [ ^ nil ].
	callHead := rhs copyFrom: 1 to: lparen - 1.
	headToks := callHead substrings.
	headToks isEmpty ifTrue: [ ^ nil ].
	firstWord := headToks first.
	callPos := 1.
	(#( 'tail' 'musttail' 'notail' ) includes: firstWord) ifTrue: [
		callPos := 2 ].
	(headToks size >= callPos and: [ (headToks at: callPos) = 'call' ])
		ifFalse: [ ^ nil ].
	atPos := callHead lastIndexOf: $@.
	atPos = 0 ifTrue: [ ^ nil ].
	idPair := LLVMIRVerifier extractIrIdentFrom: callHead startingAt: atPos + 1.
	idPair ifNil: [ ^ nil ].
	afterId := callHead copyFrom: idPair second to: callHead size.
	afterId trimBoth isEmpty ifFalse: [ ^ nil ].
	ccPrefix := callHead copyFrom: 1 to: atPos - 1.
	^ {
		  idPair first.
		  (self extractAotHelperCcFromPrefix: ccPrefix) }
]

{ #category : 'private - pass3' }
LLVMIRVerifierPass3AndSimd class >> verifyAotColdHelperCallingConventionsIn: modOrIrText isWasm: isWasm [

	| errors |
	errors := OrderedCollection new.
	self
		verifyAotColdHelperCallingConventionsIn: modOrIrText
		isWasm: isWasm
		errors: errors.
	^ errors asArray
]

{ #category : 'private - pass3' }
LLVMIRVerifierPass3AndSimd class >> verifyAotColdHelperCallingConventionsIn: modOrIrText isWasm: isWasm errors: errors [
	"Verify calling-convention consistency across all 7 AOT-only cold runtime helpers:
	 - On WebAssembly (`isWasm = true`), reject ANY `preserve_mostcc` on declarations, definitions, or call sites.
	 - On native, parse each declared helper's calling convention (`preserve_mostcc` vs `ccc`) and verify EVERY call site to that helper uses the EXACT same calling convention as its declaration."

	| mod helperSet declaredCCs |
	mod := LLVMIRVerifier ensureModule: modOrIrText.
	helperSet := self aotColdHelperNames asSet.
	declaredCCs := Dictionary new.

	mod declOrder do: [ :dName |
		| decl declLine declCC atIdx prefix |
		decl := mod decls at: dName.
		declLine := decl at: #line.
		atIdx := declLine indexOf: $@.
		prefix := atIdx > 0
			          ifTrue: [ declLine copyFrom: 1 to: atIdx - 1 ]
			          ifFalse: [ declLine ].
		declCC := self extractAotHelperCcFromPrefix: prefix.
		(isWasm and: [ declCC = 'preserve_mostcc' ]) ifTrue: [
			errors add:
				'L' , (decl at: #lineNo) printString
				, ': forbidden `preserve_mostcc` on WebAssembly declaration @' , dName ].
		(helperSet includes: dName)
			ifTrue: [
				declaredCCs at: dName put: declCC.
				(isWasm not and: [
					 (declCC = 'preserve_mostcc' or: [ declCC = 'ccc' ]) not ]) ifTrue: [
					errors add:
						'L' , (decl at: #lineNo) printString
						, ': unexpected calling convention `' , declCC
						, '` on AOT cold helper declaration @' , dName ] ]
			ifFalse: [
				(isWasm not and: [ declCC = 'preserve_mostcc' ]) ifTrue: [
					errors add:
						'L' , (decl at: #lineNo) printString
						, ': forbidden `preserve_mostcc` on non-AOT-only helper declaration @' , dName ] ] ].

	mod funcOrder do: [ :fname |
		| fn blocks |
		fn := mod funcs at: fname.
		(isWasm and: [
			 LLVMIRVerifier containsWord: 'preserve_mostcc' in: (fn at: #header) ]) ifTrue: [
			errors add:
				'L' , (fn at: #lineNo) printString
				, ': forbidden `preserve_mostcc` on WebAssembly function @' , fname ].
		blocks := fn at: #blocks.
		(fn at: #blockOrder) do: [ :blk |
			(blocks at: blk) do: [ :pair |
				| lineno ins callInfo |
				lineno := pair first.
				ins := pair second.
				(isWasm and: [ LLVMIRVerifier containsWord: 'preserve_mostcc' in: ins ]) ifTrue: [
					errors add:
						'L' , lineno printString , ' (@' , fname
						, '): forbidden `preserve_mostcc` in WebAssembly IR: ' , ins ].
				callInfo := self matchDirectCallCalleeAndCcIn: ins.
				callInfo ifNotNil: [
					| callee callCC |
					callee := callInfo first.
					callCC := callInfo second.
					(helperSet includes: callee) ifTrue: [
						| expectedCC |
						expectedCC := declaredCCs at: callee ifAbsent: [ nil ].
						expectedCC
							ifNil: [
								errors add:
									'L' , lineno printString , ' (@' , fname
									, '): call to undeclared AOT cold helper @' , callee ]
							ifNotNil: [
								callCC = expectedCC ifFalse: [
									errors add:
										'L' , lineno printString , ' (@' , fname
										, '): calling convention mismatch on @' , callee
										, ' (declared `' , expectedCC , '`, called with `' , callCC , '`)' ] ] ] ] ] ] ]
]

{ #category : 'private - pass3' }
LLVMIRVerifierPass3AndSimd class >> verifyAotMethodFunction: fn isWasm: isWasm errors: errors [
	"Verify safepoints, volatile stackLimit, zero decline sentinel, Tarjan SCC loop guards, and aot_events return checks on one @llvmir_aot_fn_*. Answer `{ directSafepointCount . eventsCallsCount }`."

	| fname succs blocks blockOrder directSp periodicSp guardedSp preds remainingNodes remCycles eventsCalls |
	fname := fn at: #name.
	blocks := fn at: #blocks.
	blockOrder := fn at: #blockOrder.
	succs := self buildCfgFor: fn.

	isWasm ifFalse: [
		blockOrder do: [ :blk |
			(blocks at: blk) do: [ :pair |
				((pair second) includesSubstring: 'load ptr, ptr %vm_limp')
					ifTrue: [
						errors add:
							'L' , pair first printString , ' (@' , fname
							, '): non-volatile load of %vm_limp in native AOT (must be `load volatile ptr`)' ] ] ] ].

	blockOrder do: [ :blk |
		(blocks at: blk) do: [ :pair |
			(self matchesRetDeclineSentinelIn: pair second) ifTrue: [
				errors add:
					'L' , pair first printString , ' (@' , fname
					, '): forbidden `ret i64 15` (AOT_DECLINE_SENTINEL) inside AOT method' ] ] ].

	directSp := (blockOrder select: [ :b |
		             self
			             isDirectSafepointBlock: b
			             in: fn
			             succs: succs
			             isWasm: isWasm ]) asSet.
	periodicSp := (blockOrder select: [ :b |
		               self
			               isPeriodicSafepointGate: b
			               in: fn
			               succs: succs
			               directSafepoints: directSp ]) asSet.
	guardedSp := directSp union: periodicSp.

	preds := Dictionary new: blockOrder size * 2.
	blockOrder do: [ :b | preds at: b put: OrderedCollection new ].
	succs keysAndValuesDo: [ :b :ds |
		ds do: [ :d |
			(preds at: d ifAbsent: [ nil ]) ifNotNil: [ :col | col add: b ] ] ].

	remainingNodes := blockOrder asSet difference: guardedSp.
	remCycles := self findCyclesTarjanNodes: remainingNodes succs: succs.
	remCycles do: [ :scc |
		| pcPrefixes allIntra |
		pcPrefixes := Set new.
		allIntra := true.
		scc do: [ :b |
			allIntra ifTrue: [
				(self intraBytecodePrefixOf: b)
					ifNotNil: [ :pref | pcPrefixes add: pref ]
					ifNil: [ allIntra := false ] ] ].
		((allIntra and: [ pcPrefixes size = 1 ]) or: [
			 self
				 isBoundedStripMinedInnerLoop: scc
				 in: fn
				 succs: succs
				 preds: preds
				 directSafepoints: directSp ]) ifFalse: [
			| preview |
			preview := scc sorted.
			preview := preview first: (8 min: preview size).
			errors add:
				'L' , (fn at: #lineNo) printString , ' (@' , fname
				, '): unguarded cycle without safepoint/stackLimit check: '
				, preview printString ] ].

	eventsCalls := 0.
	blockOrder do: [ :blk |
		| insns |
		insns := blocks at: blk.
		1 to: insns size do: [ :i |
			| pair rv |
			pair := insns at: i.
			rv := self matchAotEventsCallIn: pair second.
			rv ifNotNil: [
				| chkFound |
				eventsCalls := eventsCalls + 1.
				chkFound := false.
				i + 1 to: (i + 4 min: insns size) do: [ :j |
					(self
						 matchesAotEventsResultCheckFor: rv
						 in: (insns at: j) second) ifTrue: [ chkFound := true ] ].
				chkFound ifFalse: [
					errors add:
						'L' , pair first printString , ' (@' , fname
						, '): @llvmir_rt_aot_events result ' , rv
						, ' is not checked against 0 (g_aot_epoch bailout)' ] ] ] ].

	^ { directSp size. eventsCalls }
]

{ #category : 'mode 4 - pass3-aot' }
LLVMIRVerifierPass3AndSimd class >> verifyPass3AotOn: mod target: target canonicalPath: canonicalPathOrNil [

	| errors stats isWasm tripleSubs epochHelpersOk aotFns safepointBlocksTotal eventsCallsChecked aotTableN |
	errors := OrderedCollection new.
	stats := Dictionary new.
	isWasm := target = 'wasm64'.
	tripleSubs := target = 'x86_64'
		              ifTrue: [ #( 'x86_64' ) ]
		              ifFalse: [
			              target = 'aarch64'
				              ifTrue: [ #( 'aarch64' 'arm64' ) ]
				              ifFalse: [ #( 'wasm64-unknown-emscripten' ) ] ].

	LLVMIRVerifier
		checkDatalayoutAndTripleOn: mod
		expectedSubstrings: tripleSubs
		canonicalPath: canonicalPathOrNil
		matchOnlyIfTripleMatches: true
		errors: errors.
	isWasm ifTrue: [ LLVMIRVerifier checkZeroNounwindOn: mod errors: errors ].
	LLVMIRVerifier
		checkNoNoreturnOnRuntimeOn: mod errors: errors;
		checkHeartbeatIrOn: mod
		expectPresent: isWasm
		errors: errors
		stats: stats.
	self
		verifyAotColdHelperCallingConventionsIn: mod
		isWasm: isWasm
		errors: errors.

	"1. @llvmir_aot_exec_closure invariants"
	(mod funcs includesKey: 'llvmir_aot_exec_closure')
		ifFalse: [ errors add: 'Missing `@llvmir_aot_exec_closure` in Pass 3 AOT IR' ]
		ifTrue: [
			self
				checkAotExecClosure: (mod funcs at: 'llvmir_aot_exec_closure')
				isWasm: isWasm
				errors: errors ].

	"2. @llvmir_aot_scan_leaf rejects (253, 94)"
	(mod funcs includesKey: 'llvmir_aot_scan_leaf')
		ifFalse: [ errors add: 'Missing `@llvmir_aot_scan_leaf` in Pass 3 AOT IR' ]
		ifTrue: [
			self
				checkAotScanLeaf: (mod funcs at: 'llvmir_aot_scan_leaf')
				errors: errors ].

	"3. g_aot_epoch guards in @llvmir_aot_arith_mixed, @llvmir_aot_float_box, and optional @orc_send_probe"
	epochHelpersOk := 0.
	{
		{ 'llvmir_aot_arith_mixed'. 'llvmir_rt_arith_mixed' }.
		{ 'llvmir_aot_float_box'. 'llvmir_rt_float_box' } } do: [ :pair |
		| hName rtName |
		hName := pair first.
		rtName := pair second.
		(mod funcs includesKey: hName)
			ifFalse: [ errors add: 'Missing `@' , hName , '` in Pass 3 AOT IR' ]
			ifTrue: [
				(self
					 checkEpochGuardInHelper: (mod funcs at: hName)
					 callPredicate: [ :ins | ins includesSubstring: '@' , rtName , '(' ]
					 callLabel: '@' , rtName
					 errors: errors) ifTrue: [
					epochHelpersOk := epochHelpersOk + 1 ] ] ].
	(mod funcs at: 'orc_send_probe' ifAbsent: [ nil ]) ifNotNil: [ :probeFn |
		"Verify @orc_send_probe epoch guard whenever AOT-to-AOT indirect callee invocation is emitted"
		| hasIndirectAotCall |
		hasIndirectAotCall := (probeFn at: #blockOrder) anySatisfy: [ :b |
			                      ((probeFn at: #blocks) at: b) anySatisfy: [ :p |
				                      p second includesSubstring: 'call i64 %' ] ].
		hasIndirectAotCall ifTrue: [
			self
				checkEpochGuardInHelper: probeFn
				callPredicate: [ :ins | ins includesSubstring: 'call i64 %' ]
				callLabel: 'indirect AOT call'
				errors: errors ] ].

	"4. Sound Tarjan SCC loop-safepoint check across EVERY @llvmir_aot_fn_*"
	aotFns := 0.
	safepointBlocksTotal := 0.
	eventsCallsChecked := 0.
	mod funcOrder do: [ :fname |
		(fname beginsWith: 'llvmir_aot_fn_') ifTrue: [
			| counts |
			aotFns := aotFns + 1.
			counts := self
				          verifyAotMethodFunction: (mod funcs at: fname)
				          isWasm: isWasm
				          errors: errors.
			safepointBlocksTotal := safepointBlocksTotal + counts first.
			eventsCallsChecked := eventsCallsChecked + counts second ] ].
	aotFns = 0 ifTrue: [
		errors add:
			'Expected > 0 `@llvmir_aot_fn_*` functions in Pass 3 AOT IR, found 0' ].
	safepointBlocksTotal = 0 ifTrue: [
		errors add: 'Expected > 0 AOT loop safepoint blocks checked, found 0' ].
	eventsCallsChecked = 0 ifTrue: [
		errors add:
			'Expected > 0 `@llvmir_rt_aot_events` call sites checked, found 0' ].

	"4b. Entry-0 stubs @llvmir_aot_e0_* must pass i64 0 (never %tos!) as dpc"
	mod funcOrder do: [ :fname |
		(fname beginsWith: 'llvmir_aot_e0_') ifTrue: [
			| fn foundZeroDpc |
			fn := mod funcs at: fname.
			foundZeroDpc := false.
			(fn at: #blockOrder) do: [ :blk |
				((fn at: #blocks) at: blk) do: [ :pair |
					| ins |
					ins := pair second.
					(ins includesSubstring: '@llvmir_aot_exec_e0(') ifTrue: [
						(self matchesEntry0ZeroDpcCallIn: ins)
							ifTrue: [ foundZeroDpc := true ]
							ifFalse: [
								errors add:
									'L' , pair first printString , ' (@' , fname
									, '): Entry-0 stub must pass `i64 0` (not %tos) to @llvmir_aot_exec_e0: '
									, ins ] ] ] ].
			foundZeroDpc ifFalse: [
				errors add:
					'L' , (fn at: #lineNo) printString , ' (@' , fname
					, '): Entry-0 stub missing `i64 0` @llvmir_aot_exec_e0 call' ] ] ].

	"5. @llvmir_aot_table and @llvmir_aot_count range [1, 512]"
	aotTableN := nil.
	(mod globalsRaw at: 'llvmir_aot_table' ifAbsent: [ nil ]) ifNotNil: [ :gp |
		aotTableN := self parseAotTableLengthIn: gp second.
		(aotTableN notNil and: [ aotTableN < 1 or: [ aotTableN > 512 ] ])
			ifTrue: [
				errors add:
					'L' , gp first printString , ': @llvmir_aot_table size '
					, aotTableN printString , ' out of allowed range [1, 512]' ] ].
	(mod globalsRaw at: 'llvmir_aot_count' ifAbsent: [ nil ]) ifNotNil: [ :gp |
		(self parseAotCountIn: gp second) ifNotNil: [ :cnt |
			(cnt < 1 or: [ cnt > 512 ]) ifTrue: [
				errors add:
					'L' , gp first printString , ': @llvmir_aot_count='
					, cnt printString , ' out of allowed range [1, 512]' ].
			(aotTableN notNil and: [ cnt ~= aotTableN ]) ifTrue: [
				errors add:
					'L' , gp first printString , ': @llvmir_aot_count ('
					, cnt printString , ') != @llvmir_aot_table length ('
					, aotTableN printString , ')' ] ] ].
	aotTableN ifNil: [
		errors add: 'Missing `@llvmir_aot_table` global in Pass 3 AOT IR' ].

	stats
		at: 'aot_fns' put: aotFns;
		at: 'epoch_helpers_ok' put: epochHelpersOk;
		at: 'safepoint_blocks' put: safepointBlocksTotal;
		at: 'aot_events_calls' put: eventsCallsChecked;
		at: 'aot_table_entries' put: (aotTableN ifNil: [ 0 ]).
	^ { errors asArray. stats }
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> verifySimdPrimsA64Disasm: dis errors: errors [
	"Accept both ELF NEON syntax (`cmeq v0.16b`) and Darwin Mach-O Apple NEON syntax (`cmeq.16b v0`)."

	| checks |
	checks := {
		          { 'cmeq.16b'. 'cmeq'. '.16b' }.
		          { 'fadd.4s'. 'fadd'. '.4s' }.
		          { 'fmul.4s'. 'fmul'. '.4s' }.
		          { 'fadd.2d'. 'fadd'. '.2d' }.
		          { 'fcvtl'. 'fcvtl'. nil }.
		          { 'add.4s'. 'add'. '.4s' } }.
	checks do: [ :spec |
		| label mn lane found |
		label := spec first.
		mn := spec second.
		lane := spec third.
		found := lane isNil
			         ifTrue: [ LLVMIRVerifier containsWord: mn in: dis ]
			         ifFalse: [ self hasNeonMnemonic: mn laneSuffix: lane in: dis ].
		found ifFalse: [
			errors add:
				'AArch64 NEON object missing expected vector instruction `'
				, label , '`' ] ]
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> hasNeonMnemonic: mn laneSuffix: lane in: dis [
	"Match `\b<mn>(?:<lane>\s+v\d+|\s+v\d+<lane>)\b`."

	| pos n hit |
	(dis includesSubstring: mn) ifFalse: [ ^ false ].
	n := dis size.
	pos := 1.
	[
		hit := dis findString: mn startingAt: pos.
		hit > 0 ] whileTrue: [
		(hit = 1 or: [ (LLVMIRVerifier isWordChar: (dis at: hit - 1)) not ])
			ifTrue: [
				| p |
				p := hit + mn size.
				"Case A: `<mn><lane>\s+v\d+\b` (Darwin Mach-O)"
				((dis copyFrom: p to: ((p + lane size - 1) min: n)) = lane)
					ifTrue: [
						| q dStart |
						q := p + lane size.
						(q <= n and: [ (dis at: q) isSeparator ]) ifTrue: [
							q := LLVMIRVerifier skipSeparatorsIn: dis startingAt: q.
							(q < n and: [
								 (dis at: q) == $v and: [ (dis at: q + 1) isDigit ] ])
								ifTrue: [
									dStart := q + 1.
									q := dStart.
									[ q <= n and: [ (dis at: q) isDigit ] ] whileTrue: [
										q := q + 1 ].
									(q > n or: [
										 (LLVMIRVerifier isWordChar: (dis at: q)) not ])
										ifTrue: [ ^ true ] ] ] ]
					ifFalse: [
						"Case B: `<mn>\s+v\d+<lane>\b` (ELF)"
						(p <= n and: [ (dis at: p) isSeparator ]) ifTrue: [
							| q |
							q := LLVMIRVerifier skipSeparatorsIn: dis startingAt: p.
							(q < n and: [
								 (dis at: q) == $v and: [ (dis at: q + 1) isDigit ] ])
								ifTrue: [
									q := q + 1.
									[ q <= n and: [ (dis at: q) isDigit ] ] whileTrue: [
										q := q + 1 ].
									((dis
										  copyFrom: q
										  to: ((q + lane size - 1) min: n)) = lane and: [
										 q + lane size > n or: [
											 (LLVMIRVerifier isWordChar:
												  (dis at: q + lane size)) not ] ]) ifTrue: [
										^ true ] ] ] ] ].
		pos := hit + 1 ].
	^ false
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> verifySimdPrimsA64ObjectReader: reader errors: errors stats: stats [
	"Pure-Smalltalk ELF64 AArch64 `.text` NEON machine-code instruction verifier."

	| found |
	found := Set new.
	reader sections do: [ :sec |
		(((sec at: #type) = 1) and: [ ((sec at: #flags) bitAnd: 4) ~= 0 ])
			ifTrue: [
				| code sz |
				sz := sec at: #size.
				code := reader sectionBytesFor: sec from: 0 size: sz.
				0 to: sz - 4 by: 4 do: [ :off |
					| w |
					w := LLVMElf64ObjectReader uint32LEFrom: code at: off.
					((w bitAnd: 16rFFE0FC00) = 16r6E208C00 or: [
						 (w bitAnd: 16rFFFFFC00) = 16r4E209800 ]) ifTrue: [
						found add: 'cmeq.16b' ].
					(w bitAnd: 16rFFE0FC00) = 16r4E20D400 ifTrue: [
						found add: 'fadd.4s' ].
					(w bitAnd: 16rFFE0FC00) = 16r6E20DC00 ifTrue: [
						found add: 'fmul.4s' ].
					(w bitAnd: 16rFFE0FC00) = 16r4E60D400 ifTrue: [
						found add: 'fadd.2d' ].
					(w bitAnd: 16rBFBFFC00) = 16r0E217800 ifTrue: [
						found add: 'fcvtl' ].
					(w bitAnd: 16rFFE0FC00) = 16r4EA08400 ifTrue: [
						found add: 'add.4s' ] ] ] ].
	#( 'cmeq.16b' 'fadd.4s' 'fmul.4s' 'fadd.2d' 'fcvtl' 'add.4s' ) do: [ :req |
		(found includes: req) ifFalse: [
			errors add:
				'AArch64 NEON object missing expected vector instruction `'
				, req , '`' ] ].
	stats at: 'neon_verified' put: 1
]

{ #category : 'mode 5 - simd-prims' }
LLVMIRVerifierPass3AndSimd class >> instructionLinesOfDisasm: dis [
	"Answer dis without the lines of llvm-objdump that have no instruction: the path of the object file, the section names and the symbols. A path like build-k1/simd.o is not a use of register k1."

	^ String streamContents: [ :s |
		  dis linesDo: [ :line |
			  ((line includesSubstring: 'file format ')
				   or: [ (line beginsWith: 'Disassembly of section ') or: [ line trimRight endsWith: '>:' ] ])
				  ifFalse: [ s nextPutAll: line; lf ] ] ]
]

{ #category : 'mode 5 - simd-prims' }
LLVMIRVerifierPass3AndSimd class >> verifySimdPrimsDisasm: disassembly target: target [

	| dis errors stats |
	dis := self instructionLinesOfDisasm: disassembly.
	errors := OrderedCollection new.
	stats := Dictionary new.
	target = 'x86_64' ifTrue: [
		| bad |
		#( 'pcmpeqb' 'pmovmskb' 'addps' 'mulps' 'addpd' 'paddd' 'cmpeqps' )
			do: [ :req |
				(LLVMIRVerifier containsWord: req in: dis) ifFalse: [
					errors add:
						'x86-64 SSE2 object missing expected vector instruction `'
						, req , '`' ] ].
		bad := self scanForbiddenX64DisasmTokensIn: dis.
		bad ifNotEmpty: [
			errors add:
				'x86-64 baseline SSE2 object contains forbidden non-SSE2 instructions: '
				, (', ' join: bad) ].
		stats at: 'sse2_verified' put: 1 ].
	target = 'aarch64' ifTrue: [
		self verifySimdPrimsA64Disasm: dis errors: errors.
		stats at: 'neon_verified' put: 1 ].
	target = 'wasm64' ifTrue: [
		#( 'i8x16.eq' 'v128.any_true' 'f32x4.add' 'f32x4.mul' 'f32x4.eq'
		   'f64x2.add' 'i32x4.add' ) do: [ :req |
			(dis includesSubstring: req) ifFalse: [
				errors add:
					'Wasm SIMD128 object missing expected vector instruction `'
					, req , '`' ] ].
		stats at: 'wasm_simd128_verified' put: 1 ].
	^ { errors asArray. stats }
]

{ #category : 'mode 5 - simd-prims' }
LLVMIRVerifierPass3AndSimd class >> verifySimdPrimsLlOn: mod target: target expectSimd: expectSimd [

	| errors stats tripleSubs allowedExt vecReqs vecI8 vecF32 vecF64 vecI32 |
	errors := OrderedCollection new.
	stats := Dictionary new.
	tripleSubs := target = 'x86_64'
		              ifTrue: [ #( 'x86_64' ) ]
		              ifFalse: [
			              target = 'aarch64'
				              ifTrue: [ #( 'aarch64' 'arm64' ) ]
				              ifFalse: [ #( 'wasm64' 'wasm32' ) ] ].
	LLVMIRVerifier
		checkDatalayoutAndTripleOn: mod
		expectedSubstrings: tripleSubs
		canonicalPath: nil
		errors: errors.

	self simdExpectedExports do: [ :exp |
		(mod funcs includesKey: exp) ifFalse: [
			errors add: 'Missing required SIMD kernel export `@' , exp , '`' ] ].

	allowedExt := #( 'memcpy' 'memmove' 'memset' 'bcmp' 'memcmp' 'memchr' ).
	mod declOrder do: [ :name |
		| decl ln |
		decl := mod decls at: name.
		ln := decl at: #lineNo.
		(#( 'setjmp' '_setjmp' 'sigsetjmp' 'longjmp' '_longjmp' 'siglongjmp' )
			 includes: name) ifTrue: [
			errors add:
				'L' , ln printString , ': forbidden `' , name
				, '` in SIMD primitives IR' ].
		((name beginsWith: 'llvmir_rt_') or: [
			 (name beginsWith: 'vm_h_') or: [ name beginsWith: 'primitive' ] ])
			ifTrue: [
				errors add:
					'L' , ln printString , ': forbidden VM callback `@' , name
					, '` in leaf SIMD primitives IR' ].
		(name beginsWith: 'llvm.matrix.') ifTrue: [
			errors add:
				'L' , ln printString
				, ': unlowered `@' , name
				, '` declaration in SIMD primitives IR' ].
		((name beginsWith: 'llvm.') or: [ allowedExt includes: name ])
			ifFalse: [
				errors add:
					'L' , ln printString
					, ': unexpected external declaration `@' , name
					, '` in leaf SIMD primitives IR' ] ].

	vecReqs := self simdPerFnVecReq.
	vecI8 := 0.
	vecF32 := 0.
	vecF64 := 0.
	vecI32 := 0.

	mod funcOrder do: [ :fname |
		| fn fnI8 fnF32 fnF64 fnI32 |
		fn := mod funcs at: fname.
		(fn at: #cc) = 'ccc' ifFalse: [
			errors add:
				'L' , (fn at: #lineNo) printString , ': SIMD kernel `@' , fname
				, '` must use C calling convention, got `' , (fn at: #cc) , '`' ].
		fnI8 := 0.
		fnF32 := 0.
		fnF64 := 0.
		fnI32 := 0.
		(fn at: #blockOrder) do: [ :blk |
			((fn at: #blocks) at: blk) do: [ :pair |
				| lineno ins assign rhs |
				lineno := pair first.
				ins := pair second.
				assign := LLVMIRVerifier parseLhsAssignIn: ins.
				rhs := assign
					       ifNotNil: [ assign second ]
					       ifNil: [ ins ].
				((rhs beginsWith: 'invoke') and: [
					 rhs size = 6 or: [
						 (LLVMIRVerifier isWordChar: (rhs at: 7)) not ] ]) ifTrue: [
					errors add:
						'L' , lineno printString , ' (@' , fname
						, '): forbidden `invoke` in leaf SIMD kernel' ].
				(ins includesSubstring: '@llvm.matrix.') ifTrue: [
					errors add:
						'L' , lineno printString , ' (@' , fname
						, '): unlowered `@llvm.matrix.*` call in leaf SIMD kernel' ].
				((ins includesSubstring: '<16 x i8>') or: [
					 ins includesSubstring: '<16 x i1>' ]) ifTrue: [
					vecI8 := vecI8 + 1.
					fnI8 := fnI8 + 1 ].
				(self hasVectorOfElement: 'float' in: ins) ifTrue: [
					vecF32 := vecF32 + 1.
					fnF32 := fnF32 + 1 ].
				(self hasVectorOfElement: 'double' in: ins) ifTrue: [
					vecF64 := vecF64 + 1.
					fnF64 := fnF64 + 1 ].
				((ins includesSubstring: '<4 x i32>') or: [
					 ins includesSubstring: '<8 x i32>' ]) ifTrue: [
					vecI32 := vecI32 + 1.
					fnI32 := fnI32 + 1 ] ] ].
		(expectSimd and: [ vecReqs includesKey: fname ]) ifTrue: [
			| reqKind got |
			reqKind := vecReqs at: fname.
			got := reqKind = 'i8'
				       ifTrue: [ fnI8 ]
				       ifFalse: [
					       reqKind = 'f32'
						       ifTrue: [ fnF32 ]
						       ifFalse: [
							       reqKind = 'f64'
								       ifTrue: [ fnF64 ]
								       ifFalse: [ fnI32 ] ] ].
			got = 0 ifTrue: [
				errors add:
					'L' , (fn at: #lineNo) printString , ': SIMD kernel `@'
					, fname , '` went scalar (expected ' , reqKind
					, ' vector IR)' ] ] ].

	expectSimd ifTrue: [
		vecI8 = 0 ifTrue: [
			errors add:
				'Expected <16 x i8> vector operations in SIMD primitives IR, found 0' ].
		vecF32 = 0 ifTrue: [
			errors add:
				'Expected <4 x float> vector operations in SIMD primitives IR, found 0' ].
		vecF64 = 0 ifTrue: [
			errors add:
				'Expected <2 x double> vector operations in SIMD primitives IR, found 0' ].
		vecI32 = 0 ifTrue: [
			errors add:
				'Expected <4 x i32> vector operations in SIMD primitives IR, found 0' ] ].

	stats
		at: 'kernels' put: mod funcs size;
		at: 'vec_i8' put: vecI8;
		at: 'vec_f32' put: vecF32;
		at: 'vec_f64' put: vecF64;
		at: 'vec_i32' put: vecI32.
	^ { errors asArray. stats }
]

{ #category : 'mode 5 - simd-prims' }
LLVMIRVerifierPass3AndSimd class >> verifySimdPrimsObjectBytes: elfBytes target: target [
	"Pure-Smalltalk ELF64 `.text` machine-code SIMD instruction verifier for `x86_64` and `aarch64`."

	| errors stats reader |
	errors := OrderedCollection new.
	stats := Dictionary new.
	(#( 'x86_64' 'aarch64' ) includes: target) ifFalse: [
		errors add:
			'Pure-Smalltalk binary SIMD object verification supports ELF64 x86_64/aarch64; supply disasmText: (--objdump) for '
			, target printString.
		^ { errors asArray. stats } ].
	reader := LLVMElf64ObjectReader on: elfBytes.
	reader archName = target ifFalse: [
		errors add:
			'SIMD object architecture `' , reader archName
			, '` does not match expected `' , target , '`'.
		^ { errors asArray. stats } ].
	target = 'x86_64' ifTrue: [
		self verifySimdPrimsX64ObjectReader: reader errors: errors stats: stats.
		^ { errors asArray. stats } ].
	self verifySimdPrimsA64ObjectReader: reader errors: errors stats: stats.
	^ { errors asArray. stats }
]

{ #category : 'mode 5 - simd-prims' }
LLVMIRVerifierPass3AndSimd class >> verifySimdPrimsObjectFile: objPathOrNil target: target disasmText: disasmOrNil expectSimd: expectSimd [

	| elfBytes |
	expectSimd ifFalse: [ ^ { #(  ). Dictionary new } ].
	(disasmOrNil notNil and: [ disasmOrNil isNotEmpty ]) ifTrue: [
		^ self verifySimdPrimsDisasm: disasmOrNil target: target ].
	(objPathOrNil isNil or: [ objPathOrNil isEmpty ]) ifTrue: [
		^ { #(  ). Dictionary new } ].
	"Match Python verify_ir.py when --obj is passed without --objdump for non-ELF64 wasm64 objects."
	target = 'wasm64' ifTrue: [ ^ { #(  ). Dictionary new } ].
	elfBytes := objPathOrNil asFileReference binaryReadStreamDo: [ :s |
		            s contents ].
	^ self verifySimdPrimsObjectBytes: elfBytes target: target
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> verifySimdPrimsX64ObjectReader: reader errors: errors stats: stats [
	"Pure-Smalltalk ELF64 x86-64 `.text` baseline-SSE2 machine-code instruction verifier."

	| extractor found bad |
	extractor := LLVMElf64StencilExtractor new.
	found := Set new.
	bad := Set new.
	reader sections do: [ :sec |
		(((sec at: #type) = 1) and: [ ((sec at: #flags) bitAnd: 4) ~= 0 ])
			ifTrue: [
				| code sz pos |
				sz := sec at: #size.
				code := reader sectionBytesFor: sec from: 0 size: sz.
				pos := 0.
				[ pos < sz ] whileTrue: [
					pos := self
						       scanOneX64SimdInsnIn: code
						       at: pos
						       extractor: extractor
						       found: found
						       forbidden: bad ] ] ].
	#( 'pcmpeqb' 'pmovmskb' 'addps' 'mulps' 'addpd' 'paddd' 'cmpeqps' )
		do: [ :req |
			(found includes: req) ifFalse: [
				errors add:
					'x86-64 SSE2 object missing expected vector instruction `'
					, req , '`' ] ].
	bad ifNotEmpty: [
		errors add:
			'x86-64 baseline SSE2 object contains forbidden non-SSE2 instructions: '
			, (', ' join: bad asArray sorted) ].
	stats at: 'sse2_verified' put: 1
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> scanOneX64SimdInsnIn: code at: start extractor: extractor found: found forbidden: bad [
	"Decode one x86-64 instruction at 0-based `start`, recording required SSE2 and forbidden post-SSE2 opcodes. Answer next 0-based byte offset."

	| p n has66 hasF2 hasF3 rex scanning op |
	p := start.
	n := code size.
	has66 := false.
	hasF2 := false.
	hasF3 := false.
	rex := 0.
	scanning := true.
	[ scanning and: [ p < n ] ] whileTrue: [
		| b |
		b := code at: p + 1.
		b = 16r66
			ifTrue: [
				has66 := true.
				rex := 0.
				p := p + 1 ]
			ifFalse: [
				b = 16rF2
					ifTrue: [
						hasF2 := true.
						rex := 0.
						p := p + 1 ]
					ifFalse: [
						b = 16rF3
							ifTrue: [
								hasF3 := true.
								rex := 0.
								p := p + 1 ]
							ifFalse: [
								(#( 16rF0 16r2E 16r36 16r3E 16r26 16r64 16r65 16r67 )
									 includes: b)
									ifTrue: [
										rex := 0.
										p := p + 1 ]
									ifFalse: [
										(b between: 16r40 and: 16r4F)
											ifTrue: [
												rex := b.
												p := p + 1 ]
											ifFalse: [ scanning := false ] ] ] ] ] ].
	p >= n ifTrue: [ ^ n ].
	op := code at: p + 1.

	"VEX (C4/C5) or EVEX (62) in 64-bit mode is strictly forbidden AVX/AVX2/AVX-512"
	(#( 16rC4 16rC5 16r62 ) includes: op) ifTrue: [
		bad add: 'vex'.
		^ n ].

	"1-byte string ops (movs/cmps/stos/lods/scas)"
	((op between: 16rA4 and: 16rA7) or: [ op between: 16rAA and: 16rAF ])
		ifTrue: [ ^ p + 1 ].

	op = 16r0F ifTrue: [
		^ self
			  scanX64Simd0FIn: code
			  start: start
			  at: p + 1
			  has66: has66
			  hasF2: hasF2
			  hasF3: hasF3
			  rex: rex
			  extractor: extractor
			  found: found
			  forbidden: bad ].

	^ start + (extractor decodeX64InsnIn: code at: start) first
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> scanX64Simd0FIn: code start: start at: pos0 has66: has66 hasF2: hasF2 hasF3: hasF3 rex: rex extractor: extractor found: found forbidden: bad [

	| p n rexB rexX op2 modrmInfo nextPos isPlain isOnly66 |
	p := pos0.
	n := code size.
	p >= n ifTrue: [ ^ n ].
	rexB := (rex bitAnd: 1) ~= 0.
	rexX := (rex bitAnd: 2) ~= 0.
	op2 := code at: p + 1.
	p := p + 1.

	(op2 between: 16r80 and: 16r8F) ifTrue: [ ^ p + 4 ].
	(#( 16r05 16r0B 16r31 16rA2 ) includes: op2) ifTrue: [ ^ p ].
	(op2 between: 16rC8 and: 16rCF) ifTrue: [ ^ p ].

	op2 = 16r38 ifTrue: [
		| op3 |
		p >= n ifTrue: [ ^ n ].
		op3 := code at: p + 1.
		modrmInfo := extractor
			             decodeX64ModRMIn: code
			             at: p + 1
			             rexB: rexB
			             rexX: rexX.
		bad add: (self x64Forbidden0F38NameFor: op3).
		^ modrmInfo first ].

	op2 = 16r3A ifTrue: [
		| op3 |
		p >= n ifTrue: [ ^ n ].
		op3 := code at: p + 1.
		modrmInfo := extractor
			             decodeX64ModRMIn: code
			             at: p + 1
			             rexB: rexB
			             rexX: rexX.
		bad add: (self x64Forbidden0F3ANameFor: op3).
		^ modrmInfo first + 1 ].

	modrmInfo := extractor
		             decodeX64ModRMIn: code
		             at: p
		             rexB: rexB
		             rexX: rexX.
	nextPos := modrmInfo first.
	isPlain := has66 not and: [ hasF2 not and: [ hasF3 not ] ].
	isOnly66 := has66 and: [ hasF2 not and: [ hasF3 not ] ].

	(op2 = 16r74 and: [ isOnly66 ]) ifTrue: [ found add: 'pcmpeqb' ].
	(op2 = 16rD7 and: [ isOnly66 ]) ifTrue: [ found add: 'pmovmskb' ].
	(op2 = 16r58 and: [ isPlain ]) ifTrue: [ found add: 'addps' ].
	(op2 = 16r58 and: [ isOnly66 ]) ifTrue: [ found add: 'addpd' ].
	(op2 = 16r59 and: [ isPlain ]) ifTrue: [ found add: 'mulps' ].
	(op2 = 16rFE and: [ isOnly66 ]) ifTrue: [ found add: 'paddd' ].

	(op2 = 16r12 and: [ hasF2 ]) ifTrue: [ bad add: 'movddup' ].
	(op2 = 16r7C and: [ has66 or: [ hasF2 ] ]) ifTrue: [ bad add: 'haddps' ].
	(op2 = 16r7D and: [ has66 or: [ hasF2 ] ]) ifTrue: [ bad add: 'hsubps' ].
	(op2 = 16rF0 and: [ hasF2 ]) ifTrue: [ bad add: 'lddqu' ].
	(op2 = 16rB8 and: [ hasF3 ]) ifTrue: [ bad add: 'popcnt' ].
	(op2 = 16rBC and: [ hasF3 ]) ifTrue: [ bad add: 'tzcnt' ].
	(op2 = 16rBD and: [ hasF3 ]) ifTrue: [ bad add: 'lzcnt' ].

	(#( 16r70 16r71 16r72 16r73 16rA4 16rAC 16rBA 16rC2 16rC4 16rC5 16rC6 )
		 includes: op2) ifTrue: [
		(op2 = 16rC2 and: [
			 isPlain and: [ nextPos < n and: [ (code at: nextPos + 1) = 0 ] ] ])
			ifTrue: [ found add: 'cmpeqps' ].
		nextPos := nextPos + 1 ].

	^ nextPos
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> x64Forbidden0F38NameFor: op3 [

	op3 = 16r00 ifTrue: [ ^ 'pshufb' ].
	op3 = 16r10 ifTrue: [ ^ 'pblendvb' ].
	op3 = 16r17 ifTrue: [ ^ 'ptest' ].
	(op3 between: 16r20 and: 16r25) ifTrue: [ ^ 'pmovsx' ].
	op3 = 16r29 ifTrue: [ ^ 'pcmpeqq' ].
	(op3 between: 16r30 and: 16r35) ifTrue: [ ^ 'pmovzx' ].
	op3 = 16r3B ifTrue: [ ^ 'pminud' ].
	op3 = 16r3F ifTrue: [ ^ 'pmaxud' ].
	op3 = 16r40 ifTrue: [ ^ 'pmulld' ].
	op3 = 16rF2 ifTrue: [ ^ 'andn' ].
	op3 = 16rF3 ifTrue: [ ^ 'blsi' ].
	op3 = 16rF5 ifTrue: [ ^ 'bzhi' ].
	^ '0f38_' , (LLVMElf64StencilExtractor new formatHexByte: op3)
]

{ #category : 'private - simd' }
LLVMIRVerifierPass3AndSimd class >> x64Forbidden0F3ANameFor: op3 [

	op3 = 16r08 ifTrue: [ ^ 'roundps' ].
	op3 = 16r09 ifTrue: [ ^ 'roundpd' ].
	op3 = 16r0F ifTrue: [ ^ 'palignr' ].
	op3 = 16r16 ifTrue: [ ^ 'pextrd' ].
	op3 = 16r22 ifTrue: [ ^ 'pinsrd' ].
	^ '0f3a_' , (LLVMElf64StencilExtractor new formatHexByte: op3)
]

"
I compile multi-method Pass 2 PIC clusters into a single `LLVMModule` so LLVM's `IPSCCPPass`, `ModuleInlinerWrapperPass`, and `SROAPass` inline unmodified Smalltalk call chains and scalarize temporary value-object allocations (`Point`, `Rectangle`, and fixed-layout `basicNew` objects) with zero pragmas and zero runtime heap allocation on hot paths.

I support two complementary cluster emission modes under the caller's `speculativeEpoch`:
1. Transactional acyclic internal cluster functions (`define internal i1 @orc_cluster_<id>(ptr %vm, ptr %out_res, ...)`), specialized per `(calleeMethod, rcvrClassIdx, arg0ClassIdx, arg1ClassIdx)` tuple from V4 Pass 2 PIC telemetry, supporting nested cluster calls (up to depth 3), quick getters (`256..519`), `basicNew` (prim 70 on fixed-size pointer classes) with fresh-scratch ivar stores, `@` / `x` / `y`, `min:` / `max:` / `abs`, arithmetic/comparisons/bitwise ops, collection reads (`at:`, `size`), and caller-level cross-statement virtual `[3 x i64]` `Point` scratch `alloca`s with upfront Eden headroom checks and identity-preserving cold deoptimization materialization;
2. General looping or mutating `MONO_PURE` AOT-eligible callees lowered as `internal` `i64 @orc_callee_aot_<id>(...)` functions in the same module and invoked via epoch/class/methodCache-guarded direct calls with constant `dpc = 0`.

Limit: a temp that holds a virtual `Point` and is not read again has nil in the frame. The method itself cannot see this, but the debugger, `thisContext` and other processes can.
"
Class {
	#name : 'LLVMAOTClusterCompiler',
	#superclass : 'LLVMAOTEmitterBase',
	#instVars : [
		'picResolverBlock',
		'clusterFunctionsByKey',
		'aotCalleeFunctionsByKey',
		'nextClusterId',
		'callerVirtualPointSites',
		'callerVirtualPointBufs',
		'callerVirtualInStatesByPc',
		'callerLiveTempsByPc',
		'callerLiveStackByPc',
		'callerSendPlansByPc',
		'callerVirtualHeadroomByPc',
		'pointClassIdxCache'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'constants' }
LLVMAOTClusterCompiler class >> maxAotCalleesPerModule [

	^ 4
]

{ #category : 'constants' }
LLVMAOTClusterCompiler class >> maxClusterBytecodes [

	^ 256
]

{ #category : 'constants' }
LLVMAOTClusterCompiler class >> maxClusterDepth [

	^ 3
]

{ #category : 'constants' }
LLVMAOTClusterCompiler class >> maxClusterFunctionsPerModule [

	^ 32
]

{ #category : 'constants' }
LLVMAOTClusterCompiler class >> maxClusterTemps [

	^ 16
]

{ #category : 'constants' }
LLVMAOTClusterCompiler class >> maxScratchInstSize [

	^ 6
]

{ #category : 'initialization' }
LLVMAOTClusterCompiler >> initialize [

	super initialize.
	clusterFunctionsByKey := Dictionary new.
	aotCalleeFunctionsByKey := Dictionary new.
	nextClusterId := 0.
	callerVirtualPointSites := Set new.
	callerVirtualPointBufs := Dictionary new.
	callerVirtualInStatesByPc := Dictionary new.
	callerLiveTempsByPc := Dictionary new.
	callerLiveStackByPc := Dictionary new.
	callerSendPlansByPc := Dictionary new.
	callerVirtualHeadroomByPc := Dictionary new
]

{ #category : 'accessing' }
LLVMAOTClusterCompiler >> picResolverBlock [

	^ picResolverBlock
]

{ #category : 'accessing' }
LLVMAOTClusterCompiler >> picResolverBlock: aOneArgBlockOrNil [

	picResolverBlock := aOneArgBlockOrNil
]

{ #category : 'testing' }
LLVMAOTClusterCompiler >> isActive [

	^ self lowering enableClusterInlining
		  and: [ self targetLayout isWasm not
		  and: [ self builder address32 not
		  and: [ self lowering speculativeEpoch notNil
		  and: [ self lowering speculativeEpoch > 0 ] ] ] ]
]

{ #category : 'querying' }
LLVMAOTClusterCompiler >> hasCallerSendPlanAtPc: aPc [

	^ callerSendPlansByPc includesKey: aPc
]

{ #category : 'querying' }
LLVMAOTClusterCompiler >> isDirectClusterSendOpcode: op [
	"Answer true when SistaV1 opcode `op` dispatches directly through `lowerLiteralSend:` or `emitSendSpecialSelector:` -> `tryLowerClusterSend:` without first running `lowerBinaryArithOrCmp:` or `collectionEmitter` on `stackSlots`."

	(op between: 128 and: 175) ifTrue: [ ^ true ].
	op = 234 ifTrue: [ ^ true ].
	^ #( 115 116 117 121 122 123 124 125 ) includes: op
]

{ #category : 'querying' }
LLVMAOTClusterCompiler >> isValidPointerSlotAccessAt: zeroBasedIvarIdx forClassIdx: classIdx [
	"Verify at compile time that `classIdx` resolves to a non-Context pointer-bearing Spur64 Behavior (`instSpec` in `1..5`) whose `instSize` strictly covers `zeroBasedIvarIdx`."

	| beh |
	(zeroBasedIvarIdx isInteger and: [ zeroBasedIvarIdx >= 0 ]) ifFalse: [ ^ false ].
	(classIdx isInteger and: [
		 classIdx > 8 and: [ classIdx ~= LLVMAOTFrameModel spurClassContextIndex ] ])
		ifFalse: [ ^ false ].
	beh := LLVMAOTSpeculativeInliner behaviorForClassIndex: classIdx.
	beh ifNil: [ ^ false ].
	^ ([ (beh instSpec between: 1 and: 5) and: [ zeroBasedIvarIdx < beh instSize ] ]
		   on: Error
		   do: [ false ]) == true
]

{ #category : 'querying' }
LLVMAOTClusterCompiler >> isVirtualCallerPointSite: aPc [

	^ callerVirtualPointSites includes: aPc
]

{ #category : 'querying' }
LLVMAOTClusterCompiler >> pointClassIndex [

	pointClassIdxCache ifNotNil: [ ^ pointClassIdxCache ].
	pointClassIdxCache := (Smalltalk globals at: #Point ifAbsent: [ nil ])
		                      ifNil: [ 0 ]
		                      ifNotNil: [ :cls | [ cls basicIdentityHash ] on: Error do: [ 0 ] ].
	^ pointClassIdxCache
]

{ #category : 'preparation' }
LLVMAOTClusterCompiler >> prepareFromLowering [
	"Discover cluster callees for root caller PIC sites and compute non-escaping cross-statement virtual Point sites in the root caller."

	callerVirtualPointSites := Set new.
	callerVirtualPointBufs := Dictionary new.
	callerVirtualInStatesByPc := Dictionary new.
	callerLiveTempsByPc := Dictionary new.
	callerLiveStackByPc := Dictionary new.
	callerSendPlansByPc := Dictionary new.
	callerVirtualHeadroomByPc := Dictionary new.
	self isActive ifFalse: [ ^ self ].
	self lowering picFeedback ifNil: [ ^ self ].

	self computeCallerBackwardLiveness.
	self discoverCallerClusterSites.
	self analyzeCallerVirtualPoints
]

{ #category : 'entry allocas' }
LLVMAOTClusterCompiler >> emitEntryVirtualAllocas [

	callerVirtualPointBufs := Dictionary new.
	callerVirtualPointSites asArray sorted do: [ :pc |
		| arrTy buf |
		arrTy := LLVMType array: 3 of: LLVMType i64.
		buf := self builder
			       alloca: arrTy
			       name: 'cluster.vp.' , pc asString
			       align: 8.
		callerVirtualPointBufs at: pc put: buf ]
]

{ #category : 'private - liveness' }
LLVMAOTClusterCompiler >> computeCallerBackwardLiveness [

	| dec insns changed |
	dec := self decoder.
	insns := dec reachableInstructions.
	insns do: [ :ins |
		callerLiveTempsByPc at: ins pc put: Set new.
		callerLiveStackByPc at: ins pc put: Set new ].

	changed := true.
	[ changed ] whileTrue: [
		changed := false.
		insns reverseDo: [ :ins |
			| pc inDepth outT outS inT inS oldT oldS |
			pc := ins pc.
			inDepth := dec depthAtPc: pc.
			outT := Set new.
			outS := Set new.
			(self successorPcsForInstruction: ins) do: [ :spc |
				(callerLiveTempsByPc at: spc ifAbsent: [ nil ]) ifNotNil: [ :s | outT addAll: s ].
				(callerLiveStackByPc at: spc ifAbsent: [ nil ]) ifNotNil: [ :s | outS addAll: s ] ].
			inT := outT copy.
			inS := outS copy.
			self transferLivenessFor: ins inDepth: inDepth temps: inT stack: inS.
			oldT := (callerLiveTempsByPc at: pc) size.
			oldS := (callerLiveStackByPc at: pc) size.
			(callerLiveTempsByPc at: pc) addAll: inT.
			(callerLiveStackByPc at: pc) addAll: inS.
			((callerLiveTempsByPc at: pc) size > oldT or: [
				 (callerLiveStackByPc at: pc) size > oldS ]) ifTrue: [
				changed := true ] ] ]
]

{ #category : 'private - liveness' }
LLVMAOTClusterCompiler >> successorPcsForInstruction: ins [

	| op |
	op := ins opcode.
	(op between: 88 and: 94) ifTrue: [ ^ #(  ) ].
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [ ^ { ins jumpTarget } ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		^ { ins jumpTarget. ins nextPc } ].
	^ { ins nextPc }
]

{ #category : 'private - liveness' }
LLVMAOTClusterCompiler >> transferLivenessFor: ins inDepth: inDepth temps: liveT stack: liveS [

	| op |
	op := ins opcode.
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		liveS remove: inDepth + 1 ifAbsent: [ ].
		liveT add: ins tempIndex.
		^ self ].
	op = 83 ifTrue: [
		liveS remove: inDepth + 1 ifAbsent: [ ].
		liveS add: inDepth.
		^ self ].
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		liveT remove: ins tempIndex ifAbsent: [ ].
		liveS add: inDepth.
		^ self ].
	op = 216 ifTrue: [
		liveS remove: inDepth ifAbsent: [ ].
		^ self ].
	((op between: 0 and: 63) or: [
		 (op between: 76 and: 82) or: [
			 #( 226 227 228 232 233 251 ) includes: op ] ]) ifTrue: [
		liveS remove: inDepth + 1 ifAbsent: [ ].
		^ self ].
	op = 92 ifTrue: [
		liveS add: inDepth.
		^ self ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		liveS add: inDepth.
		^ self ].
	((op between: 200 and: 207) or: [
		 op = 240 or: [ op = 243 or: [ op = 252 or: [ op = 253 ] ] ] ]) ifTrue: [
		liveS add: inDepth.
		^ self ].
	op = 231 ifTrue: [
		| k popVals resDepth |
		k := ins pushNewArrayCount.
		popVals := ins pushNewArrayPopValues.
		resDepth := popVals ifTrue: [ inDepth - k + 1 ] ifFalse: [ inDepth + 1 ].
		liveS remove: resDepth ifAbsent: [ ].
		popVals ifTrue: [ inDepth - k + 1 to: inDepth do: [ :i | liveS add: i ] ].
		^ self ].
	op = 249 ifTrue: [
		| popCount resDepth |
		popCount := ins closurePopCount.
		resDepth := inDepth - popCount + 1.
		liveS remove: resDepth ifAbsent: [ ].
		inDepth - popCount + 1 to: inDepth do: [ :i | liveS add: i ].
		^ self ].
	(op between: 96 and: 127) ifTrue: [
		| na base |
		na := LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1.
		base := inDepth - na.
		liveS remove: base ifAbsent: [ ].
		base to: inDepth do: [ :i | liveS add: i ].
		^ self ].
	((op between: 128 and: 175) or: [ op = 234 or: [ op = 235 ] ]) ifTrue: [
		| na base |
		na := ins sendNumArgs.
		base := inDepth - na.
		liveS remove: base ifAbsent: [ ].
		base to: inDepth do: [ :i | liveS add: i ].
		^ self ]
]

{ #category : 'private - discovery' }
LLVMAOTClusterCompiler >> discoverCallerClusterSites [

	| hasCallerAt ptCi |
	ptCi := self pointClassIndex.
	hasCallerAt := self decoder reachableInstructions anySatisfy: [ :i | i opcode = 107 ].
	self decoder reachableInstructions do: [ :ins |
		| op site na callee |
		callerSendPlansByPc size < self class maxClusterFunctionsPerModule ifTrue: [
			op := ins opcode.
			((self isDirectClusterSendOpcode: op) and: [
				 (site := self lowering picSiteAtPc: ins pc) notNil ]) ifTrue: [
				na := (op between: 96 and: 127)
					      ifTrue: [ LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1 ]
					      ifFalse: [ ins sendNumArgs ].
				(site isMonomorphicPure and: [
					 site isSuperSend not and: [
						 site nargs = na and: [
							 (callee := site resolvedCalleeMethod) notNil ] ] ]) ifTrue: [
					| sel a0Ci a1Ci calleePic calleeEntry involvesPoint skipSite summary |
					sel := (op between: 96 and: 127)
						       ifTrue: [ Smalltalk specialSelectors at: (op - 96) * 2 + 1 ifAbsent: [ nil ] ]
						       ifFalse: [
							       | li |
							       li := ins sendLiteralIndex.
							       (li notNil and: [ li >= 0 and: [ li + 1 <= self method numLiterals ] ])
								       ifTrue: [ self method literalAt: li + 1 ]
								       ifFalse: [ nil ] ].
					calleePic := self picMapForCallee: callee.
					calleeEntry := calleePic ifNotNil: [ calleePic at: 16rFFFF ifAbsent: [ nil ] ].
					a0Ci := na >= 1
						        ifTrue: [
							        site isGenericDispatch
								        ifTrue: [ site isArg0Monomorphic ifTrue: [ site arg0ClassIdx ] ifFalse: [ 0 ] ]
								        ifFalse: [
									        calleeEntry
										        ifNotNil: [
											        (calleeEntry isEntryArgMonomorphicAt: 0)
												        ifTrue: [ calleeEntry entryArgClassIdxAt: 0 ]
												        ifFalse: [ 0 ] ]
										        ifNil: [ site isArg0Monomorphic ifTrue: [ site arg0ClassIdx ] ifFalse: [ 0 ] ] ] ]
						        ifFalse: [ 0 ].
					a1Ci := na >= 2
						        ifTrue: [
							        site isGenericDispatch
								        ifTrue: [ site isArg1Monomorphic ifTrue: [ site arg1ClassIdx ] ifFalse: [ 0 ] ]
								        ifFalse: [
									        calleeEntry
										        ifNotNil: [
											        (calleeEntry isEntryArgMonomorphicAt: 1)
												        ifTrue: [ calleeEntry entryArgClassIdxAt: 1 ]
												        ifFalse: [ 0 ] ]
										        ifNil: [ site isArg1Monomorphic ifTrue: [ site arg1ClassIdx ] ifFalse: [ 0 ] ] ] ]
						        ifFalse: [ 0 ].
					involvesPoint := ptCi > 0 and: [
						                 hasCallerAt
							                 or: [ site rcvrClassIdx = ptCi
							                 or: [ a0Ci = ptCi or: [ a1Ci = ptCi ] ] ] ].
					"Respect multi-arg generic predicate guards and defer dedicated hardware/header intrinsics or pure non-Point leaves to LLVMAOTSpeculativeInliner."
					skipSite := (LLVMAOTSpeculativeInliner
						             satisfiesMultiArgGuardsForSite: site
						             nargs: na
						             selector: sel) not
						            or: [
							            (LLVMAOTSpeculativeInliner
								             isEligibleForSpeculativeIntrinsicSite: site
								             nargs: na)
								            or: [
									            involvesPoint not and: [
										            LLVMAOTSpeculativeInliner
											            isEligibleForSpeculativeLeafInline: callee
											            nargs: na
											            rcvrClassIdx: site rcvrClassIdx ] ] ].
					skipSite ifFalse: [
						summary := self
							           analyzeAcyclicClusterCallee: callee
							           nargs: na
							           rcvrClassIdx: site rcvrClassIdx
							           arg0ClassIdx: a0Ci
							           arg1ClassIdx: a1Ci
							           isFreshScratchReceiver: false
							           depth: 1
							           activeMethods: (IdentitySet with: self method with: callee).
						summary
							ifNotNil: [
								summary
									at: #picSite put: site;
									at: #kind put: #transactional.
								callerSendPlansByPc at: ins pc put: summary ]
							ifNil: [
								| aotSnap |
								aotSnap := LLVMAOTSliceLowering snapshotForInlinedCallee: callee.
								(self isEligibleGeneralAotCallee: callee nargs: na) ifTrue: [
									callerSendPlansByPc at: ins pc put: (Dictionary new
										 at: #kind put: #aotCallee;
										 at: #callee put: callee;
										 at: #calleeSnapshot put: aotSnap;
										 at: #nargs put: na;
										 at: #picSite put: site;
										 yourself) ] ] ] ] ] ] ]
]

{ #category : 'private - discovery' }
LLVMAOTClusterCompiler >> isEligibleGeneralAotCallee: calleeMethod nargs: expectedNargs [

	| bytes elig |
	(calleeMethod notNil and: [ calleeMethod isCompiledMethod ]) ifFalse: [ ^ false ].
	((calleeMethod respondsTo: #isCompiledBlock) and: [ calleeMethod isCompiledBlock ])
		ifTrue: [ ^ false ].
	calleeMethod numArgs = expectedNargs ifFalse: [ ^ false ].
	calleeMethod primitive = 0 ifFalse: [ ^ false ].
	bytes := LLVMAOTSpeculativeInliner extractBytecodesFrom: calleeMethod.
	(bytes isNil or: [ bytes size > self class maxClusterBytecodes ]) ifTrue: [ ^ false ].
	elig := [ LLVMAOTEligibility check: calleeMethod ] on: Error do: [ :ignore | ^ false ].
	^ elig isEligible
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> picMapForCallee: calleeMethod [

	picResolverBlock ifNil: [ ^ nil ].
	^ [ picResolverBlock value: calleeMethod ] on: Error do: [ :ignore | nil ]
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> analyzeAcyclicClusterCallee: calleeMethod nargs: expectedNargs rcvrClassIdx: rcvrCi arg0ClassIdx: arg0Ci arg1ClassIdx: arg1Ci isFreshScratchReceiver: freshRcvrBool depth: clusterDepth activeMethods: activeSet [
	"Statically verify calleeMethod is an acyclic transactional cluster candidate and infer whether it returns a fresh Point (`returnsFreshPoint`), needs `calleeMethodOop` (`needsMethodOop`), and never escapes its arguments (`nonEscapingArgs`). Answer a plan Dictionary or nil."

	| calleeSnap bytes dec picMap hasReturn needsMethodOop states tempInit returnsFreshPt returnsFreshScratch returnsAnyOther childPlans planDict |
	clusterDepth > self class maxClusterDepth ifTrue: [ ^ nil ].
	(calleeMethod notNil and: [ calleeMethod isCompiledMethod ]) ifFalse: [ ^ nil ].
	((calleeMethod respondsTo: #isCompiledBlock) and: [ calleeMethod isCompiledBlock ])
		ifTrue: [ ^ false ifTrue: [ nil ] ifFalse: [ nil ] ].
	calleeMethod primitive = 0 ifFalse: [ ^ nil ].
	calleeMethod numArgs = expectedNargs ifFalse: [ ^ nil ].
	calleeMethod numTemps <= self class maxClusterTemps ifFalse: [ ^ nil ].
	(calleeMethod basicSize - calleeMethod endPC) = 5 ifFalse: [ ^ nil ].
	(rcvrCi isInteger and: [ rcvrCi > 0 ]) ifFalse: [ ^ nil ].

	calleeSnap := LLVMAOTSliceLowering snapshotForInlinedCallee: calleeMethod.
	bytes := LLVMAOTSpeculativeInliner extractBytecodesFrom: calleeMethod.
	(bytes isNil or: [ bytes size > self class maxClusterBytecodes ]) ifTrue: [ ^ nil ].
	dec := [ LLVMSistaDecoder decodeBytecodes: bytes ] on: Error do: [ :ignore | ^ nil ].
	(dec reachableInstructions isEmpty or: [ dec maxStackDepth > 32 ]) ifTrue: [ ^ nil ].

	picMap := self picMapForCallee: calleeMethod.
	hasReturn := false.
	needsMethodOop := false.
	returnsFreshPt := false.
	returnsFreshScratch := nil.
	returnsAnyOther := false.
	childPlans := Dictionary new.

	"Abstract values in callee analysis:
	 - { #arg. argIndex. classIdx }
	 - { #rcvr. rcvrCi. freshRcvrBool }
	 - { #freshPoint. pc }
	 - { #freshScratch. pc. instClassIdx. instSize }
	 - { #classAssoc. behavior. instCls }
	 - { #typed. classIdx }
	 - #unknown"
	states := Dictionary new.
	tempInit := Array new: calleeMethod numTemps withAll: #unknown.
	expectedNargs >= 1 ifTrue: [ tempInit at: 1 put: { #arg. 0. arg0Ci } ].
	expectedNargs >= 2 ifTrue: [ tempInit at: 2 put: { #arg. 1. arg1Ci } ].
	2 to: expectedNargs - 1 do: [ :ai | tempInit at: ai + 1 put: { #arg. ai. 0 } ].
	states at: dec reachableInstructions first pc put: { tempInit. #(  ) }.

	dec reachableInstructions do: [ :ins |
		| pc op state inDepth temps stack outStack ok |
		pc := ins pc.
		op := ins opcode.
		inDepth := dec depthAtPc: pc.
		state := states at: pc ifAbsent: [
			         { (Array new: calleeMethod numTemps withAll: #unknown).
			           (Array new: inDepth withAll: #unknown) } ].
		temps := state first copy.
		stack := state second copy.

		(ins hasExtA and: [ (#( 226 227 228 234 240 243 ) includes: op) not ]) ifTrue: [ ^ nil ].
		(ins hasExtB and: [ (#( 232 233 237 238 239 ) includes: op) not ]) ifTrue: [ ^ nil ].
		ins isJump ifTrue: [
			(ins isBackwardJump or: [
				 ins jumpTarget isNil or: [
					 ins jumpTarget <= pc or: [ (dec depthAt includesKey: ins jumpTarget) not ] ] ])
				ifTrue: [ ^ nil ] ].

		ok := true.
		outStack := nil.

		"Receiver ivar push"
		((op between: 0 and: 15) or: [ op = 226 ]) ifTrue: [
			(self isValidPointerSlotAccessAt: ins ivarIndex forClassIdx: rcvrCi) ifFalse: [ ^ nil ].
			outStack := self
				            pushVal: (freshRcvrBool ifTrue: [ #maybeScratch ] ifFalse: [ #unknown ])
				            on: stack
				            depth: inDepth ].

		"Global class Association / LiteralVariable pushLitVar"
		(outStack isNil and: [ (op between: 16 and: 31) or: [ op = 227 ] ]) ifTrue: [
			| litIdx assoc isLitVar val |
			litIdx := (op between: 16 and: 31) ifTrue: [ op - 16 ] ifFalse: [ ins literalIndex ].
			(litIdx < 0 or: [ litIdx + 1 > calleeMethod numLiterals ]) ifTrue: [ ^ nil ].
			assoc := calleeMethod literalAt: litIdx + 1.
			isLitVar := (assoc isKindOf: LookupKey) or: [
				            (Smalltalk globals at: #LiteralVariable ifAbsent: [ nil ])
					            ifNil: [ false ]
					            ifNotNil: [ :lvCls | assoc isKindOf: lvCls ] ].
			(isLitVar and: [
				 assoc class instSize >= 2 and: [
					 (val := [ assoc value ] on: Error do: [ nil ]) notNil and: [
						 val isBehavior and: [ (assoc instVarAt: 2) == val ] ] ] ]) ifFalse: [ ^ nil ].
			needsMethodOop := true.
			outStack := self
				            pushVal: { #classAssoc. val classSide. val instanceSide }
				            on: stack
				            depth: inDepth ].

		"Immediate / singleton literal push"
		(outStack isNil and: [ (op between: 32 and: 63) or: [ op = 228 ] ]) ifTrue: [
			| litIdx lit |
			litIdx := ins literalIndex.
			(litIdx < 0 or: [ litIdx + 1 > calleeMethod numLiterals ]) ifTrue: [ ^ nil ].
			lit := calleeMethod literalAt: litIdx + 1.
			(LLVMAOTSpeculativeInliner isAllowedInlineLiteral: lit) ifFalse: [ ^ nil ].
			outStack := self
				            pushVal: ((lit class == SmallInteger)
						             ifTrue: [ { #typed. 1 } ]
						             ifFalse: [
							             (LLVMAOTRuntimeABI isSmallFloat64Object: lit)
								             ifTrue: [ { #typed. 4 } ]
								             ifFalse: [ #unknown ] ])
				            on: stack
				            depth: inDepth ].

		"Push temp"
		(outStack isNil and: [ (op between: 64 and: 75) or: [ op = 229 ] ]) ifTrue: [
			| ti |
			ti := ins tempIndex.
			(ti < 0 or: [ ti >= calleeMethod numTemps ]) ifTrue: [ ^ nil ].
			outStack := self pushVal: (temps at: ti + 1) on: stack depth: inDepth ].

		"Push self / constants / dup / nop"
		outStack isNil ifTrue: [
			op = 76 ifTrue: [
				outStack := self pushVal: { #rcvr. rcvrCi. freshRcvrBool } on: stack depth: inDepth ].
			(op between: 77 and: 79) ifTrue: [
				outStack := self pushVal: #immediate on: stack depth: inDepth ].
			(op = 80 or: [ op = 81 or: [ op = 232 ] ]) ifTrue: [
				outStack := self pushVal: { #typed. 1 } on: stack depth: inDepth ].
			op = 233 ifTrue: [
				outStack := self pushVal: { #typed. 2 } on: stack depth: inDepth ].
			op = 83 ifTrue: [
				outStack := self pushVal: (stack at: inDepth) on: stack depth: inDepth ].
			op = 95 ifTrue: [ outStack := stack ] ].

		"Fresh-scratch receiver ivar store ONLY"
		(outStack isNil and: [
			 (op between: 200 and: 207) or: [ op = 240 or: [ op = 243 ] ] ]) ifTrue: [
			(freshRcvrBool and: [
				 self isValidPointerSlotAccessAt: ins ivarIndex forClassIdx: rcvrCi ])
				ifFalse: [ ^ nil ].
			outStack := ((op between: 200 and: 207) or: [ op = 240 ])
				            ifTrue: [ stack copyFrom: 1 to: inDepth - 1 ]
				            ifFalse: [ stack copy ] ].

		"Store / popStore temp / pop"
		(outStack isNil and: [
			 (op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ] ]) ifTrue: [
			| ti |
			ti := ins tempIndex.
			(ti < 0 or: [ ti >= calleeMethod numTemps ]) ifTrue: [ ^ nil ].
			temps at: ti + 1 put: (stack at: inDepth).
			outStack := ((op between: 208 and: 215) or: [ op = 242 ])
				            ifTrue: [ stack copyFrom: 1 to: inDepth - 1 ]
				            ifFalse: [ stack copy ] ].
		(outStack isNil and: [ op = 216 ]) ifTrue: [
			outStack := stack copyFrom: 1 to: inDepth - 1 ].

		"Jumps & returns"
		(outStack isNil and: [ (op between: 176 and: 183) or: [ op = 237 ] ]) ifTrue: [
			outStack := stack ].
		(outStack isNil and: [ (op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ] ]) ifTrue: [
			outStack := stack copyFrom: 1 to: inDepth - 1 ].
		(outStack isNil and: [ op between: 88 and: 92 ]) ifTrue: [
			hasReturn := true.
			op = 88
				ifTrue: [
					freshRcvrBool ifTrue: [
						(clusterDepth > 1 and: [ self methodAlwaysReturnsSelf: calleeMethod ])
							ifFalse: [ ^ nil ] ].
					returnsAnyOther := true ]
				ifFalse: [
					(op between: 89 and: 91)
						ifTrue: [ returnsAnyOther := true ]
						ifFalse: [
							| retV |
							retV := stack at: inDepth.
							(retV isArray and: [ retV first == #freshPoint ])
								ifTrue: [ returnsFreshPt := true ]
								ifFalse: [
									(retV isArray and: [ retV first == #freshScratch ])
										ifTrue: [
											| info |
											"Internal freshScratch (e.g. Rectangle) can return ONLY to a parent cluster callee (clusterDepth > 1), never raw to root caller!"
											clusterDepth = 1 ifTrue: [ ^ nil ].
											info := { retV third. retV fourth }.
											returnsFreshScratch
												ifNil: [ returnsFreshScratch := info ]
												ifNotNil: [ returnsFreshScratch = info ifFalse: [ ^ nil ] ] ]
										ifFalse: [
											(self mayContainScratchPointer: retV) ifTrue: [ ^ nil ].
											returnsAnyOther := true ] ] ] ].
			outStack := #(  ) ].

		"Special sends (96..127)"
		(outStack isNil and: [ op between: 96 and: 127 ]) ifTrue: [
			outStack := self
				            analyzeSpecialSendInCallee: ins
				            stack: stack
				            inDepth: inDepth.
			outStack ifNil: [ ^ nil ] ].

		"Literal sends (128..175, 234)"
		(outStack isNil and: [ (op between: 128 and: 175) or: [ op = 234 ] ]) ifTrue: [
			| sendRes |
			sendRes := self
				           analyzeLiteralSendInCallee: ins
				           calleeMethod: calleeMethod
				           picMap: picMap
				           stack: stack
				           inDepth: inDepth
				           depth: clusterDepth
				           activeMethods: activeSet.
			sendRes ifNil: [ ^ nil ].
			(sendRes at: #plan) ifNotNil: [ :cp |
				childPlans at: pc put: cp.
				(cp at: #needsMethodOop ifAbsent: [ false ]) ifTrue: [ needsMethodOop := true ] ].
			outStack := sendRes at: #stack ].

		outStack ifNil: [ ^ nil ].

		(self successorPcsForInstruction: ins) do: [ :spc |
			self mergeCalleeState: { temps. outStack } intoPc: spc states: states ] ].

	hasReturn ifFalse: [ ^ nil ].
	"If one return path returns a freshPoint or freshScratch, require ALL return paths to match."
	(returnsFreshPt and: [ returnsAnyOther or: [ returnsFreshScratch notNil ] ]) ifTrue: [ ^ nil ].
	(returnsFreshScratch notNil and: [ returnsAnyOther ]) ifTrue: [ ^ nil ].

	planDict := Dictionary new
		            at: #callee put: calleeMethod;
		            at: #calleeSnapshot put: calleeSnap;
		            at: #decoder put: dec;
		            at: #clusterDepth put: clusterDepth;
		            at: #nargs put: expectedNargs;
		            at: #rcvrClassIdx put: rcvrCi;
		            at: #arg0ClassIdx put: arg0Ci;
		            at: #arg1ClassIdx put: arg1Ci;
		            at: #isFreshScratchReceiver put: freshRcvrBool;
		            at: #needsMethodOop put: needsMethodOop;
		            at: #returnsFreshPoint put: returnsFreshPt;
		            at: #returnsFreshScratch put: returnsFreshScratch;
		            at: #useRetBuf put: (clusterDepth = 1 and: [ returnsFreshPt ]);
		            at: #childPlans put: childPlans;
		            at: #inStates put: states;
		            yourself.
	self
		computeScratchArenaLayoutFor: dec
		childPlans: childPlans
		into: planDict.
	^ planDict
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> computeScratchArenaLayoutFor: dec childPlans: childPlans into: planDict [

	| arenaWords localByteOffsets childArenaByteOffsets |
	arenaWords := 0.
	localByteOffsets := Dictionary new.
	childArenaByteOffsets := Dictionary new.
	dec reachableInstructions do: [ :ins |
		ins opcode = 107 ifTrue: [
			localByteOffsets at: ins pc put: arenaWords * 8.
			arenaWords := arenaWords + 3 ].
		(childPlans at: ins pc ifAbsent: [ nil ]) ifNotNil: [ :cp |
			(cp at: #sendKind) == #basicNewScratch ifTrue: [
				localByteOffsets at: ins pc put: arenaWords * 8.
				arenaWords := arenaWords + 1 + (cp at: #instSize) ].
			(cp at: #sendKind) == #nestedCluster ifTrue: [
				| cw |
				cw := cp at: #arenaWords ifAbsent: [ 0 ].
				cw > 0 ifTrue: [
					childArenaByteOffsets at: ins pc put: arenaWords * 8.
					arenaWords := arenaWords + cw ] ] ] ].
	planDict
		at: #arenaWords put: arenaWords;
		at: #localByteOffsets put: localByteOffsets;
		at: #childArenaByteOffsets put: childArenaByteOffsets
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> analyzeSpecialSendInCallee: ins stack: stack inDepth: inDepth [

	| op |
	op := ins opcode.
	(op between: 96 and: 104) ifTrue: [
		| resVal |
		resVal := (#( 96 97 104 ) includes: op)
			          ifTrue: [
				          | lv rv |
				          lv := stack at: inDepth - 1.
				          rv := stack at: inDepth.
				          ((self classIdxOfAbstractVal: lv) = 1 and: [
					           (self classIdxOfAbstractVal: rv) = 1 ])
					          ifTrue: [ { #typed. 1 } ]
					          ifFalse: [ #immediate ] ]
			          ifFalse: [ #immediate ].
		^ self replaceTop: 2 on: stack depth: inDepth with: resVal ].
	(#( 105 118 120 ) includes: op) ifTrue: [
		^ self replaceTop: 2 on: stack depth: inDepth with: #immediate ].
	(#( 106 108 109 110 111 ) includes: op) ifTrue: [
		^ self replaceTop: 2 on: stack depth: inDepth with: { #typed. 1 } ].
	op = 107 ifTrue: [
		^ self replaceTop: 2 on: stack depth: inDepth with: { #freshPoint. ins pc } ].
	op = 112 ifTrue: [
		| resVal |
		resVal := (self mayContainScratchPointer: (stack at: inDepth - 1))
			          ifTrue: [ #maybeScratch ]
			          ifFalse: [ #unknown ].
		^ self replaceTop: 2 on: stack depth: inDepth with: resVal ].
	op = 114 ifTrue: [
		^ self replaceTop: 1 on: stack depth: inDepth with: { #typed. 1 } ].
	(op = 126 or: [ op = 127 ]) ifTrue: [
		| resVal |
		resVal := (self mayContainScratchPointer: (stack at: inDepth))
			          ifTrue: [ #maybeScratch ]
			          ifFalse: [ #unknown ].
		^ self replaceTop: 1 on: stack depth: inDepth with: resVal ].
	^ nil
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> analyzeLiteralSendInCallee: ins calleeMethod: calleeMethod picMap: picMap stack: stack inDepth: inDepth depth: clusterDepth activeMethods: activeSet [

	| na litIdx sel rcvrAbst rcvrCi site targetMethod a0Abst a1Abst a0Ci a1Ci |
	na := ins sendNumArgs.
	litIdx := ins sendLiteralIndex.
	(litIdx isNil or: [ litIdx < 0 or: [ litIdx + 1 > calleeMethod numLiterals ] ]) ifTrue: [
		^ nil ].
	sel := calleeMethod literalAt: litIdx + 1.
	sel isSymbol ifFalse: [ ^ nil ].
	rcvrAbst := stack at: inDepth - na.
	rcvrCi := self classIdxOfAbstractVal: rcvrAbst.
	site := picMap ifNotNil: [ picMap at: ins pc ifAbsent: [ nil ] ].
	(site notNil and: [ site isMonomorphic and: [ site isSuperSend not and: [ site nargs = na ] ] ])
		ifTrue: [ rcvrCi = 0 ifTrue: [ rcvrCi := site rcvrClassIdx ] ].

	"1. basicNew (0-arg) on a statically bound fixed-size pointer Behavior (`Rectangle basicNew` or `self basicNew` inside a metaclass method like `Rectangle class >> #origin:corner:`)"
	(na = 0 and: [ sel == #basicNew ]) ifTrue: [
		| metaCls instCls targetM |
		metaCls := nil.
		instCls := nil.
		(rcvrAbst isArray and: [ rcvrAbst first == #classAssoc ])
			ifTrue: [
				metaCls := rcvrAbst second.
				instCls := rcvrAbst third ]
			ifFalse: [
				rcvrCi > 7 ifTrue: [
					| beh |
					beh := LLVMAOTSpeculativeInliner behaviorForClassIndex: rcvrCi.
					(beh notNil and: [ beh isMeta ]) ifTrue: [
						metaCls := beh.
						instCls := beh instanceSide ] ] ].
		metaCls ifNotNil: [
			targetM := [ metaCls lookupSelector: #basicNew ] on: Error do: [ nil ].
			(targetM notNil and: [
				 targetM primitive = 70 and: [
					 instCls instSpec = 1 and: [
						 instCls instSize between: 1 and: self class maxScratchInstSize ] ] ]) ifTrue: [
				| instCi metaCi |
				instCi := [ instCls basicIdentityHash ] on: Error do: [ 0 ].
				metaCi := [ metaCls basicIdentityHash ] on: Error do: [ 0 ].
				(instCi > 7 and: [ metaCi > 7 ]) ifTrue: [
					^ Dictionary new
						  at: #plan put: (Dictionary new
								   at: #sendKind put: #basicNewScratch;
								   at: #calleeSnapshot put: (LLVMAOTSliceLowering snapshotForInlinedCallee: targetM);
								   at: #metaClassIdx put: metaCi;
								   at: #instClassIdx put: instCi;
								   at: #instSize put: instCls instSize;
								   yourself);
						  at: #stack put: (self
								   replaceTop: 1
								   on: stack
								   depth: inDepth
								   with: { #freshScratch. ins pc. instCi. instCls instSize });
						  yourself ] ] ] ].

	"2. Hardware-intrinsic min: / max: / abs"
	(na = 1 and: [ sel == #min: or: [ sel == #max: ] ]) ifTrue: [
		(self isCanonicalMinMaxForClassIdx: rcvrCi selector: sel) ifTrue: [
			| mmCls mmMethod |
			mmCls := rcvrCi = 4 ifTrue: [ SmallFloat64 ] ifFalse: [ SmallInteger ].
			mmMethod := [ mmCls lookupSelector: sel ] on: Error do: [ nil ].
			^ Dictionary new
				  at: #plan put: (Dictionary new
						   at: #sendKind put: #minMax;
						   at: #isMin put: (sel == #min:);
						   at: #calleeSnapshot put: (LLVMAOTSliceLowering snapshotForInlinedCallee: mmMethod);
						   yourself);
				  at: #stack put: (self replaceTop: 2 on: stack depth: inDepth with: #immediate);
				  yourself ] ].
	(na = 0 and: [ sel == #abs and: [ self isCanonicalAbsForClassIdx: rcvrCi ] ]) ifTrue: [
		| extraSnaps |
		extraSnaps := OrderedCollection new.
		(rcvrCi = 0 or: [ rcvrCi = 1 ]) ifTrue: [
			([ SmallInteger lookupSelector: #abs ] on: Error do: [ nil ]) ifNotNil: [ :m |
				extraSnaps add: (LLVMAOTSliceLowering snapshotForInlinedCallee: m) ].
			([ SmallInteger lookupSelector: #negated ] on: Error do: [ nil ]) ifNotNil: [ :m |
				extraSnaps add: (LLVMAOTSliceLowering snapshotForInlinedCallee: m) ] ].
		(rcvrCi = 0 or: [ rcvrCi = 4 ]) ifTrue: [
			([ SmallFloat64 lookupSelector: #abs ] on: Error do: [ nil ]) ifNotNil: [ :m |
				extraSnaps add: (LLVMAOTSliceLowering snapshotForInlinedCallee: m) ] ].
		^ Dictionary new
			  at: #plan put: (Dictionary new
					   at: #sendKind put: #abs;
					   at: #extraSnapshots put: extraSnaps asArray;
					   yourself);
			  at: #stack put: (self replaceTop: 1 on: stack depth: inDepth with: #immediate);
			  yourself ].

	"3. Resolve target method via PIC site or statically known rcvrCi"
	targetMethod := nil.
	(site notNil and: [ site isMonomorphic and: [ site nargs = na ] ]) ifTrue: [
		site isMonomorphicQuick ifTrue: [
			((LLVMAOTSpeculativeInliner isEligibleQuickSite: site nargs: na) and: [
				 site calleePrimIdx between: 256 and: 519 ]) ifTrue: [
				| qpAbst quickSnap |
				(site calleePrimIdx >= 264 and: [
					 (self
						  isValidPointerSlotAccessAt: site calleePrimIdx - 264
						  forClassIdx: site rcvrClassIdx) not ]) ifTrue: [ ^ nil ].
				quickSnap := LLVMAOTSpeculativeInliner
					             quickCalleeSnapshotForSite: site
					             selector: sel.
				quickSnap ifNil: [ ^ nil ].
				qpAbst := site calleePrimIdx = 256
					          ifTrue: [ rcvrAbst ]
					          ifFalse: [
						          site calleePrimIdx < 264
							          ifTrue: [ #immediate ]
							          ifFalse: [
								          (self mayContainScratchPointer: rcvrAbst)
									          ifTrue: [ #maybeScratch ]
									          ifFalse: [ #unknown ] ] ].
				^ Dictionary new
					  at: #plan put: (Dictionary new
							   at: #sendKind put: #quickPrim;
							   at: #calleeSnapshot put: quickSnap;
							   at: #rcvrClassIdx put: site rcvrClassIdx;
							   at: #primIdx put: site calleePrimIdx;
							   yourself);
					  at: #stack put: (self replaceTop: 1 on: stack depth: inDepth with: qpAbst);
					  yourself ] ].
		site isMonomorphicPure ifTrue: [ targetMethod := site resolvedCalleeMethod ] ].

	(targetMethod isNil and: [ rcvrCi > 0 ]) ifTrue: [
		| beh |
		beh := (rcvrAbst isArray and: [ rcvrAbst first == #classAssoc ])
			       ifTrue: [ rcvrAbst second ]
			       ifFalse: [ LLVMAOTSpeculativeInliner behaviorForClassIndex: rcvrCi ].
		beh ifNotNil: [
			targetMethod := [ beh lookupSelector: sel ] on: Error do: [ nil ].
			(targetMethod notNil and: [ targetMethod numArgs = na ]) ifTrue: [
				(targetMethod primitive between: 256 and: 519) ifTrue: [
					| qpAbst |
					(targetMethod primitive >= 264 and: [
						 (self
							  isValidPointerSlotAccessAt: targetMethod primitive - 264
							  forClassIdx: rcvrCi) not ])
						ifTrue: [ ^ nil ].
					qpAbst := targetMethod primitive = 256
						          ifTrue: [ rcvrAbst ]
						          ifFalse: [
							          targetMethod primitive < 264
								          ifTrue: [ #immediate ]
								          ifFalse: [
									          (self mayContainScratchPointer: rcvrAbst)
										          ifTrue: [ #maybeScratch ]
										          ifFalse: [ #unknown ] ] ].
					^ Dictionary new
						  at: #plan put: (Dictionary new
								   at: #sendKind put: #quickPrim;
								   at: #calleeSnapshot put: (LLVMAOTSliceLowering snapshotForInlinedCallee: targetMethod);
								   at: #rcvrClassIdx put: rcvrCi;
								   at: #primIdx put: targetMethod primitive;
								   yourself);
						  at: #stack put: (self replaceTop: 1 on: stack depth: inDepth with: qpAbst);
						  yourself ] ] ] ].

	(targetMethod notNil and: [
		 targetMethod primitive = 0 and: [
			 (activeSet includes: targetMethod) not and: [
				 clusterDepth < self class maxClusterDepth ] ] ]) ifTrue: [
		| isFreshRcvr childSummary nextActive resAbst anyScratchInput |
		a0Abst := na >= 1 ifTrue: [ stack at: inDepth - na + 1 ] ifFalse: [ nil ].
		a1Abst := na >= 2 ifTrue: [ stack at: inDepth - na + 2 ] ifFalse: [ nil ].
		a0Ci := self classIdxOfAbstractVal: a0Abst.
		(a0Ci = 0 and: [ site notNil and: [ site isArg0Monomorphic ] ]) ifTrue: [
			a0Ci := site arg0ClassIdx ].
		a1Ci := self classIdxOfAbstractVal: a1Abst.
		(a1Ci = 0 and: [ site notNil and: [ site isArg1Monomorphic ] ]) ifTrue: [
			a1Ci := site arg1ClassIdx ].
		isFreshRcvr := rcvrAbst isArray and: [ rcvrAbst first == #freshScratch ].
		nextActive := activeSet copy.
		nextActive add: targetMethod.
		childSummary := self
			                analyzeAcyclicClusterCallee: targetMethod
			                nargs: na
			                rcvrClassIdx: rcvrCi
			                arg0ClassIdx: a0Ci
			                arg1ClassIdx: a1Ci
			                isFreshScratchReceiver: isFreshRcvr
			                depth: clusterDepth + 1
			                activeMethods: nextActive.
		(childSummary notNil and: [
			 (childSummary at: #needsMethodOop ifAbsent: [ false ]) not ]) ifTrue: [
			childSummary at: #sendKind put: #nestedCluster.
			anyScratchInput := (inDepth - na to: inDepth) anySatisfy: [ :idx |
				                   self mayContainScratchPointer: (stack at: idx) ].
			resAbst := (childSummary at: #returnsFreshPoint)
				           ifTrue: [ { #freshPoint. ins pc } ]
				           ifFalse: [
					           (childSummary at: #returnsFreshScratch)
						           ifNotNil: [ :fsInfo |
							           { #freshScratch. ins pc. fsInfo first. fsInfo second } ]
						           ifNil: [
							           (isFreshRcvr and: [ self methodAlwaysReturnsSelf: targetMethod ])
								           ifTrue: [ rcvrAbst ]
								           ifFalse: [
									           (self calleeAlwaysReturnsImmediateOrSingleton: childSummary)
										           ifTrue: [ #immediate ]
										           ifFalse: [
											           anyScratchInput
												           ifTrue: [ #maybeScratch ]
												           ifFalse: [ #unknown ] ] ] ] ].
			^ Dictionary new
				  at: #plan put: childSummary;
				  at: #stack put: (self replaceTop: na + 1 on: stack depth: inDepth with: resAbst);
				  yourself ] ].

	^ nil
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> isCanonicalMinMaxForClassIdx: rcvrCi selector: sel [

	| m |
	rcvrCi = 0 ifTrue: [
		"Allow runtime SmallInteger/SmallFloat64 check when Magnitude>>min:/max: are stock."
		m := [ SmallInteger lookupSelector: sel ] on: Error do: [ nil ].
		^ m notNil and: [
			  sel == #min:
				  ifTrue: [ LLVMAOTSpeculativeInliner isCanonicalMagnitudeMin: m ]
				  ifFalse: [ LLVMAOTSpeculativeInliner isCanonicalMagnitudeMax: m ] ] ].
	(rcvrCi = 1 or: [ rcvrCi = 4 ]) ifFalse: [ ^ false ].
	m := [
	     (rcvrCi = 1
		      ifTrue: [ SmallInteger ]
		      ifFalse: [ SmallFloat64 ]) lookupSelector: sel ]
		     on: Error
		     do: [ nil ].
	m ifNil: [ ^ false ].
	^ sel == #min:
		  ifTrue: [ LLVMAOTSpeculativeInliner isCanonicalMagnitudeMin: m ]
		  ifFalse: [ LLVMAOTSpeculativeInliner isCanonicalMagnitudeMax: m ]
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> isCanonicalAbsForClassIdx: rcvrCi [

	| smiM fltM |
	(#( 0 1 4 ) includes: rcvrCi) ifFalse: [ ^ false ].
	smiM := [ SmallInteger lookupSelector: #abs ] on: Error do: [ nil ].
	fltM := [ SmallFloat64 lookupSelector: #abs ] on: Error do: [ nil ].
	rcvrCi = 1 ifTrue: [ ^ smiM notNil and: [ LLVMAOTSpeculativeInliner isCanonicalNumberAbs: smiM ] ].
	rcvrCi = 4 ifTrue: [ ^ fltM notNil and: [ LLVMAOTSpeculativeInliner isCanonicalFloatAbs: fltM ] ].
	^ smiM notNil and: [
		  fltM notNil and: [
			  (LLVMAOTSpeculativeInliner isCanonicalNumberAbs: smiM) and: [
				  LLVMAOTSpeculativeInliner isCanonicalFloatAbs: fltM ] ] ]
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> methodAlwaysReturnsSelf: aCompiledMethod [

	| bytes dec |
	bytes := LLVMAOTSpeculativeInliner extractBytecodesFrom: aCompiledMethod.
	bytes ifNil: [ ^ false ].
	dec := [ LLVMSistaDecoder decodeBytecodes: bytes ] on: Error do: [ ^ false ].
	^ dec reachableInstructions allSatisfy: [ :ins |
		  (ins opcode between: 89 and: 92) not ]
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> classIdxOfAbstractVal: aVal [

	aVal isArray ifFalse: [ ^ 0 ].
	aVal first == #arg ifTrue: [ ^ aVal third ifNil: [ 0 ] ].
	aVal first == #rcvr ifTrue: [ ^ aVal second ifNil: [ 0 ] ].
	aVal first == #typed ifTrue: [ ^ aVal second ifNil: [ 0 ] ].
	aVal first == #freshPoint ifTrue: [ ^ self pointClassIndex ].
	aVal first == #freshScratch ifTrue: [ ^ aVal third ifNil: [ 0 ] ].
	aVal first == #classAssoc ifTrue: [
		^ [ aVal second basicIdentityHash ] on: Error do: [ 0 ] ].
	^ 0
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> mayContainScratchPointer: aVal [

	aVal == #maybeScratch ifTrue: [ ^ true ].
	aVal isArray ifFalse: [ ^ false ].
	(#( #freshPoint #freshScratch #maybeScratch ) includes: aVal first) ifTrue: [ ^ true ].
	^ aVal first == #rcvr and: [ aVal size >= 3 and: [ aVal third == true ] ]
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> isGuaranteedImmediateOrSingleton: aVal [

	aVal == #immediate ifTrue: [ ^ true ].
	^ aVal isArray and: [
		  aVal first == #typed and: [ #( 1 2 4 ) includes: aVal second ] ]
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> calleeAlwaysReturnsImmediateOrSingleton: aClusterPlan [

	| dec states |
	dec := aClusterPlan at: #decoder.
	states := aClusterPlan at: #inStates.
	^ dec reachableInstructions allSatisfy: [ :ins |
		  | op |
		  op := ins opcode.
		  (op between: 88 and: 92) not or: [
			  (op between: 89 and: 91) or: [
				  op = 92 and: [
					  | st |
					  st := states at: ins pc ifAbsent: [ nil ].
					  st notNil and: [
						  st second isNotEmpty and: [
							  self isGuaranteedImmediateOrSingleton: st second last ] ] ] ] ] ]
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> mergeCalleeVal: a with: b [

	a = b ifTrue: [ ^ a ].
	((self mayContainScratchPointer: a) or: [ self mayContainScratchPointer: b ]) ifTrue: [
		^ #maybeScratch ].
	((self isGuaranteedImmediateOrSingleton: a) and: [
		 self isGuaranteedImmediateOrSingleton: b ]) ifTrue: [
		^ #immediate ].
	^ #unknown
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> mergeCalleeState: outState intoPc: targetPc states: states [

	| cur newTemps newStack |
	cur := states at: targetPc ifAbsent: [ nil ].
	cur ifNil: [
		states at: targetPc put: { outState first copy. outState second copy }.
		^ self ].
	newTemps := cur first copy.
	1 to: newTemps size do: [ :i |
		newTemps at: i put: (self mergeCalleeVal: (newTemps at: i) with: (outState first at: i)) ].
	newStack := cur second copy.
	1 to: (newStack size min: outState second size) do: [ :i |
		newStack at: i put: (self mergeCalleeVal: (newStack at: i) with: (outState second at: i)) ].
	states at: targetPc put: { newTemps. newStack }
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> pushVal: aVal on: stack depth: inDepth [

	| ns |
	ns := Array new: inDepth + 1 withAll: #unknown.
	1 to: inDepth do: [ :i | ns at: i put: (stack at: i) ].
	ns at: inDepth + 1 put: aVal.
	^ ns
]

{ #category : 'private - analysis' }
LLVMAOTClusterCompiler >> replaceTop: popCount on: stack depth: inDepth with: aVal [

	| resDepth ns |
	resDepth := inDepth - popCount + 1.
	ns := Array new: resDepth withAll: #unknown.
	1 to: resDepth - 1 do: [ :i | ns at: i put: (stack at: i) ].
	ns at: resDepth put: aVal.
	^ ns
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> analyzeCallerVirtualPoints [
	"Identify non-escaping cross-statement Point allocations in the root caller (`@` sites not already scalarized by `escapeAnalyzer`, plus transactional cluster calls with `returnsFreshPoint = true`) that are never live across backward-branch safepoints or dynamic sends."

	| dec candidates escaped changed |
	dec := self decoder.
	candidates := Set new.
	dec reachableInstructions do: [ :ins |
		(ins opcode = 107 and: [
			 (self lowering escapeAnalyzer isNil or: [
				  (self lowering escapeAnalyzer isScalarizedPointSite: ins pc) not ]) ])
			ifTrue: [ candidates add: ins pc ].
		(callerSendPlansByPc at: ins pc ifAbsent: [ nil ]) ifNotNil: [ :plan |
			((plan at: #kind) == #transactional and: [
				 (plan at: #returnsFreshPoint ifAbsent: [ false ]) == true ]) ifTrue: [
				candidates add: ins pc ] ] ].
	candidates isEmpty ifTrue: [ ^ self ].

	escaped := Set new.
	changed := true.
	[ changed ] whileTrue: [
		| prevEsc |
		prevEsc := escaped size.
		self
			runCallerVirtualFlowCandidates: candidates
			escaped: escaped.
		changed := escaped size > prevEsc ].

	callerVirtualPointSites := candidates reject: [ :pc | escaped includes: pc ].
	callerVirtualPointSites isEmpty ifTrue: [ ^ self ].

	"Compute exact Eden headroom bytes (24 * active distinct virtual points including self) required at each virtual Point producer PC."
	callerVirtualPointSites do: [ :prodPc |
		| state liveT liveS liveSet |
		state := callerVirtualInStatesByPc at: prodPc ifAbsent: [ nil ].
		liveSet := Set with: prodPc.
		state ifNotNil: [
			liveT := callerLiveTempsByPc at: prodPc ifAbsent: [ #(  ) ].
			liveS := callerLiveStackByPc at: prodPc ifAbsent: [ #(  ) ].
			liveT do: [ :ti |
				| v |
				v := state first at: ti + 1.
				(self isActiveVirtualVal: v escaped: escaped) ifTrue: [ liveSet add: v second ] ].
			liveS do: [ :si |
				(si between: 1 and: state second size) ifTrue: [
					| v |
					v := state second at: si.
					(self isActiveVirtualVal: v escaped: escaped) ifTrue: [ liveSet add: v second ] ] ] ].
		callerVirtualHeadroomByPc at: prodPc put: liveSet size * 24 ]
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> isActiveVirtualVal: aVal escaped: escapedSet [

	^ aVal isArray and: [
		  aVal first == #vpt and: [ (escapedSet includes: aVal second) not ] ]
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> markVirtualEscaped: aVal into: escapedSet [

	(aVal isArray and: [ aVal first == #vpt ]) ifTrue: [
		escapedSet add: aVal second ]
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> runCallerVirtualFlowCandidates: candidates escaped: escaped [

	| dec insns flowChanged |
	dec := self decoder.
	insns := dec reachableInstructions.
	callerVirtualInStatesByPc := Dictionary new.
	insns isEmpty ifTrue: [ ^ self ].
	callerVirtualInStatesByPc
		at: insns first pc
		put: {
				(Array new: self numTemps withAll: #unknown).
				(Array new: (dec depthAtPc: insns first pc) withAll: #unknown) }.

	flowChanged := true.
	[ flowChanged ] whileTrue: [
		flowChanged := false.
		insns do: [ :ins |
			| pc state inDepth outState |
			pc := ins pc.
			state := callerVirtualInStatesByPc at: pc ifAbsent: [ nil ].
			state ifNotNil: [
				inDepth := dec depthAtPc: pc.
				outState := self
					            stepCallerVirtualIns: ins
					            state: state
					            inDepth: inDepth
					            candidates: candidates
					            escaped: escaped.
				"Any virtual point live across a backward jump (heartbeat safepoint), non-virtual Eden allocation, or dynamic non-cluster send must escape to real Eden!"
				(self
					 doesCallerInsForceLiveVirtualsToEscape: ins
					 candidates: candidates
					 escaped: escaped) ifTrue: [
					(callerLiveTempsByPc at: pc ifAbsent: [ #(  ) ]) do: [ :ti |
						self markVirtualEscaped: (state first at: ti + 1) into: escaped ].
					(callerLiveStackByPc at: pc ifAbsent: [ #(  ) ]) do: [ :si |
						(si between: 1 and: state second size) ifTrue: [
							self markVirtualEscaped: (state second at: si) into: escaped ] ] ].
				(self successorPcsForInstruction: ins) do: [ :spc |
					(self
						 mergeCallerVirtualState: outState
						 intoPc: spc
						 escaped: escaped) ifTrue: [ flowChanged := true ] ] ] ] ]
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> doesCallerInsForceLiveVirtualsToEscape: ins candidates: candidates escaped: escaped [

	| op |
	op := ins opcode.
	ins isBackwardJump ifTrue: [ ^ true ].
	op = 82 ifTrue: [ ^ true ]. "pushThisContext"
	op = 231 ifTrue: [ ^ true ]. "pushNewArray"
	op = 249 ifTrue: [ ^ true ]. "pushFullClosure"
	op = 235 ifTrue: [ ^ true ]. "super send"
	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		(self lowering escapeAnalyzer notNil and: [
			 (self lowering escapeAnalyzer consumerAtPc: ins pc) notNil ]) ifTrue: [
			| cons cKind |
			cons := self lowering escapeAnalyzer consumerAtPc: ins pc.
			cKind := cons at: #kind.
			((cKind == #rectAccessor and: [
				  self lowering escapeAnalyzer isScalarizedRectSite: (cons at: #source) second ]) or: [
				 cKind == #makeRect and: [
					 self lowering escapeAnalyzer isScalarizedRectSite: (cons at: #allocPc) ] ])
				ifTrue: [ ^ false ] ] ].
	(self isDirectClusterSendOpcode: op) ifTrue: [
		| plan |
		plan := callerSendPlansByPc at: ins pc ifAbsent: [ nil ].
		(plan notNil and: [ (plan at: #kind) == #transactional ]) ifFalse: [ ^ true ].
		"If a transactional cluster call returns a fresh Point on real Eden (not virtual), it modifies vm->freeStart!"
		((plan at: #returnsFreshPoint ifAbsent: [ false ]) == true and: [
			 (candidates includes: ins pc) not or: [ escaped includes: ins pc ] ]) ifTrue: [ ^ true ].
		^ false ].
	(op between: 96 and: 127) ifTrue: [
		"A non-virtual @ (107) allocates on real Eden and modifies vm->freeStart."
		(op = 107 and: [
			 (self lowering escapeAnalyzer isNil or: [
				  (self lowering escapeAnalyzer isScalarizedPointSite: ins pc) not ]) and: [
				 (candidates includes: ins pc) not or: [ escaped includes: ins pc ] ] ]) ifTrue: [
			^ true ].
		^ false ].
	^ false
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> mergeCallerVirtualState: outState intoPc: targetPc escaped: escaped [

	| liveT masked cur changed newTemps newStack |
	liveT := callerLiveTempsByPc at: targetPc ifAbsent: [ Set new ].
	masked := outState first copy.
	1 to: masked size do: [ :i |
		(liveT includes: i - 1) ifFalse: [ masked at: i put: #unknown ] ].
	cur := callerVirtualInStatesByPc at: targetPc ifAbsent: [ nil ].
	cur ifNil: [
		callerVirtualInStatesByPc at: targetPc put: { masked. outState second copy }.
		^ true ].
	changed := false.
	newTemps := cur first copy.
	1 to: newTemps size do: [ :i |
		| a b m |
		a := cur first at: i.
		b := masked at: i.
		m := a = b
			     ifTrue: [ a ]
			     ifFalse: [
				     self markVirtualEscaped: a into: escaped.
				     self markVirtualEscaped: b into: escaped.
				     #unknown ].
		m = a ifFalse: [
			newTemps at: i put: m.
			changed := true ] ].
	newStack := cur second copy.
	1 to: (newStack size min: outState second size) do: [ :i |
		| a b m |
		a := cur second at: i.
		b := outState second at: i.
		m := a = b
			     ifTrue: [ a ]
			     ifFalse: [
				     self markVirtualEscaped: a into: escaped.
				     self markVirtualEscaped: b into: escaped.
				     #unknown ].
		m = a ifFalse: [
			newStack at: i put: m.
			changed := true ] ].
	changed ifTrue: [ callerVirtualInStatesByPc at: targetPc put: { newTemps. newStack } ].
	^ changed
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> stepCallerVirtualIns: ins state: state inDepth: inDepth candidates: candidates escaped: escaped [

	| op temps stack |
	op := ins opcode.
	temps := state first copy.
	stack := state second copy.

	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		^ { temps. (self pushVal: (temps at: ins tempIndex + 1) on: stack depth: inDepth) } ].
	op = 83 ifTrue: [
		^ { temps. (self pushVal: (stack at: inDepth) on: stack depth: inDepth) } ].
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		temps at: ins tempIndex + 1 put: (stack at: inDepth).
		^ { temps. (((op between: 208 and: 215) or: [ op = 242 ])
			   ifTrue: [ stack copyFrom: 1 to: inDepth - 1 ]
			   ifFalse: [ stack copy ]) } ].
	op = 216 ifTrue: [
		^ { temps. (stack copyFrom: 1 to: inDepth - 1) } ].
	((op between: 0 and: 63) or: [
		 (op between: 76 and: 82) or: [
			 #( 226 227 228 232 233 251 ) includes: op ] ]) ifTrue: [
		^ { temps. (self pushVal: #unknown on: stack depth: inDepth) } ].
	(op = 95 or: [ (op between: 176 and: 183) or: [ op = 237 ] ]) ifTrue: [
		^ { temps. stack } ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		self markVirtualEscaped: (stack at: inDepth) into: escaped.
		^ { temps. (stack copyFrom: 1 to: inDepth - 1) } ].
	op = 92 ifTrue: [
		self markVirtualEscaped: (stack at: inDepth) into: escaped.
		^ { temps. #(  ) } ].
	(op between: 88 and: 91) ifTrue: [ ^ { temps. #(  ) } ].
	((op between: 200 and: 207) or: [
		 op = 240 or: [ op = 243 or: [ op = 252 or: [ op = 253 ] ] ] ]) ifTrue: [
		self markVirtualEscaped: (stack at: inDepth) into: escaped.
		^ { temps. (((op between: 200 and: 207) or: [ op = 240 or: [ op = 253 ] ])
			   ifTrue: [ stack copyFrom: 1 to: inDepth - 1 ]
			   ifFalse: [ stack copy ]) } ].

	op = 107 ifTrue: [
		| res |
		self markVirtualEscaped: (stack at: inDepth - 1) into: escaped.
		self markVirtualEscaped: (stack at: inDepth) into: escaped.
		res := ((candidates includes: ins pc) and: [ (escaped includes: ins pc) not ])
			       ifTrue: [ { #vpt. ins pc } ]
			       ifFalse: [ #unknown ].
		^ { temps. (self replaceTop: 2 on: stack depth: inDepth with: res) } ].

	(op = 126 or: [ op = 127 ]) ifTrue: [
		^ { temps. (self replaceTop: 1 on: stack depth: inDepth with: #unknown) } ].

	((self isDirectClusterSendOpcode: op) and: [
		 callerSendPlansByPc includesKey: ins pc ]) ifTrue: [
		| plan na base res |
		plan := callerSendPlansByPc at: ins pc.
		na := (op between: 96 and: 127)
			      ifTrue: [ LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1 ]
			      ifFalse: [ ins sendNumArgs ].
		base := inDepth - na.
		(plan at: #kind) == #transactional
			ifTrue: [
				"If callee could return an incoming argument/receiver directly (`returnsFreshPoint == false` and callee returns self/arg), mark virtual inputs escaped unless callee returns a freshPoint or non-Point!"
				(self canCalleeReturnInputVirtualPoint: plan) ifTrue: [
					base to: inDepth do: [ :idx |
						self markVirtualEscaped: (stack at: idx) into: escaped ] ] ]
			ifFalse: [
				base to: inDepth do: [ :idx |
					self markVirtualEscaped: (stack at: idx) into: escaped ] ].
		res := ((candidates includes: ins pc) and: [ (escaped includes: ins pc) not ])
			       ifTrue: [ { #vpt. ins pc } ]
			       ifFalse: [ #unknown ].
		^ { temps. (self replaceTop: na + 1 on: stack depth: inDepth with: res) } ].

	(op between: 96 and: 127) ifTrue: [
		| na base |
		na := LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1.
		base := inDepth - na.
		base to: inDepth do: [ :idx | self markVirtualEscaped: (stack at: idx) into: escaped ].
		^ { temps. (self replaceTop: na + 1 on: stack depth: inDepth with: #unknown) } ].

	((op between: 128 and: 175) or: [ op = 234 or: [ op = 235 ] ]) ifTrue: [
		| na base |
		na := ins sendNumArgs.
		base := inDepth - na.
		base to: inDepth do: [ :idx | self markVirtualEscaped: (stack at: idx) into: escaped ].
		^ { temps. (self replaceTop: na + 1 on: stack depth: inDepth with: #unknown) } ].

	1 to: inDepth do: [ :idx | self markVirtualEscaped: (stack at: idx) into: escaped ].
	^ { temps. (Array new: ([ self decoder depthAtPc: ins nextPc ] on: Error do: [ 0 ]) withAll: #unknown) }
]

{ #category : 'private - caller virtual points' }
LLVMAOTClusterCompiler >> canCalleeReturnInputVirtualPoint: aClusterPlan [
	"Conservative check: if callee returns a freshPoint it writes a fresh Point into `retBuf` and never aliases an input Point; otherwise mark virtual Point inputs escaped unless EVERY return path provably returns an immediate/singleton value (`SmallInteger`, `SmallFloat64`, `Character`, `true`, `false`, `nil`)."

	(aClusterPlan at: #returnsFreshPoint ifAbsent: [ false ]) ifTrue: [ ^ false ].
	^ (self calleeAlwaysReturnsImmediateOrSingleton: aClusterPlan) not
]

{ #category : 'querying' }
LLVMAOTClusterCompiler >> hasLiveVirtualPointsAtPc: curPc [

	| state |
	callerVirtualPointSites isEmpty ifTrue: [ ^ false ].
	state := callerVirtualInStatesByPc at: curPc ifAbsent: [ ^ false ].
	((callerLiveTempsByPc at: curPc ifAbsent: [ #(  ) ]) anySatisfy: [ :ti |
		 | v |
		 v := state first at: ti + 1.
		 v isArray and: [ v first == #vpt and: [ callerVirtualPointSites includes: v second ] ] ])
		ifTrue: [ ^ true ].
	^ (callerLiveStackByPc at: curPc ifAbsent: [ #(  ) ]) anySatisfy: [ :si |
		  (si between: 1 and: state second size) and: [
			  | v |
			  v := state second at: si.
			  v isArray and: [ v first == #vpt and: [ callerVirtualPointSites includes: v second ] ] ] ]
]

{ #category : 'caller lowering hooks' }
LLVMAOTClusterCompiler >> emitMaterializeVirtualPointsAtPc: curPc depth: curDepth [
	"In a cold bailout or send-fallback block at curPc, materialize any live virtual `[3 x i64]` Point allocas onto Spur64 Eden `vm->freeStart` (preserving object identity when the same virtual Point is referenced by multiple live temp/stack slots) and write the real Eden Oops into `tempSlots` / `stackSlots`."

	^ self
		  emitMaterializeVirtualPointsAtPc: curPc
		  depth: curDepth
		  includeInputStackUpTo: curDepth
]

{ #category : 'caller lowering hooks' }
LLVMAOTClusterCompiler >> emitMaterializeVirtualPointsAtPc: curPc depth: curDepth includeInputStackUpTo: stackTopDepth [

	| state liveT liveS tempTargets stackTargets siteOrder b tbaaVm tbaaHdr tbaaPay fsPtr fs curFs edenOopBySite |
	callerVirtualPointSites isEmpty ifTrue: [ ^ self ].
	state := callerVirtualInStatesByPc at: curPc ifAbsent: [ ^ self ].
	liveT := callerLiveTempsByPc at: curPc ifAbsent: [ #(  ) ].
	liveS := callerLiveStackByPc at: curPc ifAbsent: [ #(  ) ].

	tempTargets := OrderedCollection new.
	stackTargets := OrderedCollection new.
	siteOrder := OrderedCollection new.

	liveT asArray sorted do: [ :ti |
		| v |
		v := state first at: ti + 1.
		(v isArray and: [ v first == #vpt and: [ callerVirtualPointSites includes: v second ] ])
			ifTrue: [
				tempTargets add: ti -> v second.
				(siteOrder includes: v second) ifFalse: [ siteOrder add: v second ] ] ].

	1 to: (stackTopDepth min: state second size) do: [ :si |
		(liveS includes: si) ifTrue: [
			| v |
			v := state second at: si.
			(v isArray and: [ v first == #vpt and: [ callerVirtualPointSites includes: v second ] ])
				ifTrue: [
					stackTargets add: si -> v second.
					(siteOrder includes: v second) ifFalse: [ siteOrder add: v second ] ] ] ].

	siteOrder isEmpty ifTrue: [ ^ self ].

	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	fsPtr := b
		         load: LLVMType ptr
		         from: (b gepI8: self vmArg offset: self targetLayout offFreeStartPtr)
		         align: 8
		         tbaa: tbaaVm.
	fs := b load: LLVMType i64 from: fsPtr align: 8 tbaa: tbaaVm.
	curFs := fs.
	edenOopBySite := Dictionary new.
	siteOrder do: [ :sitePc |
		| vbuf h x y ep |
		vbuf := callerVirtualPointBufs at: sitePc.
		h := b load: LLVMType i64 from: vbuf align: 8.
		x := b load: LLVMType i64 from: (b gepI8: vbuf offset: 8) align: 8.
		y := b load: LLVMType i64 from: (b gepI8: vbuf offset: 16) align: 8.
		ep := b intToPtr: curFs type: LLVMType ptr.
		b store: h to: ep align: 8 tbaa: tbaaHdr.
		b store: x to: (b gepI8: ep offset: 8) align: 8 tbaa: tbaaPay.
		b store: y to: (b gepI8: ep offset: 16) align: 8 tbaa: tbaaPay.
		edenOopBySite at: sitePc put: curFs.
		curFs := b add: curFs and: (LLVMValue i64: 24) ].
	b store: curFs to: fsPtr align: 8 tbaa: tbaaVm.

	tempTargets do: [ :assoc |
		self store: (edenOopBySite at: assoc value) toTempAt: assoc key ].
	stackTargets do: [ :assoc |
		self store: (edenOopBySite at: assoc value) toStackAt: assoc key ]
]

{ #category : 'caller lowering hooks' }
LLVMAOTClusterCompiler >> tryLowerCallerSpecialPointOp: ins inDepth: inDepth nextBlock: rawNextBlk [
	"Lower caller-side `@` (`107`) into a virtual `[3 x i64]` scratch buffer when `ins pc` is in `callerVirtualPointSites`, and lower `x` (`126`) / `y` (`127`) directly from a virtual `[3 x i64]` buffer when the receiver on the caller stack is a virtual Point."

	| op b state |
	callerVirtualPointSites isEmpty ifTrue: [ ^ false ].
	op := ins opcode.
	b := self builder.

	(op = 107 and: [ callerVirtualPointSites includes: ins pc ]) ifTrue: [
		| failBlk x y phdr headroom vbuf okBlk |
		failBlk := self bailBlockForPc: ins pc depth: inDepth.
		x := self loadStackAt: inDepth - 1.
		y := self loadStackAt: inDepth.
		self lowering collectionEmitter emitCheckPointCoord: x label: 'cvp_x' failBlock: failBlk.
		self lowering collectionEmitter emitCheckPointCoord: y label: 'cvp_y' failBlock: failBlk.
		headroom := callerVirtualHeadroomByPc at: ins pc ifAbsent: [ 24 ].
		phdr := self
			        emitCheckPointHeaderAndEdenHeadroom: headroom
			        prefix: 'cvp_mk'
			        failBlock: failBlk.
		vbuf := callerVirtualPointBufs at: ins pc.
		b store: phdr to: vbuf align: 8.
		b store: x to: (b gepI8: vbuf offset: 8) align: 8.
		b store: y to: (b gepI8: vbuf offset: 16) align: 8.
		"Store GC-safe vmNil in stackSlots so StackPage never holds a C-stack pointer!"
		self store: self vmNil toStackAt: inDepth - 1.
		okBlk := rawNextBlk.
		b br: okBlk.
		^ true ].

	(op = 126 or: [ op = 127 ]) ifTrue: [
		| rv |
		state := callerVirtualInStatesByPc at: ins pc ifAbsent: [ nil ].
		state ifNotNil: [
			rv := (inDepth between: 1 and: state second size)
				      ifTrue: [ state second at: inDepth ]
				      ifFalse: [ nil ].
			(rv isArray and: [ rv first == #vpt and: [ callerVirtualPointSites includes: rv second ] ])
				ifTrue: [
					| vbuf val |
					vbuf := callerVirtualPointBufs at: rv second.
					val := b
						       load: LLVMType i64
						       from: (b gepI8: vbuf offset: (op = 127 ifTrue: [ 16 ] ifFalse: [ 8 ]))
						       align: 8.
					self store: val toStackAt: inDepth.
					b br: rawNextBlk.
					^ true ] ] ].
	^ false
]

{ #category : 'caller lowering hooks' }
LLVMAOTClusterCompiler >> callerOperandAtStackIndex: oneBasedStackIdx atPc: curPc [
	"Return the `i64` operand for `stack[oneBasedStackIdx]` at `curPc`, substituting `ptrtoint ptr %vbuf to i64` when that stack slot holds an active caller virtual Point."

	| state v |
	callerVirtualPointSites isNotEmpty ifTrue: [
		state := callerVirtualInStatesByPc at: curPc ifAbsent: [ nil ].
		state ifNotNil: [
			v := (oneBasedStackIdx between: 1 and: state second size)
				     ifTrue: [ state second at: oneBasedStackIdx ]
				     ifFalse: [ nil ].
			(v isArray and: [ v first == #vpt and: [ callerVirtualPointSites includes: v second ] ])
				ifTrue: [
					^ self builder
						  ptrToInt: (callerVirtualPointBufs at: v second)
						  type: LLVMType i64 ] ] ].
	^ self loadStackAt: oneBasedStackIdx
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> recordInlinedSnapshotsForPlan: aPlanDict [

	aPlanDict ifNil: [ ^ self ].
	(aPlanDict at: #calleeSnapshot ifAbsent: [ nil ])
		ifNotNil: [ :snap | self lowering addInlinedCalleeSnapshot: snap ]
		ifNil: [
			(aPlanDict at: #callee ifAbsent: [ nil ]) ifNotNil: [ :cm |
				self lowering recordInlinedCallee: cm ] ].
	(aPlanDict at: #extraSnapshots ifAbsent: [ nil ]) ifNotNil: [ :extras |
		extras do: [ :snap | self lowering addInlinedCalleeSnapshot: snap ] ].
	(aPlanDict at: #childPlans ifAbsent: [ nil ]) ifNotNil: [ :children |
		children valuesDo: [ :childPlan | self recordInlinedSnapshotsForPlan: childPlan ] ]
]

{ #category : 'caller lowering hooks' }
LLVMAOTClusterCompiler >> tryLowerClusterSend: ins rcvr: rcvr ctag: ctag sel: selOop nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk safepointNextBlock: safepointNextBlk fallbackBlock: fallbackBlk [
	"Attempt multi-method Pass 2 PIC cluster compilation for `ins`. Any live caller virtual Points are materialized once in `emitSendWithSelector:` on cold fallback."

	| plan kind |
	self isActive ifFalse: [ ^ false ].
	plan := callerSendPlansByPc at: ins pc ifAbsent: [ ^ false ].
	kind := plan at: #kind.

	kind == #transactional ifTrue: [
		self recordInlinedSnapshotsForPlan: plan.
		self lowering markUsedSpeculation.
		self
			emitTransactionalClusterCallForPlan: plan
			ins: ins
			rcvr: rcvr
			ctag: ctag
			sel: selOop
			nargs: nargs
			inDepth: inDepth
			fastNextBlock: fastNextBlk
			fallbackBlock: fallbackBlk.
		^ true ].

	(kind == #aotCallee and: [
		 (aotCalleeFunctionsByKey includesKey: (plan at: #callee))
			 or: [ aotCalleeFunctionsByKey size < self class maxAotCalleesPerModule ] ]) ifTrue: [
		^ self
			  tryEmitGeneralAotCalleeCallForPlan: plan
			  ins: ins
			  rcvr: rcvr
			  ctag: ctag
			  sel: selOop
			  nargs: nargs
			  inDepth: inDepth
			  fastNextBlock: safepointNextBlk
			  fallbackBlock: fallbackBlk ].

	^ false
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> emitCheckPointHeaderAndEdenHeadroom: headroomBytes prefix: pfx failBlock: failBlk [

	| b tbaaVm phdr phdrOk chkFsBlk fsPtr thrPtr fs thr need ok okBlk |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	phdr := b
		        load: LLVMType i64
		        from: (b gepI8: self vmArg offset: self targetLayout offPointHeader)
		        align: 8
		        tbaa: tbaaVm.
	phdrOk := b icmp: #ne lhs: phdr rhs: (LLVMValue i64: 0).
	chkFsBlk := self function appendBlock: pfx , '_fs'.
	b condBrLikely: phdrOk trueBlock: chkFsBlk falseBlock: failBlk.

	b positionAtEnd: chkFsBlk.
	fsPtr := b
		         load: LLVMType ptr
		         from: (b gepI8: self vmArg offset: self targetLayout offFreeStartPtr)
		         align: 8
		         tbaa: tbaaVm.
	thrPtr := b
		          load: LLVMType ptr
		          from: (b gepI8: self vmArg offset: self targetLayout offScavengeThreshPtr)
		          align: 8
		          tbaa: tbaaVm.
	fs := b load: LLVMType i64 from: fsPtr align: 8 tbaa: tbaaVm.
	thr := b load: LLVMType i64 from: thrPtr align: 8 tbaa: tbaaVm.
	need := b add: fs and: (LLVMValue i64: headroomBytes).
	ok := b icmp: #ule lhs: need rhs: thr.
	okBlk := self function appendBlock: pfx , '_ok'.
	b condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.

	b positionAtEnd: okBlk.
	^ phdr
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> emitCheckPtrObject: ptrVal expectedFormat: expFmt minSlots: minSlots prefix: pfx okBlock: okBlk failBlock: failBlk [

	| b tbaaHdr hdr64 hdr32 notFwd fmtOk rawSlots isOv ovBlk ovWord ovSlots |
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	b assumeSpurObjectPtr: ptrVal.
	hdr64 := b load: LLVMType i64 from: ptrVal align: 8 tbaa: tbaaHdr.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	notFwd := b
		          icmp: #ne
		          lhs: (b and: hdr32 and: (LLVMValue i32: 16r3FFFF7))
		          rhs: (LLVMValue i32: 0).
	fmtOk := b
		         icmp: #eq
		         lhs: (b and: (b lshr: hdr32 by: (LLVMValue i32: 24)) and: (LLVMValue i32: 31))
		         rhs: (LLVMValue i32: expFmt).
	rawSlots := b lshr: hdr64 by: (LLVMValue i64: 56).
	minSlots <= 255 ifTrue: [
		b
			condBrLikely: (b
					 and: (b and: notFwd and: fmtOk)
					 and: (b icmp: #uge lhs: rawSlots rhs: (LLVMValue i64: minSlots)))
			trueBlock: okBlk
			falseBlock: failBlk.
		^ self ].
	isOv := b icmp: #eq lhs: rawSlots rhs: (LLVMValue i64: 255).
	ovBlk := self function appendBlock: pfx , '_ov'.
	b condBrLikely: (b and: (b and: notFwd and: fmtOk) and: isOv) trueBlock: ovBlk falseBlock: failBlk.
	b positionAtEnd: ovBlk.
	ovWord := b
		          load: LLVMType i64
		          from: (b gepI8: ptrVal offset: -8)
		          align: 8
		          tbaa: tbaaHdr.
	ovSlots := b and: ovWord and: (LLVMValue i64: 16r00FFFFFFFFFFFFFF).
	b
		condBrLikely: (b icmp: #uge lhs: ovSlots rhs: (LLVMValue i64: minSlots))
		trueBlock: okBlk
		falseBlock: failBlk
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> compileTimeMethodDictSlotFor: calleeMethod [

	| defCls defClsCi defMd mdArr targetSel mdOneBased |
	defCls := [ calleeMethod methodClass ] on: Error do: [ nil ].
	defClsCi := (defCls notNil and: [ defCls isBehavior ])
		            ifTrue: [ [ defCls basicIdentityHash ] on: Error do: [ 0 ] ]
		            ifFalse: [ 0 ].
	defMd := (defClsCi > 0 and: [ defClsCi < 16r400000 and: [ defClsCi ~= 8 ] ])
		         ifTrue: [ [ defCls methodDict ] on: Error do: [ nil ] ]
		         ifFalse: [ nil ].
	mdArr := (defMd notNil and: [ defMd class == MethodDictionary ])
		         ifTrue: [ [ defMd instVarAt: 2 ] on: Error do: [ nil ] ]
		         ifFalse: [ nil ].
	targetSel := [ calleeMethod selector ] on: Error do: [ nil ].
	mdOneBased := (mdArr isArray and: [ targetSel notNil ])
		              ifTrue: [
			              (1 to: (defMd basicSize min: mdArr size))
				              detect: [ :k |
				              (defMd basicAt: k) == targetSel and: [ (mdArr at: k) == calleeMethod ] ]
				              ifNone: [ 0 ] ]
		              ifFalse: [ 0 ].
	^ mdOneBased > 0
		  ifTrue: [ { defClsCi. mdOneBased } ]
		  ifFalse: [ nil ]
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> emitLookupClassAtIndex: defClsCi prefix: pfx failBlock: failBlk [

	| b tbaaVm tbaaHdr tbaaPay majOff minOff hrBlk pageLoadBlk pageBlk clsLoadBlk clsBlk mdLoadBlk hrOop hrPtr hrHdr64 hrHdr32 hrOk pageOop pagePtr pageHdr64 pageHdr32 pageOk clsOop clsPtr clsHdr64 clsHdr32 clsHash clsOk |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.
	majOff := 8 + ((defClsCi bitShift: -10) * 8).
	minOff := 8 + ((defClsCi bitAnd: 1023) * 8).

	hrBlk := self function appendBlock: pfx , '_hr'.
	pageLoadBlk := self function appendBlock: pfx , '_pld'.
	pageBlk := self function appendBlock: pfx , '_pg'.
	clsLoadBlk := self function appendBlock: pfx , '_cld'.
	clsBlk := self function appendBlock: pfx , '_cls'.
	mdLoadBlk := self function appendBlock: pfx , '_mdld'.

	hrOop := b
		         load: LLVMType i64
		         from: (b gepI8: self vmArg offset: self targetLayout offClassTableFirstPage)
		         align: 8
		         tbaa: tbaaVm.
	b
		condBrLikely: (b
				 and: (b icmp: #ne lhs: hrOop rhs: (LLVMValue i64: 0))
				 and: (b icmp: #eq lhs: (b and: hrOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0)))
		trueBlock: hrBlk
		falseBlock: failBlk.

	b positionAtEnd: hrBlk.
	hrPtr := b intToPtr: hrOop type: LLVMType ptr.
	b assumeSpurObjectPtr: hrPtr.
	hrHdr64 := b load: LLVMType i64 from: hrPtr align: 8 tbaa: tbaaHdr.
	hrHdr32 := b trunc: hrHdr64 to: LLVMType i32.
	hrOk := b
		        and: (b icmp: #ne lhs: (b and: hrHdr32 and: (LLVMValue i32: 16r3FFFF7)) rhs: (LLVMValue i32: 0))
		        and: (b icmp: #eq lhs: (b lshr: hrHdr64 by: (LLVMValue i64: 56)) rhs: (LLVMValue i64: 255)).
	b condBrLikely: hrOk trueBlock: pageLoadBlk falseBlock: failBlk.

	b positionAtEnd: pageLoadBlk.
	pageOop := b load: LLVMType i64 from: (b gepI8: hrPtr offset: majOff) align: 8 tbaa: tbaaPay.
	b
		condBrLikely: (b
				 and: (b icmp: #ne lhs: pageOop rhs: (LLVMValue i64: 0))
				 and: (b icmp: #eq lhs: (b and: pageOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0)))
		trueBlock: pageBlk
		falseBlock: failBlk.

	b positionAtEnd: pageBlk.
	pagePtr := b intToPtr: pageOop type: LLVMType ptr.
	b assumeSpurObjectPtr: pagePtr.
	pageHdr64 := b load: LLVMType i64 from: pagePtr align: 8 tbaa: tbaaHdr.
	pageHdr32 := b trunc: pageHdr64 to: LLVMType i32.
	pageOk := b
		          and: (b icmp: #ne lhs: (b and: pageHdr32 and: (LLVMValue i32: 16r3FFFF7)) rhs: (LLVMValue i32: 0))
		          and: (b icmp: #eq lhs: (b lshr: pageHdr64 by: (LLVMValue i64: 56)) rhs: (LLVMValue i64: 255)).
	b condBrLikely: pageOk trueBlock: clsLoadBlk falseBlock: failBlk.

	b positionAtEnd: clsLoadBlk.
	clsOop := b load: LLVMType i64 from: (b gepI8: pagePtr offset: minOff) align: 8 tbaa: tbaaPay.
	b
		condBrLikely: (b
				 and: (b icmp: #ne lhs: clsOop rhs: (LLVMValue i64: 0))
				 and: (b icmp: #eq lhs: (b and: clsOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0)))
		trueBlock: clsBlk
		falseBlock: failBlk.

	b positionAtEnd: clsBlk.
	clsPtr := b intToPtr: clsOop type: LLVMType ptr.
	b assumeSpurObjectPtr: clsPtr.
	clsHdr64 := b load: LLVMType i64 from: clsPtr align: 8 tbaa: tbaaHdr.
	clsHdr32 := b trunc: clsHdr64 to: LLVMType i32.
	clsHash := b
		           and: (b trunc: (b lshr: clsHdr64 by: (LLVMValue i64: 32)) to: LLVMType i32)
		           and: (LLVMValue i32: 16r3FFFFF).
	clsOk := b
		         and: (b
				          and: (b icmp: #ne lhs: (b and: clsHdr32 and: (LLVMValue i32: 16r3FFFF7)) rhs: (LLVMValue i32: 0))
				          and: (b icmp: #uge lhs: (b lshr: clsHdr64 by: (LLVMValue i64: 56)) rhs: (LLVMValue i64: 3)))
		         and: (b icmp: #eq lhs: clsHash rhs: (LLVMValue i32: defClsCi)).
	b condBrLikely: clsOk trueBlock: mdLoadBlk falseBlock: failBlk.

	b positionAtEnd: mdLoadBlk.
	^ clsPtr
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> emitResolveCalleeMethodForCallee: calleeMethod selector: selOop classTag: ctagVal expectedHeaderOop: expHeaderOop prefix: pfx missBlock: missBlk [
	"Resolve live `%callee_m` Oop for a verified epoch+classTag call site.
	First probes the defining Behavior's `MethodDictionary` at its compile-time slot index via `vm->hiddenRootsObj` (pure `!tbaa` heap loads with zero dependence on a warm `methodCache`, hoisted out of loops by LICM and immune to post-GC `methodCache` flushes), falling back to the 3-way `methodCache` probe if the `MethodDictionary` slot moved."

	| slotPair mdOneBased b tbaaHdr tbaaPay mcFallbackBlk doneBlk clsPtr mdOop mdHdrBlk mdPtr mdSlotBlk mdSel marrOop marrHdrBlk marrPtr cmLoadBlk cmDirect cmHdrBlk cmPtr cmHdr32 cmNotFwd cmFmtOk cmHdrOop cmOk cmHitPredBlk cmFromMc mcHitPredBlk |
	slotPair := self compileTimeMethodDictSlotFor: calleeMethod.
	(slotPair isNil or: [
		 self targetLayout isNil or: [ self targetLayout offClassTableFirstPage <= 0 ] ]) ifTrue: [
		^ self
			  emitMethodCacheLookupSelector: selOop
			  classTag: ctagVal
			  expectedHeaderOop: expHeaderOop
			  prefix: pfx
			  missBlock: missBlk ].

	mdOneBased := slotPair second.
	b := self builder.
	tbaaHdr := self module tbaaSpurHeaderId.
	tbaaPay := self module tbaaSpurPayloadId.

	mdHdrBlk := self function appendBlock: pfx , '_mdh'.
	mdSlotBlk := self function appendBlock: pfx , '_mds'.
	marrHdrBlk := self function appendBlock: pfx , '_mah'.
	cmLoadBlk := self function appendBlock: pfx , '_cmld'.
	cmHdrBlk := self function appendBlock: pfx , '_cmh'.
	mcFallbackBlk := self function appendBlock: pfx , '_mcfb'.
	doneBlk := self function appendBlock: pfx , '_ok'.

	clsPtr := self
		          emitLookupClassAtIndex: slotPair first
		          prefix: pfx
		          failBlock: mcFallbackBlk.

	mdOop := b load: LLVMType i64 from: (b gepI8: clsPtr offset: 16) align: 8 tbaa: tbaaPay.
	b
		condBrLikely: (b
				 and: (b icmp: #ne lhs: mdOop rhs: (LLVMValue i64: 0))
				 and: (b icmp: #eq lhs: (b and: mdOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0)))
		trueBlock: mdHdrBlk
		falseBlock: mcFallbackBlk.

	b positionAtEnd: mdHdrBlk.
	mdPtr := b intToPtr: mdOop type: LLVMType ptr.
	self
		emitCheckPtrObject: mdPtr
		expectedFormat: 3
		minSlots: 2 + mdOneBased
		prefix: pfx , '_md'
		okBlock: mdSlotBlk
		failBlock: mcFallbackBlk.

	b positionAtEnd: mdSlotBlk.
	mdSel := b
		         load: LLVMType i64
		         from: (b gepI8: mdPtr offset: 16 + (mdOneBased * 8))
		         align: 8
		         tbaa: tbaaPay.
	marrOop := b load: LLVMType i64 from: (b gepI8: mdPtr offset: 16) align: 8 tbaa: tbaaPay.
	b
		condBrLikely: (b
				 and: (b icmp: #eq lhs: mdSel rhs: selOop)
				 and: (b
						  and: (b icmp: #ne lhs: marrOop rhs: (LLVMValue i64: 0))
						  and: (b icmp: #eq lhs: (b and: marrOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0))))
		trueBlock: marrHdrBlk
		falseBlock: mcFallbackBlk.

	b positionAtEnd: marrHdrBlk.
	marrPtr := b intToPtr: marrOop type: LLVMType ptr.
	self
		emitCheckPtrObject: marrPtr
		expectedFormat: 2
		minSlots: mdOneBased
		prefix: pfx , '_ma'
		okBlock: cmLoadBlk
		failBlock: mcFallbackBlk.

	b positionAtEnd: cmLoadBlk.
	cmDirect := b
		            load: LLVMType i64
		            from: (b gepI8: marrPtr offset: mdOneBased * 8)
		            align: 8
		            tbaa: tbaaPay.
	b
		condBrLikely: (b
				 and: (b icmp: #ne lhs: cmDirect rhs: (LLVMValue i64: 0))
				 and: (b icmp: #eq lhs: (b and: cmDirect and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0)))
		trueBlock: cmHdrBlk
		falseBlock: mcFallbackBlk.

	b positionAtEnd: cmHdrBlk.
	cmPtr := b intToPtr: cmDirect type: LLVMType ptr.
	b assumeSpurObjectPtr: cmPtr.
	cmHdr32 := b load: LLVMType i32 from: cmPtr align: 8 tbaa: tbaaHdr.
	cmNotFwd := b
		            icmp: #ne
		            lhs: (b and: cmHdr32 and: (LLVMValue i32: 16r3FFFF7))
		            rhs: (LLVMValue i32: 0).
	cmFmtOk := b
		           icmp: #uge
		           lhs: (b and: (b lshr: cmHdr32 by: (LLVMValue i32: 24)) and: (LLVMValue i32: 31))
		           rhs: (LLVMValue i32: 24).
	cmHdrOop := b load: LLVMType i64 from: (b gepI8: cmPtr offset: 8) align: 8 tbaa: self module tbaaSpurMethodLiteralId.
	cmOk := b
		        and: (b and: cmNotFwd and: cmFmtOk)
		        and: (b
				         icmp: #eq
				         lhs: (b or: cmHdrOop and: (LLVMValue i64: 16r8000000000000000))
				         rhs: (LLVMValue i64: expHeaderOop)).
	cmHitPredBlk := b currentBlock.
	b condBrLikely: cmOk trueBlock: doneBlk falseBlock: mcFallbackBlk.

	b positionAtEnd: mcFallbackBlk.
	cmFromMc := self
		            emitMethodCacheLookupSelector: selOop
		            classTag: ctagVal
		            expectedHeaderOop: expHeaderOop
		            prefix: pfx , '_fb'
		            missBlock: missBlk.
	mcHitPredBlk := b currentBlock.
	b br: doneBlk.

	b positionAtEnd: doneBlk.
	^ b
		  phi: LLVMType i64
		  incoming: {
				  cmDirect -> cmHitPredBlk.
				  cmFromMc -> mcHitPredBlk }
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> emitMethodCacheLookupSelector: selOop classTag: ctagVal expectedHeaderOop: expHeaderOop prefix: pfx missBlock: missBlk [
	"Probe the 3-way 1-based VM methodCache for `(selOop, ctagVal)`, verify `pf == 0` (+32) and `(headerOop == expHeaderOop)` on `calleeM` (+24), and answer `%callee_m` positioned in the hit block."

	| b tbaaVm mcBase hash tag64 curBlk hitBlk mCandidates |
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	mcBase := b
		          load: LLVMType ptr
		          from: (b gepI8: self vmArg offset: self targetLayout offMethodCache)
		          align: 8
		          tbaa: tbaaVm.
	hash := b xor: (b trunc: selOop to: LLVMType i32) and: (b shl: ctagVal by: (LLVMValue i32: 3)).
	tag64 := b zext: ctagVal to: LLVMType i64.
	hitBlk := self function appendBlock: pfx , '_mchit'.
	mCandidates := OrderedCollection new.

	0 to: 2 do: [ :probe |
		| shifted mp byteOff ent mSel mCls mPf selEq clsEq pfZero hit chkHdrBlk calleeM mPtr hd hdEq nextProbeBlk |
		shifted := probe = 0
			           ifTrue: [ hash ]
			           ifFalse: [ b lshr: hash by: (LLVMValue i32: probe) ].
		mp := b and: shifted and: (LLVMValue i32: 32760).
		byteOff := b zext: (b shl: mp by: (LLVMValue i32: 3)) to: LLVMType i64.
		ent := b gepI8: mcBase offset: byteOff.
		mSel := b load: LLVMType i64 from: (b gepI8: ent offset: 8) align: 8 tbaa: tbaaVm.
		mCls := b load: LLVMType i64 from: (b gepI8: ent offset: 16) align: 8 tbaa: tbaaVm.
		mPf := b load: LLVMType i64 from: (b gepI8: ent offset: 32) align: 8 tbaa: tbaaVm.
		selEq := b icmp: #eq lhs: mSel rhs: selOop.
		clsEq := b icmp: #eq lhs: mCls rhs: tag64.
		pfZero := b icmp: #eq lhs: mPf rhs: (LLVMValue i64: 0).
		hit := b and: (b and: selEq and: clsEq) and: pfZero.
		chkHdrBlk := self function appendBlock: pfx , '_mchdr_' , probe asString.
		nextProbeBlk := probe < 2
			                ifTrue: [ self function appendBlock: pfx , '_mcp_' , (probe + 1) asString ]
			                ifFalse: [ missBlk ].
		b condBrLikely: hit trueBlock: chkHdrBlk falseBlock: nextProbeBlk.

		b positionAtEnd: chkHdrBlk.
		calleeM := b load: LLVMType i64 from: (b gepI8: ent offset: 24) align: 8 tbaa: tbaaVm.
		mPtr := b intToPtr: calleeM type: LLVMType ptr.
		b assumeSpurObjectPtr: mPtr.
		hd := b load: LLVMType i64 from: (b gepI8: mPtr offset: 8) align: 8 tbaa: self module tbaaSpurMethodLiteralId.
		hdEq := b
			        icmp: #eq
			        lhs: (b or: hd and: (LLVMValue i64: 16r8000000000000000))
			        rhs: (LLVMValue i64: expHeaderOop).
		curBlk := b currentBlock.
		mCandidates add: calleeM -> curBlk.
		b condBrLikely: hdEq trueBlock: hitBlk falseBlock: missBlk.

		probe < 2 ifTrue: [ b positionAtEnd: nextProbeBlk ] ].

	b positionAtEnd: hitBlk.
	^ b phi: LLVMType i64 incoming: mCandidates asArray
]

{ #category : 'private - caller emission' }
LLVMAOTClusterCompiler >> emitTransactionalClusterCallForPlan: plan ins: ins rcvr: rcvr ctag: ctag sel: selOop nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [

	| b site surviving guardPassBlk commitBlk clusterFn outSlot arenaWords arenaBuf returnsFreshPt isVirtualRet retBuf fsPtr fsBefore callArgs rcvrVal calleeM ok |
	b := self builder.
	site := plan at: #picSite.
	surviving := inDepth - nargs - 1.
	returnsFreshPt := (plan at: #returnsFreshPoint ifAbsent: [ false ]) == true.
	isVirtualRet := returnsFreshPt and: [ callerVirtualPointSites includes: ins pc ].

	clusterFn := self ensureTransactionalClusterFunctionForPlan: plan.
	outSlot := b entryAlloca: LLVMType i64 name: 'cl.out.' , ins pc asString align: 8.
	arenaWords := plan at: #arenaWords ifAbsent: [ 0 ].
	arenaBuf := arenaWords > 0
		            ifTrue: [
			            b
				            entryAlloca: (LLVMType array: arenaWords of: LLVMType i64)
				            name: 'cl.arena.' , ins pc asString
				            align: 8 ]
		            ifFalse: [ nil ].

	guardPassBlk := self function appendBlock: 'cl_g_' , ins pc asString.
	self lowering speculativeInliner
		emitEpochAndClassGuardForSite: site
		ctag: ctag
		fastBlock: guardPassBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: guardPassBlk.
	calleeM := nil.
	(plan at: #needsMethodOop ifAbsent: [ false ]) ifTrue: [
		calleeM := self
			           emitResolveCalleeMethodForCallee: (plan at: #callee)
			           selector: selOop
			           classTag: ctag
			           expectedHeaderOop: site calleeHeaderOop
			           prefix: 'cl_mc_' , ins pc asString
			           missBlock: fallbackBlk ].

	fsPtr := nil.
	fsBefore := nil.
	retBuf := nil.
	returnsFreshPt ifTrue: [
		isVirtualRet
			ifTrue: [
				| headroom |
				headroom := callerVirtualHeadroomByPc at: ins pc ifAbsent: [ 24 ].
				self
					emitCheckPointHeaderAndEdenHeadroom: headroom
					prefix: 'cl_vp_' , ins pc asString
					failBlock: fallbackBlk.
				retBuf := callerVirtualPointBufs at: ins pc ]
			ifFalse: [
				| tbaaVm |
				tbaaVm := self module tbaaVmHotStateId.
				self
					emitCheckPointHeaderAndEdenHeadroom: 24
					prefix: 'cl_ep_' , ins pc asString
					failBlock: fallbackBlk.
				fsPtr := b
					         load: LLVMType ptr
					         from: (b gepI8: self vmArg offset: self targetLayout offFreeStartPtr)
					         align: 8
					         tbaa: tbaaVm.
				fsBefore := b load: LLVMType i64 from: fsPtr align: 8 tbaa: tbaaVm.
				retBuf := b intToPtr: fsBefore type: LLVMType ptr ] ].

	rcvrVal := self callerOperandAtStackIndex: surviving + 1 atPc: ins pc.
	callArgs := OrderedCollection with: self vmArg with: outSlot.
	arenaBuf ifNotNil: [ callArgs add: arenaBuf ].
	retBuf ifNotNil: [ callArgs add: retBuf ].
	calleeM ifNotNil: [ callArgs add: calleeM ].
	callArgs add: rcvrVal.
	0 to: nargs - 1 do: [ :ai |
		callArgs add: (self callerOperandAtStackIndex: surviving + 2 + ai atPc: ins pc) ].

	ok := b
		      call: clusterFn name
		      returnType: LLVMType i1
		      args: callArgs asArray
		      name: 'clok'.
	commitBlk := self function appendBlock: 'cl_ok_' , ins pc asString.
	b condBrLikely: ok trueBlock: commitBlk falseBlock: fallbackBlk.

	b positionAtEnd: commitBlk.
	returnsFreshPt
		ifTrue: [
			isVirtualRet
				ifTrue: [
					"The Point has no object, so its slot holds nil. Safepoints and bailouts make the object only when the slot is live."
					self store: self vmNil toStackAt: surviving + 1 ]
				ifFalse: [
					b
						store: (b add: fsBefore and: (LLVMValue i64: 24))
						to: fsPtr
						align: 8
						tbaa: self module tbaaVmHotStateId.
					self store: fsBefore toStackAt: surviving + 1 ] ]
		ifFalse: [
			| res |
			res := b load: LLVMType i64 from: outSlot align: 8.
			self store: res toStackAt: surviving + 1 ].
	b br: fastNextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> ensureTransactionalClusterFunctionForPlan: plan [

	| callee rcvrCi a0Ci a1Ci freshRcvr useRetBuf arenaWords isRootCluster key fn fnId paramTypes paramNames savedBlk idx vmP outP arenaP retBufP methodP rcvrP argPs |
	callee := plan at: #callee.
	rcvrCi := plan at: #rcvrClassIdx.
	a0Ci := plan at: #arg0ClassIdx.
	a1Ci := plan at: #arg1ClassIdx.
	freshRcvr := (plan at: #isFreshScratchReceiver ifAbsent: [ false ]) == true.
	useRetBuf := (plan at: #useRetBuf ifAbsent: [ false ]) == true.
	arenaWords := plan at: #arenaWords ifAbsent: [ 0 ].
	isRootCluster := (plan at: #clusterDepth ifAbsent: [ 1 ]) = 1.
	key := { callee. rcvrCi. a0Ci. a1Ci. freshRcvr. useRetBuf. arenaWords. isRootCluster }.
	(clusterFunctionsByKey at: key ifAbsent: [ nil ]) ifNotNil: [ :existing | ^ existing ].

	nextClusterId := nextClusterId + 1.
	fnId := nextClusterId.
	paramTypes := OrderedCollection with: LLVMType ptr with: LLVMType ptr.
	paramNames := OrderedCollection with: 'vm' with: 'out_res'.
	arenaWords > 0 ifTrue: [
		paramTypes add: LLVMType ptr.
		paramNames add: 'arena' ].
	useRetBuf ifTrue: [
		paramTypes add: LLVMType ptr.
		paramNames add: 'ret_buf' ].
	(plan at: #needsMethodOop ifAbsent: [ false ]) ifTrue: [
		paramTypes add: LLVMType i64.
		paramNames add: 'cmethod' ].
	paramTypes add: LLVMType i64.
	paramNames add: 'rcvr'.
	0 to: (plan at: #nargs) - 1 do: [ :ai |
		paramTypes add: LLVMType i64.
		paramNames add: 'arg' , ai asString ].

	fn := self module
		      defineFunction: 'orc_cluster_' , fnId asString
		      returnType: LLVMType i1
		      paramTypes: paramTypes asArray
		      paramNames: paramNames asArray
		      attributes: 'alwaysinline nounwind'.
	fn linkage: 'internal'.

	"Parameter attributes on internal cluster function"
	fn
		setParameterAttributes: (self vmParamAttributesForLayout: self targetLayout)
		at: 1.
	fn setParameterAttributes: 'nonnull align 8 noundef' at: 2.
	idx := 3.
	arenaP := nil.
	arenaWords > 0 ifTrue: [
		fn setParameterAttributes: 'nonnull align 8 noundef' at: idx.
		arenaP := fn argumentAt: idx.
		idx := idx + 1 ].
	retBufP := nil.
	useRetBuf ifTrue: [
		fn setParameterAttributes: 'nonnull align 8 noundef' at: idx.
		retBufP := fn argumentAt: idx.
		idx := idx + 1 ].
	methodP := nil.
	(plan at: #needsMethodOop ifAbsent: [ false ]) ifTrue: [
		fn setParameterAttributes: 'noundef' at: idx.
		methodP := fn argumentAt: idx.
		idx := idx + 1 ].
	fn setParameterAttributes: 'noundef' at: idx.
	rcvrP := fn argumentAt: idx.
	idx := idx + 1.
	argPs := (0 to: (plan at: #nargs) - 1) collect: [ :ai |
		         | a |
		         fn setParameterAttributes: 'noundef' at: idx.
		         a := fn argumentAt: idx.
		         idx := idx + 1.
		         a ].
	vmP := fn argumentAt: 1.
	outP := fn argumentAt: 2.

	savedBlk := self builder currentBlock.
	[
		[
			self
				emitTransactionalClusterBodyIn: fn
				plan: plan
				vm: vmP
				outPtr: outP
				arenaPtr: arenaP
				retBuf: retBufP
				calleeMethodVal: methodP
				rcvr: rcvrP
				args: argPs.
			clusterFunctionsByKey at: key put: fn ]
			ifCurtailed: [ self module functions remove: fn ifAbsent: [ ] ] ]
		ensure: [
			savedBlk ifNotNil: [ self builder positionAtEnd: savedBlk ] ].
	^ fn
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> vmParamAttributesForLayout: aLayout [

	| hs |
	hs := aLayout ifNotNil: [ :l | l hotStateSize ].
	^ (hs isInteger and: [ hs > 0 ])
		  ifTrue: [
			  'noalias nonnull align 64 dereferenceable(' , hs asString , ') noundef' ]
		  ifFalse: [ 'noalias nonnull align 64 noundef' ]
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitTransactionalClusterBodyIn: fn plan: plan vm: vmVal outPtr: outPtr arenaPtr: arenaOrNil retBuf: retBufOrNil calleeMethodVal: cmethodOrNil rcvr: rcvrVal args: argVals [

	| cb callee dec entryBlk failBlk vmNilVal vmTrueVal vmFalseVal tempSlots stkSlots scratchBufs pcBlocks ctx |
	callee := plan at: #callee.
	dec := plan at: #decoder.
	cb := LLVMIRBuilder new.
	cb address32: self targetLayout address32.
	cb emitNoundefOnTbaaLoads: true.
	"Note: internal cluster functions are 100% safepoint-free; gate header !invariant.group on native 64-bit targets."
	cb emitInvariantGroupOnSpurHeaders:
		(self targetLayout notNil and: [
			 self targetLayout isWasm not and: [ self targetLayout address32 not ] ]).

	entryBlk := fn appendBlock: 'entry'.
	failBlk := fn appendBlock: 'fail'.
	cb positionAtEnd: failBlk.
	cb ret: (LLVMValue i1: false).

	cb positionAtEnd: entryBlk.
	vmNilVal := cb
		            loadInvariant: LLVMType i64
		            from: (cb gepI8: vmVal offset: self targetLayout offNilObj)
		            align: 8
		            tbaa: self module tbaaVmHotStateId.
	vmTrueVal := cb
		             loadInvariant: LLVMType i64
		             from: (cb gepI8: vmVal offset: self targetLayout offTrueObj)
		             align: 8
		             tbaa: self module tbaaVmHotStateId.
	vmFalseVal := cb
		              loadInvariant: LLVMType i64
		              from: (cb gepI8: vmVal offset: self targetLayout offFalseObj)
		              align: 8
		              tbaa: self module tbaaVmHotStateId.

	tempSlots := (0 to: callee numTemps - 1) collect: [ :ti |
		             cb alloca: LLVMType i64 name: 'ctmp.' , ti asString align: 8 ].
	stkSlots := (0 to: dec maxStackDepth) collect: [ :si |
		            cb alloca: LLVMType i64 name: 'cstk.' , si asString align: 8 ].

	"Slice caller-owned %arena at static constant byte offsets for every `@` (107) and `basicNewScratch` in this callee (zero callee-stack lifetime hazards across nested returns)."
	scratchBufs := Dictionary new.
	arenaOrNil ifNotNil: [
		(plan at: #localByteOffsets) keysAndValuesDo: [ :spc :byteOff |
			scratchBufs
				at: spc
				put: (byteOff = 0
						 ifTrue: [ arenaOrNil ]
						 ifFalse: [ cb gepI8: arenaOrNil offset: byteOff ]) ] ].

	"Guard specialized arg0ClassIdx / arg1ClassIdx once on entry!"
	((plan at: #nargs) >= 1 and: [ (plan at: #arg0ClassIdx) > 0 ]) ifTrue: [
		self
			emitClusterClassGuardOn: cb
			function: fn
			oop: (argVals at: 1)
			expectedClassIdx: (plan at: #arg0ClassIdx)
			prefix: 'ca0'
			failBlock: failBlk ].
	((plan at: #nargs) >= 2 and: [ (plan at: #arg1ClassIdx) > 0 ]) ifTrue: [
		self
			emitClusterClassGuardOn: cb
			function: fn
			oop: (argVals at: 2)
			expectedClassIdx: (plan at: #arg1ClassIdx)
			prefix: 'ca1'
			failBlock: failBlk ].

	0 to: (plan at: #nargs) - 1 do: [ :ai |
		cb store: (argVals at: ai + 1) to: (tempSlots at: ai + 1) align: 8 ].
	(plan at: #nargs) to: callee numTemps - 1 do: [ :ti |
		cb store: vmNilVal to: (tempSlots at: ti + 1) align: 8 ].

	pcBlocks := Dictionary new.
	dec reachableInstructions do: [ :ins |
		pcBlocks at: ins pc put: (fn appendBlock: 'cpc_' , ins pc asString) ].
	cb br: (pcBlocks at: dec reachableInstructions first pc).

	ctx := Dictionary new
		       at: #fn put: fn;
		       at: #cb put: cb;
		       at: #plan put: plan;
		       at: #callee put: callee;
		       at: #vm put: vmVal;
		       at: #outPtr put: outPtr;
		       at: #arena put: arenaOrNil;
		       at: #retBuf put: retBufOrNil;
		       at: #cmethod put: cmethodOrNil;
		       at: #rcvr put: rcvrVal;
		       at: #nil put: vmNilVal;
		       at: #true put: vmTrueVal;
		       at: #false put: vmFalseVal;
		       at: #temps put: tempSlots;
		       at: #stack put: stkSlots;
		       at: #scratch put: scratchBufs;
		       at: #pcBlocks put: pcBlocks;
		       at: #failBlk put: failBlk;
		       yourself.

	dec reachableInstructions do: [ :ins |
		cb positionAtEnd: (pcBlocks at: ins pc).
		self
			emitClusterInstruction: ins
			inDepth: (dec depthAtPc: ins pc)
			context: ctx ]
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterClassGuardOn: cb function: fn oop: oopVal expectedClassIdx: expCi prefix: pfx failBlock: failBlk [

	| tag okBlk ptrBlk ptr hdr32 ci ok |
	expCi <= 7 ifTrue: [
		tag := cb and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
		ok := cb icmp: #eq lhs: tag rhs: (LLVMValue i64: expCi).
		okBlk := fn appendBlock: pfx , '_ok'.
		cb condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.
		cb positionAtEnd: okBlk.
		^ self ].
	tag := cb and: oopVal and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	ptrBlk := fn appendBlock: pfx , '_ptr'.
	okBlk := fn appendBlock: pfx , '_ok'.
	cb condBrLikely: (cb icmp: #eq lhs: tag rhs: (LLVMValue i64: 0)) trueBlock: ptrBlk falseBlock: failBlk.
	cb positionAtEnd: ptrBlk.
	ptr := cb intToPtr: oopVal type: LLVMType ptr.
	cb assumeSpurObjectPtr: ptr.
	hdr32 := cb load: LLVMType i32 from: ptr align: 8 tbaa: self module tbaaSpurHeaderId.
	ci := cb and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ok := cb icmp: #eq lhs: ci rhs: (LLVMValue i32: expCi).
	cb condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.
	cb positionAtEnd: okBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterInstruction: ins inDepth: inDepth context: ctx [

	| cb op pcBlocks nextBlk failBlk temps stack callee |
	cb := ctx at: #cb.
	op := ins opcode.
	pcBlocks := ctx at: #pcBlocks.
	nextBlk := pcBlocks at: ins nextPc ifAbsent: [ nil ].
	failBlk := ctx at: #failBlk.
	temps := ctx at: #temps.
	stack := ctx at: #stack.
	callee := ctx at: #callee.

	((op between: 0 and: 15) or: [ op = 226 ]) ifTrue: [
		| rPtr val |
		rPtr := cb intToPtr: (ctx at: #rcvr) type: LLVMType ptr.
		cb assumeSpurObjectPtr: rPtr.
		val := cb
			       load: LLVMType i64
			       from: (cb gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ins ivarIndex))
			       align: 8
			       tbaa: self module tbaaSpurPayloadId.
		cb store: val to: (stack at: inDepth + 1) align: 8.
		^ cb br: nextBlk ].

	((op between: 16 and: 31) or: [ op = 227 ]) ifTrue: [
		^ self
			  emitClusterPushLitVar: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  context: ctx ].

	((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
		| lit lv |
		lit := callee literalAt: ins literalIndex + 1.
		lv := self llvmValueForLiteral: lit context: ctx.
		cb store: lv to: (stack at: inDepth + 1) align: 8.
		^ cb br: nextBlk ].

	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		| v |
		v := cb load: LLVMType i64 from: (temps at: ins tempIndex + 1) align: 8.
		cb store: v to: (stack at: inDepth + 1) align: 8.
		^ cb br: nextBlk ].

	op = 76 ifTrue: [ cb store: (ctx at: #rcvr) to: (stack at: inDepth + 1) align: 8. ^ cb br: nextBlk ].
	op = 77 ifTrue: [ cb store: (ctx at: #true) to: (stack at: inDepth + 1) align: 8. ^ cb br: nextBlk ].
	op = 78 ifTrue: [ cb store: (ctx at: #false) to: (stack at: inDepth + 1) align: 8. ^ cb br: nextBlk ].
	op = 79 ifTrue: [ cb store: (ctx at: #nil) to: (stack at: inDepth + 1) align: 8. ^ cb br: nextBlk ].
	op = 80 ifTrue: [ cb store: (LLVMValue i64: 1) to: (stack at: inDepth + 1) align: 8. ^ cb br: nextBlk ].
	op = 81 ifTrue: [ cb store: (LLVMValue i64: 9) to: (stack at: inDepth + 1) align: 8. ^ cb br: nextBlk ].
	op = 83 ifTrue: [
		| v |
		v := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
		cb store: v to: (stack at: inDepth + 1) align: 8.
		^ cb br: nextBlk ].
	op = 95 ifTrue: [ ^ cb br: nextBlk ].
	op = 232 ifTrue: [
		cb store: (LLVMValue i64: ((ins pushIntegerValue bitShift: 3) bitOr: 1)) to: (stack at: inDepth + 1) align: 8.
		^ cb br: nextBlk ].
	op = 233 ifTrue: [
		cb store: (LLVMValue i64: ((ins charCode bitShift: 3) bitOr: 2)) to: (stack at: inDepth + 1) align: 8.
		^ cb br: nextBlk ].

	((op between: 200 and: 207) or: [ op = 240 or: [ op = 243 ] ]) ifTrue: [
		| v rPtr |
		v := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
		rPtr := cb intToPtr: (ctx at: #rcvr) type: LLVMType ptr.
		cb
			store: v
			to: (cb gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: ins ivarIndex))
			align: 8
			tbaa: self module tbaaSpurPayloadId.
		^ cb br: nextBlk ].

	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		| v |
		v := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
		cb store: v to: (temps at: ins tempIndex + 1) align: 8.
		^ cb br: nextBlk ].
	op = 216 ifTrue: [ ^ cb br: nextBlk ].

	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
		^ cb br: (pcBlocks at: ins jumpTarget) ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		^ self
			  emitClusterConditionalJump: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  context: ctx ].

	(op between: 88 and: 92) ifTrue: [
		^ self
			  emitClusterReturn: ins
			  inDepth: inDepth
			  context: ctx ].

	(op between: 96 and: 127) ifTrue: [
		^ self
			  emitClusterSpecialSend: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  context: ctx ].

	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		^ self
			  emitClusterLiteralSend: ins
			  inDepth: inDepth
			  nextBlock: nextBlk
			  context: ctx ].

	cb br: failBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterPushLitVar: ins inDepth: inDepth nextBlock: nextBlk context: ctx [

	| cb fn op stack failBlk litIdx cmPtr assoc tag ptrBlk okBlk assocPtr hdr32 fmt ns ok val |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	op := ins opcode.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	litIdx := (op between: 16 and: 31) ifTrue: [ op - 16 ] ifFalse: [ ins literalIndex ].
	cmPtr := cb intToPtr: (ctx at: #cmethod) type: LLVMType ptr.
	cb assumeSpurObjectPtr: cmPtr.
	assoc := cb
		         load: LLVMType i64
		         from: (cb gepI8: cmPtr offset: (LLVMAOTFrameModel literalByteOffset: litIdx))
		         align: 8
		         tbaa: self module tbaaSpurMethodLiteralId.
	tag := cb and: assoc and: (LLVMValue i64: 7).
	ptrBlk := fn appendBlock: 'clv_p_' , ins pc asString.
	okBlk := fn appendBlock: 'clv_ok_' , ins pc asString.
	cb condBrLikely: (cb icmp: #eq lhs: tag rhs: (LLVMValue i64: 0)) trueBlock: ptrBlk falseBlock: failBlk.
	cb positionAtEnd: ptrBlk.
	assocPtr := cb intToPtr: assoc type: LLVMType ptr.
	cb assumeSpurObjectPtr: assocPtr.
	hdr32 := cb load: LLVMType i32 from: assocPtr align: 8 tbaa: self module tbaaSpurHeaderId.
	ns := cb load: LLVMType i8 from: (cb gepI8: assocPtr offset: 7) align: 1 tbaa: self module tbaaSpurHeaderId.
	fmt := cb
		       and: (cb lshr: hdr32 by: (LLVMValue i32: LLVMAOTFrameModel spurFormatShift))
		       and: (LLVMValue i32: LLVMAOTFrameModel spurFormatMask).
	ok := cb
		      and: (cb icmp: #ne lhs: (cb and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
		      and: (cb and: (cb icmp: #ule lhs: fmt rhs: (LLVMValue i32: 5)) and: (cb icmp: #uge lhs: ns rhs: (LLVMValue i8: 2))).
	cb condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.
	cb positionAtEnd: okBlk.
	val := cb load: LLVMType i64 from: (cb gepI8: assocPtr offset: 16) align: 8 tbaa: self module tbaaSpurPayloadId.
	cb store: val to: (stack at: inDepth + 1) align: 8.
	^ cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterConditionalJump: ins inDepth: inDepth nextBlock: nextBlk context: ctx [

	| cb fn op stack pcBlocks failBlk wantTrue cond matchVal otherVal isMatch chkBlk isOther |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	op := ins opcode.
	stack := ctx at: #stack.
	pcBlocks := ctx at: #pcBlocks.
	failBlk := ctx at: #failBlk.
	wantTrue := (op between: 184 and: 191) or: [ op = 238 ].
	cond := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
	matchVal := wantTrue ifTrue: [ ctx at: #true ] ifFalse: [ ctx at: #false ].
	otherVal := wantTrue ifTrue: [ ctx at: #false ] ifFalse: [ ctx at: #true ].
	chkBlk := fn appendBlock: 'ccj_' , ins pc asString.
	isMatch := cb icmp: #eq lhs: cond rhs: matchVal.
	cb condBr: isMatch then: (pcBlocks at: ins jumpTarget) else: chkBlk.
	cb positionAtEnd: chkBlk.
	isOther := cb icmp: #eq lhs: cond rhs: otherVal.
	^ cb condBrLikely: isOther trueBlock: nextBlk falseBlock: failBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterReturn: ins inDepth: inDepth context: ctx [

	| cb fn op stack rv retBuf rbOop diff copyBlk doneRetBlk srcPtr |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	op := ins opcode.
	stack := ctx at: #stack.
	rv := op = 88
		      ifTrue: [ ctx at: #rcvr ]
		      ifFalse: [
			      op = 89
				      ifTrue: [ ctx at: #true ]
				      ifFalse: [
					      op = 90
						      ifTrue: [ ctx at: #false ]
						      ifFalse: [
							      op = 91
								      ifTrue: [ ctx at: #nil ]
								      ifFalse: [ cb load: LLVMType i64 from: (stack at: inDepth) align: 8 ] ] ] ].
	retBuf := ctx at: #retBuf.
	retBuf ifNotNil: [
		rbOop := cb ptrToInt: retBuf type: LLVMType i64.
		diff := cb icmp: #ne lhs: rv rhs: rbOop.
		copyBlk := fn appendBlock: 'cret_cp_' , ins pc asString.
		doneRetBlk := fn appendBlock: 'cret_dn_' , ins pc asString.
		cb condBr: diff then: copyBlk else: doneRetBlk.
		cb positionAtEnd: copyBlk.
		srcPtr := cb intToPtr: rv type: LLVMType ptr.
		cb store: (cb load: LLVMType i64 from: srcPtr align: 8) to: retBuf align: 8.
		cb store: (cb load: LLVMType i64 from: (cb gepI8: srcPtr offset: 8) align: 8) to: (cb gepI8: retBuf offset: 8) align: 8.
		cb store: (cb load: LLVMType i64 from: (cb gepI8: srcPtr offset: 16) align: 8) to: (cb gepI8: retBuf offset: 16) align: 8.
		cb br: doneRetBlk.
		cb positionAtEnd: doneRetBlk.
		cb store: rbOop to: (ctx at: #outPtr) align: 8.
		^ cb ret: (LLVMValue i1: true) ].
	"Belt-and-suspenders runtime guard at root cluster boundary: never let a pointer inside `%arena` escape into `%out_res`."
	(ctx at: #arena) ifNotNil: [ :arenaPtr |
		| plan arenaWords |
		plan := ctx at: #plan.
		arenaWords := plan at: #arenaWords ifAbsent: [ 0 ].
		(arenaWords > 0 and: [ (plan at: #clusterDepth ifAbsent: [ 1 ]) = 1 ]) ifTrue: [
			| arenaBase inArena safeBlk |
			arenaBase := cb ptrToInt: arenaPtr type: LLVMType i64.
			inArena := cb
				           icmp: #ult
				           lhs: (cb sub: rv and: arenaBase)
				           rhs: (LLVMValue i64: arenaWords * 8).
			safeBlk := fn appendBlock: 'cret_ok_' , ins pc asString.
			cb condBrUnlikely: inArena trueBlock: (ctx at: #failBlk) falseBlock: safeBlk.
			cb positionAtEnd: safeBlk ] ].
	cb store: rv to: (ctx at: #outPtr) align: 8.
	^ cb ret: (LLVMValue i1: true)
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> llvmValueForLiteral: aLiteral context: ctx [

	| immOop |
	aLiteral isNil ifTrue: [ ^ ctx at: #nil ].
	aLiteral == true ifTrue: [ ^ ctx at: #true ].
	aLiteral == false ifTrue: [ ^ ctx at: #false ].
	immOop := LLVMAOTRuntimeABI immediateOopFor: aLiteral.
	^ LLVMValue i64: (LLVMAOTSpeculativeInliner signedI64ForUnsignedOop: immOop)
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterSpecialSend: ins inDepth: inDepth nextBlock: nextBlk context: ctx [

	| cb fn op stack failBlk plan inState inStack |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	op := ins opcode.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	plan := ctx at: #plan.
	inState := (plan at: #inStates) at: ins pc ifAbsent: [ nil ].
	inStack := inState ifNotNil: [ inState second ] ifNil: [ #(  ) ].

	"Point x (126) and y (127)"
	(op = 126 or: [ op = 127 ]) ifTrue: [
		| rv rAbst knownPt rPtr val off |
		rv := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
		rAbst := (inDepth <= inStack size) ifTrue: [ inStack at: inDepth ] ifFalse: [ nil ].
		knownPt := (self classIdxOfAbstractVal: rAbst) = self pointClassIndex.
		off := op = 127 ifTrue: [ 16 ] ifFalse: [ 8 ].
		knownPt ifFalse: [
			| phdr isPtr ptrBlk okBlk hdr32 ci pCi ok |
			phdr := cb load: LLVMType i64 from: (cb gepI8: (ctx at: #vm) offset: self targetLayout offPointHeader) align: 8 tbaa: self module tbaaVmHotStateId.
			isPtr := cb
				         and: (cb icmp: #ne lhs: phdr rhs: (LLVMValue i64: 0))
				         and: (cb icmp: #eq lhs: (cb and: rv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0)).
			ptrBlk := fn appendBlock: 'cpx_p_' , ins pc asString.
			okBlk := fn appendBlock: 'cpx_ok_' , ins pc asString.
			cb condBrLikely: isPtr trueBlock: ptrBlk falseBlock: failBlk.
			cb positionAtEnd: ptrBlk.
			rPtr := cb intToPtr: rv type: LLVMType ptr.
			cb assumeSpurObjectPtr: rPtr.
			hdr32 := cb load: LLVMType i32 from: rPtr align: 8 tbaa: self module tbaaSpurHeaderId.
			ci := cb and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
			pCi := cb and: (cb trunc: phdr to: LLVMType i32) and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
			ok := cb
				      and: (cb icmp: #ne lhs: (cb and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0))
				      and: (cb icmp: #eq lhs: ci rhs: pCi).
			cb condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.
			cb positionAtEnd: okBlk ].
		rPtr := cb intToPtr: rv type: LLVMType ptr.
		cb assumeSpurObjectPtr: rPtr.
		val := cb load: LLVMType i64 from: (cb gepI8: rPtr offset: off) align: 8 tbaa: self module tbaaSpurPayloadId.
		cb store: val to: (stack at: inDepth) align: 8.
		^ cb br: nextBlk ].

	"MakePoint @ (107) into scratch buffer!"
	op = 107 ifTrue: [
		| x y phdr phdrOk okBlk buf |
		x := cb load: LLVMType i64 from: (stack at: inDepth - 1) align: 8.
		y := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
		self emitCheckClusterPointCoord: x on: cb function: fn prefix: 'cmpx_' , ins pc asString failBlock: failBlk.
		self emitCheckClusterPointCoord: y on: cb function: fn prefix: 'cmpy_' , ins pc asString failBlock: failBlk.
		phdr := cb load: LLVMType i64 from: (cb gepI8: (ctx at: #vm) offset: self targetLayout offPointHeader) align: 8 tbaa: self module tbaaVmHotStateId.
		phdrOk := cb icmp: #ne lhs: phdr rhs: (LLVMValue i64: 0).
		okBlk := fn appendBlock: 'cmp_ok_' , ins pc asString.
		cb condBrLikely: phdrOk trueBlock: okBlk falseBlock: failBlk.
		cb positionAtEnd: okBlk.
		buf := (ctx at: #scratch) at: ins pc.
		cb store: phdr to: buf align: 8 tbaa: self module tbaaSpurHeaderId.
		cb store: x to: (cb gepI8: buf offset: 8) align: 8 tbaa: self module tbaaSpurPayloadId.
		cb store: y to: (cb gepI8: buf offset: 16) align: 8 tbaa: self module tbaaSpurPayloadId.
		cb store: (cb ptrToInt: buf type: LLVMType i64) to: (stack at: inDepth - 1) align: 8.
		^ cb br: nextBlk ].

	"Collection size (114) and at: (112)"
	op = 114 ifTrue: [
		^ self emitClusterSizeAtPc: ins pc inDepth: inDepth nextBlock: nextBlk context: ctx ].
	op = 112 ifTrue: [
		^ self emitClusterAtAtPc: ins pc inDepth: inDepth nextBlock: nextBlk context: ctx ].

	"Delegate pure binary arithmetic/comparison/bitwise/identity ops (96..106, 108..111, 118, 120)"
	^ self
		  emitClusterBinaryArithOrCmp: ins
		  inDepth: inDepth
		  inStack: inStack
		  nextBlock: nextBlk
		  context: ctx
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitCheckClusterPointCoord: coordVal on: cb function: fn prefix: pfx failBlock: failBlk [

	| tag isImmNum okBlk chkPtrBlk isPtr hdrBlk ptr hdr32 ci ok |
	tag := cb and: coordVal and: (LLVMValue i64: 7).
	isImmNum := cb
		            or: (cb icmp: #eq lhs: tag rhs: (LLVMValue i64: 1))
		            and: (cb icmp: #eq lhs: tag rhs: (LLVMValue i64: 4)).
	okBlk := fn appendBlock: pfx , '_ok'.
	chkPtrBlk := fn appendBlock: pfx , '_cp'.
	cb condBrLikely: isImmNum trueBlock: okBlk falseBlock: chkPtrBlk.

	cb positionAtEnd: chkPtrBlk.
	isPtr := cb icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	hdrBlk := fn appendBlock: pfx , '_hdr'.
	cb condBrLikely: isPtr trueBlock: hdrBlk falseBlock: failBlk.

	cb positionAtEnd: hdrBlk.
	ptr := cb intToPtr: coordVal type: LLVMType ptr.
	cb assumeSpurObjectPtr: ptr.
	hdr32 := cb load: LLVMType i32 from: ptr align: 8 tbaa: self module tbaaSpurHeaderId.
	ci := cb and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ok := cb icmp: #eq lhs: ci rhs: (LLVMValue i32: LLVMAOTFrameModel spurClassFloatIndex).
	cb condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.

	cb positionAtEnd: okBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterBinaryArithOrCmp: ins inDepth: inDepth inStack: inStack nextBlock: nextBlk context: ctx [

	| cb fn op stack failBlk lv rv dstSlot lCi rCi smiBlk chkSfBlk sfBlk |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	op := ins opcode.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	lv := cb load: LLVMType i64 from: (stack at: inDepth - 1) align: 8.
	rv := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
	dstSlot := stack at: inDepth - 1.

	(op = 118 or: [ op = 120 ]) ifTrue: [
		| cmp res |
		self emitCheckClusterNotForwarded: lv on: cb function: fn prefix: 'cidl_' , ins pc asString failBlock: failBlk.
		self emitCheckClusterNotForwarded: rv on: cb function: fn prefix: 'cidr_' , ins pc asString failBlock: failBlk.
		cmp := cb
			       icmp: (op = 118 ifTrue: [ #eq ] ifFalse: [ #ne ])
			       lhs: (cb stripInvariantGroupOop: lv)
			       rhs: (cb stripInvariantGroupOop: rv).
		res := cb select: cmp then: (ctx at: #true) else: (ctx at: #false).
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].

	lCi := (inDepth - 1 <= inStack size)
		       ifTrue: [ self classIdxOfAbstractVal: (inStack at: inDepth - 1) ]
		       ifFalse: [ 0 ].
	rCi := (inDepth <= inStack size)
		       ifTrue: [ self classIdxOfAbstractVal: (inStack at: inDepth) ]
		       ifFalse: [ 0 ].

	((op between: 96 and: 104) or: [ op = 105 ]) ifTrue: [
		(op = 105 and: [ lCi = 1 and: [ rCi = 1 ] ]) ifTrue: [
			^ cb br: failBlk ].
		smiBlk := fn appendBlock: 'csmi_' , ins pc asString.
		chkSfBlk := fn appendBlock: 'ccsf_' , ins pc asString.
		sfBlk := fn appendBlock: 'csf_' , ins pc asString.
		(lCi = 1 and: [ rCi = 1 ])
			ifTrue: [ cb br: smiBlk ]
			ifFalse: [
				(lCi = 4 and: [ rCi = 4 ])
					ifTrue: [ cb br: sfBlk ]
					ifFalse: [
						| bothSmi |
						bothSmi := cb
							           icmp: #ne
							           lhs: (cb and: (cb and: lv and: rv) and: (LLVMValue i64: 1))
							           rhs: (LLVMValue i64: 0).
						op = 105
							ifTrue: [ cb condBrUnlikely: bothSmi trueBlock: failBlk falseBlock: chkSfBlk ]
							ifFalse: [ cb condBrLikely: bothSmi trueBlock: smiBlk falseBlock: chkSfBlk ] ] ].

		smiBlk instructions isEmpty ifTrue: [
			cb positionAtEnd: smiBlk.
			op = 105
				ifTrue: [ cb br: failBlk ]
				ifFalse: [
					self
						emitClusterSmiArithOrCmpOp: op
						lhs: lv
						rhs: rv
						dstSlot: dstSlot
						nextBlock: nextBlk
						context: ctx ] ].

		cb positionAtEnd: chkSfBlk.
		(lCi = 4 and: [ rCi = 4 ])
			ifTrue: [ cb br: sfBlk ]
			ifFalse: [
				| lIsSf rIsSf lNum rNum bothNum |
				lIsSf := cb icmp: #eq lhs: (cb and: lv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 4).
				rIsSf := cb icmp: #eq lhs: (cb and: rv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 4).
				lNum := cb
					        or: lIsSf
					        and: (cb icmp: #eq lhs: (cb and: lv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 1)).
				rNum := cb
					        or: rIsSf
					        and: (cb icmp: #eq lhs: (cb and: rv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 1)).
				bothNum := cb and: lNum and: rNum.
				op = 105 ifTrue: [
					bothNum := cb and: bothNum and: (cb or: lIsSf and: rIsSf) ].
				cb condBrLikely: bothNum trueBlock: sfBlk falseBlock: failBlk ].

		cb positionAtEnd: sfBlk.
		^ self
			  emitClusterFloatArithOrCmpOp: op
			  lhs: lv
			  rhs: rv
			  lhsCi: lCi
			  rhsCi: rCi
			  dstSlot: dstSlot
			  nextBlock: nextBlk
			  context: ctx ].

	(#( 106 108 109 110 111 ) includes: op) ifTrue: [
		| bothSmi okBlk |
		(lCi = 1 and: [ rCi = 1 ]) ifFalse: [
			bothSmi := cb
				           icmp: #ne
				           lhs: (cb and: (cb and: lv and: rv) and: (LLVMValue i64: 1))
				           rhs: (LLVMValue i64: 0).
			okBlk := fn appendBlock: 'cbit_' , ins pc asString.
			cb condBrLikely: bothSmi trueBlock: okBlk falseBlock: failBlk.
			cb positionAtEnd: okBlk ].
		^ self
			  emitClusterSmiBitOrDivOp: op
			  lhs: lv
			  rhs: rv
			  dstSlot: dstSlot
			  nextBlock: nextBlk
			  context: ctx ].

	cb br: failBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterSmiArithOrCmpOp: op lhs: lv rhs: rv dstSlot: dstSlot nextBlock: nextBlk context: ctx [

	| cb fn failBlk okBlk |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	failBlk := ctx at: #failBlk.

	op = 96 ifTrue: [
		| r0 ov res fl |
		r0 := cb sub: rv and: (LLVMValue i64: 1).
		ov := cb saddWithOverflow64: lv and: r0.
		res := cb extractValue: ov type: '{ i64, i1 }' index: 0 resultType: LLVMType i64 name: 'cadd'.
		fl := cb extractValue: ov type: '{ i64, i1 }' index: 1 resultType: LLVMType i1 name: 'cov'.
		okBlk := fn appendBlock: 'cadd_ok'.
		cb condBrUnlikely: fl trueBlock: failBlk falseBlock: okBlk.
		cb positionAtEnd: okBlk.
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].
	op = 97 ifTrue: [
		| ov d0 fl res |
		ov := cb ssubWithOverflow64: lv and: rv.
		d0 := cb extractValue: ov type: '{ i64, i1 }' index: 0 resultType: LLVMType i64 name: 'csub'.
		fl := cb extractValue: ov type: '{ i64, i1 }' index: 1 resultType: LLVMType i1 name: 'cov'.
		okBlk := fn appendBlock: 'csub_ok'.
		cb condBrUnlikely: fl trueBlock: failBlk falseBlock: okBlk.
		cb positionAtEnd: okBlk.
		res := cb or: d0 and: (LLVMValue i64: 1).
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].
	op = 104 ifTrue: [
		| l0 rUn ov p0 fl res |
		l0 := cb sub: lv and: (LLVMValue i64: 1).
		rUn := cb ashr: rv by: (LLVMValue i64: 3).
		ov := cb smulWithOverflow64: l0 and: rUn.
		p0 := cb extractValue: ov type: '{ i64, i1 }' index: 0 resultType: LLVMType i64 name: 'cmul'.
		fl := cb extractValue: ov type: '{ i64, i1 }' index: 1 resultType: LLVMType i1 name: 'cov'.
		okBlk := fn appendBlock: 'cmul_ok'.
		cb condBrUnlikely: fl trueBlock: failBlk falseBlock: okBlk.
		cb positionAtEnd: okBlk.
		res := cb or: p0 and: (LLVMValue i64: 1).
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].

	"Comparisons 98..103"
	(op between: 98 and: 103) ifTrue: [
		| pred cmp res |
		pred := #( #slt #sgt #sle #sge #eq #ne ) at: op - 98 + 1.
		cmp := cb icmp: pred lhs: lv rhs: rv.
		res := cb select: cmp then: (ctx at: #true) else: (ctx at: #false).
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].

	cb br: failBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterFloatArithOrCmpOp: op lhs: lv rhs: rv lhsCi: lCi rhsCi: rCi dstSlot: dstSlot nextBlock: nextBlk context: ctx [

	| cb fn failBlk dl dr fres enc |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	failBlk := ctx at: #failBlk.
	dl := self
		      emitUnboxSmiOrSmallFloat: lv
		      knownCi: lCi
		      on: cb
		      function: fn
		      failBlock: failBlk.
	dr := self
		      emitUnboxSmiOrSmallFloat: rv
		      knownCi: rCi
		      on: cb
		      function: fn
		      failBlock: failBlk.

	(op between: 98 and: 103) ifTrue: [
		| pred cmp res |
		pred := #( #olt #ogt #ole #oge #oeq #une ) at: op - 98 + 1.
		cmp := cb fcmp: pred lhs: dl rhs: dr.
		res := cb select: cmp then: (ctx at: #true) else: (ctx at: #false).
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].

	op = 105 ifTrue: [
		| nz okBlk |
		nz := cb fcmp: #one lhs: dr rhs: (LLVMValue f64: 0.0).
		okBlk := fn appendBlock: 'cfdiv_ok'.
		cb condBrLikely: nz trueBlock: okBlk falseBlock: failBlk.
		cb positionAtEnd: okBlk.
		fres := cb fdiv: dl and: dr ].
	op = 96 ifTrue: [ fres := cb fadd: dl and: dr ].
	op = 97 ifTrue: [ fres := cb fsub: dl and: dr ].
	op = 104 ifTrue: [ fres := cb fmul: dl and: dr ].

	enc := LLVMAOTRuntimeABI
		       emitEncodeSmallFloat64On: cb
		       function: fn
		       value: fres
		       zeroOkBranchHint: true
		       failBlock: failBlk.
	cb store: enc to: dstSlot align: 8.
	cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitUnboxSmiOrSmallFloat: oopVal knownCi: ci on: cb function: fn failBlock: failBlk [

	| isSmi smiBlk smiOkBlk sfBlk joinBlk kv koff kok dSmi dSf |
	ci = 4 ifTrue: [ ^ LLVMAOTRuntimeABI emitDecodeSmallFloat64On: cb value: oopVal ].
	ci = 1 ifTrue: [
		kv := cb ashr: oopVal by: (LLVMValue i64: 3).
		koff := cb add: kv and: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntBias).
		kok := cb icmp: #ult lhs: koff rhs: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntLimit).
		smiOkBlk := fn appendBlock: 'cunb_smiok'.
		cb condBrLikely: kok trueBlock: smiOkBlk falseBlock: failBlk.
		cb positionAtEnd: smiOkBlk.
		^ cb sitofp: kv to: LLVMType double ].
	isSmi := cb icmp: #ne lhs: (cb and: oopVal and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
	smiBlk := fn appendBlock: 'cunb_smi'.
	smiOkBlk := fn appendBlock: 'cunb_smiok'.
	sfBlk := fn appendBlock: 'cunb_sf'.
	joinBlk := fn appendBlock: 'cunb_jn'.
	cb condBr: isSmi then: smiBlk else: sfBlk.
	cb positionAtEnd: smiBlk.
	kv := cb ashr: oopVal by: (LLVMValue i64: 3).
	koff := cb add: kv and: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntBias).
	kok := cb icmp: #ult lhs: koff rhs: (LLVMValue i64: LLVMAOTFrameModel f64ExactIntLimit).
	cb condBrLikely: kok trueBlock: smiOkBlk falseBlock: failBlk.
	cb positionAtEnd: smiOkBlk.
	dSmi := cb sitofp: kv to: LLVMType double.
	cb br: joinBlk.
	cb positionAtEnd: sfBlk.
	dSf := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: cb value: oopVal.
	cb br: joinBlk.
	cb positionAtEnd: joinBlk.
	^ cb phi: LLVMType double incoming: { (dSmi -> smiOkBlk). (dSf -> sfBlk) }
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterSmiBitOrDivOp: op lhs: lv rhs: rv dstSlot: dstSlot nextBlock: nextBlk context: ctx [

	| cb fn failBlk okBlk res |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	failBlk := ctx at: #failBlk.
	op = 110 ifTrue: [
		cb store: (cb and: lv and: rv) to: dstSlot align: 8.
		^ cb br: nextBlk ].
	op = 111 ifTrue: [
		cb store: (cb or: lv and: rv) to: dstSlot align: 8.
		^ cb br: nextBlk ].
	(op = 106 or: [ op = 109 ]) ifTrue: [
		| lraw rraw pos divVal |
		lraw := cb ashr: lv by: (LLVMValue i64: 3).
		rraw := cb ashr: rv by: (LLVMValue i64: 3).
		pos := cb
			       and: (cb icmp: #sge lhs: lraw rhs: (LLVMValue i64: 0))
			       and: (cb icmp: #sgt lhs: rraw rhs: (LLVMValue i64: 0)).
		okBlk := fn appendBlock: 'cdiv_ok'.
		cb condBrLikely: pos trueBlock: okBlk falseBlock: failBlk.
		cb positionAtEnd: okBlk.
		divVal := op = 109
			          ifTrue: [ cb udiv: lraw and: rraw ]
			          ifFalse: [ cb urem: lraw and: rraw ].
		res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: divVal on: cb.
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].
	op = 108 ifTrue: [
		| lraw nraw nonNeg le28 sh |
		lraw := cb ashr: lv by: (LLVMValue i64: 3).
		nraw := cb ashr: rv by: (LLVMValue i64: 3).
		nonNeg := cb icmp: #slt lhs: nraw rhs: (LLVMValue i64: 0).
		nonNeg := cb
			          and: (cb icmp: #sge lhs: nraw rhs: (LLVMValue i64: -60))
			          and: (cb icmp: #sle lhs: nraw rhs: (LLVMValue i64: 0)).
		le28 := cb
			        and: (cb icmp: #sgt lhs: nraw rhs: (LLVMValue i64: 0))
			        and: (cb
					         and: (cb icmp: #ule lhs: nraw rhs: (LLVMValue i64: 28))
					         and: (cb icmp: #ule lhs: (cb add: lraw and: (LLVMValue i64: 16r40000000)) rhs: (LLVMValue i64: 16r7FFFFFFF))).
		okBlk := fn appendBlock: 'cbsh_ok'.
		cb condBrLikely: (cb or: nonNeg and: le28) trueBlock: okBlk falseBlock: failBlk.
		cb positionAtEnd: okBlk.
		sh := cb
			      select: (cb icmp: #sle lhs: nraw rhs: (LLVMValue i64: 0))
			      then: (cb ashr: lraw by: (cb sub: (LLVMValue i64: 0) and: nraw))
			      else: (cb shl: lraw by: nraw).
		res := LLVMAOTRuntimeABI emitTaggedSmiFromSignedRawI64: sh on: cb.
		cb store: res to: dstSlot align: 8.
		^ cb br: nextBlk ].
	cb br: failBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitCheckClusterNotForwarded: oopVal on: cb function: fn prefix: pfx failBlock: failBlk [

	| tag isPtr chkBlk doneBlk ptr hdr32 notFwd |
	tag := cb and: oopVal and: (LLVMValue i64: 7).
	isPtr := cb icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	chkBlk := fn appendBlock: pfx , '_f'.
	doneBlk := fn appendBlock: pfx , '_ok'.
	cb condBr: isPtr then: chkBlk else: doneBlk.
	cb positionAtEnd: chkBlk.
	ptr := cb intToPtr: oopVal type: LLVMType ptr.
	cb assumeSpurObjectPtr: ptr.
	hdr32 := cb load: LLVMType i32 from: ptr align: 8 tbaa: self module tbaaSpurHeaderId.
	notFwd := cb icmp: #ne lhs: (cb and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask)) rhs: (LLVMValue i32: 0).
	cb condBrLikely: notFwd trueBlock: doneBlk falseBlock: failBlk.
	cb positionAtEnd: doneBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterSizeAtPc: curPc inDepth: inDepth nextBlock: nextBlk context: ctx [

	| cb fn stack failBlk rv isPtr hdrBlk rPtr hdr64 ci arrCi baCi bsCi ns isArr arrBlk chkBa isBa baBlk res |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	rv := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
	isPtr := cb icmp: #eq lhs: (cb and: rv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0).
	hdrBlk := fn appendBlock: 'csz_h_' , curPc asString.
	cb condBrLikely: isPtr trueBlock: hdrBlk falseBlock: failBlk.

	cb positionAtEnd: hdrBlk.
	rPtr := cb intToPtr: rv type: LLVMType ptr.
	cb assumeSpurObjectPtr: rPtr.
	hdr64 := cb load: LLVMType i64 from: rPtr align: 8 tbaa: self module tbaaSpurHeaderId.
	ns := LLVMAOTRuntimeABI emitSpurNumSlotsOn: cb function: fn objectPtr: rPtr header64: hdr64.
	ci := cb and: (cb trunc: hdr64 to: LLVMType i32) and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	arrCi := cb load: LLVMType i32 from: (cb gepI8: (ctx at: #vm) offset: self targetLayout offAotArrayClassIdx) align: 4 tbaa: self module tbaaVmHotStateId.
	baCi := cb load: LLVMType i32 from: (cb gepI8: (ctx at: #vm) offset: self targetLayout offAotByteArrayClassIdx) align: 4 tbaa: self module tbaaVmHotStateId.
	bsCi := cb load: LLVMType i32 from: (cb gepI8: (ctx at: #vm) offset: self targetLayout offAotByteStringClassIdx) align: 4 tbaa: self module tbaaVmHotStateId.
	isArr := cb and: (cb icmp: #ne lhs: arrCi rhs: (LLVMValue i32: -1)) and: (cb icmp: #eq lhs: ci rhs: arrCi).
	arrBlk := fn appendBlock: 'csz_arr_' , curPc asString.
	chkBa := fn appendBlock: 'csz_cba_' , curPc asString.
	baBlk := fn appendBlock: 'csz_ba_' , curPc asString.
	cb condBr: isArr then: arrBlk else: chkBa.

	cb positionAtEnd: arrBlk.
	res := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: ns on: cb.
	cb store: res to: (stack at: inDepth) align: 8.
	cb br: nextBlk.

	cb positionAtEnd: chkBa.
	isBa := cb
		        or: (cb and: (cb icmp: #ne lhs: baCi rhs: (LLVMValue i32: -1)) and: (cb icmp: #eq lhs: ci rhs: baCi))
		        and: (cb and: (cb icmp: #ne lhs: bsCi rhs: (LLVMValue i32: -1)) and: (cb icmp: #eq lhs: ci rhs: bsCi)).
	cb condBrLikely: isBa trueBlock: baBlk falseBlock: failBlk.

	cb positionAtEnd: baBlk.
	res := LLVMAOTRuntimeABI
		       emitTaggedNonNegSmiFromRawI64: (LLVMAOTRuntimeABI
				        emitSpurCollectionLengthForType: 'ByteArray'
				        header64: hdr64
				        numSlots: ns
				        on: cb)
		       on: cb.
	cb store: res to: (stack at: inDepth) align: 8.
	cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterAtAtPc: curPc inDepth: inDepth nextBlock: nextBlk context: ctx [

	| cb fn stack failBlk rv ixv isSmi isPtr hdrBlk rPtr hdr64 ns ci idx0 arrCi baCi isArr arrBlk chkBa isBa baBlk arrInb baInb baLen elem |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	rv := cb load: LLVMType i64 from: (stack at: inDepth - 1) align: 8.
	ixv := cb load: LLVMType i64 from: (stack at: inDepth) align: 8.
	isSmi := cb icmp: #ne lhs: (cb and: ixv and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
	isPtr := cb icmp: #eq lhs: (cb and: rv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0).
	hdrBlk := fn appendBlock: 'cat_h_' , curPc asString.
	cb condBrLikely: (cb and: isSmi and: isPtr) trueBlock: hdrBlk falseBlock: failBlk.

	cb positionAtEnd: hdrBlk.
	rPtr := cb intToPtr: rv type: LLVMType ptr.
	cb assumeSpurObjectPtr: rPtr.
	hdr64 := cb load: LLVMType i64 from: rPtr align: 8 tbaa: self module tbaaSpurHeaderId.
	ns := LLVMAOTRuntimeABI emitSpurNumSlotsOn: cb function: fn objectPtr: rPtr header64: hdr64.
	ci := cb and: (cb trunc: hdr64 to: LLVMType i32) and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	idx0 := LLVMAOTRuntimeABI emitOneBasedSmiToZeroBasedIndex0: ixv on: cb.
	arrCi := cb load: LLVMType i32 from: (cb gepI8: (ctx at: #vm) offset: self targetLayout offAotArrayClassIdx) align: 4 tbaa: self module tbaaVmHotStateId.
	baCi := cb load: LLVMType i32 from: (cb gepI8: (ctx at: #vm) offset: self targetLayout offAotByteArrayClassIdx) align: 4 tbaa: self module tbaaVmHotStateId.
	isArr := cb and: (cb icmp: #ne lhs: arrCi rhs: (LLVMValue i32: -1)) and: (cb icmp: #eq lhs: ci rhs: arrCi).
	arrBlk := fn appendBlock: 'cat_arr_' , curPc asString.
	chkBa := fn appendBlock: 'cat_cba_' , curPc asString.
	baBlk := fn appendBlock: 'cat_ba_' , curPc asString.
	cb condBr: isArr then: arrBlk else: chkBa.

	cb positionAtEnd: arrBlk.
	arrInb := fn appendBlock: 'cat_ainb_' , curPc asString.
	cb condBrLikely: (cb icmp: #ult lhs: idx0 rhs: ns) trueBlock: arrInb falseBlock: failBlk.
	cb positionAtEnd: arrInb.
	elem := cb
		        load: LLVMType i64
		        from: (LLVMAOTRuntimeABI
				         emitSpurPayloadElementPtr: rPtr
				         elementType: LLVMType i64
				         index0: idx0
				         on: cb)
		        align: 8
		        tbaa: self module tbaaSpurPayloadId.
	cb store: elem to: (stack at: inDepth - 1) align: 8.
	cb br: nextBlk.

	cb positionAtEnd: chkBa.
	isBa := cb and: (cb icmp: #ne lhs: baCi rhs: (LLVMValue i32: -1)) and: (cb icmp: #eq lhs: ci rhs: baCi).
	cb condBrLikely: isBa trueBlock: baBlk falseBlock: failBlk.

	cb positionAtEnd: baBlk.
	baInb := fn appendBlock: 'cat_binb_' , curPc asString.
	baLen := LLVMAOTRuntimeABI
		         emitSpurCollectionLengthForType: 'ByteArray'
		         header64: hdr64
		         numSlots: ns
		         on: cb.
	cb
		condBrLikely: (cb icmp: #ult lhs: idx0 rhs: baLen)
		trueBlock: baInb
		falseBlock: failBlk.
	cb positionAtEnd: baInb.
	elem := LLVMAOTRuntimeABI
		        emitTaggedNonNegSmiFromRawI64: (cb
				         zext: (cb
						          load: LLVMType i8
						          from: (LLVMAOTRuntimeABI
								           emitSpurPayloadElementPtr: rPtr
								           elementType: LLVMType i8
								           index0: idx0
								           on: cb)
						          align: 1
						          tbaa: self module tbaaSpurPayloadId)
				         to: LLVMType i64)
		        on: cb.
	cb store: elem to: (stack at: inDepth - 1) align: 8.
	cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterLiteralSend: ins inDepth: inDepth nextBlock: nextBlk context: ctx [

	| cb failBlk plan childPlan kind na surviving |
	cb := ctx at: #cb.
	failBlk := ctx at: #failBlk.
	plan := ctx at: #plan.
	childPlan := (plan at: #childPlans) at: ins pc ifAbsent: [ ^ cb br: failBlk ].
	kind := childPlan at: #sendKind.
	na := ins sendNumArgs.
	surviving := inDepth - na - 1.

	kind == #basicNewScratch ifTrue: [
		^ self
			  emitClusterBasicNewScratch: ins
			  childPlan: childPlan
			  surviving: surviving
			  nextBlock: nextBlk
			  context: ctx ].
	kind == #quickPrim ifTrue: [
		^ self
			  emitClusterQuickPrim: ins
			  childPlan: childPlan
			  surviving: surviving
			  nextBlock: nextBlk
			  context: ctx ].
	kind == #minMax ifTrue: [
		^ self
			  emitClusterMinMax: ins
			  childPlan: childPlan
			  surviving: surviving
			  nextBlock: nextBlk
			  context: ctx ].
	kind == #abs ifTrue: [
		^ self
			  emitClusterAbs: ins
			  surviving: surviving
			  nextBlock: nextBlk
			  context: ctx ].
	kind == #nestedCluster ifTrue: [
		^ self
			  emitClusterNestedCall: ins
			  childPlan: childPlan
			  nargs: na
			  surviving: surviving
			  nextBlock: nextBlk
			  context: ctx ].

	cb br: failBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterBasicNewScratch: ins childPlan: childPlan surviving: surviving nextBlock: nextBlk context: ctx [

	| cb fn stack failBlk clsOop ptrBlk okBlk clsPtr hdr64 metaCi instCi instSize ci idHash ok buf hdrWord |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	clsOop := cb load: LLVMType i64 from: (stack at: surviving + 1) align: 8.
	ptrBlk := fn appendBlock: 'cbn_p_' , ins pc asString.
	okBlk := fn appendBlock: 'cbn_ok_' , ins pc asString.
	cb condBrLikely: (cb icmp: #eq lhs: (cb and: clsOop and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 0)) trueBlock: ptrBlk falseBlock: failBlk.
	cb positionAtEnd: ptrBlk.
	clsPtr := cb intToPtr: clsOop type: LLVMType ptr.
	cb assumeSpurObjectPtr: clsPtr.
	hdr64 := cb load: LLVMType i64 from: clsPtr align: 8 tbaa: self module tbaaSpurHeaderId.
	metaCi := childPlan at: #metaClassIdx.
	instCi := childPlan at: #instClassIdx.
	instSize := childPlan at: #instSize.
	ci := cb and: (cb trunc: hdr64 to: LLVMType i32) and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	idHash := cb and: (cb trunc: (cb lshr: hdr64 by: (LLVMValue i64: 32)) to: LLVMType i32) and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	ok := cb and: (cb icmp: #eq lhs: ci rhs: (LLVMValue i32: metaCi)) and: (cb icmp: #eq lhs: idHash rhs: (LLVMValue i32: instCi)).
	cb condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.
	cb positionAtEnd: okBlk.
	buf := (ctx at: #scratch) at: ins pc.
	hdrWord := (instSize bitShift: 56) bitOr: ((1 bitShift: 24) bitOr: instCi).
	cb store: (LLVMValue i64: hdrWord) to: buf align: 8 tbaa: self module tbaaSpurHeaderId.
	1 to: instSize do: [ :si |
		cb store: (ctx at: #nil) to: (cb gepI8: buf offset: si * 8) align: 8 tbaa: self module tbaaSpurPayloadId ].
	cb store: (cb ptrToInt: buf type: LLVMType i64) to: (stack at: surviving + 1) align: 8.
	^ cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterQuickPrim: ins childPlan: childPlan surviving: surviving nextBlock: nextBlk context: ctx [

	| cb fn stack failBlk rv expCi prim res rPtr |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	rv := cb load: LLVMType i64 from: (stack at: surviving + 1) align: 8.
	expCi := childPlan at: #rcvrClassIdx.
	prim := childPlan at: #primIdx.
	self
		emitClusterClassGuardOn: cb
		function: fn
		oop: rv
		expectedClassIdx: expCi
		prefix: 'cqp_' , ins pc asString
		failBlock: failBlk.
	res := prim = 256
		       ifTrue: [ rv ]
		       ifFalse: [
			       prim = 257
				       ifTrue: [ ctx at: #true ]
				       ifFalse: [
					       prim = 258
						       ifTrue: [ ctx at: #false ]
						       ifFalse: [
							       prim = 259
								       ifTrue: [ ctx at: #nil ]
								       ifFalse: [
									       (prim between: 260 and: 263)
										       ifTrue: [ LLVMValue i64: (((prim - 261) bitShift: 3) bitOr: 1) ]
										       ifFalse: [
											       rPtr := cb intToPtr: rv type: LLVMType ptr.
											       cb assumeSpurObjectPtr: rPtr.
											       cb
												       load: LLVMType i64
												       from: (cb gepI8: rPtr offset: (LLVMAOTFrameModel ivarByteOffset: prim - 264))
												       align: 8
												       tbaa: self module tbaaSpurPayloadId ] ] ] ] ].
	cb store: res to: (stack at: surviving + 1) align: 8.
	^ cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterMinMax: ins childPlan: childPlan surviving: surviving nextBlock: nextBlk context: ctx [

	| cb fn stack failBlk lv rv isMin bothSmi smiBlk sfChkBlk sfBlk dl dr cmp res |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	lv := cb load: LLVMType i64 from: (stack at: surviving + 1) align: 8.
	rv := cb load: LLVMType i64 from: (stack at: surviving + 2) align: 8.
	isMin := childPlan at: #isMin.
	bothSmi := cb icmp: #ne lhs: (cb and: (cb and: lv and: rv) and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
	smiBlk := fn appendBlock: 'cmm_smi_' , ins pc asString.
	sfChkBlk := fn appendBlock: 'cmm_sfc_' , ins pc asString.
	sfBlk := fn appendBlock: 'cmm_sf_' , ins pc asString.
	cb condBrLikely: bothSmi trueBlock: smiBlk falseBlock: sfChkBlk.
	cb positionAtEnd: smiBlk.
	res := isMin ifTrue: [ cb smin: lv and: rv ] ifFalse: [ cb smax: lv and: rv ].
	cb store: res to: (stack at: surviving + 1) align: 8.
	cb br: nextBlk.
	cb positionAtEnd: sfChkBlk.
	cb
		condBrLikely: (cb
				 and: (cb icmp: #eq lhs: (cb and: lv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 4))
				 and: (cb icmp: #eq lhs: (cb and: rv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 4)))
		trueBlock: sfBlk
		falseBlock: failBlk.
	cb positionAtEnd: sfBlk.
	dl := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: cb value: lv.
	dr := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: cb value: rv.
	cmp := cb fcmp: (isMin ifTrue: [ #olt ] ifFalse: [ #ogt ]) lhs: dl rhs: dr.
	cb store: (cb select: cmp then: lv else: rv) to: (stack at: surviving + 1) align: 8.
	^ cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterAbs: ins surviving: surviving nextBlock: nextBlk context: ctx [

	| cb fn stack failBlk rv isSmi smiBlk sfChkBlk sfBlk v okBlk absV dx enc |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	rv := cb load: LLVMType i64 from: (stack at: surviving + 1) align: 8.
	isSmi := cb icmp: #ne lhs: (cb and: rv and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
	smiBlk := fn appendBlock: 'cabs_smi_' , ins pc asString.
	sfChkBlk := fn appendBlock: 'cabs_sfc_' , ins pc asString.
	sfBlk := fn appendBlock: 'cabs_sf_' , ins pc asString.
	cb condBrLikely: isSmi trueBlock: smiBlk falseBlock: sfChkBlk.
	cb positionAtEnd: smiBlk.
	v := cb ashr: rv by: (LLVMValue i64: 3).
	okBlk := fn appendBlock: 'cabs_ok_' , ins pc asString.
	cb condBrUnlikely: (cb icmp: #eq lhs: v rhs: (LLVMValue i64: (-1 bitShift: 60))) trueBlock: failBlk falseBlock: okBlk.
	cb positionAtEnd: okBlk.
	absV := cb smax: v and: (cb sub: (LLVMValue i64: 0) and: v).
	cb
		store: (LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: absV on: cb)
		to: (stack at: surviving + 1)
		align: 8.
	cb br: nextBlk.
	cb positionAtEnd: sfChkBlk.
	cb condBrLikely: (cb icmp: #eq lhs: (cb and: rv and: (LLVMValue i64: 7)) rhs: (LLVMValue i64: 4)) trueBlock: sfBlk falseBlock: failBlk.
	cb positionAtEnd: sfBlk.
	dx := LLVMAOTRuntimeABI emitDecodeSmallFloat64On: cb value: rv.
	enc := LLVMAOTRuntimeABI emitEncodeSmallFloat64On: cb function: fn value: (cb fabsF64: dx) zeroOkBranchHint: true failBlock: failBlk.
	cb store: enc to: (stack at: surviving + 1) align: 8.
	^ cb br: nextBlk
]

{ #category : 'private - transactional callee' }
LLVMAOTClusterCompiler >> emitClusterNestedCall: ins childPlan: childPlan nargs: na surviving: surviving nextBlock: nextBlk context: ctx [

	| cb fn stack failBlk plan childFn outSlot rv callArgs childArenaWords ok okBlk |
	cb := ctx at: #cb.
	fn := ctx at: #fn.
	stack := ctx at: #stack.
	failBlk := ctx at: #failBlk.
	plan := ctx at: #plan.
	(childPlan at: #needsMethodOop ifAbsent: [ false ]) ifTrue: [ ^ cb br: failBlk ].
	childFn := self ensureTransactionalClusterFunctionForPlan: childPlan.
	outSlot := cb entryAlloca: LLVMType i64 name: 'cnout.' , ins pc asString align: 8.
	rv := cb load: LLVMType i64 from: (stack at: surviving + 1) align: 8.
	self
		emitClusterClassGuardOn: cb
		function: fn
		oop: rv
		expectedClassIdx: (childPlan at: #rcvrClassIdx)
		prefix: 'cnc_' , ins pc asString
		failBlock: failBlk.
	callArgs := OrderedCollection with: (ctx at: #vm) with: outSlot.
	childArenaWords := childPlan at: #arenaWords ifAbsent: [ 0 ].
	childArenaWords > 0 ifTrue: [
		| childByteOff |
		childByteOff := (plan at: #childArenaByteOffsets) at: ins pc.
		callArgs add: (childByteOff = 0
				 ifTrue: [ ctx at: #arena ]
				 ifFalse: [ cb gepI8: (ctx at: #arena) offset: childByteOff ]) ].
	callArgs add: rv.
	0 to: na - 1 do: [ :ai |
		callArgs add: (cb load: LLVMType i64 from: (stack at: surviving + 2 + ai) align: 8) ].
	ok := cb call: childFn name returnType: LLVMType i1 args: callArgs asArray name: 'cnok'.
	okBlk := fn appendBlock: 'cn_ok_' , ins pc asString.
	cb condBrLikely: ok trueBlock: okBlk falseBlock: failBlk.
	cb positionAtEnd: okBlk.
	cb store: (cb load: LLVMType i64 from: outSlot align: 8) to: (stack at: surviving + 1) align: 8.
	^ cb br: nextBlk
]

{ #category : 'private - general aot callee' }
LLVMAOTClusterCompiler >> tryEmitGeneralAotCalleeCallForPlan: plan ins: ins rcvr: rcvr ctag: ctag sel: selOop nargs: nargs inDepth: inDepth fastNextBlock: fastNextBlk fallbackBlock: fallbackBlk [
	"Lower a looping or mutating MONO_PURE callee into the caller's LLVMModule as an `internal` AOT function (`@orc_callee_aot_<k>`) and invoke it via an epoch/class/methodCache/stackLimit-guarded direct call with constant `dpc = 0`."

	| callee site calleeFn b tbaaVm tbaaSf surviving numNils frameBytes guardBlk frameBlk stayBlk bailRetBlk epBefore calleeM spCur lim sp1 sp2 newFp curMethod curIp nextDepth ares isBail epAfter epSame |
	callee := plan at: #callee.
	site := plan at: #picSite.
	calleeFn := [ self ensureGeneralAotCalleeFunctionFor: callee ]
		            on: Error
		            do: [ :ignore | nil ].
	calleeFn ifNil: [ ^ false ].

	self recordInlinedSnapshotsForPlan: plan.
	self lowering markUsedSpeculation.
	b := self builder.
	tbaaVm := self module tbaaVmHotStateId.
	tbaaSf := self module tbaaStackFrameId.
	surviving := inDepth - nargs - 1.
	numNils := (callee numTemps - nargs) max: 0.
	frameBytes := 48 + (numNils * 8).

	guardBlk := self function appendBlock: 'caot_g_' , ins pc asString.
	self lowering speculativeInliner
		emitEpochAndClassGuardForSite: site
		ctag: ctag
		fastBlock: guardBlk
		fallbackBlock: fallbackBlk.

	b positionAtEnd: guardBlk.
	calleeM := self
		           emitResolveCalleeMethodForCallee: callee
		           selector: selOop
		           classTag: ctag
		           expectedHeaderOop: site calleeHeaderOop
		           prefix: 'caot_mc_' , ins pc asString
		           missBlock: fallbackBlk.

	self emitSpillTemps.
	spCur := self emitSpillStackDepth: inDepth.
	lim := b loadVolatile: LLVMType ptr from: self lowering vmLimPtr align: 8 tbaa: tbaaVm.
	frameBlk := self function appendBlock: 'caot_fr_' , ins pc asString.
	b
		condBrLikely: (b
				 and: (b icmp: #ult lhs: self depthVal rhs: (LLVMValue i32: self targetLayout aotMaxDepth))
				 and: (b icmp: #uge lhs: (b gepI8: spCur offset: frameBytes negated) rhs: lim))
		trueBlock: frameBlk
		falseBlock: fallbackBlk.

	b positionAtEnd: frameBlk.
	curMethod := self loadMethod.
	curIp := self emitCurIpAtPcOffset: ins pc + ins byteLength - 1.
	sp1 := b gepI8: spCur offset: -48.
	b store: curIp to: (b gepI8: sp1 offset: 40) align: 8 tbaa: tbaaSf.
	b store: self fpArg to: (b gepI8: sp1 offset: 32) align: 8 tbaa: tbaaSf.
	b store: calleeM to: (b gepI8: sp1 offset: 24) align: 8 tbaa: tbaaSf.
	b store: self vmNil to: (b gepI8: sp1 offset: 16) align: 8 tbaa: tbaaSf.
	b store: (LLVMValue i64: (1 bitOr: (nargs bitShift: 8))) to: (b gepI8: sp1 offset: 8) align: 8 tbaa: tbaaSf.
	b store: rcvr to: sp1 align: 8 tbaa: tbaaSf.
	1 to: numNils do: [ :k |
		b store: self vmNil to: (b gepI8: sp1 offset: k * -8) align: 8 tbaa: tbaaSf ].
	sp2 := numNils = 0 ifTrue: [ sp1 ] ifFalse: [ b gepI8: sp1 offset: numNils * -8 ].
	newFp := b gepI8: sp1 offset: 32.
	nextDepth := b add: self depthVal and: (LLVMValue i32: 1).
	epBefore := b
		            load: LLVMType i64
		            from: (LLVMAOTRuntimeABI emitLoadAotEpochPtrOn: b vm: self vmArg layout: self targetLayout)
		            align: 8
		            tbaa: tbaaVm.

	ares := b
		        call: calleeFn name
		        returnType: LLVMType i64
		        args: { self vmArg. sp2. newFp. calleeM. nextDepth }
		        name: 'caot_res'.
	isBail := b icmp: #eq lhs: ares rhs: (LLVMValue i64: self targetLayout aotBailoutSentinel).
	bailRetBlk := self function appendBlock: 'caot_bail_' , ins pc asString.
	stayBlk := self function appendBlock: 'caot_chk_' , ins pc asString.
	b condBrUnlikely: isBail trueBlock: bailRetBlk falseBlock: stayBlk.

	b positionAtEnd: bailRetBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).

	b positionAtEnd: stayBlk.
	epAfter := b
		           load: LLVMType i64
		           from: (LLVMAOTRuntimeABI emitLoadAotEpochPtrOn: b vm: self vmArg layout: self targetLayout)
		           align: 8
		           tbaa: tbaaVm.
	epSame := b icmp: #eq lhs: epBefore rhs: epAfter.
	frameBlk := self function appendBlock: 'caot_stay_' , ins pc asString.
	guardBlk := self function appendBlock: 'caot_epb_' , ins pc asString.
	b condBrLikely: epSame trueBlock: frameBlk falseBlock: guardBlk.

	b positionAtEnd: frameBlk.
	self emitReloadDepth: surviving.
	self store: (b launderInvariantGroupOop: ares) toStackAt: surviving + 1.
	b br: fastNextBlk.

	"Epoch changed inside callee before return: restore caller out_* state cleanly and bail out."
	b positionAtEnd: guardBlk.
	b store: (b gepI8: (b load: LLVMType ptr from: (b gepI8: newFp offset: 8) align: 8 tbaa: tbaaSf) offset: 1) to: (b gepI8: self vmArg offset: self targetLayout offOutIp) align: 8 tbaa: tbaaVm.
	b store: (b gepI8: spCur offset: nargs * 8) to: (b gepI8: self vmArg offset: self targetLayout offOutSp) align: 8 tbaa: tbaaVm.
	b store: ares to: (b gepI8: spCur offset: nargs * 8) align: 8 tbaa: tbaaSf.
	b store: self fpArg to: (b gepI8: self vmArg offset: self targetLayout offOutFp) align: 8 tbaa: tbaaVm.
	b store: (b load: LLVMType i64 from: (b gepI8: self fpArg offset: LLVMAOTFrameModel foxMethod) align: 8 tbaa: tbaaSf) to: (b gepI8: self vmArg offset: self targetLayout offOutMethod) align: 8 tbaa: tbaaVm.
	b store: (LLVMValue i64: 0) to: (b gepI8: self vmArg offset: self targetLayout offOutTos) align: 8 tbaa: tbaaVm.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel).
	^ true
]

{ #category : 'private - general aot callee' }
LLVMAOTClusterCompiler >> ensureGeneralAotCalleeFunctionFor: calleeMethod [

	| fnName subLowering subArt subMod mainFn idMap |
	(aotCalleeFunctionsByKey at: calleeMethod ifAbsent: [ nil ]) ifNotNil: [ :fn | ^ fn ].
	nextClusterId := nextClusterId + 1.
	fnName := 'orc_callee_aot_' , nextClusterId asString.
	subLowering := LLVMAOTSliceLowering new
		               targetLayout: self targetLayout;
		               functionNameOverride: fnName;
		               picFeedback: (self picMapForCallee: calleeMethod);
		               speculativeEpoch: self lowering speculativeEpoch;
		               enableClusterInlining: false;
		               yourself.
	subArt := subLowering lowerMethod: calleeMethod.
	subMod := subArt module.

	"Ensure caller module's Spur64 TBAA tree is initialized before remapping metadata IDs."
	self module ensureSpur64TbaaTree.
	idMap := Dictionary new.
	subMod metadataNodes withIndexDo: [ :nodeText :oneIdx |
		| oldId remapped newId |
		oldId := oneIdx - 1.
		remapped := self remapSubModuleMetadataNode: nodeText using: idMap.
		newId := self module ensureMetadataNode: remapped.
		idMap at: oldId put: newId ].

	subMod globals do: [ :gLine |
		| gName |
		gName := self extractDeclOrGlobalName: gLine.
		(gName notNil and: [
			 (self module globals anySatisfy: [ :eg | (self extractDeclOrGlobalName: eg) = gName ]) not ])
			ifTrue: [ self module addRawGlobalLine: gLine ] ].

	subMod declarations do: [ :dLine |
		| dName cc |
		dName := self extractDeclOrGlobalName: dLine.
		(dName notNil and: [
			 (self module declarations anySatisfy: [ :ed | (self extractDeclOrGlobalName: ed) = dName ]) not
			 and: [ (self module functions anySatisfy: [ :ef | ef name = dName ]) not ] ])
			ifTrue: [
				cc := (dLine includesSubstring: 'preserve_mostcc ')
					      ifTrue: [ 'preserve_mostcc' ]
					      ifFalse: [ nil ].
				self module addRawDeclarationLine: dLine named: dName callingConv: cc ] ].

	mainFn := nil.
	subMod functions do: [ :fn |
		(self module functions anySatisfy: [ :ef | ef name = fn name ]) ifFalse: [
			fn linkage: 'internal'.
			fn blocks do: [ :bb |
				1 to: bb instructions size do: [ :ii |
					bb instructions
						at: ii
						put: (self remapMetadataRefsInLine: (bb instructions at: ii) using: idMap) ] ].
			self module addImportedFunction: fn ].
		fn name = fnName ifTrue: [ mainFn := fn ] ].

	mainFn ifNotNil: [
		aotCalleeFunctionsByKey at: calleeMethod put: mainFn.
		self lowering mergeInlinedCalleeSnapshots: subArt inlinedCalleeSnapshots ].
	^ mainFn
]

{ #category : 'private - general aot callee' }
LLVMAOTClusterCompiler >> extractDeclOrGlobalName: aLine [

	| atIdx i n |
	atIdx := aLine indexOf: $@.
	atIdx > 0 ifFalse: [ ^ nil ].
	i := atIdx + 1.
	n := aLine size.
	[ i <= n and: [
		| c |
		c := aLine at: i.
		c isAlphaNumeric or: [ '_.$' includes: c ] ] ] whileTrue: [ i := i + 1 ].
	i > (atIdx + 1) ifFalse: [ ^ nil ].
	^ aLine copyFrom: atIdx + 1 to: i - 1
]

{ #category : 'private - general aot callee' }
LLVMAOTClusterCompiler >> remapSubModuleMetadataNode: nodeText using: idMap [

	(nodeText beginsWith: 'distinct !{!') ifTrue: [
		"Self-referencing loop metadata node: keep distinct and remap child refs after first self-ref"
		| commaIdx tail |
		commaIdx := nodeText indexOf: $,.
		commaIdx = 0 ifTrue: [
			^ 'distinct !{!' , self module metadataNodes size asString , '}' ].
		tail := self remapMetadataRefsInLine: (nodeText copyFrom: commaIdx to: nodeText size) using: idMap.
		^ 'distinct !{!' , self module metadataNodes size asString , tail ].
	^ self remapMetadataRefsInLine: nodeText using: idMap
]

{ #category : 'private - general aot callee' }
LLVMAOTClusterCompiler >> remapMetadataRefsInLine: aString using: idMap [

	| n out i inQuote |
	(idMap isEmpty or: [ (aString includes: $!) not ]) ifTrue: [ ^ aString ].
	n := aString size.
	out := WriteStream on: (String new: n + 8).
	i := 1.
	inQuote := false.
	[ i <= n ] whileTrue: [
		| ch |
		ch := aString at: i.
		inQuote
			ifTrue: [
				out nextPut: ch.
				ch == $" ifTrue: [ inQuote := false ] ifFalse: [
					(ch == $\ and: [ i < n ]) ifTrue: [
						i := i + 1.
						out nextPut: (aString at: i) ] ].
				i := i + 1 ]
			ifFalse: [
				ch == $"
					ifTrue: [
						inQuote := true.
						out nextPut: ch.
						i := i + 1 ]
					ifFalse: [
						(ch == $! and: [
							 i < n and: [
								 (aString at: i + 1) isDigit and: [
									 i = 1 or: [
										 | prev |
										 prev := aString at: i - 1.
										 (prev isAlphaNumeric or: [ '_.$' includes: prev ]) not ] ] ] ])
							ifTrue: [
								| j oldId |
								j := i + 1.
								[ j <= n and: [ (aString at: j) isDigit ] ] whileTrue: [ j := j + 1 ].
								oldId := (aString copyFrom: i + 1 to: j - 1) asInteger.
								out
									nextPut: $!;
									print: (idMap at: oldId ifAbsent: [ oldId ]).
								i := j ]
							ifFalse: [
								out nextPut: ch.
								i := i + 1 ] ] ] ].
	^ out contents
]

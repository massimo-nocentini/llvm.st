"
I implement Pass 3 AOT M4/M5 optimization and specialization passes on top of `LLVMAOTSliceLowering`:
- M4 loop unrolling (`<llvmAotUnroll: N>`, 1..32) attached per innermost back-edge loop header (`!llvm.loop`);
- M4 multi-specialization (`<llvmAotType: #arg as: #Type>` up to 4 specs) with forward static dataflow (`specTypesByPc`), entry/OSR type-guard chains, WordArray lazy class-index adoption, and post-safepoint reload re-checks falling back cleanly to generic blocks;
- M5 strip-mined auto-vectorization (`<llvmAotVectorize>`) for single-latch, single-exit acyclic-body numeric and byte array loops (`Float32Array`, `Float64Array`, `WordArray`, `ByteArray`) with preheader safety/bounds/aliasing/overflow guards, `VEC_CHUNK_SIZE = 256` outer event-polling loop, and pure unboxed inner loop carrying `!alias.scope`/`!noalias` and `!llvm.loop` vectorize metadata (zero `@llvm.experimental.*`).
"
Class {
	#name : 'LLVMAOTSpecializationAndVectorPass',
	#superclass : 'LLVMAOTEmitterBase',
	#instVars : [
		'specializations',
		'unrollCount',
		'vectorizeEnabled',
		'knownSendMap',
		'genericPcEntryBlocks',
		'innermostLoopHeaders',
		'specTypesByPcList',
		'activeSpecIndex',
		'activeSpecStates',
		'activeLoopMetaByHdr',
		'activeVecPlansByHdr',
		'activeScalarBlocksByHdr',
		'activeUnrollCount',
		'activeVectorizeEnabled',
		'fastMathEnabled',
		'branchlessEnabled',
		'activeFastMathEnabled',
		'activeBranchlessEnabled',
		'vexprCount'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> f64ExactIntMax [

	^ (1 bitShift: 52) - 1
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> f64ExactIntMin [

	^ -1 bitShift: 52
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> heapSpecTypes [

	^ #( 'Array' 'ByteArray' 'ByteString' 'Float32Array' 'Float64Array' 'WordArray' )
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> maxSpecializations [

	^ 4
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> smi61Max [

	^ (1 bitShift: 60) - 1
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> smi61Min [

	^ -1 bitShift: 60
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> supportedSpecTypes [

	^ #( 'SmallInteger' 'SmallFloat64' 'Array' 'ByteArray' 'ByteString' 'Float32Array' 'Float64Array' 'WordArray' )
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> vecChunkSize [

	^ 256
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> vecMaxExprs [
	"Most symbolic expressions of one loop body. A longer body stays scalar, which bounds the compile time of the vectoriser."

	^ 1024
]

{ #category : 'constants' }
LLVMAOTSpecializationAndVectorPass class >> vectorArrayTypes [

	^ #( 'Float32Array' 'Float64Array' 'WordArray' 'ByteArray' )
]

{ #category : 'accessing' }
LLVMAOTSpecializationAndVectorPass >> activeScalarBlocksByHdr [

	^ activeScalarBlocksByHdr ifNil: [ activeScalarBlocksByHdr := Dictionary new ]
]

{ #category : 'accessing' }
LLVMAOTSpecializationAndVectorPass >> activeSpecIndex [

	^ activeSpecIndex ifNil: [ 0 ]
]

{ #category : 'specialization - activation' }
LLVMAOTSpecializationAndVectorPass >> activateVariantIndex: specIndex pcEntryBlocks: variantPcBlocks [
	"Activate variant pass (`0` = generic, `1..N` = specialized variant) with its loop metadata and eligible vector plans."

	| specDict specUnroll specVec |
	activeSpecIndex := specIndex.
	activeLoopMetaByHdr := Dictionary new.
	activeVecPlansByHdr := Dictionary new.
	activeScalarBlocksByHdr := Dictionary new.

	specIndex = 0
		ifTrue: [
			"Generic body has no entry guards or post-safepoint re-checks: never trust static dataflow types or emit unreachable vector plans."
			activeSpecStates := nil.
			activeUnrollCount := unrollCount.
			activeVectorizeEnabled := false.
			activeFastMathEnabled := fastMathEnabled == true.
			activeBranchlessEnabled := branchlessEnabled == true ]
		ifFalse: [
			specDict := specializations at: specIndex.
			activeSpecStates := specTypesByPcList at: specIndex.
			specUnroll := specDict at: 'unroll' ifAbsent: [ unrollCount ].
			specVec := (specDict at: 'vectorize' ifAbsent: [ vectorizeEnabled == true ]) == true.
			activeUnrollCount := specUnroll.
			activeVectorizeEnabled := specVec.
			activeFastMathEnabled := (specDict at: 'fastMath' ifAbsent: [ fastMathEnabled == true ]) == true.
			activeBranchlessEnabled := (specDict at: 'branchless' ifAbsent: [ branchlessEnabled == true ]) == true ].

	activeVectorizeEnabled ifTrue: [
		self innermostLoopHeaders asSortedCollection do: [ :hdrPc |
			(self matchVectorizableLoopAt: hdrPc) ifNotNil: [ :plan |
				activeVecPlansByHdr at: hdrPc put: plan.
				activeScalarBlocksByHdr
					at: hdrPc
					put: (self function appendBlock: (self labelPrefixForIndex: specIndex) , 'pc_' , hdrPc asString , '_scalar') ] ] ].

	activeUnrollCount ifNotNil: [ :uc |
		self innermostLoopHeaders asSortedCollection do: [ :hdrPc |
			activeLoopMetaByHdr
				at: hdrPc
				put: (self module addLoopMetadataUnroll: uc vectorize: false) ] ]
]

{ #category : 'type analysis' }
LLVMAOTSpecializationAndVectorPass >> analyzeSpecializedTypesFor: specTypesDict [
	"Forward dataflow computing guaranteed static Spur64 type strings at each reachable PC."

	| rcvrType initTemps stateAt work |
	rcvrType := specTypesDict at: 'self' ifAbsent: [ nil ].
	initTemps := (0 to: self numTemps - 1) collect: [ :i |
		             i < self numArgs
			             ifTrue: [ specTypesDict at: i asString ifAbsent: [ nil ] ]
			             ifFalse: [ nil ] ].
	stateAt := Dictionary new.
	stateAt at: 0 put: { initTemps asArray. #(  ) }.
	work := OrderedCollection with: 0.

	[ work isEmpty ] whileFalse: [
		| cur ins curState tOut sOut succs |
		cur := work removeLast.
		ins := self decoder byPc at: cur.
		curState := stateAt at: cur.
		tOut := curState first copy.
		sOut := curState second asOrderedCollection.
		succs := self
			         stepTypeAnalysisInstruction: ins
			         temps: tOut
			         stack: sOut
			         rcvrType: rcvrType.
		succs do: [ :spc |
			self
				mergeTypeStateAt: spc
				temps: tOut
				stack: sOut asArray
				into: stateAt
				work: work ] ].

	^ self finalizeTypeStates: stateAt rcvrType: rcvrType
]

{ #category : 'type analysis' }
LLVMAOTSpecializationAndVectorPass >> finalizeTypeStates: stateAt rcvrType: rcvrType [

	| result |
	result := Dictionary new.
	self decoder reachablePCs do: [ :pc |
		(stateAt at: pc ifAbsent: [ nil ])
			ifNil: [
				result at: pc put: {
						rcvrType.
						(Array new: self numTemps).
						#(  ) } ]
			ifNotNil: [ :pair |
				result at: pc put: {
						rcvrType.
						pair first.
						pair second } ] ].
	^ result
]

{ #category : 'public - state' }
LLVMAOTSpecializationAndVectorPass >> genericPcEntryBlocks [

	^ genericPcEntryBlocks
]

{ #category : 'public - state' }
LLVMAOTSpecializationAndVectorPass >> genericPcEntryBlocks: aDictionary [

	genericPcEntryBlocks := aDictionary
]

{ #category : 'type analysis' }
LLVMAOTSpecializationAndVectorPass >> hasKnownSpecAtPc: targetPc maxStack: maxStackDepth [

	^ (self stateChecksForPc: targetPc maxStack: maxStackDepth) isNotEmpty
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> hasSpecializations [

	^ self specializations isNotEmpty
]

{ #category : 'loop analysis' }
LLVMAOTSpecializationAndVectorPass >> innermostLoopHeaders [

	^ innermostLoopHeaders ifNil: [
		  innermostLoopHeaders := self computeInnermostLoopHeaders ]
]

{ #category : 'initialization' }
LLVMAOTSpecializationAndVectorPass >> initialize [

	super initialize.
	specializations := #(  ).
	knownSendMap := Dictionary new.
	vectorizeEnabled := false.
	fastMathEnabled := false.
	branchlessEnabled := false.
	activeSpecIndex := 0.
	activeVectorizeEnabled := false.
	activeFastMathEnabled := false.
	activeBranchlessEnabled := false.
	vexprCount := 0
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> fastMathFlagsOrNil [

	^ self isFastMathEnabled
		  ifTrue: [ 'reassoc contract' ]
		  ifFalse: [ nil ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> isBranchlessEnabled [

	^ activeBranchlessEnabled == true
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> isFastMathEnabled [

	^ activeFastMathEnabled == true
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> isKnownHeapType: aTypeStringOrNil [

	aTypeStringOrNil ifNil: [ ^ false ].
	^ self class heapSpecTypes includes: aTypeStringOrNil
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> knownSendForLiteralIndex: litIdx [
	"Return `{ selectorSymbol. kindId. expectedNArgs }` for 0-based `litIdx`, or nil."

	^ knownSendMap at: litIdx ifAbsent: [ nil ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> knownSendMap [

	^ knownSendMap
]

{ #category : 'type analysis' }
LLVMAOTSpecializationAndVectorPass >> knownSendResultTypeForLitIdx: litIdx nargs: na rcvrType: rcvrType argTypes: argTypes [

	| entry kindId expNa compat |
	entry := knownSendMap at: litIdx ifAbsent: [ ^ nil ].
	kindId := entry second.
	expNa := entry third.
	na = expNa ifFalse: [ ^ nil ].
	compat := self isKnownSendKind: kindId compatibleRcvr: rcvrType argTypes: argTypes.
	compat ifFalse: [ ^ nil ].

	kindId = 0 ifTrue: [ ^ 'SmallInteger' ].
	kindId = 1 ifTrue: [
		(#( 'ByteString' 'ByteArray' 'WordArray' ) includes: rcvrType) ifTrue: [
			^ 'SmallInteger' ].
		^ nil ].
	kindId = 2 ifTrue: [
		(#( 'ByteString' 'ByteArray' 'WordArray' ) includes: rcvrType) ifTrue: [
			^ 'SmallInteger' ].
		^ argTypes second ].
	(kindId = 3 or: [ kindId = 4 ]) ifTrue: [ ^ 'SmallInteger' ].
	(kindId = 5 or: [ kindId = 6 ]) ifTrue: [
		| aType |
		aType := argTypes first.
		(rcvrType = 'SmallInteger' or: [ aType = 'SmallInteger' ]) ifTrue: [
			^ 'SmallInteger' ].
		(rcvrType = 'SmallFloat64' or: [ aType = 'SmallFloat64' ]) ifTrue: [
			^ 'SmallFloat64' ].
		^ nil ].
	kindId = 8 ifTrue: [ ^ 'SmallFloat64' ].
	kindId = 9 ifTrue: [ ^ rcvrType ].
	kindId = 10 ifTrue: [ ^ 'SmallFloat64' ].
	^ nil
]

{ #category : 'type analysis' }
LLVMAOTSpecializationAndVectorPass >> isKnownSendKind: kindId compatibleRcvr: rType argTypes: argTypes [

	| isSmiOrNil isBytesOrNil isIdxOrNil |
	isSmiOrNil := [ :t | t isNil or: [ t = 'SmallInteger' ] ].
	isBytesOrNil := [ :t | t isNil or: [ t = 'ByteString' or: [ t = 'ByteArray' ] ] ].
	isIdxOrNil := [ :t |
		t isNil or: [ #( 'Array' 'ByteArray' 'ByteString' 'WordArray' ) includes: t ] ].

	kindId = 0 ifTrue: [
		^ (isBytesOrNil value: rType) and: [ isSmiOrNil value: argTypes first ] ].
	kindId = 1 ifTrue: [
		^ (isIdxOrNil value: rType) and: [ isSmiOrNil value: argTypes first ] ].
	kindId = 2 ifTrue: [
		(isIdxOrNil value: rType) ifFalse: [ ^ false ].
		(isSmiOrNil value: argTypes first) ifFalse: [ ^ false ].
		(#( 'ByteString' 'ByteArray' 'WordArray' ) includes: rType) ifTrue: [
			^ isSmiOrNil value: argTypes second ].
		^ true ].
	kindId = 3 ifTrue: [
		^ (isBytesOrNil value: rType)
			  and: [ (isSmiOrNil value: argTypes first)
			  and: [ isSmiOrNil value: argTypes second ] ] ].
	kindId = 4 ifTrue: [
		^ (isSmiOrNil value: rType) and: [ isSmiOrNil value: argTypes first ] ].
	(kindId = 5 or: [ kindId = 6 ]) ifTrue: [
		| aType smiOk sfOk |
		aType := argTypes first.
		smiOk := (isSmiOrNil value: rType) and: [ isSmiOrNil value: aType ].
		sfOk := (rType isNil or: [ rType = 'SmallFloat64' ])
			        and: [ aType isNil or: [ aType = 'SmallFloat64' ] ].
		^ smiOk or: [ sfOk ] ].
	kindId = 7 ifTrue: [
		^ (isSmiOrNil value: rType)
			  and: [ (isSmiOrNil value: argTypes first)
			  and: [ isSmiOrNil value: argTypes second ] ] ].
	kindId = 8 ifTrue: [ ^ rType isNil or: [ rType = 'SmallFloat64' ] ].
	kindId = 9 ifTrue: [ ^ rType isNil or: [ rType = 'SmallInteger' or: [ rType = 'SmallFloat64' ] ] ].
	kindId = 10 ifTrue: [ ^ isSmiOrNil value: rType ].
	^ false
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> labelPrefixForIndex: specIndex [

	^ specIndex = 0
		  ifTrue: [ '' ]
		  ifFalse: [ 'v' , specIndex asString , '_' ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> loopMetadataForHeaderPc: targetPc [

	^ activeLoopMetaByHdr ifNotNil: [ :dict | dict at: targetPc ifAbsent: [ nil ] ]
]

{ #category : 'public - preparation' }
LLVMAOTSpecializationAndVectorPass >> prepareFromLowering [
	"Extract pragmas, optional profile overrides, known-send literals, innermost loop headers, and static specialization types."

	self extractHintsAndOverrides.
	self extractKnownSendMap.
	innermostLoopHeaders := self computeInnermostLoopHeaders.
	specTypesByPcList := specializations collect: [ :spec |
		                     self analyzeSpecializedTypesFor: (spec at: 'types') ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> relaxesArithmetic [
	"Answer true when any variant of this method may have results that differ from strict IEEE-754 (<llvmFastMath>)."

	^ fastMathEnabled == true or: [
		  specializations anySatisfy: [ :spec | (spec at: 'fastMath' ifAbsent: [ false ]) == true ] ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> scalarLoopTargetBlockForPc: targetPc [

	activeScalarBlocksByHdr ifNotNil: [ :dict |
		(dict at: targetPc ifAbsent: [ nil ]) ifNotNil: [ :blk | ^ blk ] ].
	^ self pcEntryBlocks at: targetPc
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> specializations [

	^ specializations ifNil: [ #(  ) ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> stackTypeAtPc: aPc slot: oneBasedStackIndex [
	"Return inferred static type string for 1-based stack slot at `aPc`, or nil."

	| st stackArr |
	activeSpecStates ifNil: [ ^ nil ].
	st := activeSpecStates at: aPc ifAbsent: [ ^ nil ].
	stackArr := st third.
	(oneBasedStackIndex < 1 or: [ oneBasedStackIndex > stackArr size ]) ifTrue: [
		^ nil ].
	^ stackArr at: oneBasedStackIndex
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> unrollCount [

	^ unrollCount
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> vectorPlanForHeaderPc: hdrPc [

	^ activeVecPlansByHdr ifNotNil: [ :dict | dict at: hdrPc ifAbsent: [ nil ] ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> vectorizeEnabled [

	^ vectorizeEnabled == true
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> extractHintsAndOverrides [
	"The hints of a CompiledMethod come from LLVMAOTPragmaPlugin, which also validates them at compile time and for the Pass 3 AOT export, so ORC honours exactly the pragmas that the checker accepts."

	| m isSpec hints pragmaTypes rawSpecs |
	m := self method.
	isSpec := m isKindOf: LLVMAOTMethodSpec.
	hints := isSpec ifFalse: [ LLVMAOTPragmaPlugin aotHintsForMethod: m ].
	hints ifNil: [ hints := Dictionary new ].
	unrollCount := self lowering unrollOverride.
	unrollCount ifNil: [
		isSpec
			ifTrue: [ unrollCount := m unroll ]
			ifFalse: [ unrollCount := hints at: #unroll ifAbsent: [ nil ] ] ].

	vectorizeEnabled := self lowering vectorizeOverride
		                    ifNotNil: [ :v | v == true ]
		                    ifNil: [
			                    isSpec
				                    ifTrue: [ m vectorize == true ]
				                    ifFalse: [ (hints at: #vectorize ifAbsent: [ false ]) == true ] ].

	fastMathEnabled := isSpec
		                   ifTrue: [ m fastMath == true ]
		                   ifFalse: [ (hints at: #fastMath ifAbsent: [ false ]) == true ].

	branchlessEnabled := self lowering branchlessOverride
		                     ifNotNil: [ :v | v == true ]
		                     ifNil: [
			                     isSpec
				                     ifTrue: [ m branchless == true ]
				                     ifFalse: [ (hints at: #branchless ifAbsent: [ false ]) == true ] ].

	activeFastMathEnabled := fastMathEnabled.
	activeBranchlessEnabled := branchlessEnabled.

	rawSpecs := self lowering specializationsOverride.
	(rawSpecs isNil and: [ isSpec and: [ m specializations isNotEmpty ] ]) ifTrue: [
		rawSpecs := m specializations ].
	rawSpecs
		ifNotNil: [
			specializations := self normalizeOverrideSpecializations: rawSpecs ]
		ifNil: [
			pragmaTypes := hints at: #types ifAbsent: [ Dictionary new ].
			specializations := pragmaTypes isEmpty
				                   ifTrue: [ self inferPicSpecializations ]
				                   ifFalse: [
					                   { (Dictionary new
						                    at: 'types' put: pragmaTypes;
						                    at: 'unroll' put: unrollCount;
						                    at: 'vectorize' put: vectorizeEnabled;
						                    at: 'fastMath' put: fastMathEnabled;
						                    at: 'branchless' put: branchlessEnabled;
						                    yourself) } ] ]
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> inferPicSpecializations [
	"When no explicit <llvmAotType:as:> pragma is present, infer a guarded M4 entry specialization for receiver/arguments observed monomorphically as SmallInteger (classIndex 1) or SmallFloat64 (classIndex 4) in live PIC feedback."

	| picMap initTemps stateAt work observed inferredTypes |
	picMap := self lowering picFeedback.
	(picMap isNil or: [ picMap isEmpty ]) ifTrue: [ ^ #(  ) ].
	initTemps := (0 to: self numTemps - 1) collect: [ :i |
		             i < self numArgs
			             ifTrue: [ i asString ]
			             ifFalse: [ nil ] ].
	stateAt := Dictionary new.
	stateAt at: 0 put: { initTemps asArray. #(  ) }.
	work := OrderedCollection with: 0.
	observed := Dictionary new.

	(picMap at: 16rFFFF ifAbsent: [ nil ]) ifNotNil: [ :entrySite |
		entrySite isEntrySignatureSite ifTrue: [
			entrySite isEntryRcvrMonomorphic ifTrue: [
				(self typeNameForSpurClassIndex: entrySite rcvrClassIdx) ifNotNil: [ :rt |
					(self isValidInferredSelfType: rt) ifTrue: [
						observed at: 'self' put: rt ] ] ].
			0 to: ((self numArgs min: 4) - 1) do: [ :ai |
				(entrySite isEntryArgMonomorphicAt: ai) ifTrue: [
					(self typeNameForSpurClassIndex: (entrySite entryArgClassIdxAt: ai))
						ifNotNil: [ :at | observed at: ai asString put: at ] ] ] ] ].

	[ work isEmpty ] whileFalse: [
		| cur ins curState tOut sOut succs |
		cur := work removeLast.
		ins := self decoder byPc at: cur.
		curState := stateAt at: cur.
		tOut := curState first copy.
		sOut := curState second asOrderedCollection.
		self
			observePicOriginAt: ins
			stack: sOut
			picMap: picMap
			into: observed.
		succs := self
			         stepOriginTrackingInstruction: ins
			         temps: tOut
			         stack: sOut.
		succs do: [ :spc |
			self
				mergeTypeStateAt: spc
				temps: tOut
				stack: sOut asArray
				into: stateAt
				work: work ] ].

	inferredTypes := Dictionary new.
	observed keysAndValuesDo: [ :k :v |
		(v notNil and: [ v ~~ #conflict ]) ifTrue: [
			(k ~= 'self' or: [ self isValidInferredSelfType: v ]) ifTrue: [
				inferredTypes at: k put: v ] ] ].
	inferredTypes isEmpty ifTrue: [ ^ #(  ) ].
	^ { (Dictionary new
		   at: 'types' put: inferredTypes;
		   at: 'unroll' put: unrollCount;
		   at: 'vectorize' put: (inferredTypes values anySatisfy: [ :t |
				    #( 'ByteArray' 'Float32Array' 'Float64Array' 'WordArray' ) includes: t ]);
		   at: 'fastMath' put: fastMathEnabled;
		   at: 'branchless' put: branchlessEnabled;
		   yourself) }
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass class >> typeNameForSpurClassIndex: classIdx [
	"Map a Spur64 classIndex recorded in Pass 2 PIC telemetry to one of the 8 supported Spur64 specialization type names, or nil."

	(classIdx isInteger and: [ classIdx > 0 ]) ifFalse: [ ^ nil ].
	classIdx = 1 ifTrue: [ ^ 'SmallInteger' ].
	classIdx = 4 ifTrue: [ ^ 'SmallFloat64' ].
	classIdx = 50 ifTrue: [ ^ 'ByteArray' ].
	classIdx = 51 ifTrue: [ ^ 'Array' ].
	classIdx = 52 ifTrue: [ ^ 'ByteString' ].
	#( #Float32Array #Float64Array #WordArray ) do: [ :sym |
		(Smalltalk globals at: sym ifAbsent: [ nil ]) ifNotNil: [ :cls |
			([ cls basicIdentityHash ] on: Error do: [ 0 ]) = classIdx ifTrue: [
				^ sym asString ] ] ].
	^ nil
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> isValidInferredSelfType: typeNameString [

	| m mCls typeCls |
	m := self method.
	(m isCompiledMethod and: [ m methodClass notNil ]) ifFalse: [ ^ true ].
	mCls := m methodClass.
	typeCls := Smalltalk globals at: typeNameString asSymbol ifAbsent: [ ^ false ].
	^ (typeCls respondsTo: #includesBehavior:) and: [ typeCls includesBehavior: mCls ]
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> typeNameForSpurClassIndex: classIdx [

	^ self class typeNameForSpurClassIndex: classIdx
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> observePicOriginAt: ins stack: sOut picMap: picMap into: observed [

	| op site na rcvrIdx recordTag |
	op := ins opcode.
	((op between: 96 and: 175) or: [ op = 234 ]) ifFalse: [ ^ self ].
	site := picMap at: ins pc ifAbsent: [ ^ self ].
	site isMonomorphic ifFalse: [ ^ self ].
	na := (op between: 96 and: 127)
		      ifTrue: [ LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1 ]
		      ifFalse: [ ins sendNumArgs ].
	rcvrIdx := sOut size - na.
	(rcvrIdx >= 1 and: [ rcvrIdx <= sOut size ]) ifFalse: [ ^ self ].

	recordTag := [ :stackIdx :classIdx |
		| inferredType src existing |
		inferredType := self typeNameForSpurClassIndex: classIdx.
		(inferredType notNil and: [ stackIdx between: 1 and: sOut size ]) ifTrue: [
			src := sOut at: stackIdx.
			src ifNotNil: [
				existing := observed at: src ifAbsent: [ nil ].
				existing
					ifNil: [ observed at: src put: inferredType ]
					ifNotNil: [
						existing = inferredType ifFalse: [ observed at: src put: #conflict ] ] ] ] ].

	recordTag value: rcvrIdx value: site rcvrClassIdx.
	site isGenericDispatch ifTrue: [
		(na >= 1 and: [ site isArg0Monomorphic ]) ifTrue: [
			recordTag value: rcvrIdx + 1 value: site arg0ClassIdx ].
		(na >= 2 and: [ site isArg1Monomorphic ]) ifTrue: [
			recordTag value: rcvrIdx + 2 value: site arg1ClassIdx ] ]
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> stepOriginTrackingInstruction: ins temps: tOut stack: sOut [

	| op eff |
	op := ins opcode.
	op = 76 ifTrue: [
		sOut addLast: 'self'.
		^ self successorsForInstruction: ins ].
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		sOut addLast: (tOut at: ins tempIndex + 1).
		^ self successorsForInstruction: ins ].
	op = 83 ifTrue: [
		sOut addLast: (sOut isEmpty ifTrue: [ nil ] ifFalse: [ sOut last ]).
		^ self successorsForInstruction: ins ].
	((op between: 208 and: 215) or: [ op = 242 ]) ifTrue: [
		| v |
		v := sOut isEmpty ifTrue: [ nil ] ifFalse: [ sOut removeLast ].
		tOut at: ins tempIndex + 1 put: v.
		^ self successorsForInstruction: ins ].
	op = 245 ifTrue: [
		| v |
		v := sOut isEmpty ifTrue: [ nil ] ifFalse: [ sOut last ].
		tOut at: ins tempIndex + 1 put: v.
		^ self successorsForInstruction: ins ].
	op = 216 ifTrue: [
		sOut isEmpty ifFalse: [ sOut removeLast ].
		^ self successorsForInstruction: ins ].

	eff := ins stackEffect ifNil: [ 0 ].
	eff < 0
		ifTrue: [
			1 to: eff negated do: [ :i |
				sOut isEmpty ifFalse: [ sOut removeLast ] ] ]
		ifFalse: [
			1 to: eff do: [ :i | sOut addLast: nil ] ].
	((op between: 96 and: 175) or: [
		 op = 231 or: [ op = 234 or: [ op = 235 or: [ op = 249 ] ] ] ]) ifTrue: [
		sOut isEmpty ifFalse: [ sOut at: sOut size put: nil ] ].
	^ self successorsForInstruction: ins
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> extractKnownSendMap [

	| override map m limit |
	override := self lowering knownSendMapOverride.
	override ifNotNil: [
		knownSendMap := self normalizeKnownSendOverride: override.
		^ self ].

	m := self method.
	(m isKindOf: LLVMAOTMethodSpec) ifTrue: [
		knownSendMap := self normalizeKnownSendOverride: m knownSendMap.
		^ self ].

	map := Dictionary new.
	limit := m numLiterals - 2 max: 0.
	1 to: limit do: [ :oneIdx |
		| lit pair |
		lit := m literalAt: oneIdx.
		lit isSymbol ifTrue: [
			pair := LLVMAOTRuntimeABI knownSendKindForSelector: lit.
			pair ifNotNil: [
				map at: oneIdx - 1 put: {
						lit.
						pair key.
						pair value } ] ] ].
	knownSendMap := map
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> normalizeKnownSendOverride: rawOverride [

	| map m maxIdx |
	map := Dictionary new.
	m := self method.
	maxIdx := (m isKindOf: LLVMAOTMethodSpec)
		          ifTrue: [ m numLiterals ]
		          ifFalse: [ m numLiterals - 2 max: 0 ].
	rawOverride keysAndValuesDo: [ :litIdx :entry |
		| idx sel sym pair |
		idx := ((litIdx isKindOf: Boolean) not and: [ litIdx isInteger ])
			       ifTrue: [ litIdx ]
			       ifFalse: [
				       (litIdx isString and: [
					        litIdx isNotEmpty and: [ litIdx allSatisfy: [ :ch | ch isDigit ] ] ])
					       ifTrue: [ litIdx asString asInteger ]
					       ifFalse: [ -1 ] ].
		(idx >= 0 and: [ idx < maxIdx ]) ifTrue: [
			(entry isArray and: [ entry size >= 3 ])
				ifTrue: [
					sym := entry first asSymbol.
					map at: idx put: { sym. entry second asInteger. entry third asInteger } ]
				ifFalse: [
					sel := entry isAssociation
						       ifTrue: [ entry key asSymbol ]
						       ifFalse: [ entry asSymbol ].
					pair := LLVMAOTRuntimeABI knownSendKindForSelector: sel.
					pair ifNotNil: [
						map at: idx put: { sel. pair key. pair value } ] ] ] ].
	^ map
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> normalizeOverrideSpecializations: rawSpecs [

	| list |
	list := OrderedCollection new.
	rawSpecs do: [ :item |
		list size < self class maxSpecializations ifTrue: [
			| norm |
			norm := self normalizeSingleSpec: item.
			(norm notNil and: [ (norm at: 'types') isNotEmpty ]) ifTrue: [
				list add: norm ] ] ].
	^ list asArray
]

{ #category : 'private - extraction' }
LLVMAOTSpecializationAndVectorPass >> normalizeSingleSpec: rawItem [

	| isSpec defaultU defaultV defaultFM defaultBL rawTypes normTypes u v fm bl |
	(rawItem isKindOf: Dictionary) ifFalse: [ ^ nil ].
	isSpec := self method isKindOf: LLVMAOTMethodSpec.
	defaultU := isSpec
		            ifTrue: [ nil ]
		            ifFalse: [ unrollCount ].
	defaultV := isSpec
		            ifTrue: [ false ]
		            ifFalse: [ vectorizeEnabled ].
	defaultFM := fastMathEnabled == true.
	defaultBL := branchlessEnabled == true.
	rawTypes := rawItem at: 'types' ifAbsent: [
		            rawItem at: #types ifAbsent: [ rawItem ] ].
	(rawTypes isKindOf: Dictionary) ifFalse: [ ^ nil ].
	normTypes := Dictionary new.
	rawTypes keysAndValuesDo: [ :k :val |
		| keyStr typeStr validKey |
		keyStr := k asString.
		typeStr := val asString.
		validKey := keyStr = 'self' or: [
			            keyStr allSatisfy: [ :ch | ch isDigit ] ].
		(validKey and: [ self class supportedSpecTypes includes: typeStr ]) ifTrue: [
			validKey ifTrue: [
				(keyStr = 'self' or: [ keyStr asInteger < self numArgs ]) ifTrue: [
					normTypes at: keyStr put: typeStr ] ] ] ].
	u := rawItem at: 'unroll' ifAbsent: [ rawItem at: #unroll ifAbsent: [ defaultU ] ].
	v := rawItem at: 'vectorize' ifAbsent: [ rawItem at: #vectorize ifAbsent: [ defaultV ] ].
	fm := rawItem at: 'fastMath' ifAbsent: [ rawItem at: #fastMath ifAbsent: [ defaultFM ] ].
	bl := rawItem at: 'branchless' ifAbsent: [ rawItem at: #branchless ifAbsent: [ defaultBL ] ].
	^ Dictionary new
		  at: 'types' put: normTypes;
		  at: 'unroll' put: u;
		  at: 'vectorize' put: v == true;
		  at: 'fastMath' put: fm == true;
		  at: 'branchless' put: bl == true;
		  yourself
]

{ #category : 'private - loop analysis' }
LLVMAOTSpecializationAndVectorPass >> computeInnermostLoopHeaders [

	| preds backEdges loopNodesByHdr allHdrs innermost |
	preds := Dictionary new.
	self decoder reachablePCs do: [ :pc | preds at: pc put: OrderedCollection new ].
	backEdges := OrderedCollection new.

	self decoder reachableInstructions do: [ :ins |
		| op succs |
		op := ins opcode.
		succs := self successorsForInstruction: ins.
		(op = 237 or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
			ins isBackwardJump ifTrue: [
				backEdges add: ins pc -> ins jumpTarget ] ].
		succs do: [ :s |
			(preds at: s ifAbsent: [ nil ]) ifNotNil: [ :list | list add: ins pc ] ] ].

	backEdges isEmpty ifTrue: [ ^ Set new ].

	loopNodesByHdr := Dictionary new.
	backEdges do: [ :edge |
		| src hdr nodes work |
		src := edge key.
		hdr := edge value.
		nodes := loopNodesByHdr at: hdr ifAbsentPut: [ Set with: hdr ].
		(nodes includes: src) ifFalse: [
			nodes add: src.
			work := OrderedCollection with: src.
			[ work isEmpty ] whileFalse: [
				| cur |
				cur := work removeLast.
				cur = hdr ifFalse: [
					(preds at: cur ifAbsent: [ #(  ) ]) do: [ :p |
						(nodes includes: p) ifFalse: [
							nodes add: p.
							work add: p ] ] ] ] ] ].

	allHdrs := loopNodesByHdr keys asSet.
	innermost := Set new.
	loopNodesByHdr keysAndValuesDo: [ :hdr :nodes |
		(allHdrs anySatisfy: [ :other | other ~= hdr and: [ nodes includes: other ] ])
			ifFalse: [ innermost add: hdr ] ].
	^ innermost
]

{ #category : 'private - loop analysis' }
LLVMAOTSpecializationAndVectorPass >> successorsForInstruction: ins [

	| op depthAt |
	op := ins opcode.
	depthAt := self decoder depthAt.
	(op between: 88 and: 94) ifTrue: [ ^ #(  ) ].
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
		^ (depthAt includesKey: ins jumpTarget)
			  ifTrue: [ { ins jumpTarget } ]
			  ifFalse: [ #(  ) ] ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		| out |
		out := OrderedCollection new.
		(depthAt includesKey: ins nextPc) ifTrue: [ out add: ins nextPc ].
		(depthAt includesKey: ins jumpTarget) ifTrue: [ out add: ins jumpTarget ].
		^ out asArray ].
	^ (depthAt includesKey: ins nextPc)
		  ifTrue: [ { ins nextPc } ]
		  ifFalse: [ #(  ) ]
]

{ #category : 'private - type analysis' }
LLVMAOTSpecializationAndVectorPass >> joinType: aTypeOrNil with: bTypeOrNil [

	(aTypeOrNil isNil or: [ bTypeOrNil isNil or: [ aTypeOrNil ~= bTypeOrNil ] ]) ifTrue: [
		^ nil ].
	^ aTypeOrNil
]

{ #category : 'private - type analysis' }
LLVMAOTSpecializationAndVectorPass >> mergeTypeStateAt: targetPc temps: tOut stack: sOut into: stateAt work: work [

	| curState curT curS changed newT newS lim |
	(self decoder depthAt includesKey: targetPc) ifFalse: [ ^ self ].
	(stateAt includesKey: targetPc) ifFalse: [
		stateAt at: targetPc put: { tOut copy. sOut copy }.
		work add: targetPc.
		^ self ].

	curState := stateAt at: targetPc.
	curT := curState first.
	curS := curState second.
	changed := false.
	newT := curT copy.
	1 to: curT size do: [ :idx |
		| j |
		j := self joinType: (curT at: idx) with: (tOut at: idx).
		j ~= (curT at: idx) ifTrue: [
			newT at: idx put: j.
			changed := true ] ].
	newS := curS copy.
	lim := curS size min: sOut size.
	1 to: lim do: [ :idx |
		| j |
		j := self joinType: (curS at: idx) with: (sOut at: idx).
		j ~= (curS at: idx) ifTrue: [
			newS at: idx put: j.
			changed := true ] ].
	changed ifTrue: [
		stateAt at: targetPc put: { newT. newS }.
		work add: targetPc ]
]

{ #category : 'private - type analysis' }
LLVMAOTSpecializationAndVectorPass >> specialSendResultTypeOp: op rcvrType: rType argTypes: argTypes [

	| aType heapTypes |
	(op = 96 or: [ op = 97 or: [ op = 104 ] ]) ifTrue: [
		aType := argTypes first.
		(rType = 'SmallInteger' and: [ aType = 'SmallInteger' ]) ifTrue: [
			^ 'SmallInteger' ].
		((rType = 'SmallFloat64' and: [ aType = 'SmallFloat64' or: [ aType = 'SmallInteger' ] ])
			or: [ rType = 'SmallInteger' and: [ aType = 'SmallFloat64' ] ]) ifTrue: [
			^ 'SmallFloat64' ].
		^ nil ].
	op = 105 ifTrue: [
		aType := argTypes first.
		((rType = 'SmallFloat64' and: [ aType = 'SmallFloat64' or: [ aType = 'SmallInteger' ] ])
			or: [ rType = 'SmallInteger' and: [ aType = 'SmallFloat64' ] ]) ifTrue: [
			^ 'SmallFloat64' ].
		^ nil ].
	(op = 108 or: [ op = 110 or: [ op = 111 ] ]) ifTrue: [
		(rType = 'SmallInteger' and: [ argTypes first = 'SmallInteger' ]) ifTrue: [
			^ 'SmallInteger' ].
		^ nil ].
	op = 112 ifTrue: [
		(#( 'ByteArray' 'WordArray' ) includes: rType) ifTrue: [ ^ 'SmallInteger' ].
		(#( 'Float32Array' 'Float64Array' ) includes: rType) ifTrue: [ ^ 'SmallFloat64' ].
		^ nil ].
	heapTypes := self class heapSpecTypes.
	op = 113 ifTrue: [
		(heapTypes includes: rType) ifTrue: [ ^ argTypes second ].
		^ nil ].
	op = 114 ifTrue: [
		(heapTypes includes: rType) ifTrue: [ ^ 'SmallInteger' ].
		^ nil ].
	^ nil
]

{ #category : 'private - type analysis' }
LLVMAOTSpecializationAndVectorPass >> stepTypeAnalysisInstruction: ins temps: tOut stack: sOut rcvrType: rcvrType [

	| op |
	op := ins opcode.
	(op between: 0 and: 63) ifTrue: [
		sOut addLast: nil. ^ { ins nextPc } ].
	(op between: 64 and: 75) ifTrue: [
		sOut addLast: (tOut at: op - 64 + 1). ^ { ins nextPc } ].
	op = 76 ifTrue: [
		sOut addLast: rcvrType. ^ { ins nextPc } ].
	(#( 77 78 79 82 226 227 228 233 251 ) includes: op) ifTrue: [
		sOut addLast: nil. ^ { ins nextPc } ].
	(op = 80 or: [ op = 81 or: [ op = 232 ] ]) ifTrue: [
		sOut addLast: 'SmallInteger'. ^ { ins nextPc } ].
	op = 83 ifTrue: [
		sOut addLast: (sOut isEmpty ifTrue: [ nil ] ifFalse: [ sOut last ]).
		^ { ins nextPc } ].
	(op between: 88 and: 92) ifTrue: [ ^ #(  ) ].
	op = 95 ifTrue: [ ^ { ins nextPc } ].
	(op between: 96 and: 127) ifTrue: [
		| na args rT res |
		na := LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1.
		args := Array new: na.
		na to: 1 by: -1 do: [ :idx | args at: idx put: sOut removeLast ].
		rT := sOut removeLast.
		res := self specialSendResultTypeOp: op rcvrType: rT argTypes: args.
		sOut addLast: res.
		^ { ins nextPc } ].
	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		| na args rT res |
		na := ins sendNumArgs.
		args := Array new: na.
		na to: 1 by: -1 do: [ :idx | args at: idx put: sOut removeLast ].
		rT := sOut removeLast.
		res := self
			       knownSendResultTypeForLitIdx: ins sendLiteralIndex
			       nargs: na
			       rcvrType: rT
			       argTypes: args.
		sOut addLast: res.
		^ { ins nextPc } ].
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [ ^ { ins jumpTarget } ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		sOut removeLast.
		^ { ins nextPc. ins jumpTarget } ].
	((op between: 200 and: 207) or: [ #( 216 240 253 ) includes: op ]) ifTrue: [
		sOut removeLast.
		^ { ins nextPc } ].
	(op between: 208 and: 215) ifTrue: [
		tOut at: op - 208 + 1 put: sOut removeLast.
		^ { ins nextPc } ].
	op = 229 ifTrue: [
		sOut addLast: (tOut at: ins operand + 1).
		^ { ins nextPc } ].
	op = 231 ifTrue: [
		ins pushNewArrayPopValues ifTrue: [
			1 to: ins pushNewArrayCount do: [ :ignored | sOut removeLast ] ].
		sOut addLast: nil.
		^ { ins nextPc } ].
	op = 235 ifTrue: [
		1 to: ins sendNumArgs + 1 do: [ :ignored | sOut removeLast ].
		sOut addLast: nil.
		^ { ins nextPc } ].
	op = 242 ifTrue: [
		tOut at: ins operand + 1 put: sOut removeLast.
		^ { ins nextPc } ].
	(op = 243 or: [ op = 252 ]) ifTrue: [ ^ { ins nextPc } ].
	op = 245 ifTrue: [
		tOut at: ins operand + 1 put: (sOut isEmpty ifTrue: [ nil ] ifFalse: [ sOut last ]).
		^ { ins nextPc } ].
	op = 249 ifTrue: [
		1 to: ins closurePopCount do: [ :ignored | sOut removeLast ].
		sOut addLast: nil.
		^ { ins nextPc } ].
	LLVMOrcUnsupportedMethod
		signalFor: self method
		reason: 'Unsupported opcode ' , op asString , ' during specialization type analysis'
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> classIndexOffsetForType: typeStr [

	| l |
	l := self targetLayout.
	typeStr = 'Array' ifTrue: [ ^ l offAotArrayClassIdx ].
	typeStr = 'ByteArray' ifTrue: [ ^ l offAotByteArrayClassIdx ].
	typeStr = 'ByteString' ifTrue: [ ^ l offAotByteStringClassIdx ].
	typeStr = 'Float32Array' ifTrue: [ ^ l offAotFloat32ArrayClassIdx ].
	typeStr = 'Float64Array' ifTrue: [ ^ l offAotFloat64ArrayClassIdx ].
	typeStr = 'WordArray' ifTrue: [ ^ l offAotWordArrayClassIdx ].
	self error: 'Unsupported specialized heap type: ' , typeStr
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitAfterReloadJumpTo: targetPc depth: curDepth loopMetadata: loopMetaOrNil preferScalarHeader: preferScalar [
	"Jump after safepoint/back-edge reload into active variant (re-checking static types if specialized) or generic entry."

	| targetBlock checks |
	targetBlock := preferScalar
		               ifTrue: [ self scalarLoopTargetBlockForPc: targetPc ]
		               ifFalse: [ self pcEntryBlocks at: targetPc ].
	activeSpecIndex = 0 ifTrue: [
		^ self builder br: targetBlock loopMetadata: loopMetaOrNil ].

	checks := self stateChecksForPc: targetPc maxStack: curDepth.
	checks isEmpty ifTrue: [
		^ self builder br: targetBlock loopMetadata: loopMetaOrNil ].

	self
		emitTypeCheckSequence: checks
		passBlock: targetBlock
		failBlock: (genericPcEntryBlocks at: targetPc)
		loopMetadata: loopMetaOrNil
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitEntryGuardChainVariantStarts: variantStartBlocks genericStart: genericStartBlock [
	"Emit normal_entry specialization guard chain: spec_chk_1 -> ... -> pc_0_entry."

	| firstChk |
	specializations isEmpty ifTrue: [
		^ self builder br: genericStartBlock ].

	firstChk := self function appendBlock: 'spec_chk_1'.
	self builder br: firstChk.
	self
		emitGuardChainChecksStartingAt: firstChk
		blockPrefix: 'spec_chk_'
		pc: 0
		maxStack: 0
		variantTargets: variantStartBlocks
		genericTarget: genericStartBlock
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitGuardChainChecksStartingAt: firstBlock blockPrefix: prefixStr pc: aPc maxStack: maxStackDepth variantTargets: variantTargetBlocks genericTarget: genericTargetBlock [

	| curChk |
	curChk := firstBlock.
	1 to: specializations size do: [ :idx |
		| isLast failBlk checks |
		isLast := idx = specializations size.
		failBlk := isLast
			           ifTrue: [ genericTargetBlock ]
			           ifFalse: [ self function appendBlock: prefixStr , (idx + 1) asString ].
		self builder positionAtEnd: curChk.
		checks := self
			          checksForSpecMap: (specTypesByPcList at: idx)
			          pc: aPc
			          maxStack: maxStackDepth.
		self
			emitTypeCheckSequence: checks
			passBlock: (variantTargetBlocks at: idx)
			failBlock: failBlk
			loopMetadata: nil.
		curChk := failBlk ]
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitHeapTypeCheckValue: val type: typeName passBlock: passBlk failBlock: failBlk loopMetadata: loopMetaOrNil [

	| b tag isPtr hdrBlk ptr hdr32 notFwd ci expCiOff expCi ciMatch ok |
	b := self builder.
	tag := b and: val and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask).
	isPtr := b icmp: #eq lhs: tag rhs: (LLVMValue i64: 0).
	hdrBlk := self function appendBlock: 'thdr'.
	b condBr: isPtr then: hdrBlk else: failBlk.

	b positionAtEnd: hdrBlk.
	ptr := b intToPtr: val type: LLVMType ptr.
	b assumeSpurObjectPtr: ptr.
	hdr32 := b load: LLVMType i32 from: ptr align: 8 tbaa: self module tbaaSpurHeaderId.
	notFwd := b
		          icmp: #ne
		          lhs: (b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurFwdMask))
		          rhs: (LLVMValue i32: 0).
	ci := b and: hdr32 and: (LLVMValue i32: LLVMAOTFrameModel spurClassIndexMask).
	expCiOff := self classIndexOffsetForType: typeName.
	expCi := b
		         load: LLVMType i32
		         from: (b gepI8: self vmArg offset: expCiOff)
		         align: 4
		         tbaa: self module tbaaVmHotStateId.
	ciMatch := b icmp: #eq lhs: ci rhs: expCi.
	ok := b and: notFwd and: ciMatch.

	typeName = 'WordArray' ifTrue: [
		^ self
			  emitWordArrayGuardBranchOk: ok
			  notFwd: notFwd
			  ci: ci
			  expectedCi: expCi
			  passBlock: passBlk
			  failBlock: failBlk
			  loopMetadata: loopMetaOrNil ].

	loopMetaOrNil
		ifNil: [ b condBr: ok then: passBlk else: failBlk ]
		ifNotNil: [
			| okBlk |
			okBlk := self function appendBlock: 'tpass'.
			b condBr: ok then: okBlk else: failBlk.
			b positionAtEnd: okBlk.
			b br: passBlk loopMetadata: loopMetaOrNil ]
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitOSRGuardChainForPc: opc depth: od variantTargets: variantTargets genericTarget: genericTarget [

	| firstChk |
	specializations isEmpty ifTrue: [
		^ self builder br: genericTarget ].

	firstChk := self function appendBlock: 'osr_spec_chk_' , opc asString , '_1'.
	self builder br: firstChk.
	self
		emitGuardChainChecksStartingAt: firstChk
		blockPrefix: 'osr_spec_chk_' , opc asString , '_'
		pc: opc
		maxStack: od
		variantTargets: variantTargets
		genericTarget: genericTarget
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitSingleTypeCheckSlot: slotPtr type: typeName passBlock: passBlk failBlock: failBlk loopMetadata: loopMetaOrNil [

	| b val |
	b := self builder.
	val := b load: LLVMType i64 from: slotPtr align: 8.
	typeName = 'SmallInteger' ifTrue: [
		| smi |
		smi := b icmp: #ne lhs: (b and: val and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
		^ b condBr: smi then: passBlk else: failBlk loopMetadata: loopMetaOrNil ].
	typeName = 'SmallFloat64' ifTrue: [
		| sf |
		sf := b
			      icmp: #eq
			      lhs: (b and: val and: (LLVMValue i64: LLVMAOTFrameModel spurTagMask))
			      rhs: (LLVMValue i64: LLVMAOTFrameModel spurSmallFloatTag).
		^ b condBr: sf then: passBlk else: failBlk loopMetadata: loopMetaOrNil ].
	self
		emitHeapTypeCheckValue: val
		type: typeName
		passBlock: passBlk
		failBlock: failBlk
		loopMetadata: loopMetaOrNil
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitTypeCheckSequence: checks passBlock: passBlk failBlock: failBlk loopMetadata: loopMetaOrNil [

	checks isEmpty ifTrue: [
		^ self builder br: passBlk loopMetadata: loopMetaOrNil ].

	checks withIndexDo: [ :pair :idx |
		| isLast nxtBlk meta |
		isLast := idx = checks size.
		nxtBlk := isLast
			          ifTrue: [ passBlk ]
			          ifFalse: [ self function appendBlock: 'tchk' ].
		meta := isLast
			        ifTrue: [ loopMetaOrNil ]
			        ifFalse: [ nil ].
		self
			emitSingleTypeCheckSlot: pair first
			type: pair second
			passBlock: nxtBlk
			failBlock: failBlk
			loopMetadata: meta.
		isLast ifFalse: [ self builder positionAtEnd: nxtBlk ] ]
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> emitWordArrayGuardBranchOk: ok notFwd: notFwd ci: ci expectedCi: expCi passBlock: passBlk failBlock: failBlk loopMetadata: loopMetaOrNil [

	| b missBlk adoptBlk passTramp isUnres adopted adoptOk targetOkBlk |
	b := self builder.
	missBlk := self function appendBlock: 'twmiss'.
	adoptBlk := self function appendBlock: 'twadopt'.
	targetOkBlk := loopMetaOrNil
		               ifNil: [ passBlk ]
		               ifNotNil: [
			               passTramp := self function appendBlock: 'twok'.
			               passTramp ].

	b condBr: ok then: targetOkBlk else: missBlk.

	b positionAtEnd: missBlk.
	isUnres := b
		           and: notFwd
		           and: (b icmp: #eq lhs: expCi rhs: (LLVMValue i32: -1)).
	b condBr: isUnres then: adoptBlk else: failBlk.

	b positionAtEnd: adoptBlk.
	LLVMAOTRuntimeABI declareTryAdoptWordCiOn: self module.
	adopted := b
		           call: 'llvmir_aot_try_adopt_word_ci'
		           returnType: LLVMType i32
		           args: { self vmArg. ci }
		           name: 'twad'.
	adoptOk := b icmp: #eq lhs: ci rhs: adopted.
	b condBr: adoptOk then: targetOkBlk else: failBlk.

	loopMetaOrNil ifNotNil: [
		b positionAtEnd: targetOkBlk.
		b br: passBlk loopMetadata: loopMetaOrNil ]
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> postSafepointNextBlockAtPc: nextPc depth: outDepth [
	"Return continuation block after a safepoint inside the current variant, inserting type re-check if specialized."

	| targetBlk checks savedBlk rechkBlk |
	targetBlk := self pcEntryBlocks at: nextPc.
	activeSpecIndex = 0 ifTrue: [ ^ targetBlk ].
	checks := self stateChecksForPc: nextPc maxStack: outDepth.
	checks isEmpty ifTrue: [ ^ targetBlk ].

	savedBlk := self builder currentBlock.
	rechkBlk := self function appendBlock:
		            (self labelPrefixForIndex: activeSpecIndex) , 'rechk_' , nextPc asString.
	self builder positionAtEnd: rechkBlk.
	self
		emitTypeCheckSequence: checks
		passBlock: targetBlk
		failBlock: (genericPcEntryBlocks at: nextPc)
		loopMetadata: nil.
	self builder positionAtEnd: savedBlk.
	^ rechkBlk
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> checksForSpecMap: specMap pc: targetPc maxStack: maxStackDepth [

	| st rcvrT tempsT stackT checks lim |
	st := specMap at: targetPc ifAbsent: [ ^ #(  ) ].
	checks := OrderedCollection new.
	rcvrT := st first.
	rcvrT ifNotNil: [ checks add: { self rcvrSlot. rcvrT } ].
	tempsT := st second.
	1 to: tempsT size do: [ :i |
		(tempsT at: i) ifNotNil: [ :t |
			checks add: { self tempSlotAt: i - 1. t } ] ].
	stackT := st third.
	lim := stackT size min: maxStackDepth.
	1 to: lim do: [ :s |
		(stackT at: s) ifNotNil: [ :t |
			checks add: { self stackSlotAt: s. t } ] ].
	^ checks asArray
]

{ #category : 'type guards' }
LLVMAOTSpecializationAndVectorPass >> stateChecksForPc: targetPc maxStack: maxStackDepth [

	activeSpecStates ifNil: [ ^ #(  ) ].
	^ self checksForSpecMap: activeSpecStates pc: targetPc maxStack: maxStackDepth
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> collectBackEdgesTargeting: hdrPc [

	| backSrcs |
	backSrcs := OrderedCollection new.
	self decoder reachableInstructions do: [ :ins |
		(ins opcode = 237 and: [
			 ins isBackwardJump and: [ ins jumpTarget = hdrPc ] ]) ifTrue: [
			backSrcs add: ins pc ] ].
	^ backSrcs
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> collectNaturalLoopNodesForHeader: hdrPc latchPc: latchJmpPc preds: preds [

	| loopNodes work |
	loopNodes := Set with: hdrPc with: latchJmpPc.
	work := OrderedCollection with: latchJmpPc.
	[ work isEmpty ] whileFalse: [
		| cur |
		cur := work removeLast.
		cur = hdrPc ifFalse: [
			(preds at: cur ifAbsent: [ #(  ) ]) do: [ :p |
				(loopNodes includes: p) ifFalse: [
					loopNodes add: p.
					work add: p ] ] ] ].
	^ loopNodes
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> combineIntervalsAdd: iv1 with: iv2 [

	| lo hi |
	(iv1 isNil or: [ iv2 isNil ]) ifTrue: [ ^ nil ].
	lo := iv1 first + iv2 first.
	hi := iv1 second + iv2 second.
	(lo < self class smi61Min or: [ hi > self class smi61Max ]) ifTrue: [ ^ nil ].
	^ { lo. hi }
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> combineIntervalsAnd: iv1 with: iv2 [

	(iv1 notNil and: [ iv2 notNil and: [ iv1 first >= 0 and: [ iv2 first >= 0 ] ] ]) ifTrue: [
		^ { 0. (iv1 second min: iv2 second) } ].
	(iv2 notNil and: [ iv2 first >= 0 ]) ifTrue: [ ^ { 0. iv2 second } ].
	(iv1 notNil and: [ iv1 first >= 0 ]) ifTrue: [ ^ { 0. iv1 second } ].
	^ nil
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> combineIntervalsOrXor: iv1 with: iv2 isOr: isOrBool [

	| bits hi lo |
	(iv1 notNil and: [ iv2 notNil and: [ iv1 first >= 0 and: [ iv2 first >= 0 ] ] ]) ifFalse: [
		^ nil ].
	bits := iv1 second highBit max: iv2 second highBit.
	hi := bits > 0
		      ifTrue: [ (1 bitShift: bits) - 1 ]
		      ifFalse: [ 0 ].
	hi <= self class smi61Max ifFalse: [ ^ nil ].
	lo := isOrBool
		      ifTrue: [ iv1 first max: iv2 first ]
		      ifFalse: [ 0 ].
	^ { lo. hi }
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> combineIntervalsSub: iv1 with: iv2 [

	| lo hi |
	(iv1 isNil or: [ iv2 isNil ]) ifTrue: [ ^ nil ].
	lo := iv1 first - iv2 second.
	hi := iv1 second - iv2 first.
	(lo < self class smi61Min or: [ hi > self class smi61Max ]) ifTrue: [ ^ nil ].
	^ { lo. hi }
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> computeLiveTempsAt: startPc [

	| byPc reachable work useAt defAt liveIn changed |
	byPc := self decoder byPc.
	reachable := Set new.
	work := OrderedCollection with: startPc.
	[ work isEmpty ] whileFalse: [
		| p |
		p := work removeLast.
		((reachable includes: p) not and: [ byPc includesKey: p ]) ifTrue: [
			reachable add: p.
			(self successorsForInstruction: (byPc at: p)) do: [ :s |
				(reachable includes: s) ifFalse: [ work add: s ] ] ] ].

	useAt := Dictionary new.
	defAt := Dictionary new.
	reachable do: [ :p |
		| ins u d pt dt |
		ins := byPc at: p.
		u := Set new.
		d := Set new.
		pt := self decodePushTemp: ins.
		pt
			ifNotNil: [ u add: pt ]
			ifNil: [
				(ins opcode between: 251 and: 253) ifTrue: [
					u add: ins remoteTempVectorIndex ] ].
		dt := self decodePopStoreTemp: ins.
		dt
			ifNotNil: [ d add: dt ]
			ifNil: [
				ins opcode = 245 ifTrue: [ d add: ins operand ] ].
		useAt at: p put: u.
		defAt at: p put: d ].

	liveIn := Dictionary new.
	reachable do: [ :p | liveIn at: p put: Set new ].
	changed := true.
	[ changed ] whileTrue: [
		changed := false.
		reachable do: [ :p |
			| outS newIn |
			outS := Set new.
			(self successorsForInstruction: (byPc at: p)) do: [ :s |
				(liveIn at: s ifAbsent: [ nil ]) ifNotNil: [ :sIn | outS addAll: sIn ] ].
			newIn := (useAt at: p) copy.
			outS do: [ :t | ((defAt at: p) includes: t) ifFalse: [ newIn add: t ] ].
			newIn ~= (liveIn at: p) ifTrue: [
				liveIn at: p put: newIn.
				changed := true ] ] ].
	^ liveIn at: startPc ifAbsent: [ Set new ]
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> decodePopStoreTemp: ins [

	| op |
	op := ins opcode.
	(op between: 208 and: 215) ifTrue: [ ^ op - 208 ].
	op = 242 ifTrue: [ ^ ins operand ].
	^ nil
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> decodePushConstInt: ins [

	| op |
	op := ins opcode.
	op = 80 ifTrue: [ ^ 0 ].
	op = 81 ifTrue: [ ^ 1 ].
	op = 232 ifTrue: [
		^ ins operand + (ins hasExtB
			   ifTrue: [ ins extB bitShift: 8 ]
			   ifFalse: [ 0 ]) ].
	^ nil
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> decodePushLit: ins [

	| op |
	op := ins opcode.
	(op between: 32 and: 63) ifTrue: [ ^ op - 32 ].
	op = 228 ifTrue: [ ^ ins literalIndex ].
	^ nil
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> decodePushTemp: ins [

	| op |
	op := ins opcode.
	(op between: 64 and: 75) ifTrue: [ ^ op - 64 ].
	op = 229 ifTrue: [ ^ ins operand ].
	^ nil
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> isJumpFalseInstruction: ins [

	| op |
	op := ins opcode.
	^ (op between: 192 and: 199) or: [ op = 239 ]
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> isSlotTypeSpecAtHdr: hdrPc ref: refStr [

	| st |
	st := activeSpecStates at: hdrPc ifAbsent: [ ^ nil ].
	refStr = 'rcvr' ifTrue: [ ^ st first ].
	(refStr beginsWith: 'tmp_') ifTrue: [
		| ti |
		ti := (refStr copyFrom: 5 to: refStr size) asInteger.
		^ st second at: ti + 1 ].
	^ nil
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> matchHeaderInPlan: hdrPc loopNodes: loopNodes preds: preds [

	| byPc ins0 ivTemp ins1 hdrNodes afterLimPc limKind limArg insCmp insExitJ exitPc bodyStartPc |
	byPc := self decoder byPc.
	ins0 := byPc at: hdrPc.
	ivTemp := self decodePushTemp: ins0.
	ivTemp ifNil: [ ^ nil ].

	ins1 := byPc at: ins0 nextPc ifAbsent: [ ^ nil ].
	(loopNodes includes: ins1 pc) ifFalse: [ ^ nil ].
	hdrNodes := Set with: ins0 pc with: ins1 pc.

	(self
		 parseLoopLimitFrom: ins1
		 hdrPc: hdrPc
		 ivTemp: ivTemp
		 hdrNodes: hdrNodes)
		ifNil: [ ^ nil ]
		ifNotNil: [ :limInfo |
			limKind := limInfo first.
			limArg := limInfo second.
			afterLimPc := limInfo third ].

	insCmp := byPc at: afterLimPc ifAbsent: [ ^ nil ].
	((loopNodes includes: insCmp pc) and: [
		 insCmp opcode = 98 or: [ insCmp opcode = 100 ] ]) ifFalse: [ ^ nil ].
	hdrNodes add: insCmp pc.

	insExitJ := byPc at: insCmp nextPc ifAbsent: [ ^ nil ].
	((loopNodes includes: insExitJ pc) and: [
		 self isJumpFalseInstruction: insExitJ ]) ifFalse: [ ^ nil ].
	hdrNodes add: insExitJ pc.

	exitPc := insExitJ jumpTarget.
	bodyStartPc := insExitJ nextPc.
	((loopNodes includes: exitPc) or: [ (loopNodes includes: bodyStartPc) not ]) ifTrue: [
		^ nil ].

	hdrNodes do: [ :hpc |
		hpc ~= hdrPc ifTrue: [
			((preds at: hpc ifAbsent: [ #(  ) ]) anySatisfy: [ :p |
				 (hdrNodes includes: p) not ]) ifTrue: [ ^ nil ] ] ].

	loopNodes do: [ :p |
		| insP |
		insP := byPc at: p.
		(insP opcode between: 88 and: 94) ifTrue: [ ^ nil ].
		(self successorsForInstruction: insP) do: [ :s |
			(loopNodes includes: s) ifFalse: [
				(p = insExitJ pc and: [ s = exitPc ]) ifFalse: [ ^ nil ] ] ] ].

	^ Dictionary new
		  at: #ivTemp put: ivTemp;
		  at: #limKind put: limKind;
		  at: #limArg put: limArg;
		  at: #isLe put: (insCmp opcode = 100);
		  at: #hdrNodes put: hdrNodes;
		  at: #exitPc put: exitPc;
		  at: #bodyStartPc put: bodyStartPc;
		  yourself
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> matchLatchFrom: latchJmpPc ivTemp: ivTemp loopNodes: loopNodes preds: preds [

	| byPc singlePred l3Pc l2Pc l1Pc l0Pc |
	byPc := self decoder byPc.
	singlePred := [ :pc |
	              | ps |
	              ps := (preds at: pc ifAbsent: [ #(  ) ]) select: [ :p |
		                    loopNodes includes: p ].
	              ps size = 1
		              ifTrue: [ ps first ]
		              ifFalse: [ nil ] ].

	l3Pc := singlePred value: latchJmpPc.
	(l3Pc isNil or: [ (self decodePopStoreTemp: (byPc at: l3Pc)) ~= ivTemp ]) ifTrue: [
		^ nil ].
	l2Pc := singlePred value: l3Pc.
	(l2Pc isNil or: [ (byPc at: l2Pc) opcode ~= 96 ]) ifTrue: [ ^ nil ].
	l1Pc := singlePred value: l2Pc.
	(l1Pc isNil or: [ (byPc at: l1Pc) opcode ~= 81 ]) ifTrue: [ ^ nil ].
	l0Pc := singlePred value: l1Pc.
	(l0Pc isNil or: [ (self decodePushTemp: (byPc at: l0Pc)) ~= ivTemp ]) ifTrue: [
		^ nil ].

	^ {
		  l0Pc.
		  (Set withAll: { l0Pc. l1Pc. l2Pc. l3Pc. latchJmpPc }) }
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> matchVectorizableLoopAt: hdrPc [
	"Statically match a single-latch, single-exit innermost loop eligible for strip-mined vectorization."

	| depthAt byPc preds backSrcs latchJmpPc loopNodes hdrMatch latchInfo latchStartPc latchNodes bodyNodes scanRes |
	byPc := self decoder byPc.
	depthAt := self decoder depthAt.
	((byPc includesKey: hdrPc) and: [
		 (depthAt includesKey: hdrPc) and: [ activeSpecStates includesKey: hdrPc ] ])
		ifFalse: [ ^ nil ].

	preds := Dictionary new.
	self decoder reachablePCs do: [ :pc | preds at: pc put: OrderedCollection new ].
	self decoder reachableInstructions do: [ :ins |
		(self successorsForInstruction: ins) do: [ :s |
			(preds at: s ifAbsent: [ nil ]) ifNotNil: [ :list | list add: ins pc ] ] ].

	backSrcs := self collectBackEdgesTargeting: hdrPc.
	backSrcs size = 1 ifFalse: [ ^ nil ].
	latchJmpPc := backSrcs first.

	loopNodes := self collectNaturalLoopNodesForHeader: hdrPc latchPc: latchJmpPc preds: preds.
	hdrMatch := self matchHeaderInPlan: hdrPc loopNodes: loopNodes preds: preds.
	hdrMatch ifNil: [ ^ nil ].

	latchInfo := self
		             matchLatchFrom: latchJmpPc
		             ivTemp: (hdrMatch at: #ivTemp)
		             loopNodes: loopNodes
		             preds: preds.
	latchInfo ifNil: [ ^ nil ].
	latchStartPc := latchInfo first.
	latchNodes := latchInfo second.
	(latchNodes anySatisfy: [ :n | (hdrMatch at: #hdrNodes) includes: n ]) ifTrue: [ ^ nil ].

	bodyNodes := loopNodes reject: [ :n |
		             ((hdrMatch at: #hdrNodes) includes: n) or: [ latchNodes includes: n ] ].
	(bodyNodes includes: (hdrMatch at: #bodyStartPc)) ifFalse: [ ^ nil ].

	scanRes := self
		           scanBodyNodes: bodyNodes
		           latchStartPc: latchStartPc
		           ivTemp: (hdrMatch at: #ivTemp)
		           limKind: (hdrMatch at: #limKind)
		           limArg: (hdrMatch at: #limArg).
	scanRes ifNil: [ ^ nil ].

	vexprCount := 0.
	^ self
		  verifyAndBuildVectorPlanForHdr: hdrPc
		  hdrMatch: hdrMatch
		  latchStartPc: latchStartPc
		  bodyNodes: bodyNodes
		  bodySuccs: scanRes first
		  writtenTemps: scanRes second
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> parseLoopLimitFrom: ins1 hdrPc: hdrPc ivTemp: ivTemp hdrNodes: hdrNodes [

	| byPc limT limC limL |
	byPc := self decoder byPc.
	limT := self decodePushTemp: ins1.
	limC := self decodePushConstInt: ins1.
	limL := self decodePushLit: ins1.

	limT ifNotNil: [
		| insMaybeSz |
		insMaybeSz := byPc at: ins1 nextPc ifAbsent: [ nil ].
		(insMaybeSz notNil and: [ insMaybeSz opcode = 114 ])
			ifTrue: [
				| aref atype |
				aref := 'tmp_' , limT asString.
				atype := self isSlotTypeSpecAtHdr: hdrPc ref: aref.
				(self class vectorArrayTypes includes: atype) ifFalse: [ ^ nil ].
				hdrNodes add: insMaybeSz pc.
				^ { 'size'. { aref. atype }. insMaybeSz nextPc } ]
			ifFalse: [
				limT = ivTemp ifTrue: [ ^ nil ].
				^ { 'temp'. limT. ins1 nextPc } ] ].

	ins1 opcode = 76 ifTrue: [
		| insMaybeSz atype |
		insMaybeSz := byPc at: ins1 nextPc ifAbsent: [ nil ].
		(insMaybeSz isNil or: [ insMaybeSz opcode ~= 114 ]) ifTrue: [ ^ nil ].
		atype := self isSlotTypeSpecAtHdr: hdrPc ref: 'rcvr'.
		(self class vectorArrayTypes includes: atype) ifFalse: [ ^ nil ].
		hdrNodes add: insMaybeSz pc.
		^ { 'size'. { 'rcvr'. atype }. insMaybeSz nextPc } ].

	limC ifNotNil: [ ^ { 'const'. limC. ins1 nextPc } ].
	limL ifNotNil: [ ^ { 'lit'. limL. ins1 nextPc } ].
	^ nil
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> scanBodyNodes: bodyNodes latchStartPc: latchStartPc ivTemp: ivTemp limKind: limKind limArg: limArg [

	| byPc bodyWrittenTemps allowedSpecialOps bodySuccs color dfsFn |
	byPc := self decoder byPc.
	bodyWrittenTemps := Set new.
	allowedSpecialOps := #( 96 97 98 99 100 101 102 103 104 105 108 110 111 112 113 114 118 120 ).

	bodyNodes do: [ :p |
		| ins op |
		ins := byPc at: p.
		op := ins opcode.
		(((op between: 32 and: 75)
			or: [ (#( 76 77 78 79 80 81 83 95 216 228 229 232 ) includes: op)
			or: [ (allowedSpecialOps includes: op)
			or: [ (op between: 144 and: 159)
			or: [ (op between: 176 and: 199) or: [ #( 237 238 239 ) includes: op ] ] ] ] ]) not) ifTrue: [
			op = 234
				ifTrue: [ ins sendNumArgs = 1 ifFalse: [ ^ nil ] ]
				ifFalse: [
					((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ])
						ifTrue: [
							| ti |
							ti := (op between: 208 and: 215)
								      ifTrue: [ op - 208 ]
								      ifFalse: [ ins operand ].
							ti = ivTemp ifTrue: [ ^ nil ].
							(limKind = 'temp' and: [ ti = limArg ]) ifTrue: [ ^ nil ].
							"`i <= a size` reads `a` again on every iteration, but the preheader reads its size once."
							(limKind = 'size' and: [ limArg first = ('tmp_' , ti asString) ]) ifTrue: [ ^ nil ].
							bodyWrittenTemps add: ti ]
						ifFalse: [ ^ nil ] ] ] ].

	bodySuccs := Dictionary new.
	bodyNodes do: [ :p |
		| ss |
		ss := self successorsForInstruction: (byPc at: p).
		ss isEmpty ifTrue: [ ^ nil ].
		(ss allSatisfy: [ :s | (bodyNodes includes: s) or: [ s = latchStartPc ] ]) ifFalse: [ ^ nil ].
		bodySuccs at: p put: ss ].

	color := Dictionary new.
	dfsFn := nil.
	dfsFn := [ :u |
	         u = latchStartPc ifTrue: [ true ] ifFalse: [
		         | c |
		         c := color at: u ifAbsent: [ 0 ].
		         c = 1 ifTrue: [ false ] ifFalse: [
			         c = 2 ifTrue: [ true ] ifFalse: [
				         color at: u put: 1.
				         ((bodySuccs at: u ifAbsent: [ #(  ) ]) allSatisfy: [ :v | dfsFn value: v ])
					         ifFalse: [ false ]
					         ifTrue: [ color at: u put: 2. true ] ] ] ] ].
	(dfsFn value: (bodyNodes min)) ifFalse: [ ^ nil ]. "ensure DAG from all nodes"
	(bodyNodes allSatisfy: [ :n | dfsFn value: n ]) ifFalse: [ ^ nil ].

	^ { bodySuccs. bodyWrittenTemps }
]

{ #category : 'private - vec matching' }
LLVMAOTSpecializationAndVectorPass >> verifyAndBuildVectorPlanForHdr: hdrPc hdrMatch: hdrMatch latchStartPc: latchStartPc bodyNodes: bodyNodes bodySuccs: bodySuccs writtenTemps: writtenTemps [

	| hdrDepth ctx initStk initEnv res endStk endEnv liveAtExit reductions |
	hdrDepth := self decoder depthAtPc: hdrPc.
	ctx := self
		       newVecAnalysisCtxHdrPc: hdrPc
		       hdrMatch: hdrMatch
		       latchStartPc: latchStartPc
		       bodyNodes: bodyNodes
		       bodySuccs: bodySuccs
		       writtenTemps: writtenTemps.

	initStk := ((0 to: hdrDepth - 1) collect: [ :s |
		            self vexprOp: 'outer_stk' kind: 'nil' args: { s } ]) asOrderedCollection.
	initEnv := (ctx at: #initEnv) asOrderedCollection.
	res := self
		       symExecFrom: (hdrMatch at: #bodyStartPc)
		       stop: latchStartPc
		       stk: initStk
		       env: initEnv
		       allowStores: true
		       depth: 0
		       ctx: ctx.
	res ifNil: [ ^ nil ].
	endStk := res first.
	endEnv := res second.
	endStk size = hdrDepth ifFalse: [ ^ nil ].
	((ctx at: #allArrays) isEmpty or: [
		 (ctx at: #stores) isEmpty and: [ writtenTemps isEmpty ] ]) ifTrue: [ ^ nil ].

	liveAtExit := self computeLiveTempsAt: (hdrMatch at: #exitPc).
	reductions := OrderedCollection new.
	writtenTemps asSortedCollection do: [ :ti |
		| finalE |
		finalE := endEnv at: ti + 1.
		(self hasAccRefInVExpr: finalE)
			ifTrue: [
				| red rop deltaE |
				red := self extractReductionForTemp: ti expr: finalE.
				red ifNil: [ ^ nil ].
				rop := red first.
				deltaE := red second.
				(rop = 'add' and: [ (deltaE at: #interval) isNil ]) ifTrue: [ ^ nil ].
				(rop = 'fadd' and: [ (ctx at: #stores) isNotEmpty ]) ifTrue: [ ^ nil ].
				reductions add: { ti. rop. deltaE. (deltaE at: #interval). (red size >= 3 and: [ red third == true ]) } ]
			ifFalse: [
				(liveAtExit includes: ti) ifTrue: [ ^ nil ] ] ].

	((ctx at: #stores) isEmpty and: [ reductions isEmpty ]) ifTrue: [ ^ nil ].
	^ Dictionary new
		  at: #hdrPc put: hdrPc;
		  at: #exitPc put: (hdrMatch at: #exitPc);
		  at: #hdrDepth put: hdrDepth;
		  at: #ivTemp put: (hdrMatch at: #ivTemp);
		  at: #limKind put: (hdrMatch at: #limKind);
		  at: #limArg put: (hdrMatch at: #limArg);
		  at: #isLe put: (hdrMatch at: #isLe);
		  at: #allArrays put: (ctx at: #allArrays);
		  at: #indexedArrays put: (ctx at: #indexedArrays);
		  at: #writtenArrays put: (ctx at: #writtenArrays);
		  at: #stores put: (ctx at: #stores) asArray;
		  at: #reductions put: reductions asArray;
		  at: #invRoles put: (ctx at: #invRoles);
		  at: #invIntBounds put: (ctx at: #invIntBounds);
		  at: #invDivisors put: (ctx at: #invDivisors);
		  at: #bitxorLits put: (ctx at: #bitxorLits);
		  at: #bitshiftLits put: (ctx at: #bitshiftLits);
		  yourself
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> reachFrom: nodePc ctx: ctx [

	| cache bodySuccs latchStart res |
	cache := ctx at: #reachCache.
	(cache at: nodePc ifAbsent: [ nil ]) ifNotNil: [ :r | ^ r ].
	latchStart := ctx at: #latchStartPc.
	nodePc = latchStart ifTrue: [
		| s |
		s := Set with: latchStart.
		cache at: nodePc put: s.
		^ s ].
	bodySuccs := ctx at: #bodySuccs.
	res := Set with: nodePc.
	(bodySuccs at: nodePc) do: [ :v |
		res addAll: (self reachFrom: v ctx: ctx) ].
	cache at: nodePc put: res.
	^ res
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> newVecAnalysisCtxHdrPc: hdrPc hdrMatch: hdrMatch latchStartPc: latchStartPc bodyNodes: bodyNodes bodySuccs: bodySuccs writtenTemps: writtenTemps [

	| allArrays initEnv rcvrSt rcvrExpr ivTemp |
	allArrays := Dictionary new.
	(hdrMatch at: #limKind) = 'size' ifTrue: [
		| la |
		la := hdrMatch at: #limArg.
		allArrays at: la first put: la second ].

	ivTemp := hdrMatch at: #ivTemp.
	initEnv := (0 to: self numTemps - 1) collect: [ :ti |
		           ti = ivTemp
			           ifTrue: [ self vexprOp: 'iv' kind: 'iv' args: #(  ) ]
			           ifFalse: [
				           (writtenTemps includes: ti)
					           ifTrue: [ self vexprOp: 'acc_ref' kind: 'int' args: { ti } ]
					           ifFalse: [
						           | ref st |
						           ref := 'tmp_' , ti asString.
						           st := self isSlotTypeSpecAtHdr: hdrPc ref: ref.
						           (self class vectorArrayTypes includes: st)
							           ifTrue: [ self vexprOp: 'arr' kind: 'arr' args: { ref. st } ]
							           ifFalse: [
								           self
									           vexprOp: 'inv'
									           kind: 'inv'
									           args: { ref. st }
									           exactFloat: st = 'SmallFloat64'
									           interval: nil ] ] ] ].

	rcvrSt := self isSlotTypeSpecAtHdr: hdrPc ref: 'rcvr'.
	rcvrExpr := (self class vectorArrayTypes includes: rcvrSt)
		            ifTrue: [ self vexprOp: 'arr' kind: 'arr' args: { 'rcvr'. rcvrSt } ]
		            ifFalse: [
			            self
				            vexprOp: 'inv'
				            kind: 'inv'
				            args: { 'rcvr'. rcvrSt }
				            exactFloat: rcvrSt = 'SmallFloat64'
				            interval: nil ].

	^ Dictionary new
		  at: #hdrPc put: hdrPc;
		  at: #hdrDepth put: (self decoder depthAtPc: hdrPc);
		  at: #latchStartPc put: latchStartPc;
		  at: #bodyNodes put: bodyNodes;
		  at: #bodySuccs put: bodySuccs;
		  at: #reachCache put: Dictionary new;
		  at: #initEnv put: initEnv asArray;
		  at: #rcvrExpr put: rcvrExpr;
		  at: #allArrays put: allArrays;
		  at: #indexedArrays put: Set new;
		  at: #writtenArrays put: Set new;
		  at: #stores put: OrderedCollection new;
		  at: #invRoles put: Dictionary new;
		  at: #invIntBounds put: Dictionary new;
		  at: #invDivisors put: Set new;
		  at: #bitxorLits put: Set new;
		  at: #bitshiftLits put: Dictionary new;
		  yourself
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> coerceToExactFloat: expr ctx: ctx [

	| ref st |
	((expr at: #kind) = 'float' and: [ expr at: #exactFloat ]) ifTrue: [ ^ expr ].
	(expr at: #kind) = 'inv' ifTrue: [
		ref := (expr at: #args) first.
		st := (expr at: #args) second.
		(st notNil and: [ st ~= 'SmallFloat64' ]) ifTrue: [ ^ nil ].
		(self requireInvRole: 'float_strict' for: ref ctx: ctx) ifFalse: [ ^ nil ].
		^ self
			  vexprOp: 'inv_float'
			  kind: 'float'
			  args: { ref }
			  exactFloat: true
			  interval: nil ].
	^ nil
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> coerceToFloat: expr ctx: ctx [

	| k |
	k := expr at: #kind.
	k = 'float' ifTrue: [ ^ expr ].
	k = 'inv' ifTrue: [
		| ref st |
		ref := (expr at: #args) first.
		st := (expr at: #args) second.
		(expr at: #exactFloat) ifTrue: [
			(self requireInvRole: 'float_strict' for: ref ctx: ctx) ifFalse: [ ^ nil ].
			^ self vexprOp: 'inv_float' kind: 'float' args: { ref } exactFloat: true interval: nil ].
		(st notNil and: [ st ~= 'SmallFloat64' and: [ st ~= 'SmallInteger' ] ]) ifTrue: [ ^ nil ].
		(self requireInvRole: 'float_arith' for: ref ctx: ctx) ifFalse: [ ^ nil ].
		^ self vexprOp: 'inv_float' kind: 'float' args: { ref } exactFloat: false interval: nil ].
	k = 'int' ifTrue: [
		| iv |
		(expr at: #op) = 'const_int' ifTrue: [
			| v |
			v := (expr at: #args) first.
			(v between: self class f64ExactIntMin and: self class f64ExactIntMax) ifFalse: [ ^ nil ].
			^ self vexprOp: 'const_float' kind: 'float' args: { v asFloat } exactFloat: false interval: nil ].
		iv := expr at: #interval.
		(iv notNil and: [ iv first >= self class f64ExactIntMin and: [ iv second <= self class f64ExactIntMax ] ]) ifTrue: [
			^ self vexprOp: 'sitofp' kind: 'float' args: { expr } exactFloat: false interval: nil ] ].
	^ nil
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> coerceToInt: expr ctx: ctx [

	| k ref st |
	k := expr at: #kind.
	k = 'int' ifTrue: [ ^ expr ].
	k = 'inv' ifTrue: [
		ref := (expr at: #args) first.
		st := (expr at: #args) second.
		(st notNil and: [ st ~= 'SmallInteger' ]) ifTrue: [ ^ nil ].
		(self requireInvRole: 'int' for: ref ctx: ctx) ifFalse: [ ^ nil ].
		^ self
			  vexprOp: 'inv_int'
			  kind: 'int'
			  args: { ref }
			  exactFloat: false
			  interval: ((ctx at: #invIntBounds) at: ref ifAbsent: [ nil ]) ].
	^ nil
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> extractReductionForTemp: accT expr: expr [

	| op |
	op := expr at: #op.
	(op = 'select' and: [ (expr at: #kind) = 'int' ]) ifTrue: [
		| cond tv fv inner rop rdelta ident idE miv rIv |
		cond := (expr at: #args) first.
		tv := (expr at: #args) second.
		fv := (expr at: #args) third.
		((fv at: #op) = 'acc_ref' and: [ (fv at: #args) first = accT ]) ifTrue: [
			inner := self extractReductionForTemp: accT expr: tv.
			inner ifNil: [ ^ nil ].
			rop := inner first.
			rdelta := inner second.
			ident := rop = 'and' ifTrue: [ -1 ] ifFalse: [ 0 ].
			idE := self vexprOp: 'const_int' kind: 'int' args: { ident } exactFloat: false interval: { ident. ident }.
			rIv := rdelta at: #interval.
			miv := rIv ifNotNil: [ { (rIv first min: ident). (rIv second max: ident) } ].
			^ { rop. (self vexprOp: 'select' kind: 'int' args: { cond. rdelta. idE } exactFloat: false interval: miv) } ].
		((tv at: #op) = 'acc_ref' and: [ (tv at: #args) first = accT ]) ifTrue: [
			inner := self extractReductionForTemp: accT expr: fv.
			inner ifNil: [ ^ nil ].
			rop := inner first.
			rdelta := inner second.
			ident := rop = 'and' ifTrue: [ -1 ] ifFalse: [ 0 ].
			idE := self vexprOp: 'const_int' kind: 'int' args: { ident } exactFloat: false interval: { ident. ident }.
			rIv := rdelta at: #interval.
			miv := rIv ifNotNil: [ { (rIv first min: ident). (rIv second max: ident) } ].
			^ { rop. (self vexprOp: 'select' kind: 'int' args: { cond. idE. rdelta } exactFloat: false interval: miv) } ].
		^ nil ].
	(self isFastMathEnabled and: [ op = 'select' and: [ (expr at: #kind) = 'float' ] ]) ifTrue: [
		| cond tv fv inner rdelta negZeroE |
		cond := (expr at: #args) first.
		tv := (expr at: #args) second.
		fv := (expr at: #args) third.
		"Use IEEE-754 -0.0 (0x8000000000000000) as the exact additive identity (-0.0 + -0.0 = -0.0, x + -0.0 = x for all x)."
		negZeroE := self vexprOp: 'const_float_bits' kind: 'float' args: { 16r8000000000000000 } exactFloat: true interval: nil.
		((fv at: #op) = 'acc_ref' and: [ (fv at: #args) first = accT ]) ifTrue: [
			inner := self extractReductionForTemp: accT expr: tv.
			(inner notNil and: [ inner first = 'fadd' ]) ifFalse: [ ^ nil ].
			rdelta := inner second.
			^ { 'fadd'. (self vexprOp: 'select' kind: 'float' args: { cond. rdelta. negZeroE } exactFloat: true interval: nil). true } ].
		((tv at: #op) = 'acc_ref' and: [ (tv at: #args) first = accT ]) ifTrue: [
			inner := self extractReductionForTemp: accT expr: fv.
			(inner notNil and: [ inner first = 'fadd' ]) ifFalse: [ ^ nil ].
			rdelta := inner second.
			^ { 'fadd'. (self vexprOp: 'select' kind: 'float' args: { cond. negZeroE. rdelta } exactFloat: true interval: nil). true } ].
		^ nil ].
	(self isFastMathEnabled and: [ op = 'float_bin' and: [ (expr at: #args) first = 'fadd' ] ]) ifTrue: [
		| lhs rhs |
		lhs := (expr at: #args) second.
		rhs := (expr at: #args) third.
		((lhs at: #op) = 'acc_ref' and: [ (lhs at: #args) first = accT and: [ (self hasAccRefInVExpr: rhs) not ] ])
			ifTrue: [ ^ { 'fadd'. rhs. false } ].
		((rhs at: #op) = 'acc_ref' and: [ (rhs at: #args) first = accT and: [ (self hasAccRefInVExpr: lhs) not ] ])
			ifTrue: [ ^ { 'fadd'. lhs. false } ].
		^ nil ].
	(op = 'int_bin' and: [ #( 'add' 'or' 'and' 'xor' ) includes: (expr at: #args) first ]) ifTrue: [
		| rop lhs rhs |
		rop := (expr at: #args) first.
		lhs := (expr at: #args) second.
		rhs := (expr at: #args) third.
		((lhs at: #op) = 'acc_ref' and: [ (lhs at: #args) first = accT and: [ (self hasAccRefInVExpr: rhs) not ] ])
			ifTrue: [ ^ { rop. rhs } ].
		((rhs at: #op) = 'acc_ref' and: [ (rhs at: #args) first = accT and: [ (self hasAccRefInVExpr: lhs) not ] ])
			ifTrue: [ ^ { rop. lhs } ] ].
	^ nil
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> hasAccRefInVExpr: expr [
	"Computed once in vexprOp:kind:args:exactFloat:interval:, because expressions are shared graphs: a walk visits a shared part again for every path to it."

	^ expr at: #hasAccRef
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> hasTooManyVExprs [

	^ vexprCount > self class vecMaxExprs
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> mergeVExpr: te with: fe cond: cond allowDiscard: allowDiscard ctx: ctx [

	| tk fk |
	te == fe ifTrue: [ ^ te ].
	tk := te at: #kind.
	fk := fe at: #kind.
	(tk = 'nil' and: [ fk = 'nil' ]) ifTrue: [ ^ te ].
	(allowDiscard and: [ tk = 'nil' or: [ tk = 'discard' or: [ fk = 'nil' or: [ fk = 'discard' ] ] ] ]) ifTrue: [
		^ self vexprOp: 'discard' kind: 'discard' args: #(  ) ].
	(tk = 'float' or: [ fk = 'float' or: [ (te at: #exactFloat) or: [ fe at: #exactFloat ] ] ]) ifTrue: [
		| tf ff |
		tf := (self isFastMathEnabled and: [ (te at: #op) = 'acc_ref' ])
			      ifTrue: [ self vexprOp: 'acc_ref' kind: 'float' args: (te at: #args) exactFloat: true interval: nil ]
			      ifFalse: [ self coerceToExactFloat: te ctx: ctx ].
		ff := (self isFastMathEnabled and: [ (fe at: #op) = 'acc_ref' ])
			      ifTrue: [ self vexprOp: 'acc_ref' kind: 'float' args: (fe at: #args) exactFloat: true interval: nil ]
			      ifFalse: [ self coerceToExactFloat: fe ctx: ctx ].
		(tf isNil or: [ ff isNil ]) ifTrue: [ ^ nil ].
		^ self vexprOp: 'select' kind: 'float' args: { cond. tf. ff } exactFloat: true interval: nil ].
	(tk = 'int' or: [ fk = 'int' ]) ifTrue: [
		| tie fie tiv fiv miv |
		tie := self coerceToInt: te ctx: ctx.
		fie := self coerceToInt: fe ctx: ctx.
		(tie isNil or: [ fie isNil ]) ifTrue: [ ^ nil ].
		tiv := tie at: #interval.
		fiv := fie at: #interval.
		miv := (tiv notNil and: [ fiv notNil ])
			       ifTrue: [ { (tiv first min: fiv first). (tiv second max: fiv second) } ]
			       ifFalse: [ nil ].
		^ self vexprOp: 'select' kind: 'int' args: { cond. tie. fie } exactFloat: false interval: miv ].
	(tk = 'bool' and: [ fk = 'bool' ]) ifTrue: [
		^ self vexprOp: 'select' kind: 'bool' args: { cond. te. fe } ].
	^ nil
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> proveStoreIntRange: val lo: reqLo hi: reqHi ctx: ctx [

	| iv op |
	self hasTooManyVExprs ifTrue: [ ^ nil ].
	iv := val at: #interval.
	(iv notNil and: [ iv first >= reqLo and: [ iv second <= reqHi ] ]) ifTrue: [ ^ val ].
	op := val at: #op.
	op = 'inv_int' ifTrue: [
		| ref |
		ref := (val at: #args) first.
		(self tightenInvIntBound: ref lo: reqLo hi: reqHi ctx: ctx) ifFalse: [ ^ nil ].
		^ self vexprOp: 'inv_int' kind: 'int' args: { ref } exactFloat: false interval: { reqLo. reqHi } ].
	(op = 'int_bin' and: [ (val at: #args) first = 'and' ]) ifTrue: [
		| lhs rhs |
		lhs := (val at: #args) second.
		rhs := (val at: #args) third.
		((rhs at: #op) = 'inv_int' and: [ self tightenInvIntBound: (rhs at: #args) first lo: 0 hi: reqHi ctx: ctx ]) ifTrue: [
			| nrhs |
			nrhs := self vexprOp: 'inv_int' kind: 'int' args: { (rhs at: #args) first } exactFloat: false interval: { 0. reqHi }.
			^ self vexprOp: 'int_bin' kind: 'int' args: { 'and'. lhs. nrhs } exactFloat: false interval: { 0. reqHi } ].
		((lhs at: #op) = 'inv_int' and: [ self tightenInvIntBound: (lhs at: #args) first lo: 0 hi: reqHi ctx: ctx ]) ifTrue: [
			| nlhs |
			nlhs := self vexprOp: 'inv_int' kind: 'int' args: { (lhs at: #args) first } exactFloat: false interval: { 0. reqHi }.
			^ self vexprOp: 'int_bin' kind: 'int' args: { 'and'. nlhs. rhs } exactFloat: false interval: { 0. reqHi } ].
		^ nil ].
	(op = 'select' and: [ (val at: #kind) = 'int' ]) ifTrue: [
		| tv fv |
		tv := self proveStoreIntRange: (val at: #args) second lo: reqLo hi: reqHi ctx: ctx.
		tv ifNil: [ ^ nil ].
		fv := self proveStoreIntRange: (val at: #args) third lo: reqLo hi: reqHi ctx: ctx.
		fv ifNil: [ ^ nil ].
		^ self vexprOp: 'select' kind: 'int' args: { (val at: #args) first. tv. fv } exactFloat: false interval: { reqLo. reqHi } ].
	^ nil
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> requireInvRole: role for: ref ctx: ctx [

	| roles cur |
	roles := ctx at: #invRoles.
	cur := roles at: ref ifAbsent: [ nil ].
	cur ifNil: [
		roles at: ref put: role.
		^ true ].
	cur = role ifTrue: [ ^ true ].
	((cur = 'float_arith' and: [ role = 'float_strict' ])
		or: [ cur = 'float_strict' and: [ role = 'float_arith' ] ]) ifTrue: [
		roles at: ref put: 'float_strict'.
		^ true ].
	^ false
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecArithOp: op stk: stk ctx: ctx [

	| hdrDepth rhs lhs hasExactFloat isFloat il ir iop |
	hdrDepth := ctx at: #hdrDepth.
	stk size < (hdrDepth + 2) ifTrue: [ ^ false ].
	rhs := stk removeLast.
	lhs := stk removeLast.
	hasExactFloat := (lhs at: #exactFloat) or: [ rhs at: #exactFloat ].
	isFloat := op = 105
		           ifTrue: [
			           hasExactFloat ifFalse: [ ^ false ].
			           true ]
		           ifFalse: [ hasExactFloat ].
	isFloat ifTrue: [
		| fl fr fop |
		((self hasAccRefInVExpr: lhs) or: [ self hasAccRefInVExpr: rhs ]) ifTrue: [
			(self isFastMathEnabled and: [ op = 96 ]) ifFalse: [ ^ false ].
			((lhs at: #op) = 'acc_ref' and: [ (self hasAccRefInVExpr: rhs) not ])
				ifTrue: [
					fr := self coerceToFloat: rhs ctx: ctx.
					fr ifNil: [ ^ false ].
					fl := self vexprOp: 'acc_ref' kind: 'float' args: (lhs at: #args) exactFloat: true interval: nil ]
				ifFalse: [
					((rhs at: #op) = 'acc_ref' and: [ (self hasAccRefInVExpr: lhs) not ])
						ifTrue: [
							fl := self coerceToFloat: lhs ctx: ctx.
							fl ifNil: [ ^ false ].
							fr := self vexprOp: 'acc_ref' kind: 'float' args: (rhs at: #args) exactFloat: true interval: nil ]
						ifFalse: [ ^ false ] ].
			stk addLast: (self vexprOp: 'float_bin' kind: 'float' args: { 'fadd'. fl. fr } exactFloat: true interval: nil).
			^ true ].
		fl := self coerceToFloat: lhs ctx: ctx.
		fr := self coerceToFloat: rhs ctx: ctx.
		(fl isNil or: [ fr isNil ]) ifTrue: [ ^ false ].
		op = 105 ifTrue: [
			(fr at: #op) = 'const_float'
				ifTrue: [ (fr at: #args) first = 0.0 ifTrue: [ ^ false ] ]
				ifFalse: [
					(fr at: #op) = 'inv_float'
						ifTrue: [ (ctx at: #invDivisors) add: (fr at: #args) first ]
						ifFalse: [ ^ false ] ] ].
		fop := (Dictionary newFrom: { 96 -> 'fadd'. 97 -> 'fsub'. 104 -> 'fmul'. 105 -> 'fdiv' }) at: op.
		stk addLast: (self vexprOp: 'float_bin' kind: 'float' args: { fop. fl. fr } exactFloat: true interval: nil).
		^ true ].

	op = 104 ifTrue: [ ^ false ].
	il := self coerceToInt: lhs ctx: ctx.
	ir := self coerceToInt: rhs ctx: ctx.
	(il isNil or: [ ir isNil ]) ifTrue: [ ^ false ].
	iop := op = 96 ifTrue: [ 'add' ] ifFalse: [ 'sub' ].
	((self hasAccRefInVExpr: il) or: [ self hasAccRefInVExpr: ir ])
		ifTrue: [
			iop = 'add' ifFalse: [ ^ false ].
			stk addLast: (self vexprOp: 'int_bin' kind: 'int' args: { 'add'. il. ir } exactFloat: false interval: nil) ]
		ifFalse: [
			| iv |
			iv := iop = 'add'
				      ifTrue: [ self combineIntervalsAdd: (il at: #interval) with: (ir at: #interval) ]
				      ifFalse: [ self combineIntervalsSub: (il at: #interval) with: (ir at: #interval) ].
			iv ifNil: [ ^ false ].
			stk addLast: (self vexprOp: 'int_bin' kind: 'int' args: { iop. il. ir } exactFloat: false interval: iv) ].
	^ true
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecBitOp: ins stk: stk ctx: ctx [

	| hdrDepth op rhs lhs il ir iop iv |
	hdrDepth := ctx at: #hdrDepth.
	stk size < (hdrDepth + 2) ifTrue: [ ^ false ].
	op := ins opcode.
	rhs := stk removeLast.
	lhs := stk removeLast.
	il := self coerceToInt: lhs ctx: ctx.
	ir := self coerceToInt: rhs ctx: ctx.
	(il isNil or: [ ir isNil ]) ifTrue: [ ^ false ].

	op = 110 ifTrue: [
		iop := 'and'.
		iv := ((self hasAccRefInVExpr: il) or: [ self hasAccRefInVExpr: ir ])
			      ifTrue: [ nil ]
			      ifFalse: [ self combineIntervalsAnd: (il at: #interval) with: (ir at: #interval) ].
		stk addLast: (self vexprOp: 'int_bin' kind: 'int' args: { iop. il. ir } exactFloat: false interval: iv).
		^ true ].
	op = 111 ifTrue: [
		iop := 'or'.
		iv := ((self hasAccRefInVExpr: il) or: [ self hasAccRefInVExpr: ir ])
			      ifTrue: [ nil ]
			      ifFalse: [ self combineIntervalsOrXor: (il at: #interval) with: (ir at: #interval) isOr: true ].
		stk addLast: (self vexprOp: 'int_bin' kind: 'int' args: { iop. il. ir } exactFloat: false interval: iv).
		^ true ].

	(ctx at: #bitxorLits) add: ins sendLiteralIndex.
	iv := ((self hasAccRefInVExpr: il) or: [ self hasAccRefInVExpr: ir ])
		      ifTrue: [ nil ]
		      ifFalse: [ self combineIntervalsOrXor: (il at: #interval) with: (ir at: #interval) isOr: false ].
	stk addLast: (self vexprOp: 'int_bin' kind: 'int' args: { 'xor'. il. ir } exactFloat: false interval: iv).
	^ true
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecBitShiftStk: stk ctx: ctx [

	| hdrDepth rhs lhs il loL hiL |
	hdrDepth := ctx at: #hdrDepth.
	stk size < (hdrDepth + 2) ifTrue: [ ^ false ].
	rhs := stk removeLast.
	lhs := stk removeLast.
	il := self coerceToInt: lhs ctx: ctx.
	(il isNil or: [ (self hasAccRefInVExpr: il) or: [ (il at: #interval) isNil ] ]) ifTrue: [ ^ false ].
	loL := (il at: #interval) first.
	hiL := (il at: #interval) second.

	(rhs at: #op) = 'const_int' ifTrue: [
		| k ivOut |
		k := (rhs at: #args) first.
		(k < -61 or: [ k > 60 ]) ifTrue: [ ^ false ].
		ivOut := k <= 0
			         ifTrue: [ { (loL bitShift: k). (hiL bitShift: k) } ]
			         ifFalse: [
				         | nlo nhi |
				         nlo := loL bitShift: k.
				         nhi := hiL bitShift: k.
				         (nlo < self class smi61Min or: [ nhi > self class smi61Max ]) ifTrue: [ ^ false ].
				         { nlo. nhi } ].
		stk addLast: (self vexprOp: 'int_bin' kind: 'int' args: { 'bitshift'. il. rhs } exactFloat: false interval: ivOut).
		^ true ].

	((rhs at: #kind) = 'inv' and: [ ((rhs at: #args) first) beginsWith: 'lit_' ]) ifTrue: [
		| lref maxAbs maxPos shMap prevSh reqMin reqMax nlo nhi ir |
		lref := (rhs at: #args) first.
		(self requireInvRole: 'int' for: lref ctx: ctx) ifFalse: [ ^ false ].
		maxAbs := loL abs max: hiL abs.
		maxPos := maxAbs > 0 ifTrue: [ (59 - maxAbs highBit) max: 0 ] ifFalse: [ 60 ].
		maxPos := maxPos min: 60.
		shMap := ctx at: #bitshiftLits.
		prevSh := shMap at: lref ifAbsent: [ nil ].
		reqMin := -61.
		reqMax := maxPos.
		prevSh ifNotNil: [
			reqMin := reqMin max: prevSh first.
			reqMax := reqMax min: prevSh second.
			reqMin > reqMax ifTrue: [ ^ false ] ].
		shMap at: lref put: { reqMin. reqMax }.
		nlo := loL < 0 ifTrue: [ loL min: (loL bitShift: reqMax) ] ifFalse: [ 0 ].
		nhi := hiL > 0 ifTrue: [ hiL max: (hiL bitShift: reqMax) ] ifFalse: [ 0 ].
		ir := self vexprOp: 'inv_int' kind: 'int' args: { lref }.
		stk addLast: (self vexprOp: 'int_bin' kind: 'int' args: { 'bitshift'. il. ir } exactFloat: false interval: { nlo. nhi }).
		^ true ].
	^ false
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecBranchDiamond: ins stk: stk env: env depth: diamondDepth ctx: ctx [

	| hdrDepth cond tPc fPc common joinCands joinPc tRes fRes tStk tEnv fStk fEnv newStk newEnv |
	hdrDepth := ctx at: #hdrDepth.
	(diamondDepth >= 4 or: [ stk size <= hdrDepth ]) ifTrue: [ ^ nil ].
	cond := stk removeLast.
	((cond at: #kind) = 'bool' and: [ (self hasAccRefInVExpr: cond) not ]) ifFalse: [ ^ nil ].

	(self isJumpFalseInstruction: ins)
		ifTrue: [ tPc := ins nextPc. fPc := ins jumpTarget ]
		ifFalse: [ tPc := ins jumpTarget. fPc := ins nextPc ].

	common := (self reachFrom: tPc ctx: ctx) intersection: (self reachFrom: fPc ctx: ctx).
	common isEmpty ifTrue: [ ^ nil ].
	joinCands := common select: [ :c |
		             | rc |
		             rc := self reachFrom: c ctx: ctx.
		             common allSatisfy: [ :m | rc includes: m ] ].
	joinCands size = 1 ifFalse: [ ^ nil ].
	joinPc := joinCands anyOne.

	tRes := self symExecFrom: tPc stop: joinPc stk: stk copy env: env copy allowStores: false depth: diamondDepth + 1 ctx: ctx.
	tRes ifNil: [ ^ nil ].
	fRes := self symExecFrom: fPc stop: joinPc stk: stk copy env: env copy allowStores: false depth: diamondDepth + 1 ctx: ctx.
	fRes ifNil: [ ^ nil ].

	tStk := tRes first.
	tEnv := tRes second.
	fStk := fRes first.
	fEnv := fRes second.
	(tStk size = fStk size and: [ tStk size >= hdrDepth ]) ifFalse: [ ^ nil ].

	newStk := OrderedCollection new: tStk size.
	1 to: tStk size do: [ :i |
		| me |
		me := self mergeVExpr: (tStk at: i) with: (fStk at: i) cond: cond allowDiscard: true ctx: ctx.
		me ifNil: [ ^ nil ].
		newStk add: me ].
	newEnv := OrderedCollection new: tEnv size.
	1 to: tEnv size do: [ :i |
		| me |
		me := self mergeVExpr: (tEnv at: i) with: (fEnv at: i) cond: cond allowDiscard: false ctx: ctx.
		me ifNil: [ ^ nil ].
		newEnv add: me ].
	^ { joinPc. newStk. newEnv }
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecCollectionOp: op stk: stk allowStores: allowStores ctx: ctx [

	| hdrDepth |
	hdrDepth := ctx at: #hdrDepth.
	op = 114 ifTrue: [
		| r aref atype |
		stk size <= hdrDepth ifTrue: [ ^ false ].
		r := stk removeLast.
		(r at: #kind) = 'arr' ifFalse: [ ^ false ].
		aref := (r at: #args) first.
		atype := (r at: #args) second.
		(ctx at: #allArrays) at: aref put: atype.
		stk addLast: (self vexprOp: 'size' kind: 'int' args: { aref. atype }).
		^ true ].
	op = 112 ifTrue: [
		| idxE rcvrE aref atype |
		stk size < (hdrDepth + 2) ifTrue: [ ^ false ].
		idxE := stk removeLast.
		rcvrE := stk removeLast.
		((rcvrE at: #kind) = 'arr' and: [ (idxE at: #kind) = 'iv' ]) ifFalse: [ ^ false ].
		aref := (rcvrE at: #args) first.
		atype := (rcvrE at: #args) second.
		((ctx at: #writtenArrays) includes: aref) ifTrue: [ ^ false ].
		(ctx at: #allArrays) at: aref put: atype.
		(ctx at: #indexedArrays) add: aref.
		(atype = 'Float32Array' or: [ atype = 'Float64Array' ])
			ifTrue: [ stk addLast: (self vexprOp: 'load' kind: 'float' args: { aref. atype } exactFloat: true interval: nil) ]
			ifFalse: [
				| hi |
				hi := atype = 'WordArray' ifTrue: [ 16rFFFFFFFF ] ifFalse: [ 255 ].
				stk addLast: (self vexprOp: 'load' kind: 'int' args: { aref. atype } exactFloat: false interval: { 0. hi }) ].
		^ true ].
	op = 113 ifTrue: [
		| valE idxE rcvrE aref atype sv |
		(allowStores and: [ stk size >= (hdrDepth + 3) ]) ifFalse: [ ^ false ].
		valE := stk removeLast.
		idxE := stk removeLast.
		rcvrE := stk removeLast.
		((rcvrE at: #kind) = 'arr' and: [ (idxE at: #kind) = 'iv' and: [ (self hasAccRefInVExpr: valE) not ] ])
			ifFalse: [ ^ false ].
		aref := (rcvrE at: #args) first.
		atype := (rcvrE at: #args) second.
		((ctx at: #writtenArrays) includes: aref) ifTrue: [ ^ false ].
		sv := self validateVectorStoreValue: valE arrayType: atype ctx: ctx.
		sv ifNil: [ ^ false ].
		(ctx at: #allArrays) at: aref put: atype.
		(ctx at: #indexedArrays) add: aref.
		(ctx at: #writtenArrays) add: aref.
		(ctx at: #stores) add: { aref. atype. sv }.
		stk addLast: valE.
		^ true ].
	^ false
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecCompareOp: op stk: stk ctx: ctx [

	| hdrDepth rhs lhs isFloat il ir ipred |
	hdrDepth := ctx at: #hdrDepth.
	stk size < (hdrDepth + 2) ifTrue: [ ^ false ].
	rhs := stk removeLast.
	lhs := stk removeLast.
	((self hasAccRefInVExpr: lhs) or: [ self hasAccRefInVExpr: rhs ]) ifTrue: [ ^ false ].
	isFloat := (lhs at: #exactFloat) or: [ rhs at: #exactFloat ].
	isFloat ifTrue: [
		| fl fr fpred |
		(op = 118 or: [ op = 120 ]) ifTrue: [ ^ false ].
		fl := self coerceToFloat: lhs ctx: ctx.
		fr := self coerceToFloat: rhs ctx: ctx.
		(fl isNil or: [ fr isNil ]) ifTrue: [ ^ false ].
		fpred := #( 'olt' 'ogt' 'ole' 'oge' 'oeq' 'une' ) at: op - 97.
		stk addLast: (self vexprOp: 'cmp' kind: 'bool' args: { 'float'. fpred. fl. fr }).
		^ true ].

	il := self coerceToInt: lhs ctx: ctx.
	ir := self coerceToInt: rhs ctx: ctx.
	(il isNil or: [ ir isNil ]) ifTrue: [ ^ false ].
	ipred := op = 118
		         ifTrue: [ 'eq' ]
		         ifFalse: [
			         op = 120
				         ifTrue: [ 'ne' ]
				         ifFalse: [ #( 'slt' 'sgt' 'sle' 'sge' 'eq' 'ne' ) at: op - 97 ] ].
	stk addLast: (self vexprOp: 'cmp' kind: 'bool' args: { 'int'. ipred. il. ir }).
	^ true
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecFrom: startPc stop: stopPc stk: stkArg env: envArg allowStores: allowStores depth: diamondDepth ctx: ctx [

	| pc steps byPc bodyNodes hdrDepth stk env |
	byPc := self decoder byPc.
	bodyNodes := ctx at: #bodyNodes.
	hdrDepth := ctx at: #hdrDepth.
	stk := stkArg.
	env := envArg.
	pc := startPc.
	steps := 0.

	[ pc ~= stopPc ] whileTrue: [
		| ins op |
		steps := steps + 1.
		(steps > 1024 or: [ self hasTooManyVExprs or: [ (bodyNodes includes: pc) not ] ]) ifTrue: [ ^ nil ].
		ins := byPc at: pc.
		op := ins opcode.
		(self symExecSimpleOp: ins stk: stk env: env hdrDepth: hdrDepth ctx: ctx)
			ifTrue: [ pc := ins nextPc ]
			ifFalse: [
				((op between: 176 and: 183) or: [ op = 237 ])
					ifTrue: [ pc := ins jumpTarget ]
					ifFalse: [
						((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ])
							ifTrue: [
								| jRes |
								jRes := self symExecBranchDiamond: ins stk: stk env: env depth: diamondDepth ctx: ctx.
								jRes ifNil: [ ^ nil ].
								pc := jRes first.
								stk := jRes second.
								env := jRes third ]
							ifFalse: [
								(self symExecComplexOp: ins stk: stk allowStores: allowStores ctx: ctx)
									ifFalse: [ ^ nil ].
								pc := ins nextPc ] ] ] ].
	^ { stk. env }
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecComplexOp: ins stk: stk allowStores: allowStores ctx: ctx [

	| op |
	op := ins opcode.
	(op = 112 or: [ op = 113 or: [ op = 114 ] ]) ifTrue: [
		^ self symExecCollectionOp: op stk: stk allowStores: allowStores ctx: ctx ].
	(op = 96 or: [ op = 97 or: [ op = 104 or: [ op = 105 ] ] ]) ifTrue: [
		^ self symExecArithOp: op stk: stk ctx: ctx ].
	(op = 110 or: [ op = 111 or: [ (op between: 144 and: 159) or: [ op = 234 ] ] ]) ifTrue: [
		^ self symExecBitOp: ins stk: stk ctx: ctx ].
	op = 108 ifTrue: [ ^ self symExecBitShiftStk: stk ctx: ctx ].
	((op between: 98 and: 103) or: [ op = 118 or: [ op = 120 ] ]) ifTrue: [
		^ self symExecCompareOp: op stk: stk ctx: ctx ].
	^ false
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> symExecSimpleOp: ins stk: stk env: env hdrDepth: hdrDepth ctx: ctx [

	| op pt ci li dt |
	op := ins opcode.
	pt := self decodePushTemp: ins.
	pt ifNotNil: [ stk addLast: (env at: pt + 1). ^ true ].
	op = 76 ifTrue: [ stk addLast: (ctx at: #rcvrExpr). ^ true ].
	op = 77 ifTrue: [ stk addLast: (self vexprOp: 'const_bool' kind: 'bool' args: { true }). ^ true ].
	op = 78 ifTrue: [ stk addLast: (self vexprOp: 'const_bool' kind: 'bool' args: { false }). ^ true ].
	op = 79 ifTrue: [ stk addLast: (self vexprOp: 'nil' kind: 'nil' args: #(  )). ^ true ].
	ci := self decodePushConstInt: ins.
	ci ifNotNil: [
		(ci between: self class smi61Min and: self class smi61Max) ifFalse: [ ^ false ].
		stk addLast: (self vexprOp: 'const_int' kind: 'int' args: { ci } exactFloat: false interval: { ci. ci }).
		^ true ].
	li := self decodePushLit: ins.
	li ifNotNil: [
		stk addLast: (self vexprOp: 'inv' kind: 'inv' args: { 'lit_' , li asString. nil }).
		^ true ].
	op = 83 ifTrue: [
		stk isEmpty ifTrue: [ ^ false ].
		stk addLast: stk last.
		^ true ].
	op = 95 ifTrue: [ ^ true ].
	op = 216 ifTrue: [
		stk size <= hdrDepth ifTrue: [ ^ false ].
		stk removeLast.
		^ true ].
	dt := self decodePopStoreTemp: ins.
	dt ifNotNil: [
		stk size <= hdrDepth ifTrue: [ ^ false ].
		env at: dt + 1 put: stk removeLast.
		^ true ].
	op = 245 ifTrue: [
		stk size <= hdrDepth ifTrue: [ ^ false ].
		env at: ins operand + 1 put: stk last.
		^ true ].
	^ false
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> tightenInvIntBound: ref lo: lo hi: hi ctx: ctx [

	| bounds cur |
	(self requireInvRole: 'int' for: ref ctx: ctx) ifFalse: [ ^ false ].
	bounds := ctx at: #invIntBounds.
	cur := bounds at: ref ifAbsent: [ nil ].
	cur
		ifNil: [ bounds at: ref put: { lo. hi } ]
		ifNotNil: [
			| nlo nhi |
			nlo := cur first max: lo.
			nhi := cur second min: hi.
			nlo > nhi ifTrue: [ ^ false ].
			bounds at: ref put: { nlo. nhi } ].
	^ true
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> validateVectorStoreValue: valE arrayType: atype ctx: ctx [

	| ive |
	atype = 'Float32Array' ifTrue: [ ^ self coerceToFloat: valE ctx: ctx ].
	atype = 'Float64Array' ifTrue: [ ^ self coerceToExactFloat: valE ctx: ctx ].
	atype = 'WordArray' ifTrue: [
		ive := self coerceToInt: valE ctx: ctx.
		ive ifNil: [ ^ nil ].
		^ self proveStoreIntRange: ive lo: 0 hi: 16rFFFFFFFF ctx: ctx ].
	ive := self coerceToInt: valE ctx: ctx.
	ive ifNil: [ ^ nil ].
	^ self proveStoreIntRange: ive lo: 0 hi: 255 ctx: ctx
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> vexprOp: opStr kind: kindStr args: argsArr [

	^ self
		  vexprOp: opStr
		  kind: kindStr
		  args: argsArr
		  exactFloat: false
		  interval: nil
]

{ #category : 'private - vec symexec' }
LLVMAOTSpecializationAndVectorPass >> vexprOp: opStr kind: kindStr args: argsArr exactFloat: exactBool interval: intervalOrNil [

	vexprCount := vexprCount + 1.
	^ Dictionary new
		  at: #op put: opStr;
		  at: #kind put: kindStr;
		  at: #args put: argsArr;
		  at: #hasAccRef put: (opStr = 'acc_ref' or: [
					   argsArr anySatisfy: [ :arg | (arg isKindOf: Dictionary) and: [ arg at: #hasAccRef ] ] ]);
		  at: #exactFloat put: exactBool;
		  at: #interval put: intervalOrNil;
		  yourself
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> allocAliasScopesForIndexed: indexedArrs guardedPairs: guardedPairs hdrPc: hdrPc [

	| mod ctx domId scopeId scopeListId asSuf naSuf |
	(guardedPairs isEmpty or: [ indexedArrs size < 2 ]) ifTrue: [
		^ { Dictionary new. Dictionary new } ].
	mod := self module.
	ctx := mod context.
	domId := ctx addMetadataNodeWithIdBlock: [ :id |
		         'distinct !{!' , id asString , ', !"aot_vec_dom_' , hdrPc asString , '_' , id asString , '"}' ].
	scopeId := Dictionary new.
	scopeListId := Dictionary new.
	indexedArrs do: [ :aref |
		| sid slid |
		sid := ctx addMetadataNodeWithIdBlock: [ :id |
			       'distinct !{!' , id asString , ', !' , domId asString , ', !"arr_' , aref , '"}' ].
		slid := mod addMetadataNode: '!{!' , sid asString , '}'.
		scopeId at: aref put: sid.
		scopeListId at: aref put: slid ].

	asSuf := Dictionary new.
	naSuf := Dictionary new.
	indexedArrs do: [ :aref |
		| others |
		others := indexedArrs select: [ :o |
			          o ~= aref and: [
				          (guardedPairs includes: { aref. o }) or: [ guardedPairs includes: { o. aref } ] ] ].
		others isNotEmpty ifTrue: [
			| nlid elems |
			elems := String streamContents: [ :s |
				         others withIndexDo: [ :o :i |
					         i > 1 ifTrue: [ s nextPutAll: ', ' ].
					         s nextPut: $!; print: (scopeId at: o) ] ].
			nlid := mod addMetadataNode: '!{' , elems , '}'.
			asSuf at: aref put: ', !alias.scope !' , (scopeListId at: aref) asString.
			naSuf at: aref put: ', !noalias !' , nlid asString ] ].
	^ { asSuf. naSuf }
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> appendSuffix: suffixStr toLastInstructionIn: block [

	| insts |
	suffixStr isEmpty ifTrue: [ ^ self ].
	insts := block instructions.
	insts at: insts size put: insts last , suffixStr
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitStripMinedVectorLoopForPlan: plan scalarHeaderBlock: scalarHdrBlk [
	"Emit preheader safety guards, 256-element outer chunk loop, and unboxed auto-vectorizable inner loop."

	| ctx b fn i0Val arrMeta nVal invRes aliasInfo redPrep |
	b := self builder.
	fn := self function.
	ctx := Dictionary new.
	ctx at: #plan put: plan.
	ctx at: #scalarHdr put: scalarHdrBlk.
	ctx at: #exitBlk put: (self pcEntryBlocks at: (plan at: #exitPc)).
	ctx at: #prefix put: (self labelPrefixForIndex: activeSpecIndex) , 'pc_' , (plan at: #hdrPc) asString , '_vec_'.

	self emitVecBitXorGuardsIn: ctx.
	i0Val := self emitVecInductionStartIn: ctx.
	arrMeta := self emitVecLoadArrayMetaIn: ctx.
	nVal := self emitVecLoopBoundIn: ctx i0: i0Val arrMeta: arrMeta.
	self emitVecArrayBoundsAndAliasIn: ctx nVal: nVal arrMeta: arrMeta.
	aliasInfo := self
		             allocAliasScopesForIndexed: (arrMeta at: #sortedIndexed)
		             guardedPairs: (arrMeta at: #guardedPairs)
		             hdrPc: (plan at: #hdrPc).
	invRes := self emitVecInvariantScalarsIn: ctx.
	redPrep := self emitVecReductionPreheaderIn: ctx i0: i0Val nVal: nVal.

	ctx at: #i0Val put: i0Val.
	ctx at: #nVal put: nVal.
	ctx at: #arrMeta put: arrMeta.
	ctx at: #asSuf put: aliasInfo first.
	ctx at: #naSuf put: aliasInfo second.
	ctx at: #invSsa put: invRes first.
	ctx at: #invShift put: invRes second.
	ctx at: #acc0Ssa put: redPrep first.
	ctx at: #redUseI32 put: redPrep second.

	self emitVecLoopBodyIn: ctx
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecArrayBoundsAndAliasIn: ctx nVal: nVal arrMeta: arrMeta [

	| b fn plan scalarHdr sortedIdx arrLen arrHdr arrOop guardedPairs |
	b := self builder.
	fn := self function.
	plan := ctx at: #plan.
	scalarHdr := ctx at: #scalarHdr.
	sortedIdx := arrMeta at: #sortedIndexed.
	arrLen := arrMeta at: #arrLen.
	arrHdr := arrMeta at: #arrHdr32.
	arrOop := arrMeta at: #arrOop.

	sortedIdx do: [ :aref |
		| inb abBlk |
		inb := b icmp: #sle lhs: nVal rhs: (arrLen at: aref).
		abBlk := fn appendBlock: 'vab_ok'.
		b condBr: inb then: abBlk else: scalarHdr.
		b positionAtEnd: abBlk.
		((plan at: #writtenArrays) includes: aref) ifTrue: [
			| imm mut mutBlk |
			imm := b and: (arrHdr at: aref) and: (LLVMValue i32: LLVMAOTFrameModel spurImmutableBit).
			mut := b icmp: #eq lhs: imm rhs: (LLVMValue i32: 0).
			mutBlk := fn appendBlock: 'vam_ok'.
			b condBr: mut then: mutBlk else: scalarHdr.
			b positionAtEnd: mutBlk ] ].

	guardedPairs := Set new.
	1 to: sortedIdx size do: [ :i |
		i + 1 to: sortedIdx size do: [ :j |
			| a1 a2 |
			a1 := sortedIdx at: i.
			a2 := sortedIdx at: j.
			(((plan at: #writtenArrays) includes: a1) or: [
				 (plan at: #writtenArrays) includes: a2 ]) ifTrue: [
				| ne naBlk |
				guardedPairs add: { a1. a2 }.
				ne := b icmp: #ne lhs: (arrOop at: a1) rhs: (arrOop at: a2).
				naBlk := fn appendBlock: 'vna_ok'.
				b condBr: ne then: naBlk else: scalarHdr.
				b positionAtEnd: naBlk ] ] ].
	arrMeta at: #guardedPairs put: guardedPairs
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecBitXorGuardsIn: ctx [

	| b fn plan scalarHdr |
	plan := ctx at: #plan.
	(plan at: #bitxorLits) isEmpty ifTrue: [ ^ self ].
	b := self builder.
	fn := self function.
	scalarHdr := ctx at: #scalarHdr.
	LLVMAOTRuntimeABI declareIsBitXorSelOn: self module.
	(plan at: #bitxorLits) asSortedCollection do: [ :litIdx |
		| selV bxOk bxC nxtBlk |
		selV := self loadVecSlotOop: 'lit_' , litIdx asString.
		bxOk := b call: 'llvmir_aot_is_bitxor_sel' returnType: LLVMType i32 args: { self vmArg. selV } name: 'vbx'.
		bxC := b icmp: #ne lhs: bxOk rhs: (LLVMValue i32: 0).
		nxtBlk := fn appendBlock: 'vbx_ok'.
		b condBr: bxC then: nxtBlk else: scalarHdr.
		b positionAtEnd: nxtBlk ]
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecCollectionLenForPtr: oa type: atype [

	| b hdr64 hdr32 ns len |
	b := self builder.
	hdr64 := b load: LLVMType i64 from: oa align: 8.
	hdr32 := b trunc: hdr64 to: LLVMType i32.
	ns := LLVMAOTRuntimeABI emitSpurNumSlotsOn: b function: self function objectPtr: oa header64: hdr64.
	len := LLVMAOTRuntimeABI
		       emitSpurCollectionLengthForType: atype
		       header64: hdr64
		       numSlots: ns
		       on: b.
	^ { len. hdr32 }
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecExpr: expr state: bodyCtx [

	| cache op b res |
	cache := bodyCtx at: #exprCache.
	(cache at: expr ifAbsent: [ nil ]) ifNotNil: [ :c | ^ c ].
	b := self builder.
	op := expr at: #op.
	res := nil.
	op = 'const_int' ifTrue: [ res := LLVMValue i64: (expr at: #args) first ].
	op = 'const_float' ifTrue: [ res := LLVMValue f64: (expr at: #args) first ].
	op = 'const_float_bits' ifTrue: [ res := LLVMValue f64Bits: (expr at: #args) first ].
	op = 'const_bool' ifTrue: [ res := LLVMValue i1: ((expr at: #args) first == true) ].
	(op = 'inv_int' or: [ op = 'inv_float' ]) ifTrue: [
		res := (bodyCtx at: #invSsa) at: (expr at: #args) first ].
	op = 'size' ifTrue: [
		res := (bodyCtx at: #arrLen) at: (expr at: #args) first ].
	op = 'load' ifTrue: [
		res := self emitVecExprLoad: expr state: bodyCtx ].
	op = 'sitofp' ifTrue: [
		res := b sitofp: (self emitVecExpr: (expr at: #args) first state: bodyCtx) to: LLVMType double ].
	op = 'float_bin' ifTrue: [
		res := self emitVecExprFloatBin: expr state: bodyCtx ].
	op = 'int_bin' ifTrue: [
		res := self emitVecExprIntBin: expr state: bodyCtx ].
	op = 'cmp' ifTrue: [
		res := self emitVecExprCmp: expr state: bodyCtx ].
	op = 'select' ifTrue: [
		| args |
		args := expr at: #args.
		res := b
			       select: (self emitVecExpr: args first state: bodyCtx)
			       then: (self emitVecExpr: args second state: bodyCtx)
			       else: (self emitVecExpr: args third state: bodyCtx) ].
	res ifNil: [ self error: 'Unexpected vector expr op: ' , op ].
	cache at: expr put: res.
	^ res
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecExprCmp: expr state: bodyCtx [

	| b args cty pred lv rv |
	b := self builder.
	args := expr at: #args.
	cty := args first.
	pred := args second asSymbol.
	lv := self emitVecExpr: args third state: bodyCtx.
	rv := self emitVecExpr: args fourth state: bodyCtx.
	^ cty = 'float'
		  ifTrue: [ b fcmp: pred lhs: lv rhs: rv ]
		  ifFalse: [ b icmp: pred lhs: lv rhs: rv ]
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecExprFloatBin: expr state: bodyCtx [

	| b args fop lv rv fmFlags |
	b := self builder.
	args := expr at: #args.
	fop := args first.
	lv := self emitVecExpr: args second state: bodyCtx.
	rv := self emitVecExpr: args third state: bodyCtx.
	fmFlags := self fastMathFlagsOrNil.
	fop = 'fadd' ifTrue: [ ^ b fadd: lv and: rv fastMath: fmFlags ].
	fop = 'fsub' ifTrue: [ ^ b fsub: lv and: rv fastMath: fmFlags ].
	fop = 'fmul' ifTrue: [ ^ b fmul: lv and: rv fastMath: fmFlags ].
	fop = 'fdiv' ifTrue: [ ^ b fdiv: lv and: rv fastMath: fmFlags ].
	self error: 'Unsupported float bin op: ' , fop
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecExprIntBin: expr state: bodyCtx [

	| b args iop lv rv |
	b := self builder.
	args := expr at: #args.
	iop := args first.
	lv := self emitVecExpr: args second state: bodyCtx.
	iop = 'bitshift' ifTrue: [
		| rhsE sInfo |
		rhsE := args third.
		(rhsE at: #op) = 'const_int' ifTrue: [
			| k |
			k := (rhsE at: #args) first.
			k < 0 ifTrue: [ ^ b ashr: lv by: (LLVMValue i64: k negated) ].
			k > 0 ifTrue: [ ^ b shl: lv by: (LLVMValue i64: k) ].
			^ lv ].
		sInfo := (bodyCtx at: #invShift) at: (rhsE at: #args) first.
		^ b
			  select: sInfo first
			  then: (b ashr: lv by: sInfo second)
			  else: (b shl: lv by: sInfo third) ].

	rv := self emitVecExpr: args third state: bodyCtx.
	iop = 'add' ifTrue: [ ^ b add: lv and: rv ].
	iop = 'sub' ifTrue: [ ^ b sub: lv and: rv ].
	iop = 'and' ifTrue: [ ^ b and: lv and: rv ].
	iop = 'or' ifTrue: [ ^ b or: lv and: rv ].
	iop = 'xor' ifTrue: [ ^ b xor: lv and: rv ].
	self error: 'Unsupported int bin op: ' , iop
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecExprLoad: expr state: bodyCtx [

	| aref atype loadCache info ety eal ep raw b res |
	aref := (expr at: #args) first.
	atype := (expr at: #args) second.
	loadCache := bodyCtx at: #loadCache.
	(loadCache at: aref ifAbsent: [ nil ]) ifNotNil: [ :c | ^ c ].

	b := self builder.
	info := self vecElementTypeAndAlignFor: atype.
	ety := info first.
	eal := info second.
	ep := b gepTypedInboundsNuw: ety ptr: ((bodyCtx at: #chunkBase) at: aref) index: (bodyCtx at: #vk).
	raw := b load: ety from: ep align: eal.
	self
		appendSuffix: ((bodyCtx at: #asSuf) at: aref ifAbsent: [ '' ])
				, ((bodyCtx at: #naSuf) at: aref ifAbsent: [ '' ])
		toLastInstructionIn: b currentBlock.

	atype = 'Float32Array' ifTrue: [ res := b fpext: raw to: LLVMType double ].
	atype = 'Float64Array' ifTrue: [ res := raw ].
	(atype = 'WordArray' or: [ atype = 'ByteArray' ]) ifTrue: [
		res := b zext: raw to: LLVMType i64 ].
	loadCache at: aref put: res.
	^ res
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecInductionStartIn: ctx [

	| b fn plan scalarHdr i0Oop i0Smi okBlk i0Val i0Ge1 g1Blk |
	b := self builder.
	fn := self function.
	plan := ctx at: #plan.
	scalarHdr := ctx at: #scalarHdr.

	i0Oop := b load: LLVMType i64 from: (self tempSlotAt: (plan at: #ivTemp)) align: 8.
	i0Smi := b icmp: #ne lhs: (b and: i0Oop and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
	okBlk := fn appendBlock: 'vi0_ok'.
	b condBr: i0Smi then: okBlk else: scalarHdr.
	b positionAtEnd: okBlk.

	i0Val := b ashr: i0Oop by: (LLVMValue i64: 3).
	i0Ge1 := b icmp: #sge lhs: i0Val rhs: (LLVMValue i64: 1).
	g1Blk := fn appendBlock: 'vi0_g1'.
	b condBr: i0Ge1 then: g1Blk else: scalarHdr.
	b positionAtEnd: g1Blk.
	^ i0Val
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecInnerLoopBodyAndStoresIn: ctx bodyCtx: bodyCtx innerBlk: innerBlk outerBlk: outerBlk outerMd: outerMd innerMd: innerMd [

	| b plan vk vkNext vriCur vriNext vaccOuter vchunk olatchBlk vkMore storeValues reductionValues |
	b := self builder.
	plan := ctx at: #plan.
	vk := bodyCtx at: #vk.
	vriCur := bodyCtx at: #vriCur.
	vriNext := OrderedCollection new.
	vaccOuter := bodyCtx at: #vaccOuter.
	vchunk := bodyCtx at: #vchunk.

	"Evaluate all pure store & reduction RHS expressions (and thus all array loads) strictly before any store writes memory."
	storeValues := (plan at: #stores) collect: [ :st |
		               self emitVecExpr: st third state: bodyCtx ].
	reductionValues := (plan at: #reductions) collect: [ :red |
		                   self emitVecExpr: red third state: bodyCtx ].

	(plan at: #stores) withIndexDo: [ :st :sIdx |
		| aref atype vv info ety eal ep sv |
		aref := st first.
		atype := st second.
		vv := storeValues at: sIdx.
		info := self vecElementTypeAndAlignFor: atype.
		ety := info first.
		eal := info second.
		ep := b gepTypedInboundsNuw: ety ptr: ((bodyCtx at: #chunkBase) at: aref) index: vk.
		atype = 'Float32Array' ifTrue: [ sv := b fptrunc: vv to: LLVMType float ].
		atype = 'Float64Array' ifTrue: [ sv := vv ].
		atype = 'WordArray' ifTrue: [ sv := b trunc: vv to: LLVMType i32 ].
		atype = 'ByteArray' ifTrue: [ sv := b trunc: vv to: LLVMType i8 ].
		b store: sv to: ep align: eal.
		self
			appendSuffix: ((ctx at: #asSuf) at: aref ifAbsent: [ '' ])
					, ((ctx at: #naSuf) at: aref ifAbsent: [ '' ])
			toLastInstructionIn: b currentBlock ].

	(plan at: #reductions) withIndexDo: [ :red :rIdx |
		| rop dv curR nxtR |
		rop := red second.
		dv := reductionValues at: rIdx.
		curR := vriCur at: rIdx.
		((ctx at: #redUseI32) at: rIdx)
			ifTrue: [
				| d32 |
				d32 := b trunc: dv to: LLVMType i32.
				nxtR := b add: curR and: d32 ]
			ifFalse: [
				rop = 'fadd' ifTrue: [ nxtR := b fadd: curR and: dv fastMath: self fastMathFlagsOrNil ].
				rop = 'add' ifTrue: [ nxtR := b add: curR and: dv ].
				rop = 'or' ifTrue: [ nxtR := b or: curR and: dv ].
				rop = 'and' ifTrue: [ nxtR := b and: curR and: dv ].
				rop = 'xor' ifTrue: [ nxtR := b xor: curR and: dv ] ].
		vriNext add: nxtR ].

	vkNext := b addNuwNsw: vk and: (LLVMValue i64: 1).
	vkMore := b icmp: #ult lhs: vkNext rhs: vchunk.
	olatchBlk := self function appendBlock: (ctx at: #prefix) , 'olatch'.
	b condBr: vkMore then: innerBlk else: olatchBlk loopMetadata: innerMd.

	self
		patchPhiLineAt: (bodyCtx at: #vkPhiIdx)
		inBlock: innerBlk
		reg: vk
		type: LLVMType i64
		incoming: {
				(LLVMValue i64: 0) -> outerBlk.
				vkNext -> innerBlk }.
	1 to: (plan at: #reductions) size do: [ :rIdx |
		| rop isFloatRed use32 initR phiTy |
		rop := ((plan at: #reductions) at: rIdx) second.
		isFloatRed := rop = 'fadd'.
		use32 := (ctx at: #redUseI32) at: rIdx.
		initR := use32
			         ifTrue: [ LLVMValue i32: 0 ]
			         ifFalse: [ vaccOuter at: rIdx ].
		phiTy := isFloatRed
			         ifTrue: [ LLVMType double ]
			         ifFalse: [ use32 ifTrue: [ LLVMType i32 ] ifFalse: [ LLVMType i64 ] ].
		self
			patchPhiLineAt: ((bodyCtx at: #vriPhiIdxs) at: rIdx)
			inBlock: innerBlk
			reg: (vriCur at: rIdx)
			type: phiTy
			incoming: {
					initR -> outerBlk.
					(vriNext at: rIdx) -> innerBlk } ].

	bodyCtx at: #vriNext put: vriNext asArray.
	^ olatchBlk
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecInvariantScalarsIn: ctx [

	| b fn plan scalarHdr invSsa invShift invRoles |
	b := self builder.
	fn := self function.
	plan := ctx at: #plan.
	scalarHdr := ctx at: #scalarHdr.
	invSsa := Dictionary new.
	invShift := Dictionary new.
	invRoles := plan at: #invRoles.

	invRoles keys asSortedCollection do: [ :ref |
		| role oo |
		role := invRoles at: ref.
		oo := self loadVecSlotOop: ref.
		(role = 'float_arith' or: [ role = 'float_strict' ])
			ifTrue: [
				| dv |
				dv := LLVMAOTRuntimeABI
					      emitIsBoxedFloatOn: b
					      function: fn
					      value: oo
					      allowSmi: role = 'float_arith'
					      checkSmiExact: true
					      failBlock: scalarHdr.
				((plan at: #invDivisors) includes: ref) ifTrue: [
					| nz nzBlk |
					nz := b fcmp: #une lhs: dv rhs: (LLVMValue f64: 0.0).
					nzBlk := fn appendBlock: 'vdnz_ok'.
					b condBr: nz then: nzBlk else: scalarHdr.
					b positionAtEnd: nzBlk ].
				invSsa at: ref put: dv ]
			ifFalse: [
				| isS isBlk iv |
				isS := b icmp: #ne lhs: (b and: oo and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
				isBlk := fn appendBlock: 'vis_ok'.
				b condBr: isS then: isBlk else: scalarHdr.
				b positionAtEnd: isBlk.
				iv := b ashr: oo by: (LLVMValue i64: 3).
				((plan at: #invIntBounds) at: ref ifAbsent: [ nil ]) ifNotNil: [ :bd |
					| c1 c2 ibBlk |
					c1 := b icmp: #sge lhs: iv rhs: (LLVMValue i64: bd first).
					c2 := b icmp: #sle lhs: iv rhs: (LLVMValue i64: bd second).
					ibBlk := fn appendBlock: 'vib_ok'.
					b condBr: (b and: c1 and: c2) then: ibBlk else: scalarHdr.
					b positionAtEnd: ibBlk ].
				((plan at: #bitshiftLits) at: ref ifAbsent: [ nil ]) ifNotNil: [ :sbd |
					| sc1 sc2 shBlk sneg sr sl |
					sc1 := b icmp: #sge lhs: iv rhs: (LLVMValue i64: sbd first).
					sc2 := b icmp: #sle lhs: iv rhs: (LLVMValue i64: sbd second).
					shBlk := fn appendBlock: 'vsh_ok'.
					b condBr: (b and: sc1 and: sc2) then: shBlk else: scalarHdr.
					b positionAtEnd: shBlk.
					sneg := b icmp: #slt lhs: iv rhs: (LLVMValue i64: 0).
					sr := b select: sneg then: (b sub: (LLVMValue i64: 0) and: iv) else: (LLVMValue i64: 0).
					sl := b select: sneg then: (LLVMValue i64: 0) else: iv.
					invShift at: ref put: { sneg. sr. sl } ].
				invSsa at: ref put: iv ] ].
	^ { invSsa. invShift }
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecLoadArrayMetaIn: ctx [

	| b plan allArrs sortedArrs sortedIdx arrOop arrLen arrHdr32 arrDataPtr |
	b := self builder.
	plan := ctx at: #plan.
	allArrs := plan at: #allArrays.
	sortedArrs := allArrs keys asSortedCollection asArray.
	sortedIdx := (plan at: #indexedArrays) asSortedCollection asArray.
	arrOop := Dictionary new.
	arrLen := Dictionary new.
	arrHdr32 := Dictionary new.
	arrDataPtr := Dictionary new.

	sortedArrs do: [ :aref |
		| atype oo oa info |
		atype := allArrs at: aref.
		oo := self loadVecSlotOop: aref.
		oa := b intToPtr: oo type: LLVMType ptr.
		info := self emitVecCollectionLenForPtr: oa type: atype.
		arrOop at: aref put: oo.
		arrLen at: aref put: info first.
		arrHdr32 at: aref put: info second.
		((plan at: #indexedArrays) includes: aref) ifTrue: [
			arrDataPtr at: aref put: (b gepI8InboundsNuw: oa offset: 8) ] ].

	^ Dictionary new
		  at: #sortedIndexed put: sortedIdx;
		  at: #arrOop put: arrOop;
		  at: #arrLen put: arrLen;
		  at: #arrHdr32 put: arrHdr32;
		  at: #arrDataPtr put: arrDataPtr;
		  yourself
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecLoopBodyIn: ctx [

	| b fn plan prefix innerMd outerMd preBlk outerBlk innerBlk vi viPhiIdx vaccOuter vaccPhiIdxs vrem vchunk voff0 chunkBase vk vkPhiIdx vriCur vriPhiIdxs olatchBlk bodyCtx viNext |
	b := self builder.
	fn := self function.
	plan := ctx at: #plan.
	prefix := ctx at: #prefix.
	innerMd := self module addLoopMetadataUnroll: nil vectorize: true.
	outerMd := self module addLoopMetadataUnroll: 1 vectorize: false.

	preBlk := b currentBlock.
	outerBlk := fn appendBlock: prefix , 'outer'.
	innerBlk := fn appendBlock: prefix , 'inner'.
	b br: outerBlk.

	b positionAtEnd: outerBlk.
	vi := b phi: LLVMType i64 incoming: #(  ).
	viPhiIdx := outerBlk instructions size.
	vaccOuter := OrderedCollection new.
	vaccPhiIdxs := OrderedCollection new.
	1 to: (plan at: #reductions) size do: [ :rIdx |
		| rop outerTy |
		rop := ((plan at: #reductions) at: rIdx) second.
		outerTy := rop = 'fadd' ifTrue: [ LLVMType double ] ifFalse: [ LLVMType i64 ].
		vaccOuter add: (b phi: outerTy incoming: #(  )).
		vaccPhiIdxs add: outerBlk instructions size ].

	vrem := b add: (b sub: (ctx at: #nVal) and: vi) and: (LLVMValue i64: 1).
	vchunk := b
		          select: (b icmp: #ugt lhs: vrem rhs: (LLVMValue i64: self class vecChunkSize))
		          then: (LLVMValue i64: self class vecChunkSize)
		          else: vrem.
	voff0 := b sub: vi and: (LLVMValue i64: 1).
	chunkBase := Dictionary new.
	((ctx at: #arrMeta) at: #sortedIndexed) do: [ :aref |
		| ety |
		ety := (self vecElementTypeAndAlignFor: ((plan at: #allArrays) at: aref)) first.
		chunkBase at: aref put: (b gepTypedInboundsNuw: ety ptr: (((ctx at: #arrMeta) at: #arrDataPtr) at: aref) index: voff0) ].
	b br: innerBlk.

	b positionAtEnd: innerBlk.
	vk := b phi: LLVMType i64 incoming: #(  ).
	vkPhiIdx := innerBlk instructions size.
	vriCur := OrderedCollection new.
	vriPhiIdxs := OrderedCollection new.
	1 to: (plan at: #reductions) size do: [ :rIdx |
		| rop ty |
		rop := ((plan at: #reductions) at: rIdx) second.
		ty := rop = 'fadd'
			      ifTrue: [ LLVMType double ]
			      ifFalse: [ ((ctx at: #redUseI32) at: rIdx) ifTrue: [ LLVMType i32 ] ifFalse: [ LLVMType i64 ] ].
		vriCur add: (b phi: ty incoming: #(  )).
		vriPhiIdxs add: innerBlk instructions size ].

	bodyCtx := Dictionary new
		           at: #vk put: vk;
		           at: #vkPhiIdx put: vkPhiIdx;
		           at: #vriCur put: vriCur;
		           at: #vriPhiIdxs put: vriPhiIdxs;
		           at: #vaccOuter put: vaccOuter;
		           at: #vchunk put: vchunk;
		           at: #chunkBase put: chunkBase;
		           at: #arrLen put: ((ctx at: #arrMeta) at: #arrLen);
		           at: #invSsa put: (ctx at: #invSsa);
		           at: #invShift put: (ctx at: #invShift);
		           at: #asSuf put: (ctx at: #asSuf);
		           at: #naSuf put: (ctx at: #naSuf);
		           at: #exprCache put: IdentityDictionary new;
		           at: #loadCache put: Dictionary new;
		           yourself.
	olatchBlk := self
		             emitVecInnerLoopBodyAndStoresIn: ctx
		             bodyCtx: bodyCtx
		             innerBlk: innerBlk
		             outerBlk: outerBlk
		             outerMd: outerMd
		             innerMd: innerMd.

	b positionAtEnd: olatchBlk.
	viNext := b add: vi and: vchunk.
	self
		finishVecOuterLatchAndPollIn: ctx
		bodyCtx: bodyCtx
		olatchBlk: olatchBlk
		outerBlk: outerBlk
		preBlk: preBlk
		vi: vi
		viPhiIdx: viPhiIdx
		viNext: viNext
		vaccOuter: vaccOuter
		vaccPhiIdxs: vaccPhiIdxs
		outerMd: outerMd
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> finishVecOuterLatchAndPollIn: ctx bodyCtx: bodyCtx olatchBlk: olatchBlk outerBlk: outerBlk preBlk: preBlk vi: vi viPhiIdx: viPhiIdx viNext: viNext vaccOuter: vaccOuter vaccPhiIdxs: vaccPhiIdxs outerMd: outerMd [

	| b fn plan prefix vriNext vaccNext vdone exitBlk pollBlk evBlk evStayBlk evBailBlk spCur lim ovf hdrPc hdrDepth evSp curMethod methodPtr evIp evRc evOk |
	b := self builder.
	fn := self function.
	plan := ctx at: #plan.
	prefix := ctx at: #prefix.
	vriNext := bodyCtx at: #vriNext.
	vaccNext := OrderedCollection new.
	1 to: (plan at: #reductions) size do: [ :rIdx |
		| curN |
		curN := vriNext at: rIdx.
		((ctx at: #redUseI32) at: rIdx)
			ifTrue: [ vaccNext add: (b add: (vaccOuter at: rIdx) and: (b sext: curN to: LLVMType i64)) ]
			ifFalse: [ vaccNext add: curN ] ].

	exitBlk := fn appendBlock: prefix , 'exit'.
	pollBlk := fn appendBlock: prefix , 'poll'.
	evBlk := fn appendBlock: prefix , 'ev'.
	evStayBlk := fn appendBlock: prefix , 'ev_stay'.
	evBailBlk := fn appendBlock: prefix , 'ev_bail'.

	self
		patchPhiLineAt: viPhiIdx
		inBlock: outerBlk
		reg: vi
		type: LLVMType i64
		incoming: {
				(ctx at: #i0Val) -> preBlk.
				viNext -> pollBlk }.
	1 to: (plan at: #reductions) size do: [ :rIdx |
		| rop outerTy |
		rop := ((plan at: #reductions) at: rIdx) second.
		outerTy := rop = 'fadd' ifTrue: [ LLVMType double ] ifFalse: [ LLVMType i64 ].
		self
			patchPhiLineAt: (vaccPhiIdxs at: rIdx)
			inBlock: outerBlk
			reg: (vaccOuter at: rIdx)
			type: outerTy
			incoming: {
					((ctx at: #acc0Ssa) at: rIdx) -> preBlk.
					(vaccNext at: rIdx) -> pollBlk } ].

	vdone := b icmp: #sgt lhs: viNext rhs: (ctx at: #nVal).
	b condBr: vdone then: exitBlk else: pollBlk.

	b positionAtEnd: exitBlk.
	self
		emitVecStoreTaggedStateForPlan: plan
		iv: viNext
		accVals: vaccNext
		failBlock: (ctx at: #scalarHdr).
	b br: (ctx at: #exitBlk).

	b positionAtEnd: pollBlk.
	hdrPc := plan at: #hdrPc.
	hdrDepth := plan at: #hdrDepth.
	spCur := hdrDepth = 0
		         ifTrue: [ self spBasePtr ]
		         ifFalse: [
			         b
				         gepI8: self spBasePtr
				         offset: (LLVMAOTFrameModel spOffsetFromSpBaseForDepth: hdrDepth) ].
	ovf := LLVMAOTRuntimeABI
		       emitStackLimitOrWasmHeartbeatCheckOn: b
		       module: self module
		       layout: self targetLayout
		       spCur: spCur
		       limPtr: self vmLimPtr
		       decrement: 1.
	b condBr: ovf then: evBlk else: outerBlk loopMetadata: outerMd.

	b positionAtEnd: evBlk.
	LLVMAOTRuntimeABI declareAotEventsOn: self module.
	self
		emitVecStoreTaggedStateForPlan: plan
		iv: viNext
		accVals: vaccNext
		failBlock: (ctx at: #scalarHdr).
	self emitSpillTemps.
	evSp := self emitSpillStackDepth: hdrDepth.
	curMethod := self loadMethod.
	methodPtr := b intToPtr: curMethod type: LLVMType ptr.
	evIp := b gepI8: methodPtr offset: self bcStart + hdrPc.
	evRc := b
		        call: 'llvmir_rt_aot_events'
		        returnType: LLVMType i32
		        args: {
				        self vmArg.
				        evIp.
				        evSp.
				        self fpArg.
				        curMethod.
				        (LLVMValue i32: self bcStart + hdrPc) }
		        name: 'vevrc'.
	evOk := b icmp: #ne lhs: evRc rhs: (LLVMValue i32: 0).
	b condBr: evOk then: evStayBlk else: evBailBlk.

	"Go back to the vector preheader, which checks all its guards again. The chunk before this event is done, so the loop always advances."
	b positionAtEnd: evStayBlk.
	self emitReloadDepth: hdrDepth.
	self
		emitAfterReloadJumpTo: hdrPc
		depth: hdrDepth
		loopMetadata: nil
		preferScalarHeader: false.

	b positionAtEnd: evBailBlk.
	b ret: (LLVMValue i64: self targetLayout aotBailoutSentinel)
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecLoopBoundIn: ctx i0: i0Val arrMeta: arrMeta [

	| b fn plan scalarHdr limKind limArg limVal nVal nonEmpty nonEmptyBlk |
	b := self builder.
	fn := self function.
	plan := ctx at: #plan.
	scalarHdr := ctx at: #scalarHdr.
	limKind := plan at: #limKind.
	limArg := plan at: #limArg.

	(limKind = 'temp' or: [ limKind = 'lit' ]) ifTrue: [
		| loOop isS lokBlk |
		loOop := self loadVecSlotOop: (limKind = 'temp'
			          ifTrue: [ 'tmp_' , limArg asString ]
			          ifFalse: [ 'lit_' , limArg asString ]).
		isS := b icmp: #ne lhs: (b and: loOop and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
		lokBlk := fn appendBlock: 'vl_ok'.
		b condBr: isS then: lokBlk else: scalarHdr.
		b positionAtEnd: lokBlk.
		limVal := b ashr: loOop by: (LLVMValue i64: 3) ].
	limKind = 'const' ifTrue: [ limVal := LLVMValue i64: limArg ].
	limKind = 'size' ifTrue: [ limVal := (arrMeta at: #arrLen) at: limArg first ].

	nVal := (plan at: #isLe)
		        ifTrue: [ limVal ]
		        ifFalse: [ b sub: limVal and: (LLVMValue i64: 1) ].
	nonEmpty := b
		            and: (b icmp: #sle lhs: i0Val rhs: nVal)
		            and: (b icmp: #slt lhs: nVal rhs: (LLVMValue i64: self class smi61Max)).
	nonEmptyBlk := fn appendBlock: 'vne'.
	b condBr: nonEmpty then: nonEmptyBlk else: scalarHdr.
	b positionAtEnd: nonEmptyBlk.
	^ nVal
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecReductionPreheaderIn: ctx i0: i0Val nVal: nVal [

	| b fn plan scalarHdr cntV acc0Ssa redUseI32 |
	b := self builder.
	fn := self function.
	plan := ctx at: #plan.
	scalarHdr := ctx at: #scalarHdr.
	cntV := b add: (b sub: nVal and: i0Val) and: (LLVMValue i64: 1).
	acc0Ssa := OrderedCollection new.
	redUseI32 := OrderedCollection new.

	(plan at: #reductions) do: [ :red |
		| accT rop div isCond ao a0 use32 |
		accT := red first.
		rop := red second.
		div := red fourth.
		isCond := red size >= 5 and: [ red fifth == true ].
		ao := b load: LLVMType i64 from: (self tempSlotAt: accT) align: 8.
		rop = 'fadd'
			ifTrue: [
				"Conditional float reductions must require a Float accumulator (allowSmi: false) so a zero-contribution loop never converts SmallInteger 0 into SmallFloat64 0.0."
				a0 := LLVMAOTRuntimeABI
					      emitIsBoxedFloatOn: b
					      function: fn
					      value: ao
					      allowSmi: isCond not
					      checkSmiExact: isCond not
					      failBlock: scalarHdr.
				acc0Ssa add: a0.
				use32 := false ]
			ifFalse: [
				| isS okBlk |
				isS := b icmp: #ne lhs: (b and: ao and: (LLVMValue i64: 1)) rhs: (LLVMValue i64: 0).
				okBlk := fn appendBlock: 'va_ok'.
				b condBr: isS then: okBlk else: scalarHdr.
				b positionAtEnd: okBlk.
				a0 := b ashr: ao by: (LLVMValue i64: 3).
				acc0Ssa add: a0.

				use32 := false.
				rop = 'add' ifTrue: [
					| dlo dhi bounds |
					dlo := div first.
					dhi := div second.
					bounds := dlo = dhi ifTrue: [ { dhi } ] ifFalse: [ { dhi. dlo } ].
					bounds do: [ :bval |
						bval ~= 0 ifTrue: [
							self emitVecAccumulatorOverflowGuardCnt: cntV init: a0 step: bval failBlock: scalarHdr ] ].
					((self class vecChunkSize * dlo) >= (-1 bitShift: 30)
						and: [ (self class vecChunkSize * dhi) <= ((1 bitShift: 30) - 1) ]) ifTrue: [
						use32 := true ] ] ].
		redUseI32 add: use32 ].
	^ { acc0Ssa asArray. redUseI32 asArray }
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecAccumulatorOverflowGuardCnt: cntV init: a0 step: bval failBlock: failBlk [

	| b mo mp mf1 so ss sf2 top tmsk in61 anyOv noOv ok ovBlk |
	b := self builder.
	mo := b smulWithOverflow: cntV and: (LLVMValue i64: bval).
	mp := b extractValue: mo index: 0.
	mf1 := b extractValue: mo index: 1.
	so := b saddWithOverflow: a0 and: mp.
	ss := b extractValue: so index: 0.
	sf2 := b extractValue: so index: 1.
	top := b lshr: ss by: (LLVMValue i64: 60).
	tmsk := b and: (b add: top and: (LLVMValue i64: 1)) and: (LLVMValue i64: 15).
	in61 := b icmp: #ule lhs: tmsk rhs: (LLVMValue i64: 1).
	anyOv := b or: mf1 and: sf2.
	noOv := b icmp: #eq lhs: anyOv rhs: (LLVMValue i1: 0).
	ok := b and: in61 and: noOv.
	ovBlk := self function appendBlock: 'vaov_ok'.
	b condBr: ok then: ovBlk else: failBlk.
	b positionAtEnd: ovBlk
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecStoreTaggedStateForPlan: plan iv: ivVal accVals: accVals [

	^ self
		  emitVecStoreTaggedStateForPlan: plan
		  iv: ivVal
		  accVals: accVals
		  failBlock: nil
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> emitVecStoreTaggedStateForPlan: plan iv: ivVal accVals: accVals failBlock: failBlkOrNil [

	| b iSmi encodedAccs |
	b := self builder.
	encodedAccs := OrderedCollection new: (plan at: #reductions) size.
	(plan at: #reductions) withIndexDo: [ :red :rIdx |
		| rop aVal enc |
		rop := red second.
		aVal := accVals at: rIdx.
		enc := rop = 'fadd'
			       ifTrue: [
				       LLVMAOTRuntimeABI
					       emitEncodeSmallFloat64On: b
					       function: self function
					       value: aVal
					       zeroOkBranchHint: true
					       failBlock: failBlkOrNil ]
			       ifFalse: [
				       LLVMAOTRuntimeABI emitTaggedSmiFromSignedRawI64: aVal on: b ].
		encodedAccs add: enc ].
	iSmi := LLVMAOTRuntimeABI emitTaggedNonNegSmiFromRawI64: ivVal on: b.
	self store: iSmi toTempAt: (plan at: #ivTemp).
	(plan at: #reductions) withIndexDo: [ :red :rIdx |
		self store: (encodedAccs at: rIdx) toTempAt: red first ]
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> loadVecSlotOop: refStr [

	| b |
	b := self builder.
	refStr = 'rcvr' ifTrue: [ ^ self loadReceiver ].
	(refStr beginsWith: 'tmp_') ifTrue: [
		^ self loadTempAt: (refStr copyFrom: 5 to: refStr size) asInteger ].
	(refStr beginsWith: 'lit_') ifTrue: [
		| li mPtr |
		li := (refStr copyFrom: 5 to: refStr size) asInteger.
		mPtr := b intToPtr: self loadMethod type: LLVMType ptr.
		b assumeSpurObjectPtr: mPtr.
		^ b
			  load: LLVMType i64
			  from: (b gepI8: mPtr offset: (LLVMAOTFrameModel literalByteOffset: li))
			  align: 8
			  tbaa: self module tbaaSpurMethodLiteralId ].
	self error: 'Unknown invariant slot ref: ' , refStr
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> patchPhiLineAt: lineIdx inBlock: block reg: reg type: anLLVMType incoming: pairsArray [

	| line |
	line := String streamContents: [ :s |
		        s
			        nextPutAll: reg irOperand;
			        nextPutAll: ' = phi ';
			        nextPutAll: anLLVMType irString;
			        space.
		        pairsArray withIndexDo: [ :pair :i |
			        i > 1 ifTrue: [ s nextPutAll: ', ' ].
			        s
				        nextPutAll: '[ ';
				        nextPutAll: pair key irOperand;
				        nextPutAll: ', %';
				        nextPutAll: pair value name;
				        nextPutAll: ' ]' ] ].
	block instructions at: lineIdx put: line
]

{ #category : 'vector codegen' }
LLVMAOTSpecializationAndVectorPass >> vecElementTypeAndAlignFor: atype [

	atype = 'Float32Array' ifTrue: [ ^ { LLVMType float. 4 } ].
	atype = 'Float64Array' ifTrue: [ ^ { LLVMType double. 8 } ].
	atype = 'WordArray' ifTrue: [ ^ { LLVMType i32. 4 } ].
	^ { LLVMType i8. 1 }
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> hasM4bHints [
	"Return true when M4 specialization, unroll, or M5 vectorization hints are present."

	^ self specializations isNotEmpty
		  or: [ unrollCount notNil or: [ vectorizeEnabled == true ] ]
]

{ #category : 'public - queries' }
LLVMAOTSpecializationAndVectorPass >> shouldPinInHybridAutoWithBytecodeSize: bytecodeSize [
	"Match M8 selective Hybrid pin=auto policy (bit 3 / 8): pin compact M4/M5 kernels
	 with zero residual sends or a zero-send outermost loop reachable from pc=0."

	| primaryState resSends hasBackEdge |
	(self hasM4bHints and: [ bytecodeSize <= 256 ]) ifFalse: [ ^ false ].
	primaryState := specTypesByPcList isEmpty
		                ifTrue: [ nil ]
		                ifFalse: [ specTypesByPcList first ].
	resSends := self residualSendsForPrimaryState: primaryState.
	hasBackEdge := self decoder hasBackwardJump.
	(resSends isEmpty and: [
		 hasBackEdge or: [ self hasSmallFloatOpsForPrimaryState: primaryState ] ])
		ifTrue: [ ^ true ].
	^ self hasZeroSendOuterReachableWithResSends: resSends
]

{ #category : 'private - pin policy' }
LLVMAOTSpecializationAndVectorPass >> hasSmallFloatOpsForPrimaryState: primaryState [

	(specializations isNotEmpty
		 and: [ (specializations first at: 'types') values includes: 'SmallFloat64' ])
		ifTrue: [ ^ true ].
	primaryState ifNil: [ ^ false ].
	primaryState valuesDo: [ :st |
		(st second anySatisfy: [ :t | t = 'SmallFloat64' ]) ifTrue: [ ^ true ].
		(st third anySatisfy: [ :t | t = 'SmallFloat64' ]) ifTrue: [ ^ true ] ].
	^ false
]

{ #category : 'private - pin policy' }
LLVMAOTSpecializationAndVectorPass >> residualSendsForPrimaryState: primaryState [
	"Return { pc. nargs } pairs for sends not statically eliminated inline."

	| dec out inlineSpecials specialNArgs heapTypes |
	dec := self decoder.
	out := OrderedCollection new.
	inlineSpecials := #( 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 118 119 120 126 127 ).
	specialNArgs := LLVMSistaDecoder specialSelectorArgCounts.
	heapTypes := self class heapSpecTypes.
	dec reachablePCs do: [ :lpc |
		| ins op stPc inDepth pt |
		ins := dec byPc at: lpc.
		op := ins opcode.
		stPc := primaryState ifNotNil: [ primaryState at: lpc ifAbsent: [ nil ] ].
		inDepth := dec depthAtPc: lpc.
		pt := [ :zeroIdx |
		      (stPc isNil or: [ zeroIdx < 0 or: [ zeroIdx >= stPc third size ] ])
			      ifTrue: [ nil ]
			      ifFalse: [ stPc third at: zeroIdx + 1 ] ].
		((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
			| lIdx lNa knownEntry |
			lIdx := ins sendLiteralIndex.
			lNa := ins sendNumArgs.
			knownEntry := knownSendMap at: lIdx ifAbsent: [ nil ].
			(knownEntry notNil and: [
				 knownEntry third = lNa and: [
					 stPc isNil or: [
						 | rType aTypes |
						 rType := pt value: inDepth - lNa - 1.
						 aTypes := (0 to: lNa - 1) collect: [ :j |
							           pt value: inDepth - lNa + j ].
						 self
							 isKnownSendKind: knownEntry second
							 compatibleRcvr: rType
							 argTypes: aTypes ] ] ]) ifFalse: [ out add: { lpc. lNa } ] ].
		op = 235 ifTrue: [ out add: { lpc. ins sendNumArgs } ].
		(op between: 96 and: 127) ifTrue: [
			(inlineSpecials includes: op) ifFalse: [
				op = 112
					ifTrue: [
						(stPc notNil and: [ heapTypes includes: (pt value: inDepth - 2) ])
							ifFalse: [ out add: { lpc. 1 } ] ]
					ifFalse: [
						op = 113
							ifTrue: [
								| rt vt |
								rt := pt value: inDepth - 3.
								vt := pt value: inDepth - 1.
								(stPc notNil and: [
									 (heapTypes includes: rt) and: [
										 (rt = 'Float64Array' and: [ vt = 'SmallInteger' ]) not ] ])
									ifFalse: [ out add: { lpc. 2 } ] ]
							ifFalse: [
								op = 114
									ifTrue: [
										(stPc notNil and: [ heapTypes includes: (pt value: inDepth - 1) ])
											ifFalse: [ out add: { lpc. 0 } ] ]
									ifFalse: [
										out add: { lpc. (specialNArgs at: op - 96 + 1) } ] ] ] ] ] ].
	^ out
]

{ #category : 'private - pin policy' }
LLVMAOTSpecializationAndVectorPass >> hasZeroSendOuterReachableWithResSends: resSends [

	| backRanges outerRanges zeroSendOuterHeaders sendOuterRanges outsideSends visited work dec |
	dec := self decoder.
	backRanges := dec reachableInstructions
		              select: [ :ins | ins isBackwardJump ]
		              thenCollect: [ :ins | { ins jumpTarget. ins pc } ].
	backRanges isEmpty ifTrue: [ ^ false ].

	outerRanges := backRanges reject: [ :pair |
		               backRanges anySatisfy: [ :other |
			               other first <= pair first
				               and: [ pair second <= other second
				               and: [ (other first = pair first and: [ other second = pair second ]) not ] ] ] ].
	zeroSendOuterHeaders := Set new.
	sendOuterRanges := OrderedCollection new.
	outerRanges do: [ :pair |
		(resSends anySatisfy: [ :sp | sp first between: pair first and: pair second ])
			ifTrue: [ sendOuterRanges add: pair ]
			ifFalse: [ zeroSendOuterHeaders add: pair first ] ].
	zeroSendOuterHeaders isEmpty ifTrue: [ ^ false ].

	outsideSends := resSends reject: [ :sp |
		                backRanges anySatisfy: [ :br | sp first between: br first and: br second ] ].
	(outsideSends size <= 1 and: [ outsideSends allSatisfy: [ :sp | sp second = 0 ] ])
		ifFalse: [ ^ false ].

	visited := Set new.
	work := OrderedCollection with: 0.
	[ work isEmpty ] whileFalse: [
		| cur ins |
		cur := work removeLast.
		((visited includes: cur)
			or: [ (dec byPc includesKey: cur) not
			or: [ sendOuterRanges anySatisfy: [ :sr | cur between: sr first and: sr second ] ] ])
			ifFalse: [
				(zeroSendOuterHeaders includes: cur) ifTrue: [ ^ true ].
				visited add: cur.
				ins := dec byPc at: cur.
				(self successorsForInstruction: ins) do: [ :s | work add: s ] ] ].
	^ false
]

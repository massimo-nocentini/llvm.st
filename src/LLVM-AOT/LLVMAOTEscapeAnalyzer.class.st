"
I perform sound intraprocedural escape and bailout-liveness analysis over a decoded SistaV1 method (`LLVMSistaDecoder`) to support `<llvmStackAlloc: #(Point Rectangle)>` scalar replacement of aggregates (SROA) in Pass 3 Offline AOT and live ORC compilation (`LLVMAOTSliceLowering`).

A `Point` (`@`, opcode 107) or `Rectangle` (`Point>>corner:` on two non-escaping scalarized `Point`s) allocation is promoted to `entry:`-block `alloca i64` scalar slots (which LLVM `sroa`/`mem2reg` eliminates into registers with zero Spur64 heap allocation) ONLY when I statically prove:
1. The allocated object never escapes via return, ivar/remote-temp/array/closure/global store, unknown send, identity comparison, or ambiguous CFG join;
2. The allocated object is never live across any instruction that can bail out or trigger a safepoint/GC, ensuring 100% deoptimization and GC soundness without needing runtime heap materialization on cold paths.

`Point>>corner:` sorts the coordinates of its two points, so a `Rectangle` is scalarised only when all four are known `SmallInteger`s, which the lowering can sort inline.

Some of these proofs read the literal frame (the selector `corner:` and numeric literals), which is not part of the AOT key. `dependsOnLiterals` tells the lowering that the code must be keyed on the literals too; with `trustsLiterals: false` (static tables) I make no such proof.

Limit: `<llvmStackAlloc:>` with `Rectangle` assumes the standard `Point>>corner:` and `Rectangle` accessors. Installed code does not notice a later redefinition of them; retire it by hand.

Any allocation that escapes or is live across a bailout is conservatively rejected and falls back to standard Spur64 heap allocation.
"
Class {
	#name : 'LLVMAOTEscapeAnalyzer',
	#superclass : 'Object',
	#instVars : [
		'method',
		'decoder',
		'numTemps',
		'allowedClasses',
		'hasExplicitStackAllocPragma',
		'guardedNumericArgIndices',
		'escapedSites',
		'inStatesByPc',
		'liveTempsByPc',
		'liveStackByPc',
		'pointSites',
		'rectSites',
		'consumersByPc',
		'rectConstituents',
		'trustsLiterals',
		'unorderedPointSites'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'analyzing' }
LLVMAOTEscapeAnalyzer class >> analyzeMethod: aMethod decoder: aDecoder numTemps: numTempsInt [

	^ self
		  analyzeMethod: aMethod
		  decoder: aDecoder
		  numTemps: numTempsInt
		  guardedNumericArgIndices: #(  )
]

{ #category : 'analyzing' }
LLVMAOTEscapeAnalyzer class >> analyzeMethod: aMethod decoder: aDecoder numTemps: numTempsInt guardedNumericArgIndices: argIdxCollection [

	^ self new
		  guardedNumericArgIndices: argIdxCollection;
		  analyzeMethod: aMethod
		  decoder: aDecoder
		  numTemps: numTempsInt;
		  yourself
]

{ #category : 'accessing' }
LLVMAOTEscapeAnalyzer >> allowedClasses [

	^ allowedClasses ifNil: [ #(  ) ]
]

{ #category : 'analyzing' }
LLVMAOTEscapeAnalyzer >> analyzeMethod: aMethod decoder: aDecoder numTemps: numTempsInt [

	| changed |
	method := aMethod.
	decoder := aDecoder.
	numTemps := numTempsInt.
	allowedClasses := self resolveAllowedClassesFor: aMethod.
	escapedSites := Set new.
	pointSites := Set new.
	rectSites := Set new.
	consumersByPc := Dictionary new.
	rectConstituents := Dictionary new.
	unorderedPointSites := Set new.
	inStatesByPc := Dictionary new.
	liveTempsByPc := Dictionary new.
	liveStackByPc := Dictionary new.

	allowedClasses isEmpty ifTrue: [ ^ self ].

	self computeBackwardLiveness.

	changed := true.
	[ changed ] whileTrue: [
		| prevEscapedCount |
		prevEscapedCount := escapedSites size.
		self runForwardAbstractFlow.
		self pruneEscapedAcrossBailouts.
		changed := escapedSites size > prevEscapedCount ].

	self finalizePlan
]

{ #category : 'querying' }
LLVMAOTEscapeAnalyzer >> consumerAtPc: aPc [
	"Answer a Dictionary describing an SROA consumer at aPc, or nil if normal lowering should be used."

	^ consumersByPc at: aPc ifAbsent: [ nil ]
]

{ #category : 'querying' }
LLVMAOTEscapeAnalyzer >> escapedSites [

	^ escapedSites
]

{ #category : 'testing' }
LLVMAOTEscapeAnalyzer >> hasAnyScalarizedSites [

	^ pointSites isNotEmpty or: [ rectSites isNotEmpty ]
]

{ #category : 'testing' }
LLVMAOTEscapeAnalyzer >> hasExplicitStackAllocPragma [

	^ hasExplicitStackAllocPragma == true
]

{ #category : 'testing' }
LLVMAOTEscapeAnalyzer >> isScalarizedPointSite: aPc [

	^ pointSites includes: aPc
]

{ #category : 'testing' }
LLVMAOTEscapeAnalyzer >> isScalarizedRectSite: aPc [

	^ rectSites includes: aPc
]

{ #category : 'accessing' }
LLVMAOTEscapeAnalyzer >> pointSites [

	^ pointSites
]

{ #category : 'accessing' }
LLVMAOTEscapeAnalyzer >> rectSites [

	^ rectSites
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> allowsPoint [

	^ allowedClasses identityIncludes: #Point
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> allowsRectangle [

	^ (allowedClasses identityIncludes: #Rectangle) and: [ self allowsPoint and: [ self trustsLiterals ] ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> canBecomeRectOrigin: rcvrVal corner: argVal [
	"corner: sorts the coordinates. A rectangle is made only of SmallInteger coordinates, so the points of another rectangle qualify."

	^ { rcvrVal. argVal } allSatisfy: [ :each |
		  (self isPointLikeAbstractVal: each) and: [
			  each first ~~ #point or: [ (unorderedPointSites includes: each second) not ] ] ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> canInstructionBailOut: ins abstractState: state inDepth: inDepth [
	"Answer true if ins may bail out to Pass 1 / trigger safepoint/GC while live temps/stack slots remain needed."

	| op |
	op := ins opcode.
	"Pure stack/temp/constant/nop/forward-unconditional-jump ops never bail."
	((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [ ^ false ].
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [ ^ false ].
	((op between: 76 and: 81) or: [ op = 83 or: [ op = 95 ] ]) ifTrue: [ ^ false ].
	(op = 232 or: [ op = 233 ]) ifTrue: [ ^ false ].
	((op between: 208 and: 216) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [ ^ false ].
	(((op between: 176 and: 183) or: [ op = 237 ]) and: [ ins isBackwardJump not ]) ifTrue: [ ^ false ].
	"Returns never bail out into a continuation of this method's body."
	(op between: 88 and: 92) ifTrue: [ ^ false ].
	"Scalarized Point makePoint @ (107) never bails if non-escaped AND both operands are proven SmallInteger/SmallFloat64 constants or typed args!"
	(op = 107 and: [ self allowsPoint and: [ (escapedSites includes: ins pc) not ] ]) ifTrue: [
		| xv yv |
		xv := self stackValAt: inDepth - 1 in: state.
		yv := self stackValAt: inDepth in: state.
		((self isNumericAbstractVal: xv) and: [ self isNumericAbstractVal: yv ]) ifTrue: [ ^ false ] ].
	"Scalarized Point x/y never bail."
	(op = 126 or: [ op = 127 ]) ifTrue: [
		| rcvrVal |
		rcvrVal := self stackValAt: inDepth in: state.
		(self isPointLikeAbstractVal: rcvrVal) ifTrue: [ ^ false ] ].
	"Scalarized Rectangle corner: and accessors never bail."
	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		| sel na rcvrVal |
		sel := self selectorForSend: ins.
		na := ins sendNumArgs.
		rcvrVal := self stackValAt: inDepth - na in: state.
		(na = 0 and: [ (self isRectAbstractVal: rcvrVal) and: [ #( #left #top #right #bottom #origin #corner ) identityIncludes: sel ] ])
			ifTrue: [ ^ false ].
		(na = 1 and: [ sel == #corner: and: [ self allowsRectangle and: [ (escapedSites includes: ins pc) not ] ] ]) ifTrue: [
			| argVal |
			argVal := self stackValAt: inDepth in: state.
			(self canBecomeRectOrigin: rcvrVal corner: argVal) ifTrue: [ ^ false ] ] ].
	^ true
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> computeBackwardLiveness [
	"Standard backward dataflow liveness for temps (0..numTemps-1) and stack slots (1..maxDepth) at each PC."

	| insns changed |
	insns := decoder reachableInstructions.
	insns do: [ :ins |
		liveTempsByPc at: ins pc put: Set new.
		liveStackByPc at: ins pc put: Set new ].

	changed := true.
	[ changed ] whileTrue: [
		changed := false.
		insns reverseDo: [ :ins |
			| pc inDepth succs outTemps outStack inT inS oldTSize oldSSize |
			pc := ins pc.
			inDepth := decoder depthAtPc: pc.
			succs := self successorPcsFor: ins.
			outTemps := Set new.
			outStack := Set new.
			succs do: [ :spc |
				(liveTempsByPc at: spc ifAbsent: [ nil ]) ifNotNil: [ :s | outTemps addAll: s ].
				(liveStackByPc at: spc ifAbsent: [ nil ]) ifNotNil: [ :s | outStack addAll: s ] ].

			inT := outTemps copy.
			inS := outStack copy.
			self
				transferLivenessFor: ins
				inDepth: inDepth
				temps: inT
				stack: inS.

			oldTSize := (liveTempsByPc at: pc) size.
			oldSSize := (liveStackByPc at: pc) size.
			(liveTempsByPc at: pc) addAll: inT.
			(liveStackByPc at: pc) addAll: inS.
			((liveTempsByPc at: pc) size > oldTSize or: [ (liveStackByPc at: pc) size > oldSSize ])
				ifTrue: [ changed := true ] ] ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> emptyStateForDepth: aDepth [

	| temps stack typeHints |
	temps := Array new: numTemps withAll: #unknown.
	typeHints := self resolveNumericArgIndices.
	typeHints do: [ :argIdx |
		(argIdx between: 0 and: numTemps - 1) ifTrue: [
			temps at: argIdx + 1 put: #knownNumeric ] ].
	stack := Array new: aDepth withAll: #unknown.
	^ { temps. stack }
]

{ #category : 'testing' }
LLVMAOTEscapeAnalyzer >> dependsOnLiterals [
	"Answer true if my plan holds only for this literal frame: a rectangle (selector corner:) or a scalarised point with a literal coordinate."

	^ rectSites isNotEmpty or: [
		  pointSites anySatisfy: [ :pc |
			  | inDepth state |
			  inDepth := decoder depthAtPc: pc.
			  state := inStatesByPc at: pc.
			  (self isLiteralAbstractVal: (self stackValAt: inDepth - 1 in: state)) or: [
				  self isLiteralAbstractVal: (self stackValAt: inDepth in: state) ] ] ]
]

{ #category : 'accessing' }
LLVMAOTEscapeAnalyzer >> guardedNumericArgIndices: aCollection [

	guardedNumericArgIndices := aCollection ifNil: [ #(  ) ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> resolveNumericArgIndices [

	^ guardedNumericArgIndices ifNil: [ #(  ) ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> finalizePlan [

	| allPts allRcs |
	allPts := Set new.
	allRcs := Set new.
	consumersByPc := Dictionary new.

	decoder reachableInstructions do: [ :ins |
		| pc op state inDepth |
		pc := ins pc.
		op := ins opcode.
		inDepth := decoder depthAtPc: pc.
		state := inStatesByPc at: pc ifAbsent: [ nil ].
		state ifNotNil: [
			(op = 107 and: [ self allowsPoint and: [ (escapedSites includes: pc) not ] ]) ifTrue: [
				allPts add: pc ].
			(op = 126 or: [ op = 127 ]) ifTrue: [
				| rv |
				rv := self stackValAt: inDepth in: state.
				(self isPointLikeAbstractVal: rv) ifTrue: [
					consumersByPc at: pc put: (Dictionary new
						 at: #kind put: #pointCoord;
						 at: #isY put: (op = 127);
						 at: #source put: rv;
						 yourself) ] ].
			((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
				| sel na rv |
				sel := self selectorForSend: ins.
				na := ins sendNumArgs.
				rv := self stackValAt: inDepth - na in: state.
				(na = 1 and: [ sel == #corner: and: [ self allowsRectangle and: [ (escapedSites includes: pc) not ] ] ]) ifTrue: [
					| av |
					av := self stackValAt: inDepth in: state.
					(self canBecomeRectOrigin: rv corner: av) ifTrue: [
						allRcs add: pc.
						consumersByPc at: pc put: (Dictionary new
							 at: #kind put: #makeRect;
							 at: #allocPc put: pc;
							 at: #originSource put: rv;
							 at: #cornerSource put: av;
							 yourself) ] ].
				(na = 0 and: [ (self isRectAbstractVal: rv) and: [ #( #left #top #right #bottom #origin #corner ) identityIncludes: sel ] ])
					ifTrue: [
						consumersByPc at: pc put: (Dictionary new
							 at: #kind put: #rectAccessor;
							 at: #selector put: sel;
							 at: #source put: rv;
							 yourself) ] ] ] ].

	pointSites := allPts.
	rectSites := allRcs
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> isLiteralAbstractVal: aVal [

	^ #( #literalSmallInteger #literalNumeric ) identityIncludes: aVal
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> isNumericAbstractVal: aVal [

	^ #( #knownNumeric #knownSmallInteger #literalNumeric #literalSmallInteger ) identityIncludes: aVal
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> isPointLikeAbstractVal: aVal [

	aVal isArray ifFalse: [ ^ false ].
	(#( #point #rectOrigin #rectCorner ) identityIncludes: aVal first) ifFalse: [ ^ false ].
	^ (escapedSites includes: aVal second) not
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> isRectAbstractVal: aVal [

	aVal isArray ifFalse: [ ^ false ].
	aVal first == #rect ifFalse: [ ^ false ].
	^ (escapedSites includes: aVal second) not
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> markAbstractValEscaped: aVal [

	aVal isArray ifFalse: [ ^ self ].
	self markSiteEscaped: aVal second
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> markSiteEscaped: aPc [

	(escapedSites includes: aPc) ifTrue: [ ^ self ].
	escapedSites add: aPc.
	(rectConstituents at: aPc ifAbsent: [ nil ]) ifNotNil: [ :pair |
		self markAbstractValEscaped: pair first.
		self markAbstractValEscaped: pair second ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> mergeAbstractVal: a with: b [

	a = b ifTrue: [ ^ a ].
	a == #uninit ifTrue: [ ^ b ].
	b == #uninit ifTrue: [ ^ a ].
	((self isNumericAbstractVal: a) and: [ self isNumericAbstractVal: b ]) ifTrue: [
		^ ((self isLiteralAbstractVal: a) or: [ self isLiteralAbstractVal: b ])
			  ifTrue: [ #literalNumeric ]
			  ifFalse: [ #knownNumeric ] ].
	"Any mismatch involving an allocated site forces that site to escape conservatively."
	self markAbstractValEscaped: a.
	self markAbstractValEscaped: b.
	^ #unknown
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> mergeState: outState intoPc: targetPc [

	| cur changed newTemps newStack liveT maskedTemps |
	liveT := liveTempsByPc at: targetPc ifAbsent: [ Set new ].
	maskedTemps := outState first copy.
	1 to: maskedTemps size do: [ :i |
		(liveT includes: i - 1) ifFalse: [ maskedTemps at: i put: #unknown ] ].
	cur := inStatesByPc at: targetPc ifAbsent: [ nil ].
	cur ifNil: [
		inStatesByPc at: targetPc put: { maskedTemps. outState second copy }.
		^ true ].
	changed := false.
	newTemps := cur first copy.
	1 to: newTemps size do: [ :i |
		| merged |
		merged := self mergeAbstractVal: (cur first at: i) with: (maskedTemps at: i).
		merged = (cur first at: i) ifFalse: [
			newTemps at: i put: merged.
			changed := true ] ].
	newStack := cur second copy.
	1 to: (newStack size min: outState second size) do: [ :i |
		| merged |
		merged := self mergeAbstractVal: (cur second at: i) with: (outState second at: i).
		merged = (cur second at: i) ifFalse: [
			newStack at: i put: merged.
			changed := true ] ].
	changed ifTrue: [ inStatesByPc at: targetPc put: { newTemps. newStack } ].
	^ changed
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> pruneEscapedAcrossBailouts [

	decoder reachableInstructions do: [ :ins |
		| pc inDepth state |
		pc := ins pc.
		inDepth := decoder depthAtPc: pc.
		state := inStatesByPc at: pc ifAbsent: [ nil ].
		(state notNil and: [ self canInstructionBailOut: ins abstractState: state inDepth: inDepth ]) ifTrue: [
			| liveT liveS |
			liveT := liveTempsByPc at: pc ifAbsent: [ #(  ) ].
			liveS := liveStackByPc at: pc ifAbsent: [ #(  ) ].
			liveT do: [ :tIdx |
				(tIdx between: 0 and: numTemps - 1) ifTrue: [
					self markAbstractValEscaped: (state first at: tIdx + 1) ] ].
			liveS do: [ :sIdx |
				(sIdx between: 1 and: state second size) ifTrue: [
					self markAbstractValEscaped: (state second at: sIdx) ] ] ] ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> resolveAllowedClassesFor: aMethod [

	| explicit |
	(aMethod isKindOf: LLVMAOTMethodSpec) ifTrue: [
		explicit := aMethod stackAllocClasses.
		hasExplicitStackAllocPragma := explicit notNil and: [ explicit isNotEmpty ].
		^ hasExplicitStackAllocPragma
			  ifTrue: [ explicit ]
			  ifFalse: [ #( #Point ) ] ].
	aMethod isCompiledMethod ifTrue: [
		explicit := LLVMAOTPragmaPlugin stackAllocClassesForMethod: aMethod.
		hasExplicitStackAllocPragma := explicit notNil and: [ explicit isNotEmpty ].
		^ hasExplicitStackAllocPragma
			  ifTrue: [ explicit ]
			  ifFalse: [ #( #Point ) ] ].
	hasExplicitStackAllocPragma := false.
	^ #(  )
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> runForwardAbstractFlow [

	| insns changed |
	inStatesByPc := Dictionary new.
	rectConstituents := Dictionary new.
	insns := decoder reachableInstructions.
	insns isEmpty ifTrue: [ ^ self ].
	inStatesByPc at: insns first pc put: (self emptyStateForDepth: (decoder depthAtPc: insns first pc)).

	changed := true.
	[ changed ] whileTrue: [
		changed := false.
		insns do: [ :ins |
			| pc state inDepth outState |
			pc := ins pc.
			state := inStatesByPc at: pc ifAbsent: [ nil ].
			state ifNotNil: [
				inDepth := decoder depthAtPc: pc.
				outState := self stepAbstractInstruction: ins state: state inDepth: inDepth.
				(self successorPcsFor: ins) do: [ :spc |
					(self mergeState: outState intoPc: spc) ifTrue: [ changed := true ] ] ] ] ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> selectorForSend: ins [

	| litIdx lit |
	method isCompiledMethod ifFalse: [ ^ nil ].
	litIdx := ins sendLiteralIndex.
	litIdx ifNil: [ ^ nil ].
	lit := [ method literalAt: litIdx + 1 ] on: Error do: [ :ignore | nil ].
	^ lit isSymbol
		  ifTrue: [ lit ]
		  ifFalse: [ nil ]
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> stackValAt: oneBasedIndex in: aState [

	| stk |
	stk := aState second.
	(oneBasedIndex between: 1 and: stk size) ifFalse: [ ^ #unknown ].
	^ stk at: oneBasedIndex
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> pushAbstractValue: aVal ontoStack: stack depth: inDepth [

	| newStack |
	newStack := Array new: inDepth + 1 withAll: #unknown.
	1 to: inDepth do: [ :i | newStack at: i put: (stack at: i) ].
	newStack at: inDepth + 1 put: aVal.
	^ newStack
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> replaceTopN: popCount onStack: stack depth: inDepth with: aVal [

	| resDepth newStack |
	resDepth := inDepth - popCount + 1.
	newStack := Array new: resDepth withAll: #unknown.
	1 to: resDepth - 1 do: [ :i | newStack at: i put: (stack at: i) ].
	newStack at: resDepth put: aVal.
	^ newStack
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> stepLiteralPush: ins temps: temps stack: stack inDepth: inDepth [

	| op litIdx lit litVal |
	op := ins opcode.
	litIdx := (op between: 32 and: 63)
		          ifTrue: [ op - 32 ]
		          ifFalse: [ ins literalIndex ].
	lit := method isCompiledMethod
		       ifTrue: [ [ method literalAt: litIdx + 1 ] on: Error do: [ :ignore | nil ] ]
		       ifFalse: [ nil ].
	litVal := #unknown.
	self trustsLiterals ifTrue: [
		lit class == SmallInteger ifTrue: [ litVal := #literalSmallInteger ].
		lit class == SmallFloat64 ifTrue: [ litVal := #literalNumeric ] ].
	^ { temps. (self pushAbstractValue: litVal ontoStack: stack depth: inDepth) }
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> stepSpecialSend: ins temps: temps stack: stack inDepth: inDepth [

	| op na base |
	op := ins opcode.
	op = 107 ifTrue: [
		| resVal |
		self markAbstractValEscaped: (stack at: inDepth - 1).
		self markAbstractValEscaped: (stack at: inDepth).
		(#( #knownSmallInteger #literalSmallInteger ) includesAll: { (stack at: inDepth - 1). (stack at: inDepth) }) ifFalse: [
			unorderedPointSites add: ins pc ].
		resVal := (self allowsPoint and: [ (escapedSites includes: ins pc) not ])
			          ifTrue: [ { #point. ins pc } ]
			          ifFalse: [ #unknown ].
		^ { temps. (self replaceTopN: 2 onStack: stack depth: inDepth with: resVal) } ].

	(op = 126 or: [ op = 127 ]) ifTrue: [
		| rv newStack |
		rv := stack at: inDepth.
		(self isPointLikeAbstractVal: rv) ifFalse: [ self markAbstractValEscaped: rv ].
		newStack := stack copy.
		newStack at: inDepth put: #unknown.
		^ { temps. newStack } ].

	na := LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1.
	base := inDepth - na.
	base to: inDepth do: [ :idx | self markAbstractValEscaped: (stack at: idx) ].
	^ { temps. (self replaceTopN: na + 1 onStack: stack depth: inDepth with: #unknown) }
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> stepLiteralSend: ins temps: temps stack: stack inDepth: inDepth [

	| sel na base rv av newStack |
	sel := self selectorForSend: ins.
	na := ins sendNumArgs.
	base := inDepth - na.
	rv := stack at: base.
	(na = 1 and: [ sel == #corner: and: [ self allowsRectangle and: [ (escapedSites includes: ins pc) not ] ] ]) ifTrue: [
		av := stack at: inDepth.
		(self canBecomeRectOrigin: rv corner: av) ifTrue: [
			rectConstituents at: ins pc put: { rv. av }.
			^ { temps. (self replaceTopN: na + 1 onStack: stack depth: inDepth with: { #rect. ins pc }) } ] ].
	(na = 0 and: [ self isRectAbstractVal: rv ]) ifTrue: [
		(#( #left #top #right #bottom ) identityIncludes: sel) ifTrue: [
			newStack := stack copy.
			newStack at: base put: #unknown.
			^ { temps. newStack } ].
		sel == #origin ifTrue: [
			newStack := stack copy.
			newStack at: base put: { #rectOrigin. rv second }.
			^ { temps. newStack } ].
		sel == #corner ifTrue: [
			newStack := stack copy.
			newStack at: base put: { #rectCorner. rv second }.
			^ { temps. newStack } ] ].
	base to: inDepth do: [ :idx | self markAbstractValEscaped: (stack at: idx) ].
	^ { temps. (self replaceTopN: na + 1 onStack: stack depth: inDepth with: #unknown) }
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> stepArrayOrClosure: ins temps: temps stack: stack inDepth: inDepth [

	| op |
	op := ins opcode.
	op = 231 ifTrue: [
		| k popVals |
		k := ins pushNewArrayCount.
		popVals := ins pushNewArrayPopValues.
		popVals ifTrue: [
			inDepth - k + 1 to: inDepth do: [ :idx |
				self markAbstractValEscaped: (stack at: idx) ].
			^ { temps. (self replaceTopN: k onStack: stack depth: inDepth with: #unknown) } ].
		^ { temps. (self pushAbstractValue: #unknown ontoStack: stack depth: inDepth) } ].

	"pushFullClosure (249): copied values escape!"
	inDepth - ins closurePopCount + 1 to: inDepth do: [ :idx |
		self markAbstractValEscaped: (stack at: idx) ].
	^ { temps. (self replaceTopN: ins closurePopCount onStack: stack depth: inDepth with: #unknown) }
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> stepAbstractInstruction: ins state: state inDepth: inDepth [

	| op temps stack |
	op := ins opcode.
	temps := state first copy.
	stack := state second copy.

	"Push temp"
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		^ { temps. (self pushAbstractValue: (temps at: ins tempIndex + 1) ontoStack: stack depth: inDepth) } ].

	"Dup"
	op = 83 ifTrue: [
		^ { temps. (self pushAbstractValue: (stack at: inDepth) ontoStack: stack depth: inDepth) } ].

	"Pop / store temp"
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		temps at: ins tempIndex + 1 put: (stack at: inDepth).
		^ { temps. (((op between: 208 and: 215) or: [ op = 242 ])
			   ifTrue: [ stack copyFrom: 1 to: inDepth - 1 ]
			   ifFalse: [ stack copy ]) } ].

	"Pop stack top"
	op = 216 ifTrue: [
		^ { temps. (stack copyFrom: 1 to: inDepth - 1) } ].

	"Numeric literal pushes (0, 1, pushInteger 232) are in the bytecodes"
	(op = 80 or: [ op = 81 or: [ op = 232 ] ]) ifTrue: [
		^ { temps. (self pushAbstractValue: #knownSmallInteger ontoStack: stack depth: inDepth) } ].

	"Literal pushes (32..63, 228)"
	((op between: 32 and: 63) or: [ op = 228 ]) ifTrue: [
		^ self stepLiteralPush: ins temps: temps stack: stack inDepth: inDepth ].

	"Pure pushes (ivars, litVars, receiver, booleans, nil, thisContext, pushChar, remote temp)"
	((op between: 0 and: 31) or: [
		 (op between: 76 and: 82) or: [
			 (#( 226 227 233 251 ) includes: op) ] ]) ifTrue: [
		^ { temps. (self pushAbstractValue: #unknown ontoStack: stack depth: inDepth) } ].

	"Nop / unconditional jump"
	(op = 95 or: [ (op between: 176 and: 183) or: [ op = 237 ] ]) ifTrue: [
		^ { temps. stack } ].

	"Conditional jump: consumes condition (must not be a scalarized object)"
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		self markAbstractValEscaped: (stack at: inDepth).
		^ { temps. (stack copyFrom: 1 to: inDepth - 1) } ].

	"Returns: returning a scalarized object forces escape!"
	op = 92 ifTrue: [
		self markAbstractValEscaped: (stack at: inDepth).
		^ { temps. #(  ) } ].
	(op between: 88 and: 91) ifTrue: [ ^ { temps. #(  ) } ].

	"Ivar store / remote temp store: value escapes!"
	((op between: 200 and: 207) or: [ op = 240 or: [ op = 243 or: [ op = 252 or: [ op = 253 ] ] ] ]) ifTrue: [
		self markAbstractValEscaped: (stack at: inDepth).
		^ { temps. (((op between: 200 and: 207) or: [ op = 240 or: [ op = 253 ] ])
			   ifTrue: [ stack copyFrom: 1 to: inDepth - 1 ]
			   ifFalse: [ stack copy ]) } ].

	"pushNewArray (231) / pushFullClosure (249)"
	(op = 231 or: [ op = 249 ]) ifTrue: [
		^ self stepArrayOrClosure: ins temps: temps stack: stack inDepth: inDepth ].

	"Special sends (96..127)"
	(op between: 96 and: 127) ifTrue: [
		^ self stepSpecialSend: ins temps: temps stack: stack inDepth: inDepth ].

	"Literal sends (128..175, 234)"
	((op between: 128 and: 175) or: [ op = 234 ]) ifTrue: [
		^ self stepLiteralSend: ins temps: temps stack: stack inDepth: inDepth ].

	"Super send (235): receiver and args escape"
	op = 235 ifTrue: [
		| na |
		na := ins sendNumArgs.
		inDepth - na to: inDepth do: [ :idx | self markAbstractValEscaped: (stack at: idx) ].
		^ { temps. (self replaceTopN: na + 1 onStack: stack depth: inDepth with: #unknown) } ].

	"Fallback conservative escape"
	1 to: inDepth do: [ :idx | self markAbstractValEscaped: (stack at: idx) ].
	^ { temps. (Array new: ([ decoder depthAtPc: ins nextPc ] on: Error do: [ 0 ]) withAll: #unknown) }
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> successorPcsFor: ins [

	| op |
	op := ins opcode.
	(op between: 88 and: 92) ifTrue: [ ^ #(  ) ].
	((op between: 176 and: 183) or: [ op = 237 ]) ifTrue: [
		^ { ins jumpTarget } ].
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		^ { ins jumpTarget. ins nextPc } ].
	^ { ins nextPc }
]

{ #category : 'private' }
LLVMAOTEscapeAnalyzer >> transferLivenessFor: ins inDepth: inDepth temps: liveT stack: liveS [

	| op |
	op := ins opcode.
	"Push temp: defines stack[inDepth+1], uses temp[idx]"
	((op between: 64 and: 75) or: [ op = 229 ]) ifTrue: [
		liveS remove: inDepth + 1 ifAbsent: [ ].
		liveT add: ins tempIndex.
		^ self ].
	"Dup: defines stack[inDepth+1], uses stack[inDepth]"
	op = 83 ifTrue: [
		liveS remove: inDepth + 1 ifAbsent: [ ].
		liveS add: inDepth.
		^ self ].
	"Store / popStore temp: defines temp[idx], uses stack[inDepth]"
	((op between: 208 and: 215) or: [ op = 242 or: [ op = 245 ] ]) ifTrue: [
		liveT remove: ins tempIndex ifAbsent: [ ].
		liveS add: inDepth.
		^ self ].
	"Pop stack top"
	op = 216 ifTrue: [
		liveS remove: inDepth ifAbsent: [ ].
		^ self ].
	"Pure pushes: define stack[inDepth+1]"
	((op between: 0 and: 63) or: [
		 (op between: 76 and: 82) or: [
			 (#( 226 227 228 232 233 251 ) includes: op) ] ]) ifTrue: [
		liveS remove: inDepth + 1 ifAbsent: [ ].
		^ self ].
	"Return top: uses stack[inDepth]"
	op = 92 ifTrue: [
		liveS add: inDepth.
		^ self ].
	"Conditional jump: uses stack[inDepth]"
	((op between: 184 and: 199) or: [ op = 238 or: [ op = 239 ] ]) ifTrue: [
		liveS add: inDepth.
		^ self ].
	"Ivar / remote temp store: uses stack[inDepth]"
	((op between: 200 and: 207) or: [ op = 240 or: [ op = 243 or: [ op = 252 or: [ op = 253 ] ] ] ]) ifTrue: [
		liveS add: inDepth.
		^ self ].
	"pushNewArray"
	op = 231 ifTrue: [
		| k popVals resDepth |
		k := ins pushNewArrayCount.
		popVals := ins pushNewArrayPopValues.
		resDepth := popVals
			            ifTrue: [ inDepth - k + 1 ]
			            ifFalse: [ inDepth + 1 ].
		liveS remove: resDepth ifAbsent: [ ].
		popVals ifTrue: [ inDepth - k + 1 to: inDepth do: [ :i | liveS add: i ] ].
		^ self ].
	"pushFullClosure"
	op = 249 ifTrue: [
		| popCount resDepth |
		popCount := ins closurePopCount.
		resDepth := inDepth - popCount + 1.
		liveS remove: resDepth ifAbsent: [ ].
		inDepth - popCount + 1 to: inDepth do: [ :i | liveS add: i ].
		^ self ].
	"Special sends"
	(op between: 96 and: 127) ifTrue: [
		| na base |
		na := LLVMSistaDecoder specialSelectorArgCounts at: op - 96 + 1.
		base := inDepth - na.
		liveS remove: base ifAbsent: [ ].
		base to: inDepth do: [ :i | liveS add: i ].
		^ self ].
	"Literal & super sends"
	((op between: 128 and: 175) or: [ op = 234 or: [ op = 235 ] ]) ifTrue: [
		| na base |
		na := ins sendNumArgs.
		base := inDepth - na.
		liveS remove: base ifAbsent: [ ].
		base to: inDepth do: [ :i | liveS add: i ].
		^ self ]
]

{ #category : 'accessing' }
LLVMAOTEscapeAnalyzer >> trustsLiterals [

	^ trustsLiterals ~~ false
]

{ #category : 'accessing' }
LLVMAOTEscapeAnalyzer >> trustsLiterals: aBoolean [

	trustsLiterals := aBoolean
]

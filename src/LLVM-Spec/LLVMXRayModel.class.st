"
I am the headless-safe inspection and lowering model behind the `LLVM-Spec` X-Ray Tool.
Given any `CompiledMethod` and an `LLVMOrcEngine` (defaulting to `LLVMOrcEngine default`), I compute:
- Pass 3 / ORC eligibility (`LLVMAOTEligibility`), `<llvm*>` pragmas, AOT/JIT hints, obsolete-method check, and literal hash;
- decoded SistaV1 bytecode rows (0-based PC, stack depth, accurate `extA`/`extB`-aware mnemonic, OSR and PIC markers), falling back to instruction-only decoding so even ineligible/primitive methods display their full bytecode stream;
- lowered LLVM IR via `LLVMAOTSliceLowering` (using the live `LLVMOrcPlugin` layout when available or `LLVMTargetLayout defaultNativeX86_64WithJIT` offline, enriched from the same single PIC snapshot);
- PC-to-LLVM-IR basic block mapping (`irSliceForPC:`, `irSelectionIntervalForPC:`);
- live Pass 2 PIC sites with resolved monomorphic callees;
- live ORC installation state and one-click Promote / Retire operations.
"
Class {
	#name : 'LLVMXRayModel',
	#superclass : 'Object',
	#instVars : [
		'method',
		'engine',
		'useLivePicFeedback',
		'eligibility',
		'decoder',
		'picProfile',
		'picSitesByPc',
		'artifact',
		'irString',
		'loweringError',
		'usedLiveLayout',
		'usedSpeculativePics'
	],
	#category : 'LLVM-Spec-Model',
	#package : 'LLVM-Spec',
	#tag : 'Model'
}

{ #category : 'instance creation' }
LLVMXRayModel class >> forMethod: aCompiledMethod [

	^ self forMethod: aCompiledMethod engine: LLVMOrcEngine default
]

{ #category : 'instance creation' }
LLVMXRayModel class >> forMethod: aCompiledMethod engine: anLLVMOrcEngine [

	^ self new
		  method: aCompiledMethod;
		  engine: anLLVMOrcEngine;
		  refresh;
		  yourself
]

{ #category : 'accessing' }
LLVMXRayModel >> aotHints [

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ ^ Dictionary new ].
	^ [ LLVMCompiler aotHintsFor: method ]
		  on: Error
		  do: [ Dictionary new ]
]

{ #category : 'accessing' }
LLVMXRayModel >> artifact [

	^ artifact
]

{ #category : 'private' }
LLVMXRayModel >> buildSpeculativePicInputsFromProfile [
	"Build { picMap. epoch } from the already-fetched picProfile snapshot so PIC badges and lowered IR always reflect the exact same AOT epoch."

	| epoch sites picMap hasUsable |
	(useLivePicFeedback and: [
		 self engine useSpeculativePicFeedback and: [ picProfile notNil ] ]) ifFalse: [ ^ nil ].
	epoch := picProfile at: #aotEpoch ifAbsent: [ 0 ].
	sites := picProfile at: #sites ifAbsent: [ #(  ) ].
	(epoch isInteger and: [ epoch > 0 and: [ sites isNotEmpty ] ]) ifFalse: [ ^ nil ].
	picMap := Dictionary new.
	hasUsable := false.
	sites do: [ :site |
		site isMonomorphic ifTrue: [
			picMap at: site bcOff put: site.
			(site isMonomorphicQuick
				 or: [ (site isMonomorphicPure and: [ site resolvedCalleeMethod notNil ])
				 or: [ site rcvrClassIdx = 1 or: [
					 site rcvrClassIdx = 4 or: [
						 site isGenericDispatch and: [
							 (site isArg0Monomorphic and: [ site arg0ClassIdx = 1 or: [ site arg0ClassIdx = 4 ] ])
								 or: [ site isArg1Monomorphic and: [ site arg1ClassIdx = 1 or: [ site arg1ClassIdx = 4 ] ] ] ] ] ] ] ]) ifTrue: [
				hasUsable := true ] ] ].
	hasUsable ifFalse: [ ^ nil ].
	^ { picMap. epoch }
]

{ #category : 'formatting' }
LLVMXRayModel >> bytecodeRows [
	"Answer an Array of Dictionaries describing each decoded SistaV1 bytecode instruction with PC, depth, raw hex, mnemonic, and OSR/PIC badges."

	| osrSet rows |
	decoder ifNil: [ ^ #(  ) ].
	osrSet := (decoder osrPCs ifNil: [ #(  ) ]) asSet.
	rows := OrderedCollection new.
	decoder instructions do: [ :ins |
		| pc depth picSite flags |
		pc := ins pc.
		depth := decoder depthAt
			         ifNil: [ nil ]
			         ifNotNil: [ :map | map at: pc ifAbsent: [ nil ] ].
		picSite := picSitesByPc at: pc ifAbsent: [ nil ].
		flags := OrderedCollection new.
		(osrSet includes: pc) ifTrue: [ flags add: 'OSR' ].
		ins isBackwardJump ifTrue: [ flags add: 'LOOP' ].
		picSite ifNotNil: [
			picSite isPopulated ifTrue: [
				flags add: picSite stateName.
				picSite isGenericDispatch ifTrue: [ flags add: '[Generic]' ] ] ].
		rows add: (Dictionary new
				 at: #pc put: pc;
				 at: #opcode put: ins opcode;
				 at: #depth put: (depth ifNil: [ '-' ] ifNotNil: [ :d | d printString ]);
				 at: #hex put: (self formatHexBytes: ins rawBytes);
				 at: #mnemonic put: (self formatInstruction: ins);
				 at: #flags put: (' ' join: flags);
				 at: #instruction put: ins;
				 at: #picSite put: picSite;
				 yourself) ].
	^ rows asArray
]

{ #category : 'testing' }
LLVMXRayModel >> canPromote [

	^ self engine isAvailable and: [ self isEligible and: [ self isMethodCurrent ] ]
]

{ #category : 'accessing' }
LLVMXRayModel >> decoder [

	^ decoder
]

{ #category : 'diagnostics' }
LLVMXRayModel >> diagnosticsRows [
	"Answer an Array of { Category. Key. Value } rows for the LLVM / ORC & PICs diagnostics table."

	| rows inst verdict pragmas aotH jitH litHash |
	rows := OrderedCollection new.
	verdict := (eligibility notNil and: [ eligibility isEligible ])
		           ifTrue: [ 'ELIGIBLE' ]
		           ifFalse: [ 'INELIGIBLE' ].
	rows add: { 'Eligibility'. 'Verdict'. verdict }.
	self isMethodCurrent ifFalse: [
		rows add: { 'Eligibility'. 'Method Version'. 'OBSOLETE (recompiled; inspect current version)' } ].
	eligibility ifNotNil: [
		rows add: { 'Eligibility'. 'Bytecode Size'. eligibility bytecodeSize printString , ' bytes' }.
		rows add: {
				'Eligibility'.
				'Max Stack Depth'.
				(eligibility maxStackDepth ifNil: [ '-' ] ifNotNil: [ :d | d printString ]) }.
		rows add: {
				'Eligibility'.
				'Backward Jump (OSR)'.
				(eligibility hasBackwardJump ifTrue: [ 'Yes' ] ifFalse: [ 'No' ]) }.
		rows add: {
				'Eligibility'.
				'FNV-1a 64 Hash'.
				(eligibility contentHashHex ifNil: [ '-' ]) }.
		eligibility reasons isNotEmpty ifTrue: [
			rows add: { 'Eligibility'. 'Ineligibility Reasons'. '; ' join: eligibility reasons } ].
		eligibility warnings isNotEmpty ifTrue: [
			rows add: { 'Eligibility'. 'Advisory Warnings'. '; ' join: eligibility warnings } ] ].

	litHash := [ LLVMOrcEngine literalHashFor: method ]
		           on: Error
		           do: [ nil ].
	litHash ifNotNil: [
		rows add: { 'Identity'. 'GC-Invariant lit_hash'. '0x' , (litHash printStringBase: 16) } ].

	pragmas := self llvmPragmas.
	rows add: {
			'Pragmas'.
			'<llvm*> Pragmas'.
			(pragmas isEmpty
				 ifTrue: [ '(none)' ]
				 ifFalse: [ ', ' join: (pragmas collect: #printString) ]) }.
	aotH := self aotHints.
	aotH isNotEmpty ifTrue: [
		rows add: { 'Pragmas'. 'AOT Hints'. aotH printString } ].
	jitH := self jitHints.
	jitH isNotEmpty ifTrue: [
		rows add: { 'Pragmas'. 'JIT Hints'. jitH printString } ].

	rows add: { 'ORC Runtime'. 'Plugin Available'. self engine isAvailable printString }.
	rows add: { 'ORC Runtime'. 'ORC Status'. self orcStatusLabel }.
	inst := self installedMethod.
	inst ifNotNil: [
		rows add: { 'ORC Runtime'. 'Slot Handle'. inst slotHandle printString }.
		rows add: {
				'ORC Runtime'.
				'Slot Flags'.
				inst flags printString
				, (((inst flags bitAnd: 4) ~= 0) ifTrue: [ ' (SPECULATIVE)' ] ifFalse: [ '' ]) }.
		rows add: { 'ORC Runtime'. 'Live Hits'. ([ inst hits printString ] on: Error do: [ '-' ]) } ].

	picProfile ifNotNil: [
		rows add: { 'Pass 2 PICs'. 'AOT Epoch'. (picProfile at: #aotEpoch ifAbsent: [ 0 ]) printString }.
		rows add: {
				'Pass 2 PICs'.
				'Sites (Mono / Poly / Empty)'.
				(picProfile at: #monoCount ifAbsent: [ 0 ]) printString , ' / '
				, (picProfile at: #polyCount ifAbsent: [ 0 ]) printString , ' / '
				, (picProfile at: #emptyCount ifAbsent: [ 0 ]) printString } ].

	^ rows asArray
]

{ #category : 'accessing' }
LLVMXRayModel >> eligibility [

	^ eligibility
]

{ #category : 'accessing' }
LLVMXRayModel >> engine [

	^ engine ifNil: [ engine := LLVMOrcEngine default ]
]

{ #category : 'accessing' }
LLVMXRayModel >> engine: anLLVMOrcEngine [

	engine := anLLVMOrcEngine
]

{ #category : 'private - formatting' }
LLVMXRayModel >> formatArgClassesForSite: aPicSite [

	| a0 a1 |
	(aPicSite isNil or: [ aPicSite nargs <= 0 ]) ifTrue: [ ^ '-' ].
	a0 := (aPicSite isArg0Monomorphic and: [ aPicSite arg0ClassIdx > 0 ])
		      ifTrue: [ aPicSite arg0ClassName ifNil: [ '*' ] ]
		      ifFalse: [ nil ].
	aPicSite nargs = 1 ifTrue: [ ^ a0 ifNil: [ '-' ] ].
	a1 := (aPicSite isArg1Monomorphic and: [ aPicSite arg1ClassIdx > 0 ])
		      ifTrue: [ aPicSite arg1ClassName ifNil: [ '*' ] ]
		      ifFalse: [ nil ].
	(a0 isNil and: [ a1 isNil ]) ifTrue: [ ^ '-' ].
	^ '(' , (a0 ifNil: [ '*' ]) , ', ' , (a1 ifNil: [ '*' ]) , ')'
]

{ #category : 'private - formatting' }
LLVMXRayModel >> formatHexBytes: aByteArray [

	(aByteArray isNil or: [ aByteArray isEmpty ]) ifTrue: [ ^ '' ].
	^ String streamContents: [ :stream |
		  aByteArray doWithIndex: [ :b :idx |
			  idx > 1 ifTrue: [ stream space ].
			  b < 16 ifTrue: [ stream nextPut: $0 ].
			  stream nextPutAll: (b printStringBase: 16) ] ]
]

{ #category : 'private - formatting' }
LLVMXRayModel >> formatInstruction: anInstruction [

	| op target |
	op := anInstruction opcode.
	target := anInstruction jumpTarget.
	(op between: 0 and: 15) ifTrue: [ ^ 'pushRcvr: ' , anInstruction ivarIndex printString ].
	(op between: 16 and: 31) ifTrue: [ ^ 'pushLitVar: ' , (self literalSummaryAt: anInstruction literalIndex) ].
	(op between: 32 and: 63) ifTrue: [ ^ 'pushLit: ' , (self literalSummaryAt: anInstruction literalIndex) ].
	(op between: 64 and: 75) ifTrue: [ ^ 'pushTemp: ' , anInstruction tempIndex printString ].
	op = 76 ifTrue: [ ^ 'pushSelf' ].
	op = 77 ifTrue: [ ^ 'pushTrue' ].
	op = 78 ifTrue: [ ^ 'pushFalse' ].
	op = 79 ifTrue: [ ^ 'pushNil' ].
	op = 80 ifTrue: [ ^ 'pushConst: 0' ].
	op = 81 ifTrue: [ ^ 'pushConst: 1' ].
	op = 82 ifTrue: [ ^ 'pushThisContext' ].
	op = 83 ifTrue: [ ^ 'dup' ].
	op = 88 ifTrue: [ ^ 'returnSelf' ].
	op = 89 ifTrue: [ ^ 'returnTrue' ].
	op = 90 ifTrue: [ ^ 'returnFalse' ].
	op = 91 ifTrue: [ ^ 'returnNil' ].
	op = 92 ifTrue: [ ^ 'returnTop' ].
	op = 93 ifTrue: [ ^ 'returnNilFromBlock' ].
	op = 94 ifTrue: [ ^ 'returnTopFromBlock' ].
	op = 95 ifTrue: [ ^ 'nop' ].
	(op between: 96 and: 127) ifTrue: [ ^ 'sendSpecial: ' , (self specialSelectorNameFor: op - 96) ].
	(op between: 128 and: 143) ifTrue: [ ^ 'send0: ' , (self literalSummaryAt: anInstruction sendLiteralIndex) ].
	(op between: 144 and: 159) ifTrue: [ ^ 'send1: ' , (self literalSummaryAt: anInstruction sendLiteralIndex) ].
	(op between: 160 and: 175) ifTrue: [ ^ 'send2: ' , (self literalSummaryAt: anInstruction sendLiteralIndex) ].
	(op between: 176 and: 183) ifTrue: [ ^ 'jump -> pc ' , (target ifNil: [ '?' ] ifNotNil: [ :t | t printString ]) ].
	(op between: 184 and: 191) ifTrue: [ ^ 'jumpTrue -> pc ' , (target ifNil: [ '?' ] ifNotNil: [ :t | t printString ]) ].
	(op between: 192 and: 199) ifTrue: [ ^ 'jumpFalse -> pc ' , (target ifNil: [ '?' ] ifNotNil: [ :t | t printString ]) ].
	(op between: 200 and: 207) ifTrue: [ ^ 'popIntoRcvr: ' , anInstruction ivarIndex printString ].
	(op between: 208 and: 215) ifTrue: [ ^ 'popIntoTemp: ' , anInstruction tempIndex printString ].
	op = 216 ifTrue: [ ^ 'pop' ].
	op = 217 ifTrue: [ ^ 'trap' ].
	op = 226 ifTrue: [ ^ 'extPushRcvr: ' , anInstruction ivarIndex printString ].
	op = 227 ifTrue: [ ^ 'extPushLitVar: ' , (self literalSummaryAt: anInstruction literalIndex) ].
	op = 228 ifTrue: [ ^ 'extPushLit: ' , (self literalSummaryAt: anInstruction literalIndex) ].
	op = 229 ifTrue: [ ^ 'extPushTemp: ' , anInstruction tempIndex printString ].
	op = 231 ifTrue: [
		^ (anInstruction pushNewArrayPopValues
			   ifTrue: [ 'pushNewArrayPop: ' ]
			   ifFalse: [ 'pushNewArray: ' ]) , anInstruction pushNewArrayCount printString ].
	op = 232 ifTrue: [
		| val |
		val := anInstruction operand
		       + (anInstruction hasExtB ifTrue: [ anInstruction extB * 256 ] ifFalse: [ 0 ]).
		^ 'pushInt: ' , val printString ].
	op = 233 ifTrue: [
		| cp |
		cp := anInstruction operand
		      + (anInstruction hasExtA ifTrue: [ anInstruction extA * 256 ] ifFalse: [ 0 ]).
		^ 'pushChar: ' , (Character value: (cp max: 0)) printString ].
	op = 234 ifTrue: [
		^ 'extSend: ' , (self literalSummaryAt: anInstruction sendLiteralIndex) , ' ('
		  , anInstruction sendNumArgs printString , ' args)' ].
	op = 235 ifTrue: [
		^ 'extSendSuper: ' , (self literalSummaryAt: anInstruction sendLiteralIndex) , ' ('
		  , anInstruction sendNumArgs printString , ' args)' ].
	op = 237 ifTrue: [ ^ 'longJump -> pc ' , (target ifNil: [ '?' ] ifNotNil: [ :t | t printString ]) ].
	op = 238 ifTrue: [ ^ 'longJumpTrue -> pc ' , (target ifNil: [ '?' ] ifNotNil: [ :t | t printString ]) ].
	op = 239 ifTrue: [ ^ 'longJumpFalse -> pc ' , (target ifNil: [ '?' ] ifNotNil: [ :t | t printString ]) ].
	op = 240 ifTrue: [ ^ 'extPopIntoRcvr: ' , anInstruction ivarIndex printString ].
	op = 241 ifTrue: [ ^ 'popIntoLitVar: ' , (self literalSummaryAt: anInstruction literalIndex) ].
	op = 242 ifTrue: [ ^ 'extPopIntoTemp: ' , anInstruction tempIndex printString ].
	op = 243 ifTrue: [ ^ 'extStoreIntoRcvr: ' , anInstruction ivarIndex printString ].
	op = 244 ifTrue: [ ^ 'storeIntoLitVar: ' , (self literalSummaryAt: anInstruction literalIndex) ].
	op = 245 ifTrue: [ ^ 'extStoreIntoTemp: ' , anInstruction tempIndex printString ].
	op = 248 ifTrue: [
		| raw primWord primNum |
		raw := anInstruction rawBytes.
		primWord := raw size >= 3
			            ifTrue: [ (raw at: raw size - 1) + ((raw last) bitShift: 8) ]
			            ifFalse: [ anInstruction operand ifNil: [ 0 ] ].
		primNum := primWord bitAnd: 16r7FFF.
		^ ((primWord bitAnd: 16r8000) ~= 0
			   ifTrue: [ 'callInlinePrimitive: ' ]
			   ifFalse: [ 'callPrimitive: ' ]) , primNum printString ].
	op = 249 ifTrue: [
		^ 'pushFullClosure: ' , (self literalSummaryAt: anInstruction literalIndex)
		  , ' (copied=' , anInstruction closureCopyCount printString , ')' ].
	op = 251 ifTrue: [
		^ 'pushRemoteTemp: ' , anInstruction remoteTempSlotIndex printString
		  , ' inVec: ' , anInstruction remoteTempVectorIndex printString ].
	op = 252 ifTrue: [
		^ 'storeRemoteTemp: ' , anInstruction remoteTempSlotIndex printString
		  , ' inVec: ' , anInstruction remoteTempVectorIndex printString ].
	op = 253 ifTrue: [
		^ 'popIntoRemoteTemp: ' , anInstruction remoteTempSlotIndex printString
		  , ' inVec: ' , anInstruction remoteTempVectorIndex printString ].
	^ 'op_' , op printString , (anInstruction operand ifNil: [ '' ] ifNotNil: [ :a | ' (' , a printString , ')' ])
]

{ #category : 'initialization' }
LLVMXRayModel >> initialize [

	super initialize.
	useLivePicFeedback := true.
	picSitesByPc := Dictionary new.
	usedLiveLayout := false.
	usedSpeculativePics := false
]

{ #category : 'accessing' }
LLVMXRayModel >> installedMethod [

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ ^ nil ].
	^ self engine installedMethods
		  detect: [ :each | each method == method and: [ each isValid ] ]
		  ifNone: [ nil ]
]

{ #category : 'ir-mapping' }
LLVMXRayModel >> irBlockLabelsForPC: aPcInteger [

	| pcStr |
	pcStr := aPcInteger printString.
	^ {
		  'pc_' , pcStr , '_entry:'.
		  'pc_' , pcStr , '_body:'.
		  'osr_pc_' , pcStr , ':'.
		  'bail_pc_' , pcStr , ':' }
]

{ #category : 'ir-mapping' }
LLVMXRayModel >> irSelectionIntervalForPC: aPcInteger [
	"Return a 1-based Interval in irString covering the primary LLVM IR basic block for aPcInteger, or nil if not found."

	| text startPos endPos nextLabel |
	text := self irString.
	(text isNil or: [ text isEmpty ]) ifTrue: [ ^ nil ].
	startPos := self irStartPositionForPC: aPcInteger in: text.
	startPos ifNil: [ ^ nil ].
	nextLabel := self nextBlockHeaderAfter: startPos in: text.
	endPos := nextLabel
		          ifNil: [ text size ]
		          ifNotNil: [ (nextLabel - 1) max: startPos ].
	^ startPos to: endPos
]

{ #category : 'ir-mapping' }
LLVMXRayModel >> irSliceForPC: aPcInteger [
	"Return all LLVM IR basic blocks associated with SistaV1 PC aPcInteger (entry, body, OSR, bailout, specialized variants), or a diagnostic comment if none match."

	| text lines pcToken capturing out |
	text := self irString.
	(text isNil or: [ text isEmpty ]) ifTrue: [ ^ '; No LLVM IR available.' ].
	pcToken := 'pc_' , aPcInteger printString , '_'.
	lines := text lines.
	out := OrderedCollection new.
	capturing := false.
	lines do: [ :line |
		| trimmed isBlockHeader |
		trimmed := line trimBoth.
		isBlockHeader := line isNotEmpty and: [
			                 line first isSeparator not and: [
				                 (trimmed endsWith: ':') and: [ (trimmed beginsWith: ';') not ] ] ].
		isBlockHeader ifTrue: [
			capturing := (trimmed includesSubstring: pcToken)
				             or: [ (trimmed = ('osr_pc_' , aPcInteger printString , ':'))
				             or: [ trimmed = ('bail_pc_' , aPcInteger printString , ':') ] ].
			(capturing and: [ out isNotEmpty ]) ifTrue: [ out add: '' ] ].
		capturing ifTrue: [
			(trimmed = '}')
				ifTrue: [ capturing := false ]
				ifFalse: [ out add: line ] ] ].
	out isEmpty ifTrue: [
		^ '; No direct IR block found for PC ' , aPcInteger printString
		  , ' (merged into neighboring basic block or optimized away).' ].
	^ String lf join: out
]

{ #category : 'private' }
LLVMXRayModel >> irStartPositionForPC: aPcInteger in: aString [

	| labels |
	labels := self irBlockLabelsForPC: aPcInteger.
	labels do: [ :label |
		| needle idx |
		needle := String lf , label.
		idx := aString findString: needle startingAt: 1.
		idx > 0 ifTrue: [ ^ idx + 1 ].
		(aString beginsWith: label) ifTrue: [ ^ 1 ] ].
	^ (aString findString: '_pc_' , aPcInteger printString , '_entry:' startingAt: 1)
		  in: [ :pos |
			  pos = 0
				  ifTrue: [ nil ]
				  ifFalse: [
					  | lineStart |
					  lineStart := aString lastIndexOf: Character lf startingAt: pos ifAbsent: [ 0 ].
					  lineStart + 1 ] ]
]

{ #category : 'accessing' }
LLVMXRayModel >> irString [

	^ irString ifNil: [ '' ]
]

{ #category : 'testing' }
LLVMXRayModel >> isEligible [

	^ eligibility notNil and: [ eligibility isEligible ]
]

{ #category : 'testing' }
LLVMXRayModel >> isInstalledInOrc [

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ ^ false ].
	^ self engine isMethodInstalled: method
]

{ #category : 'testing' }
LLVMXRayModel >> isMethodCurrent [
	"True unless method was replaced in its defining Behavior (anonymous methods with nil methodClass are treated as current)."

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ ^ false ].
	method methodClass ifNil: [ ^ true ].
	^ [ method isInstalled ]
		  on: Error
		  do: [ true ]
]

{ #category : 'accessing' }
LLVMXRayModel >> jitHints [

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ ^ Dictionary new ].
	^ [ LLVMCompiler jitHintsFor: method ]
		  on: Error
		  do: [ Dictionary new ]
]

{ #category : 'private - formatting' }
LLVMXRayModel >> literalSummaryAt: zeroBasedIndex [

	| lit str |
	(method isNil or: [ method isCompiledMethod not ]) ifTrue: [ ^ '#' , zeroBasedIndex printString ].
	lit := [ method literalAt: zeroBasedIndex + 1 ]
		       on: Error
		       do: [ ^ '#' , zeroBasedIndex printString ].
	(lit isVariableBinding or: [ lit isKindOf: Association ]) ifTrue: [
		^ lit key asString ].
	str := lit printString.
	^ str size > 48
		  ifTrue: [ (str first: 45) , '...' ]
		  ifFalse: [ str ]
]

{ #category : 'accessing' }
LLVMXRayModel >> llvmPragmas [

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ ^ #(  ) ].
	^ (method pragmas select: [ :p | p selector asString beginsWith: 'llvm' ]) asArray
]

{ #category : 'accessing' }
LLVMXRayModel >> loweringError [

	^ loweringError
]

{ #category : 'accessing' }
LLVMXRayModel >> method [

	^ method
]

{ #category : 'accessing' }
LLVMXRayModel >> method: aCompiledMethod [

	method := aCompiledMethod
]

{ #category : 'accessing' }
LLVMXRayModel >> methodDisplayName [

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [ ^ '<none>' ].
	^ self engine methodDisplayNameFor: method
]

{ #category : 'private' }
LLVMXRayModel >> nextBlockHeaderAfter: startPos in: aString [

	| pos len |
	len := aString size.
	pos := aString indexOf: Character lf startingAt: startPos.
	[ pos > 0 and: [ pos < len ] ] whileTrue: [
		| lineStart lineEnd line trimmed |
		lineStart := pos + 1.
		lineEnd := aString indexOf: Character lf startingAt: lineStart.
		lineEnd = 0 ifTrue: [ lineEnd := len + 1 ].
		line := aString copyFrom: lineStart to: lineEnd - 1.
		trimmed := line trimBoth.
		(trimmed = '}' or: [
			 line isNotEmpty and: [
				 line first isSeparator not and: [
					 (trimmed endsWith: ':') and: [ (trimmed beginsWith: ';') not ] ] ] ]) ifTrue: [
			^ lineStart ].
		pos := lineEnd <= len ifTrue: [ lineEnd ] ifFalse: [ 0 ] ].
	^ nil
]

{ #category : 'accessing' }
LLVMXRayModel >> orcStatusLabel [

	self isMethodCurrent ifFalse: [ ^ 'OBSOLETE (Recompiled)' ].
	self engine isAvailable ifFalse: [ ^ 'Plugin Unavailable (Offline Preview)' ].
	self installedMethod ifNotNil: [ :inst |
		^ 'INSTALLED (ORC slot #' , inst slotHandle printString , ')' ].
	self isInstalledInOrc ifTrue: [ ^ 'INSTALLED (Static VM AOT)' ].
	self isEligible ifTrue: [ ^ 'ELIGIBLE (Not Installed)' ].
	^ 'INELIGIBLE'
]

{ #category : 'accessing' }
LLVMXRayModel >> picProfile [

	^ picProfile
]

{ #category : 'accessing' }
LLVMXRayModel >> picSiteRows [
	"Answer an Array of Dictionaries describing each live Pass 2 PIC site, including multi-arg (arg0, arg1) class names and [Generic] dispatch badges."

	| sites |
	picProfile ifNil: [ ^ #(  ) ].
	sites := picProfile at: #sites ifAbsent: [ #(  ) ].
	^ (sites collect: [ :site |
		   | callee baseCallee stateDisp badgePrefix |
		   callee := site resolvedCalleeMethod.
		   baseCallee := callee
			                 ifNotNil: [ self engine methodDisplayNameFor: callee ]
			                 ifNil: [
				                 site isMonomorphicPrimitive
					                 ifTrue: [ 'prim #' , site calleePrimIdx printString ]
					                 ifFalse: [
						                 site isMonomorphicQuick
							                 ifTrue: [ 'quick #' , site calleePrimIdx printString ]
							                 ifFalse: [ '-' ] ] ].
		   stateDisp := site isGenericDispatch
			                ifTrue: [ site stateName asString , ' [Generic]' ]
			                ifFalse: [ site stateName asString ].
		   badgePrefix := site isGenericDispatch
			                  ifTrue: [
				                  site isPredicated
					                  ifTrue: [ '[Generic+Pred] ' ]
					                  ifFalse: [ '[Generic] ' ] ]
			                  ifFalse: [ '' ].
		   Dictionary new
			   at: #bcOff put: site bcOff;
			   at: #nargs put: site nargs;
			   at: #stateName put: site stateName;
			   at: #stateDisplay put: stateDisp;
			   at: #rcvrClassIdx put: site rcvrClassIdx;
			   at: #rcvrClassName put: (site rcvrClassName ifNil: [ '-' ]);
			   at: #arg0ClassName put: site arg0ClassName;
			   at: #arg1ClassName put: site arg1ClassName;
			   at: #argClassesDisplay put: (self formatArgClassesForSite: site);
			   at: #isGenericDispatch put: site isGenericDispatch;
			   at: #calleeDisplay put: badgePrefix , baseCallee;
			   at: #site put: site;
			   at: #calleeMethod put: callee;
			   yourself ]) asArray
]

{ #category : 'actions' }
LLVMXRayModel >> promote [

	^ self promoteWithOptLevel: 3
]

{ #category : 'actions' }
LLVMXRayModel >> promoteWithOptLevel: optLevel [

	| installed |
	self isMethodCurrent ifFalse: [
		LLVMOrcError signal: 'Cannot promote obsolete CompiledMethod; inspect the current version.' ].
	self engine isAvailable ifFalse: [
		LLVMOrcError signal: 'LLVMOrcPlugin is not available on this VM.' ].
	self engine isEnabled ifFalse: [ self engine enable ].
	installed := self engine compileAndInstall: method optLevel: optLevel.
	self refresh.
	^ installed
]

{ #category : 'refreshing' }
LLVMXRayModel >> refresh [

	| layout picInputs picMap epoch |
	eligibility := nil.
	decoder := nil.
	picProfile := nil.
	picSitesByPc := Dictionary new.
	artifact := nil.
	irString := ''.
	loweringError := nil.
	usedLiveLayout := false.
	usedSpeculativePics := false.

	(method notNil and: [ method isCompiledMethod ]) ifFalse: [
		irString := '; Select a CompiledMethod to inspect SistaV1 <-> LLVM IR.'.
		^ self ].

	eligibility := [ LLVMCompiler aotEligibilityFor: method ]
		               on: Error
		               do: [ nil ].
	decoder := [ LLVMSistaDecoder decodeMethod: method ]
		           on: Error
		           do: [
			           [ LLVMSistaDecoder decodeInstructionsOnlyForMethod: method ]
				           on: Error
				           do: [ nil ] ].

	self refreshPicProfile.

	layout := self resolveTargetLayout.
	picInputs := self buildSpeculativePicInputsFromProfile.
	picMap := picInputs ifNotNil: [ :pair | pair first ].
	epoch := picInputs ifNotNil: [ :pair | pair second ].
	usedSpeculativePics := picMap notNil.

	[
	artifact := self engine
		            lowerMethod: method
		            withPicFeedback: picMap
		            speculativeEpoch: epoch
		            layout: layout
		            forceBailSupport: false
		            forceBailAtPC: nil.
	irString := artifact irString ]
		on: Error
		do: [ :ex |
			loweringError := ex messageText.
			irString := String streamContents: [ :s |
				            s
					            nextPutAll: '; LLVM IR lowering unavailable for ';
					            nextPutAll: self methodDisplayName;
					            lf;
					            nextPutAll: '; Reason: ';
					            nextPutAll: (ex messageText ifNil: [ ex printString ]);
					            lf.
				            (eligibility notNil and: [ eligibility reasons isNotEmpty ]) ifTrue: [
					            s nextPutAll: '; Eligibility reasons:'; lf.
					            eligibility reasons do: [ :r |
						            s nextPutAll: ';   - '; nextPutAll: r; lf ] ] ] ]
]

{ #category : 'private' }
LLVMXRayModel >> refreshPicProfile [

	| sites |
	picProfile := [ self engine picProfileFor: method ]
		              on: Error
		              do: [ nil ].
	picSitesByPc := Dictionary new.
	picProfile ifNil: [ ^ self ].
	sites := picProfile at: #sites ifAbsent: [ #(  ) ].
	sites do: [ :site |
		site isMonomorphicPure ifTrue: [
			[ site resolveCalleeUsing: self engine ] on: Error do: [ ] ].
		picSitesByPc at: site bcOff put: site ]
]

{ #category : 'private' }
LLVMXRayModel >> resolveTargetLayout [

	self engine isAvailable ifTrue: [
		| live |
		live := [ self engine vmLayout ]
			        on: Error
			        do: [ nil ].
		live ifNotNil: [
			usedLiveLayout := true.
			^ live ] ].
	usedLiveLayout := false.
	^ LLVMTargetLayout defaultNativeX86_64WithJIT
]

{ #category : 'actions' }
LLVMXRayModel >> retire [
	"Retire method's live ORC slot if installed. Answers true if a live ORC slot was retired, false otherwise."

	| hadLiveSlot |
	hadLiveSlot := self installedMethod notNil.
	hadLiveSlot ifTrue: [ self engine retireMethodIfInstalled: method ].
	self refresh.
	^ hadLiveSlot
]

{ #category : 'private - formatting' }
LLVMXRayModel >> specialSelectorNameFor: zeroBasedIndex [

	| sel |
	sel := [ Smalltalk specialSelectorAt: zeroBasedIndex + 1 ]
		       on: Error
		       do: [ nil ].
	^ sel
		  ifNil: [ 'special#' , zeroBasedIndex printString ]
		  ifNotNil: [ '#' , sel asString ]
]

{ #category : 'formatting' }
LLVMXRayModel >> summaryStatusText [

	| parts |
	parts := OrderedCollection new.
	parts add: (usedLiveLayout ifTrue: [ 'Live Layout' ] ifFalse: [ 'Offline x86_64 Preview' ]).
	usedSpeculativePics ifTrue: [ parts add: 'Stage 1B PICs' ].
	eligibility ifNotNil: [
		parts add: eligibility bytecodeSize printString , ' B'.
		eligibility maxStackDepth ifNotNil: [ :d | parts add: 'depth ' , d printString ] ].
	decoder ifNotNil: [
		parts add: (decoder osrPCs ifNil: [ #(  ) ]) size printString , ' OSR' ].
	artifact ifNotNil: [
		parts add: irString lines size printString , ' IR lines' ].
	^ '  |  ' join: parts
]

{ #category : 'accessing' }
LLVMXRayModel >> useLivePicFeedback [

	^ useLivePicFeedback
]

{ #category : 'accessing' }
LLVMXRayModel >> useLivePicFeedback: aBoolean [

	useLivePicFeedback := aBoolean == true
]

{ #category : 'testing' }
LLVMXRayModel >> usedLiveLayout [

	^ usedLiveLayout
]

{ #category : 'testing' }
LLVMXRayModel >> usedSpeculativePics [

	^ usedSpeculativePics
]

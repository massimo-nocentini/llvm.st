"
Deterministic Spur64 heap builder, 126-handler manifest extractor, and
559-case differential test suite generator for `LLVMSimCDiffHarness`
(409 targeted cases covering all 126 `bc_*` handlers + 150 seeded
randomized edge cases by default).
"
Class {
	#name : 'LLVMSimCDiffCaseBuilder',
	#superclass : 'Object',
	#instVars : [
		'oldCur',
		'newCur',
		'permCur',
		'mem64',
		'mem8',
		'baseMem64',
		'baseMem8',
		'fixtures',
		'cToSt',
		'cases',
		'rngState'
	],
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'building' }
LLVMSimCDiffCaseBuilder class >> buildAllCasesForHandlers: handlers seed: seedInteger randCases: randCount [

	^ self new
		  buildAllCasesForHandlers: handlers
		  seed: seedInteger
		  randCases: randCount
]

{ #category : 'building' }
LLVMSimCDiffCaseBuilder class >> buildAllCasesFromRepoRoot: aFileReference seed: seedInteger randCases: randCount [

	| handlers |
	handlers := self parseHandlersFromRepoRoot: aFileReference.
	^ self
		  buildAllCasesForHandlers: handlers
		  seed: seedInteger
		  randCases: randCount
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> charOop: codepoint [

	^ self i64: (((codepoint bitAnd: 16rFFFFFFFF) bitShift: 3) bitOr: 2)
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> defaultFreeStart [

	^ 16r00180000
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> defaultPointHeader [

	^ ((2 bitShift: 56) bitOr: (1 bitShift: 24)) bitOr: 54
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> defaultRandCases [

	^ 150
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> defaultScavengeThreshold [

	^ 16r001F0000
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> defaultSeed [

	^ 1337
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> doubleToU64: aNumber [

	| f hi lo |
	f := aNumber asFloat.
	hi := f basicAt: 1.
	lo := f basicAt: 2.
	^ ((hi bitAnd: 16rFFFFFFFF) bitShift: 32) bitOr: (lo bitAnd: 16rFFFFFFFF)
]

{ #category : 'parsing - handlers' }
LLVMSimCDiffCaseBuilder class >> extractManifestSelectorsFromSource: normalizedSource [

	| headerIdx openIdx closeIdx body out idx n |
	headerIdx := normalizedSource findString: 'LLVMIRBytecodes class >> handlerManifest'.
	headerIdx = 0 ifTrue: [
		self error: 'handlerManifest not found in LLVMIRBytecodes.class.st' ].
	openIdx := normalizedSource indexOf: $[ startingAt: headerIdx.
	closeIdx := normalizedSource findString: (String lf , ']') startingAt: openIdx.
	(openIdx = 0 or: [ closeIdx = 0 ]) ifTrue: [
		self error: 'Malformed handlerManifest method body' ].
	body := normalizedSource copyFrom: openIdx + 1 to: closeIdx - 1.
	out := OrderedCollection new.
	n := body size.
	idx := 1.
	[ idx <= (n - 2) ] whileTrue: [
		((body at: idx) == $#
			and: [ (body at: idx + 1) == $b
			and: [ (body at: idx + 2) == $c ] ])
			ifTrue: [
				| end |
				end := idx + 3.
				[ end <= n and: [ (body at: end) isAlphaNumeric ] ] whileTrue: [
					end := end + 1 ].
				(end <= n and: [ (body at: end) == $: ])
					ifTrue: [ idx := end + 1 ]
					ifFalse: [
						out add: (body copyFrom: idx + 1 to: end - 1).
						idx := end ] ]
			ifFalse: [ idx := idx + 1 ] ].
	^ out asArray
]

{ #category : 'parsing - handlers' }
LLVMSimCDiffCaseBuilder class >> extractPragmaHandlerMapFromSource: normalizedSource [

	| selToC currentSel prefix |
	selToC := Dictionary new.
	currentSel := nil.
	prefix := 'LLVMIRBytecodes >> '.
	normalizedSource linesDo: [ :line |
		(line beginsWith: prefix)
			ifTrue: [
				| rest end |
				rest := line allButFirst: prefix size.
				end := 1.
				[ end <= rest size and: [ (rest at: end) isAlphaNumeric or: [ (rest at: end) == $: ] ] ]
					whileTrue: [ end := end + 1 ].
				currentSel := rest copyFrom: 1 to: end - 1 ]
			ifFalse: [
				currentSel ifNotNil: [
					| trimmed |
					trimmed := line trimBoth.
					trimmed isEmpty ifFalse: [
						(trimmed beginsWith: '<llvmirHandler:')
							ifTrue: [
								| q1 q2 |
								q1 := trimmed indexOf: $' startingAt: 1.
								q2 := q1 > 0 ifTrue: [ trimmed indexOf: $' startingAt: q1 + 1 ] ifFalse: [ 0 ].
								(q1 > 0 and: [ q2 > q1 ]) ifTrue: [
									selToC at: currentSel put: (trimmed copyFrom: q1 + 1 to: q2 - 1) ].
								currentSel := nil ]
							ifFalse: [
								(trimmed beginsWith: '<') ifFalse: [ currentSel := nil ] ] ] ] ] ].
	^ selToC
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> falseObj [

	^ 16r10000010
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> formatDecimalColonHexDictionary: aDictionary [

	| sortedKeys |
	aDictionary isEmpty ifTrue: [ ^ '' ].
	sortedKeys := aDictionary keys asArray sorted.
	^ String streamContents: [ :ws |
		  sortedKeys
			  do: [ :k |
				  ws
					  nextPutAll: k asString;
					  nextPut: $:;
					  nextPutAll: (self formatHex: (aDictionary at: k)) ]
			  separatedBy: [ ws space ] ]
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> formatDecimalDictionary: aDictionary [

	| sortedKeys |
	aDictionary isEmpty ifTrue: [ ^ '' ].
	sortedKeys := aDictionary keys asArray sorted.
	^ String streamContents: [ :ws |
		  sortedKeys
			  do: [ :k |
				  ws
					  nextPutAll: k asString;
					  nextPut: $:;
					  nextPutAll: (aDictionary at: k) asString ]
			  separatedBy: [ ws space ] ]
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> formatHex: anInteger [

	^ ((self u64: anInteger) printStringBase: 16) asLowercase
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> formatHexDictionary: aDictionary [

	| sortedKeys |
	aDictionary isEmpty ifTrue: [ ^ '' ].
	sortedKeys := aDictionary keys asArray sorted.
	^ String streamContents: [ :ws |
		  sortedKeys
			  do: [ :addr |
				  ws
					  nextPutAll: (self formatHex: addr);
					  nextPut: $:;
					  nextPutAll: (self formatHex: (aDictionary at: addr)) ]
			  separatedBy: [ ws space ] ]
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> hexFromBytes: aByteArray [

	| digits |
	digits := '0123456789abcdef'.
	^ String streamContents: [ :ws |
		  1 to: aByteArray size do: [ :i |
			  | b |
			  b := aByteArray at: i.
			  ws
				  nextPut: (digits at: (b bitShift: -4) + 1);
				  nextPut: (digits at: (b bitAnd: 15) + 1) ] ]
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> i64: anInteger [

	| u |
	u := anInteger bitAnd: 16rFFFFFFFFFFFFFFFF.
	^ u >= 16r8000000000000000
		  ifTrue: [ u - 16r10000000000000000 ]
		  ifFalse: [ u ]
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> newSpaceBase [

	^ 16r00100000
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> nilObj [

	^ 16r10000000
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> oldSpaceBase [

	^ 16r10000000
]

{ #category : 'parsing - handlers' }
LLVMSimCDiffCaseBuilder class >> parseHandlersFromFile: aFileReference [

	^ self
		  parseHandlersFromSource: aFileReference asFileReference contents
		  expectedCount: 126
]

{ #category : 'parsing - handlers' }
LLVMSimCDiffCaseBuilder class >> parseHandlersFromRepoRoot: aFileReference [

	^ self parseHandlersFromFile:
		  aFileReference asFileReference / 'smalltalksrc' / 'VMMaker' / 'LLVMIRBytecodes.class.st'
]

{ #category : 'parsing - handlers' }
LLVMSimCDiffCaseBuilder class >> parseHandlersFromSource: sourceString expectedCount: expectedCountOrNil [

	| norm manifestSels selToC out |
	norm := (sourceString copyReplaceAll: String crlf with: String lf)
		        copyReplaceAll: String cr
		        with: String lf.
	manifestSels := self extractManifestSelectorsFromSource: norm.
	selToC := self extractPragmaHandlerMapFromSource: norm.
	out := OrderedCollection new: manifestSels size.
	manifestSels do: [ :sel |
		| cName |
		cName := selToC at: sel ifAbsent: [
			         self error: 'Manifest selector #' , sel , ' missing <llvmirHandler:>' ].
		out add: { cName. sel } ].
	(expectedCountOrNil notNil and: [ out size ~= expectedCountOrNil ]) ifTrue: [
		self error: 'Expected ' , expectedCountOrNil asString , ' handlers, got ' , out size asString ].
	^ out asArray
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> permSpaceBase [

	^ 16r20000000000
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> serializeCase: aCase cachedMem64Ref: sharedMem64 cachedMem64Str: sharedMem64Str cachedMem8Ref: sharedMem8 cachedMem8Str: sharedMem8Str on: ws [

	| m64 m8 stack |
	ws
		nextPutAll: 'CASE'; tab;
		nextPutAll: (aCase at: #caseId); tab;
		nextPutAll: (aCase at: #cName); tab;
		nextPutAll: (aCase at: #stSel); tab;
		nextPutAll: (aCase at: #mode); lf.
	ws
		nextPutAll: 'SET'; tab;
		nextPutAll: (aCase at: #receiver) asString; tab;
		nextPutAll: (aCase at: #method) asString; tab;
		nextPutAll: (self u64: (aCase at: #methodHeader)) asString; tab;
		nextPutAll: (aCase at: #immSlot) asString; tab;
		nextPutAll: (aCase at: #immI32) asString; tab;
		nextPutAll: (aCase at: #immI321) asString; tab;
		nextPutAll: (aCase at: #frameHasContext) asString; tab;
		nextPutAll: (aCase at: #frameContext) asString; tab;
		nextPutAll: (aCase at: #hiddenRootsObj) asString; tab;
		nextPutAll: (aCase at: #freeStart) asString; tab;
		nextPutAll: (aCase at: #scavengeThreshold) asString; tab;
		nextPutAll: (aCase at: #pointHeader) asString; lf.
	ws nextPutAll: 'BYTES'; tab; nextPutAll: (self hexFromBytes: (aCase at: #bytecodeBytes)); lf.
	stack := aCase at: #stack.
	ws nextPutAll: 'STACK'; tab.
	stack do: [ :v | ws nextPutAll: v asString ] separatedBy: [ ws space ].
	ws lf.
	ws nextPutAll: 'TEMPS'; tab; nextPutAll: (self formatDecimalDictionary: (aCase at: #temps)); lf.
	ws nextPutAll: 'FPTEMPS'; tab; nextPutAll: (self formatDecimalDictionary: (aCase at: #fpTemps)); lf.
	ws nextPutAll: 'LITS'; tab; nextPutAll: (self formatDecimalDictionary: (aCase at: #literals)); lf.
	m64 := aCase at: #mem64.
	ws
		nextPutAll: 'MEM64'; tab;
		nextPutAll: (m64 == sharedMem64 ifTrue: [ sharedMem64Str ] ifFalse: [ self formatHexDictionary: m64 ]); lf.
	m8 := aCase at: #mem8.
	ws
		nextPutAll: 'MEM8'; tab;
		nextPutAll: (m8 == sharedMem8 ifTrue: [ sharedMem8Str ] ifFalse: [ self formatHexDictionary: m8 ]); lf.
	ws nextPutAll: 'ATCACHE'; tab; nextPutAll: (self formatDecimalColonHexDictionary: (aCase at: #atCache)); lf.
	ws nextPutAll: 'END'; lf
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> serializeCases: casesCollection on: ws [

	| sharedMem64 sharedMem8 sharedMem64Str sharedMem8Str |
	casesCollection isEmpty ifTrue: [ ^ self ].
	sharedMem64 := casesCollection first at: #mem64.
	sharedMem8 := casesCollection first at: #mem8.
	sharedMem64Str := self formatHexDictionary: sharedMem64.
	sharedMem8Str := self formatHexDictionary: sharedMem8.
	casesCollection do: [ :c |
		self
			serializeCase: c
			cachedMem64Ref: sharedMem64
			cachedMem64Str: sharedMem64Str
			cachedMem8Ref: sharedMem8
			cachedMem8Str: sharedMem8Str
			on: ws ]
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> serializeCases: casesCollection toFile: aFileReference [

	| ref text |
	ref := aFileReference asFileReference.
	text := self serializeCasesString: casesCollection.
	ref ensureDelete.
	ref writeStreamDo: [ :ws | ws nextPutAll: text ]
]

{ #category : 'serialization' }
LLVMSimCDiffCaseBuilder class >> serializeCasesString: casesCollection [

	^ String streamContents: [ :ws |
		  self serializeCases: casesCollection on: ws ]
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> sfloat: aNumber [

	^ (self sfloatFromBits: (self doubleToU64: aNumber)) ifNil: [
		  self error: 'Double does not fit in SmallFloat64: ' , aNumber printString ]
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> sfloatFromBits: bitsInteger [

	| b rot expOffsetShifted |
	b := bitsInteger bitAnd: 16rFFFFFFFFFFFFFFFF.
	rot := ((b bitShift: 1) bitOr: (b bitShift: -63)) bitAnd: 16rFFFFFFFFFFFFFFFF.
	rot <= 1 ifTrue: [
		^ self i64: ((rot bitShift: 3) bitOr: 4) ].
	expOffsetShifted := 896 bitShift: 53.
	rot := (rot - expOffsetShifted) bitAnd: 16rFFFFFFFFFFFFFFFF.
	((rot - 2) bitAnd: 16rFFFFFFFFFFFFFFFF) < ((1 bitShift: 61) - 2) ifTrue: [
		^ self i64: ((rot bitShift: 3) bitOr: 4) ].
	^ nil
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> smi: anInteger [

	(anInteger < self smiMin or: [ anInteger > self smiMax ]) ifTrue: [
		self error: 'SmallInteger out of 61-bit range: ' , anInteger asString ].
	^ self i64: (((anInteger bitAnd: 16rFFFFFFFFFFFFFFFF) bitShift: 3) bitOr: 1)
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> smiMax [

	^ (1 bitShift: 60) - 1
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> smiMin [

	^ (1 bitShift: 60) negated
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> specialNargs [

	^ #( 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 1 0 1 0 1 0 1 1 0 1 0 0 )
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> specialSelectorAt: zeroBasedIndex [

	^ 16r10000030 + (zeroBasedIndex * 16)
]

{ #category : 'constants' }
LLVMSimCDiffCaseBuilder class >> trueObj [

	^ 16r10000020
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> u64: anInteger [

	^ anInteger bitAnd: 16rFFFFFFFFFFFFFFFF
]

{ #category : 'spur64 encoding' }
LLVMSimCDiffCaseBuilder class >> u64ToDouble: anUnsigned64 [

	| f hi lo |
	hi := (anUnsigned64 bitShift: -32) bitAnd: 16rFFFFFFFF.
	lo := anUnsigned64 bitAnd: 16rFFFFFFFF.
	f := BoxedFloat64 basicNew: 2.
	f basicAt: 1 put: hi.
	f basicAt: 2 put: lo.
	^ f
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addArithAndComparisonCases [

	| specs |
	specs := self arithAndComparisonPairSpecs.
	specs do: [ :spec |
		| tag cname pairs |
		tag := spec first.
		cname := spec second.
		pairs := spec third.
		1 to: pairs size do: [ :idx |
			| pair |
			pair := pairs at: idx.
			self
				addCase: tag , '_' , (idx - 1) asString
				cName: cname
				with: [ :c | c at: #stack put: { pair first. pair second } ] ] ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addCase: caseId cName: cName [

	self addCase: caseId cName: cName with: [ :c | ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addCase: caseId cName: cName with: aConfigBlock [

	| stSel caseDict |
	stSel := cToSt at: cName ifAbsent: [
		         self error: 'Unknown handler C name: ' , cName ].
	caseDict := self defaultCaseNamed: caseId cName: cName stSel: stSel.
	aConfigBlock value: caseDict.
	(caseDict includesKey: #extraMem64) ifTrue: [
		| copy64 |
		copy64 := baseMem64 copy.
		(caseDict removeKey: #extraMem64) keysAndValuesDo: [ :k :v | copy64 at: k put: v ].
		caseDict at: #mem64 put: copy64 ].
	(caseDict includesKey: #extraMem8) ifTrue: [
		| copy8 |
		copy8 := baseMem8 copy.
		(caseDict removeKey: #extraMem8) keysAndValuesDo: [ :k :v | copy8 at: k put: v ].
		caseDict at: #mem8 put: copy8 ].
	cases add: caseDict
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addFusedComparisonAndNilCases [

	| arrNew arrOld fwd8 bfNan cmpPairs |
	arrNew := self fixture: #arrNew.
	arrOld := self fixture: #arrOld.
	fwd8 := self fixture: #fwd8.
	bfNan := self fixture: #bfNan.
	cmpPairs := {
		            { self smi: 1. self smi: 2 }.
		            { self smi: 2. self smi: 2 }.
		            { self smi: 3. self smi: 2 }.
		            { self sfloat: 1.0. self sfloat: 2.0 }.
		            { bfNan. self sfloat: 1.0 }.
		            { self nilObj. self smi: 1 } }.
	#( 'bc_fused_lt_jfalse' 'bc_fused_gt_jfalse' 'bc_fused_le_jfalse'
	   'bc_fused_ge_jfalse' 'bc_fused_eq_jfalse' 'bc_fused_ne_jfalse'
	   'bc_fused_lt_jtrue' 'bc_fused_gt_jtrue' 'bc_fused_le_jtrue'
	   'bc_fused_ge_jtrue' 'bc_fused_eq_jtrue' 'bc_fused_ne_jtrue' ) do: [ :cname |
		1 to: cmpPairs size do: [ :idx |
			| pair |
			pair := cmpPairs at: idx.
			self addCase: cname , '_' , (idx - 1) asString cName: cname with: [ :c |
				c at: #mode put: 'pass2'; at: #stack put: { pair first. pair second } ] ] ].
	#( 'bc_fused_ident_jfalse' 'bc_fused_ident_jtrue'
	   'bc_fused_not_ident_jfalse' 'bc_fused_not_ident_jtrue' ) do: [ :cname |
		| idPairs |
		idPairs := { { arrNew. arrNew }. { arrNew. arrOld }. { arrNew. fwd8 } }.
		1 to: idPairs size do: [ :idx |
			| pair |
			pair := idPairs at: idx.
			self addCase: cname , '_' , (idx - 1) asString cName: cname with: [ :c |
				c at: #mode put: 'pass2'; at: #stack put: { pair first. pair second } ] ] ].
	#( 'bc_fused_is_nil_jfalse' 'bc_fused_is_nil_jtrue'
	   'bc_fused_dup_is_nil_jfalse' 'bc_fused_dup_is_nil_jtrue' ) do: [ :cname |
		self addCase: cname , '_nil' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { self nilObj } ].
		self addCase: cname , '_smi' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { self smi: 5 } ].
		self addCase: cname , '_ptr' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { arrNew } ].
		self addCase: cname , '_fwd' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { fwd8 } ] ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addFusedTempAndImmCases [

	| rcvrNew rcvrCtx |
	rcvrNew := self fixture: #rcvrNew.
	rcvrCtx := self fixture: #rcvrCtx.
	self addCase: 'fused_add_imm_ok' cName: 'bc_fused_add_imm' with: [ :c |
		c at: #mode put: 'pass2'; at: #stack put: { self smi: 10 }; at: #immI32 put: (self smi: 7) ].
	self addCase: 'fused_add_imm_ovf' cName: 'bc_fused_add_imm' with: [ :c |
		c at: #mode put: 'pass2'; at: #stack put: { self smi: self class smiMax }; at: #immI32 put: (self smi: 1) ].
	self addCase: 'fused_add_imm_non_smi' cName: 'bc_fused_add_imm' with: [ :c |
		c at: #mode put: 'pass2'; at: #stack put: { self nilObj }; at: #immI32 put: (self smi: 1) ].
	#( 'bc_fused_lt_imm_jfalse' 'bc_fused_le_imm_jfalse' ) do: [ :cname |
		self addCase: cname , '_t' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { self smi: 5 }; at: #immI32 put: (self smi: 10) ].
		self addCase: cname , '_eq' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { self smi: 10 }; at: #immI32 put: (self smi: 10) ].
		self addCase: cname , '_f' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { self smi: 15 }; at: #immI32 put: (self smi: 10) ].
		self addCase: cname , '_non_smi' cName: cname with: [ :c | c at: #mode put: 'pass2'; at: #stack put: { self nilObj }; at: #immI32 put: (self smi: 10) ] ].
	#( 'bc_fused_add_temp' 'bc_fused_sub_temp' ) do: [ :cname |
		| lim |
		lim := (cname includesSubstring: 'add') ifTrue: [ self class smiMax ] ifFalse: [ self class smiMin ].
		self addCase: cname , '_ok' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #stack put: { self smi: 10 }; at: #immI32 put: -40;
				at: #fpTemps put: (Dictionary with: -40 -> (self smi: 3)) ].
		self addCase: cname , '_ovf' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #stack put: { self smi: lim }; at: #immI32 put: -40;
				at: #fpTemps put: (Dictionary with: -40 -> (self smi: 1)) ].
		self addCase: cname , '_non_smi' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #stack put: { self nilObj }; at: #immI32 put: -40;
				at: #fpTemps put: (Dictionary with: -40 -> (self smi: 3)) ] ].
	#( 'bc_fused_le_temp_jfalse' 'bc_fused_lt_temp_jfalse' ) do: [ :cname |
		self addCase: cname , '_t' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #stack put: { self smi: 3 }; at: #immI32 put: -40;
				at: #fpTemps put: (Dictionary with: -40 -> (self smi: 5)) ].
		self addCase: cname , '_eq' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #stack put: { self smi: 5 }; at: #immI32 put: -40;
				at: #fpTemps put: (Dictionary with: -40 -> (self smi: 5)) ].
		self addCase: cname , '_f' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #stack put: { self smi: 7 }; at: #immI32 put: -40;
				at: #fpTemps put: (Dictionary with: -40 -> (self smi: 5)) ].
		self addCase: cname , '_non_smi' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #stack put: { self nilObj }; at: #immI32 put: -40;
				at: #fpTemps put: (Dictionary with: -40 -> (self smi: 5)) ] ].
	#( 'bc_fused_add1_temp_store' 'bc_fused_sub1_temp_store' ) do: [ :cname |
		| lim |
		lim := (cname includesSubstring: 'add') ifTrue: [ self class smiMax ] ifFalse: [ self class smiMin ].
		self addCase: cname , '_ok' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #fpTemps put: (Dictionary with: -40 -> (self smi: 10)) ].
		self addCase: cname , '_ovf' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #fpTemps put: (Dictionary with: -40 -> (self smi: lim)) ].
		self addCase: cname , '_non_smi' cName: cname with: [ :c |
			c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #fpTemps put: (Dictionary with: -40 -> self nilObj) ] ].
	self addCase: 'fused_add_temps_store_ok' cName: 'bc_fused_add_temps_store' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #immI321 put: -48;
			at: #fpTemps put: (Dictionary with: -40 -> (self smi: 20) with: -48 -> (self smi: 30)) ].
	self addCase: 'fused_add_temps_store_ovf' cName: 'bc_fused_add_temps_store' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #immI321 put: -48;
			at: #fpTemps put: (Dictionary with: -40 -> (self smi: self class smiMax) with: -48 -> (self smi: 1)) ].
	self addCase: 'fused_add_temps_store_non_smi' cName: 'bc_fused_add_temps_store' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #immI321 put: -48;
			at: #fpTemps put: (Dictionary with: -40 -> (self smi: 1) with: -48 -> self nilObj) ].
	self addCase: 'fused_push_ivar_ret_top_ok' cName: 'bc_fused_push_ivar_ret_top' with: [ :c |
		c at: #mode put: 'pass2'; at: #receiver put: rcvrNew; at: #immI32 put: 2 ].
	self addCase: 'fused_push_ivar_ret_top_ctx' cName: 'bc_fused_push_ivar_ret_top' with: [ :c |
		c at: #mode put: 'pass2'; at: #receiver put: rcvrCtx; at: #immI32 put: 0 ].
	self addCase: 'fused_push_temp_ret_top' cName: 'bc_fused_push_temp_ret_top' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #fpTemps put: (Dictionary with: -40 -> (self smi: 444)) ].
	self addCase: 'fused_push_rcvr_send_pic0' cName: 'bc_fused_push_rcvr_send_pic_0' with: [ :c |
		c at: #mode put: 'pass2'; at: #receiver put: rcvrNew ].
	self addCase: 'fused_push_temp_send_pic0' cName: 'bc_fused_push_temp_send_pic_0' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #fpTemps put: (Dictionary with: -40 -> rcvrNew) ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addJumpStoreAndPopCases [

	| rcvrNew rcvrOld rcvrOldRem rcvrPerm rcvrImmut rcvrCtx arrNew tempVecNew tempVecOld tempVecImmut fwd8 |
	rcvrNew := self fixture: #rcvrNew.
	rcvrOld := self fixture: #rcvrOld.
	rcvrOldRem := self fixture: #rcvrOldRem.
	rcvrPerm := self fixture: #rcvrPerm.
	rcvrImmut := self fixture: #rcvrImmut.
	rcvrCtx := self fixture: #rcvrCtx.
	arrNew := self fixture: #arrNew.
	tempVecNew := self fixture: #tempVecNew.
	tempVecOld := self fixture: #tempVecOld.
	tempVecImmut := self fixture: #tempVecImmut.
	fwd8 := self fixture: #fwd8.
	self addCase: 'jump_short' cName: 'bc_jump_short' with: [ :c | c at: #immSlot put: 5 ].
	self addCase: 'jump_true_short' cName: 'bc_jump_true_short' with: [ :c |
		c at: #immSlot put: 3; at: #stack put: { self class trueObj } ].
	self addCase: 'jump_false_short' cName: 'bc_jump_false_short' with: [ :c |
		c at: #immSlot put: 4; at: #stack put: { self class falseObj } ].
	self addCase: 'extb_jump_fwd' cName: 'bc_extb_jump' with: [ :c | c at: #bytecodeBytes put: #[ 225 1 237 5 ] ].
	self addCase: 'extb_jump_back' cName: 'bc_extb_jump' with: [ :c | c at: #bytecodeBytes put: #[ 225 255 237 250 ] ].
	self addCase: 'extb_jump_other' cName: 'bc_extb_jump' with: [ :c | c at: #bytecodeBytes put: #[ 225 0 238 1 ] ].
	self addCase: 'jump_u8' cName: 'bc_jump_u8' with: [ :c | c at: #bytecodeBytes put: #[ 237 40 ] ].
	self addCase: 'jump_true_u8' cName: 'bc_jump_true_u8' with: [ :c |
		c at: #bytecodeBytes put: #[ 238 12 ]; at: #stack put: { self class trueObj } ].
	self addCase: 'jump_false_u8' cName: 'bc_jump_false_u8' with: [ :c |
		c at: #bytecodeBytes put: #[ 239 13 ]; at: #stack put: { self class falseObj } ].
	self addCase: 'pop' cName: 'bc_pop' with: [ :c | c at: #stack put: { self smi: 1. self smi: 2 } ].
	self addCase: 'pop_store_temp' cName: 'bc_pop_store_temp' with: [ :c |
		c at: #immSlot put: 2; at: #stack put: { self smi: 55 } ].
	self addCase: 'pop_store_temp_u8' cName: 'bc_pop_store_temp_u8' with: [ :c |
		c at: #bytecodeBytes put: #[ 245 4 ]; at: #stack put: { self smi: 66 } ].
	self addCase: 'store_temp_u8' cName: 'bc_store_temp_u8' with: [ :c |
		c at: #bytecodeBytes put: #[ 246 5 ]; at: #stack put: { self smi: 77 } ].
	self addCase: 'pop_store_ivar_new' cName: 'bc_pop_store_ivar' with: [ :c |
		c at: #receiver put: rcvrNew; at: #immSlot put: 1; at: #stack put: { self smi: 111 } ].
	self addCase: 'pop_store_ivar_ctx' cName: 'bc_pop_store_ivar' with: [ :c |
		c at: #receiver put: rcvrCtx; at: #immSlot put: 0; at: #stack put: { self smi: 111 } ].
	self addCase: 'pop_store_ivar_immut' cName: 'bc_pop_store_ivar' with: [ :c |
		c at: #receiver put: rcvrImmut; at: #immSlot put: 0; at: #stack put: { self smi: 111 } ].
	self addCase: 'pop_store_ivar_wb' cName: 'bc_pop_store_ivar' with: [ :c |
		c at: #receiver put: rcvrOld; at: #immSlot put: 0; at: #stack put: { rcvrNew } ].
	self addCase: 'pop_store_ivar_old_rem' cName: 'bc_pop_store_ivar' with: [ :c |
		c at: #receiver put: rcvrOldRem; at: #immSlot put: 0; at: #stack put: { rcvrNew } ].
	self addCase: 'pop_store_ivar_perm_wb' cName: 'bc_pop_store_ivar' with: [ :c |
		c at: #receiver put: rcvrPerm; at: #immSlot put: 0; at: #stack put: { rcvrOld } ].
	self addCase: 'pop_store_ivar_u8_ok' cName: 'bc_pop_store_ivar_u8' with: [ :c |
		c at: #receiver put: rcvrNew; at: #bytecodeBytes put: #[ 240 2 ]; at: #stack put: { self smi: 222 } ].
	self addCase: 'pop_store_ivar_u8_wb' cName: 'bc_pop_store_ivar_u8' with: [ :c |
		c at: #receiver put: rcvrOld; at: #bytecodeBytes put: #[ 240 1 ]; at: #stack put: { rcvrNew } ].
	self addCase: 'store_ivar_u8_ok' cName: 'bc_store_ivar_u8' with: [ :c |
		c at: #receiver put: rcvrNew; at: #bytecodeBytes put: #[ 243 1 ]; at: #stack put: { self smi: 333 } ].
	self addCase: 'store_ivar_u8_ctx' cName: 'bc_store_ivar_u8' with: [ :c |
		c at: #receiver put: rcvrCtx; at: #bytecodeBytes put: #[ 243 1 ]; at: #stack put: { self smi: 333 } ].
	self addCase: 'store_remote_temp_ok' cName: 'bc_store_remote_temp' with: [ :c |
		c at: #bytecodeBytes put: #[ 252 1 3 ]; at: #temps put: (Dictionary with: 3 -> tempVecNew); at: #stack put: { self smi: 888 } ].
	self addCase: 'store_remote_temp_wb' cName: 'bc_store_remote_temp' with: [ :c |
		c at: #bytecodeBytes put: #[ 252 1 3 ]; at: #temps put: (Dictionary with: 3 -> tempVecOld); at: #stack put: { arrNew } ].
	self addCase: 'store_remote_temp_immut' cName: 'bc_store_remote_temp' with: [ :c |
		c at: #bytecodeBytes put: #[ 252 0 3 ]; at: #temps put: (Dictionary with: 3 -> tempVecImmut); at: #stack put: { self smi: 1 } ].
	self addCase: 'pop_store_remote_temp_ok' cName: 'bc_pop_store_remote_temp' with: [ :c |
		c at: #bytecodeBytes put: #[ 253 2 3 ]; at: #temps put: (Dictionary with: 3 -> tempVecNew); at: #stack put: { self smi: 999 } ].
	self addCase: 'pop_store_remote_temp_fwd' cName: 'bc_pop_store_remote_temp' with: [ :c |
		c at: #bytecodeBytes put: #[ 253 0 3 ]; at: #temps put: (Dictionary with: 3 -> fwd8); at: #stack put: { self smi: 999 } ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addLiteralAndSuperSendCases [

	| rcvrNew cmHdr |
	rcvrNew := self fixture: #rcvrNew.
	cmHdr := self fixture: #cmHdr.
	self addCase: 'send_lit0' cName: 'bc_send_lit_0' with: [ :c |
		c at: #immSlot put: 2; at: #literals put: (Dictionary with: 2 -> (self class specialSelectorAt: 0)) ].
	self addCase: 'send_lit1' cName: 'bc_send_lit_1' with: [ :c |
		c at: #immSlot put: 3; at: #literals put: (Dictionary with: 3 -> (self class specialSelectorAt: 1)) ].
	self addCase: 'send_lit2' cName: 'bc_send_lit_2' with: [ :c |
		c at: #immSlot put: 4; at: #literals put: (Dictionary with: 4 -> (self class specialSelectorAt: 2)) ].
	self addCase: 'send_ext' cName: 'bc_send_ext' with: [ :c |
		c at: #bytecodeBytes put: #[ 238 43 ]; at: #literals put: (Dictionary with: 5 -> (self class specialSelectorAt: 3)) ].
	self addCase: 'send_super_ext_ok' cName: 'bc_send_super_ext' with: [ :c |
		c
			at: #bytecodeBytes put: #[ 239 17 ];
			at: #method put: (self fixture: #cmObj);
			at: #methodHeader put: cmHdr;
			at: #literals put: (Dictionary with: 2 -> (self class specialSelectorAt: 4));
			at: #stack put: { rcvrNew. self smi: 1 } ].
	self addCase: 'send_super_ext_nil_sup' cName: 'bc_send_super_ext' with: [ :c |
		c
			at: #bytecodeBytes put: #[ 239 17 ];
			at: #method put: (self fixture: #cmNilSup);
			at: #methodHeader put: cmHdr;
			at: #literals put: (Dictionary with: 2 -> (self class specialSelectorAt: 4));
			at: #stack put: { rcvrNew. self smi: 1 } ].
	self addCase: 'send_super_ext_fwd' cName: 'bc_send_super_ext' with: [ :c |
		c
			at: #bytecodeBytes put: #[ 239 17 ];
			at: #method put: (self fixture: #cmFwdCls);
			at: #methodHeader put: cmHdr;
			at: #literals put: (Dictionary with: 2 -> (self class specialSelectorAt: 4));
			at: #stack put: { rcvrNew. self smi: 1 } ].
	self addCase: 'send_super_ext_empty' cName: 'bc_send_super_ext' with: [ :c |
		c
			at: #bytecodeBytes put: #[ 239 17 ];
			at: #method put: (self fixture: #cmEmptyCls);
			at: #methodHeader put: cmHdr;
			at: #literals put: (Dictionary with: 2 -> (self class specialSelectorAt: 4));
			at: #stack put: { rcvrNew. self smi: 1 } ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addPass2JitHelperCases [

	self addCase: 'jit_flush_tos' cName: 'bc_jit_flush_tos' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_cold_fallback' cName: 'bc_jit_cold_fallback' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_jump_fwd' cName: 'bc_jit_jump_fwd' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_jump_back' cName: 'bc_jit_jump_back' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_push_smi_imm' cName: 'bc_jit_push_smi_imm' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -12345 ].
	self addCase: 'jit_push_temp_fp' cName: 'bc_jit_push_temp_fp' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -40; at: #fpTemps put: (Dictionary with: -40 -> (self smi: 505)) ].
	self addCase: 'jit_pop_store_temp_fp' cName: 'bc_jit_pop_store_temp_fp' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -48; at: #stack put: { self smi: 606 }; at: #fpTemps put: (Dictionary with: -48 -> 0) ].
	self addCase: 'jit_store_temp_fp' cName: 'bc_jit_store_temp_fp' with: [ :c |
		c at: #mode put: 'pass2'; at: #immI32 put: -56; at: #stack put: { self smi: 707 }; at: #fpTemps put: (Dictionary with: -56 -> 0) ].
	self addCase: 'jit_send_pic_0' cName: 'bc_jit_send_pic_0' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_send_pic_1' cName: 'bc_jit_send_pic_1' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_send_pic_2' cName: 'bc_jit_send_pic_2' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_send_pic_n' cName: 'bc_jit_send_pic_n' with: [ :c | c at: #mode put: 'pass2'; at: #immI32 put: 4 ].
	self addCase: 'jit_send_pic_sp0' cName: 'bc_jit_send_pic_special_0' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_send_pic_sp1' cName: 'bc_jit_send_pic_special_1' with: [ :c | c at: #mode put: 'pass2' ].
	self addCase: 'jit_send_pic_sp2' cName: 'bc_jit_send_pic_special_2' with: [ :c | c at: #mode put: 'pass2' ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addPushCases [

	| rcvrNew rcvrCtx assocVal fwd8 fwd0 ctxObj cbObj tempVecNew |
	rcvrNew := self fixture: #rcvrNew.
	rcvrCtx := self fixture: #rcvrCtx.
	assocVal := self fixture: #assocVal.
	fwd8 := self fixture: #fwd8.
	fwd0 := self fixture: #fwd0.
	ctxObj := self fixture: #ctxObj.
	cbObj := self fixture: #cbObj.
	tempVecNew := self fixture: #tempVecNew.
	self addCase: 'push_ivar_ok' cName: 'bc_push_ivar' with: [ :c | c at: #receiver put: rcvrNew; at: #immSlot put: 2 ].
	self addCase: 'push_ivar_ctx' cName: 'bc_push_ivar' with: [ :c | c at: #receiver put: rcvrCtx; at: #immSlot put: 1 ].
	self addCase: 'push_ivar_u8_ok' cName: 'bc_push_ivar_u8' with: [ :c | c at: #receiver put: rcvrNew; at: #bytecodeBytes put: #[ 226 3 ] ].
	self addCase: 'push_ivar_u8_ctx' cName: 'bc_push_ivar_u8' with: [ :c | c at: #receiver put: rcvrCtx; at: #bytecodeBytes put: #[ 226 0 ] ].
	self addCase: 'push_lit_var_ok' cName: 'bc_push_lit_var' with: [ :c | c at: #immSlot put: 1; at: #literals put: (Dictionary with: 1 -> assocVal) ].
	self addCase: 'push_lit_var_fwd' cName: 'bc_push_lit_var' with: [ :c | c at: #immSlot put: 1; at: #literals put: (Dictionary with: 1 -> fwd8) ].
	self addCase: 'push_lit_var_u8_ok' cName: 'bc_push_lit_var_u8' with: [ :c | c at: #bytecodeBytes put: #[ 227 2 ]; at: #literals put: (Dictionary with: 2 -> assocVal) ].
	self addCase: 'push_lit_var_u8_fwd' cName: 'bc_push_lit_var_u8' with: [ :c | c at: #bytecodeBytes put: #[ 227 2 ]; at: #literals put: (Dictionary with: 2 -> fwd0) ].
	self addCase: 'push_lit' cName: 'bc_push_lit' with: [ :c | c at: #immSlot put: 4; at: #literals put: (Dictionary with: 4 -> (self smi: 42)) ].
	self addCase: 'push_lit_u8' cName: 'bc_push_lit_u8' with: [ :c | c at: #bytecodeBytes put: #[ 228 5 ]; at: #literals put: (Dictionary with: 5 -> (self smi: -99)) ].
	self addCase: 'push_temp' cName: 'bc_push_temp' with: [ :c | c at: #immSlot put: 3; at: #temps put: (Dictionary with: 3 -> (self smi: 123)) ].
	self addCase: 'push_temp_u8' cName: 'bc_push_temp_u8' with: [ :c | c at: #bytecodeBytes put: #[ 229 7 ]; at: #temps put: (Dictionary with: 7 -> (self smi: -456)) ].
	self addCase: 'push_rcvr' cName: 'bc_push_rcvr' with: [ :c | c at: #receiver put: rcvrNew ].
	self addCase: 'push_true' cName: 'bc_push_true'.
	self addCase: 'push_false' cName: 'bc_push_false'.
	self addCase: 'push_nil' cName: 'bc_push_nil'.
	self addCase: 'push_zero' cName: 'bc_push_zero'.
	self addCase: 'push_one_plain' cName: 'bc_push_one' with: [ :c | c at: #mode put: 'pass1Tos0' ].
	self addCase: 'push_one_fuse_add' cName: 'bc_push_one' with: [ :c | c at: #mode put: 'pass1Tos1'; at: #stack put: { self smi: 41 }; at: #bytecodeBytes put: #[ 81 96 ] ].
	self addCase: 'push_one_fuse_sub' cName: 'bc_push_one' with: [ :c | c at: #mode put: 'pass1Tos1'; at: #stack put: { self smi: 43 }; at: #bytecodeBytes put: #[ 81 97 ] ].
	self addCase: 'push_one_fuse_add_ovf' cName: 'bc_push_one' with: [ :c | c at: #mode put: 'pass1Tos1'; at: #stack put: { self smi: self class smiMax }; at: #bytecodeBytes put: #[ 81 96 ] ].
	self addCase: 'push_one_fuse_sub_ovf' cName: 'bc_push_one' with: [ :c | c at: #mode put: 'pass1Tos1'; at: #stack put: { self smi: self class smiMin }; at: #bytecodeBytes put: #[ 81 97 ] ].
	self addCase: 'push_one_fuse_non_smi' cName: 'bc_push_one' with: [ :c | c at: #mode put: 'pass1Tos1'; at: #stack put: { self nilObj }; at: #bytecodeBytes put: #[ 81 96 ] ].
	self addCase: 'push_this_ctx_married' cName: 'bc_push_this_context' with: [ :c | c at: #frameHasContext put: 1; at: #frameContext put: ctxObj ].
	self addCase: 'push_this_ctx_unmarried' cName: 'bc_push_this_context' with: [ :c | c at: #frameHasContext put: 0 ].
	self addCase: 'dup' cName: 'bc_dup' with: [ :c | c at: #stack put: { self smi: 77 } ].
	self addCase: 'push_int_u8' cName: 'bc_push_int_u8' with: [ :c | c at: #bytecodeBytes put: #[ 232 200 ] ].
	self addCase: 'push_char_u8' cName: 'bc_push_char_u8' with: [ :c | c at: #bytecodeBytes put: #[ 233 65 ] ].
	self addCase: 'push_new_array_empty' cName: 'bc_push_new_array' with: [ :c | c at: #bytecodeBytes put: #[ 234 0 ] ].
	self addCase: 'push_new_array_alloc3' cName: 'bc_push_new_array' with: [ :c | c at: #bytecodeBytes put: #[ 234 3 ] ].
	self addCase: 'push_new_array_pop3' cName: 'bc_push_new_array' with: [ :c | c at: #bytecodeBytes put: #[ 234 131 ]; at: #stack put: { self smi: 1. self smi: 2. self smi: 3 } ].
	self addCase: 'push_new_array_eden_full' cName: 'bc_push_new_array' with: [ :c |
		c at: #bytecodeBytes put: #[ 234 130 ]; at: #stack put: { self smi: 1. self smi: 2 };
			at: #freeStart put: self class defaultScavengeThreshold - 8 ].
	self addCase: 'push_full_closure_0' cName: 'bc_push_full_closure' with: [ :c |
		c at: #bytecodeBytes put: #[ 249 0 0 ]; at: #literals put: (Dictionary with: 0 -> cbObj);
			at: #frameHasContext put: 1; at: #frameContext put: ctxObj; at: #receiver put: rcvrNew ].
	self addCase: 'push_full_closure_2_copied' cName: 'bc_push_full_closure' with: [ :c |
		c at: #bytecodeBytes put: #[ 249 0 2 ]; at: #literals put: (Dictionary with: 0 -> cbObj);
			at: #frameHasContext put: 1; at: #frameContext put: ctxObj; at: #receiver put: rcvrNew;
			at: #stack put: { self smi: 10. self smi: 20 } ].
	self addCase: 'push_full_closure_unmarried' cName: 'bc_push_full_closure' with: [ :c |
		c at: #bytecodeBytes put: #[ 249 0 1 ]; at: #literals put: (Dictionary with: 0 -> cbObj);
			at: #frameHasContext put: 0; at: #stack put: { self smi: 10 } ].
	self addCase: 'push_full_closure_ignore_outer' cName: 'bc_push_full_closure' with: [ :c |
		c at: #bytecodeBytes put: #[ 249 0 16r41 ]; at: #literals put: (Dictionary with: 0 -> cbObj);
			at: #frameHasContext put: 0; at: #stack put: { self smi: 10 } ].
	self addCase: 'push_full_closure_eden_full' cName: 'bc_push_full_closure' with: [ :c |
		c at: #bytecodeBytes put: #[ 249 0 1 ]; at: #literals put: (Dictionary with: 0 -> cbObj);
			at: #frameHasContext put: 1; at: #frameContext put: ctxObj; at: #stack put: { self smi: 10 };
			at: #freeStart put: self class defaultScavengeThreshold ].
	self addCase: 'push_remote_temp_ok' cName: 'bc_push_remote_temp' with: [ :c |
		c at: #bytecodeBytes put: #[ 251 1 2 ]; at: #temps put: (Dictionary with: 2 -> tempVecNew) ].
	self addCase: 'push_remote_temp_fwd' cName: 'bc_push_remote_temp' with: [ :c |
		c at: #bytecodeBytes put: #[ 251 1 2 ]; at: #temps put: (Dictionary with: 2 -> fwd8) ]
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> addRandomAtCaseIndex: idxTag [

	| arrNew baNew strNew rc fmt sz ff idx ac |
	arrNew := self fixture: #arrNew.
	baNew := self fixture: #baNew.
	strNew := self fixture: #strNew.
	rc := self chooseFrom: { arrNew. baNew. strNew }.
	fmt := rc = arrNew ifTrue: [ 3 ] ifFalse: [ rc = baNew ifTrue: [ 16 ] ifFalse: [ 48 ] ].
	sz := rc = arrNew ifTrue: [ 2 ] ifFalse: [ rc = baNew ifTrue: [ 3 ] ifFalse: [ 5 ] ].
	ff := rc = arrNew ifTrue: [ 2 ] ifFalse: [ 0 ].
	idx := self smi: (self chooseFrom: #( -1 0 1 2 3 5 6 )).
	ac := (self nextRandBelow: 100) < 80
		      ifTrue: [ self makeAtCacheFor: rc size: sz fmt: fmt fixed: ff isPut: 0 ]
		      ifFalse: [ Dictionary new ].
	self addCase: 'rand_' , idxTag , '_at' cName: 'bc_send_at' with: [ :c |
		c at: #stack put: { rc. idx }; at: #atCache put: ac ]
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> addRandomAtPutCaseIndex: idxTag [

	| arrNew arrOld baNew strNew rc fmt sz ff idx val ac |
	arrNew := self fixture: #arrNew.
	arrOld := self fixture: #arrOld.
	baNew := self fixture: #baNew.
	strNew := self fixture: #strNew.
	rc := self chooseFrom: { arrNew. arrOld. self fixture: #arrOldRem.
			      self fixture: #arrPerm. self fixture: #arrImmut. baNew. strNew }.
	fmt := rc = baNew ifTrue: [ 16 ] ifFalse: [ rc = strNew ifTrue: [ 48 ] ifFalse: [ rc = arrNew ifTrue: [ 3 ] ifFalse: [ 2 ] ] ].
	sz := rc = baNew ifTrue: [ 3 ] ifFalse: [ rc = strNew ifTrue: [ 5 ] ifFalse: [ 2 ] ].
	ff := rc = arrNew ifTrue: [ 2 ] ifFalse: [ 0 ].
	idx := self smi: (self chooseFrom: #( 0 1 2 3 )).
	val := self chooseFrom: { self smi: -1. self smi: 0. self smi: 42. self smi: 255. self smi: 256.
			       self class charOop: 70. arrNew. arrOld. self nilObj }.
	ac := (self nextRandBelow: 100) < 85
		      ifTrue: [ self makeAtCacheFor: rc size: sz fmt: fmt fixed: ff isPut: 1 ]
		      ifFalse: [ Dictionary new ].
	self addCase: 'rand_' , idxTag , '_atput' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { rc. idx. val }; at: #atCache put: ac ]
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> addRandomBucket4CaseIndex: idxTag oopPool: oopPool [

	| sub |
	sub := self chooseFrom: #( 'at' 'atput' 'ivar' 'fused_add_imm' 'fused_is_nil' ).
	sub = 'at' ifTrue: [ ^ self addRandomAtCaseIndex: idxTag ].
	sub = 'atput' ifTrue: [ ^ self addRandomAtPutCaseIndex: idxTag ].
	sub = 'ivar' ifTrue: [
		| rc val slot |
		rc := self chooseFrom: { self fixture: #rcvrNew. self fixture: #rcvrOld. self fixture: #rcvrOldRem.
				      self fixture: #rcvrPerm. self fixture: #rcvrImmut. self fixture: #rcvrCtx }.
		val := self chooseFrom: { self smi: 7. self fixture: #rcvrNew. self fixture: #rcvrOld. self nilObj }.
		slot := self chooseFrom: #( 0 1 ).
		^ self addCase: 'rand_' , idxTag , '_ivar' cName: 'bc_pop_store_ivar' with: [ :c |
			  c at: #receiver put: rc; at: #immSlot put: slot; at: #stack put: { val } ] ].
	sub = 'fused_add_imm' ifTrue: [
		| v im |
		v := self chooseFrom: oopPool.
		im := self smi: (self chooseFrom: #( -1000 -1 0 1 42 1000 )).
		^ self addCase: 'rand_' , idxTag , '_faddimm' cName: 'bc_fused_add_imm' with: [ :c |
			  c at: #mode put: 'pass2'; at: #stack put: { v }; at: #immI32 put: im ] ].
	^ self addRandomFusedIsNilCaseIndex: idxTag oopPool: oopPool
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> addRandomCasesCount: randCount seed: seedInteger [

	| smiPool oopPool binOps fusedCmpOps |
	randCount <= 0 ifTrue: [ ^ self ].
	self seedRng: seedInteger.
	smiPool := self randomSmiPool.
	oopPool := self randomOopPoolFromSmiPool: smiPool.
	binOps := #( 'bc_send_add' 'bc_send_sub' 'bc_send_mul' 'bc_send_div' 'bc_send_mod'
	             'bc_send_intdiv' 'bc_send_bitand' 'bc_send_bitor' 'bc_send_bitshift'
	             'bc_send_lt' 'bc_send_gt' 'bc_send_le' 'bc_send_ge' 'bc_send_eq' 'bc_send_ne'
	             'bc_send_identical' 'bc_send_not_identical' 'bc_send_make_point' ).
	fusedCmpOps := #( 'bc_fused_lt_jfalse' 'bc_fused_gt_jfalse' 'bc_fused_le_jfalse'
	                  'bc_fused_ge_jfalse' 'bc_fused_eq_jfalse' 'bc_fused_ne_jfalse'
	                  'bc_fused_lt_jtrue' 'bc_fused_gt_jtrue' 'bc_fused_le_jtrue'
	                  'bc_fused_ge_jtrue' 'bc_fused_eq_jtrue' 'bc_fused_ne_jtrue'
	                  'bc_fused_ident_jfalse' 'bc_fused_ident_jtrue'
	                  'bc_fused_not_ident_jfalse' 'bc_fused_not_ident_jtrue' ).
	0 to: randCount - 1 do: [ :i |
		| bucket idxTag |
		bucket := i \\ 5.
		idxTag := self padFourDigits: i.
		bucket <= 2
			ifTrue: [
				| cname a b |
				cname := self chooseFrom: binOps.
				(self nextRandBelow: 100) < 60
					ifTrue: [
						a := self smi: (self chooseFrom: smiPool).
						b := self smi: (self chooseFrom: smiPool) ]
					ifFalse: [
						a := self chooseFrom: oopPool.
						b := self chooseFrom: oopPool ].
				self addCase: 'rand_' , idxTag , '_' , cname cName: cname with: [ :c | c at: #stack put: { a. b } ] ]
			ifFalse: [
				bucket = 3
					ifTrue: [
						| cname a b |
						cname := self chooseFrom: fusedCmpOps.
						a := self chooseFrom: oopPool.
						b := self chooseFrom: oopPool.
						self addCase: 'rand_' , idxTag , '_' , cname cName: cname with: [ :c |
							c at: #mode put: 'pass2'; at: #stack put: { a. b } ] ]
					ifFalse: [ self addRandomBucket4CaseIndex: idxTag oopPool: oopPool ] ] ]
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> addRandomFusedIsNilCaseIndex: idxTag oopPool: oopPool [

	| cname v |
	cname := self chooseFrom: #( 'bc_fused_is_nil_jfalse' 'bc_fused_is_nil_jtrue'
	                             'bc_fused_dup_is_nil_jfalse' 'bc_fused_dup_is_nil_jtrue' ).
	v := self chooseFrom: oopPool.
	self addCase: 'rand_' , idxTag , '_' , cname cName: cname with: [ :c |
		c at: #mode put: 'pass2'; at: #stack put: { v } ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addReturnAndNopCases [

	| rcvrNew |
	rcvrNew := self fixture: #rcvrNew.
	self addCase: 'ret_rcvr' cName: 'bc_return_rcvr' with: [ :c | c at: #receiver put: rcvrNew ].
	self addCase: 'ret_true' cName: 'bc_return_true'.
	self addCase: 'ret_false' cName: 'bc_return_false'.
	self addCase: 'ret_nil' cName: 'bc_return_nil'.
	self addCase: 'ret_top' cName: 'bc_return_top' with: [ :c | c at: #stack put: { self smi: 88 } ].
	self addCase: 'ret_nil_blk' cName: 'bc_return_nil_block'.
	self addCase: 'ret_top_blk' cName: 'bc_return_top_block' with: [ :c | c at: #stack put: { self smi: 99 } ].
	self addCase: 'ext_nop' cName: 'bc_ext_nop'
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addSpecialAtAndAtPutCases [

	| arrNew arrOld arrOldRem arrPerm arrImmut baNew strNew |
	arrNew := self fixture: #arrNew.
	arrOld := self fixture: #arrOld.
	arrOldRem := self fixture: #arrOldRem.
	arrPerm := self fixture: #arrPerm.
	arrImmut := self fixture: #arrImmut.
	baNew := self fixture: #baNew.
	strNew := self fixture: #strNew.
	self addCase: 'send_at_arr' cName: 'bc_send_at' with: [ :c |
		c at: #stack put: { arrNew. self smi: 2 }; at: #atCache put: (self makeAtCacheFor: arrNew size: 2 fmt: 3 fixed: 2 isPut: 0) ].
	self addCase: 'send_at_arr_oob0' cName: 'bc_send_at' with: [ :c |
		c at: #stack put: { arrNew. self smi: 0 }; at: #atCache put: (self makeAtCacheFor: arrNew size: 2 fmt: 3 fixed: 2 isPut: 0) ].
	self addCase: 'send_at_arr_oobhi' cName: 'bc_send_at' with: [ :c |
		c at: #stack put: { arrNew. self smi: 3 }; at: #atCache put: (self makeAtCacheFor: arrNew size: 2 fmt: 3 fixed: 2 isPut: 0) ].
	self addCase: 'send_at_ba' cName: 'bc_send_at' with: [ :c |
		c at: #stack put: { baNew. self smi: 3 }; at: #atCache put: (self makeAtCacheFor: baNew size: 3 fmt: 16 fixed: 0 isPut: 0) ].
	self addCase: 'send_at_str' cName: 'bc_send_at' with: [ :c |
		c at: #stack put: { strNew. self smi: 4 }; at: #atCache put: (self makeAtCacheFor: strNew size: 5 fmt: 48 fixed: 0 isPut: 0) ].
	self addCase: 'send_at_miss' cName: 'bc_send_at' with: [ :c | c at: #stack put: { arrNew. self smi: 1 } ].
	self addCase: 'send_at_non_smi_idx' cName: 'bc_send_at' with: [ :c |
		c at: #stack put: { arrNew. self nilObj }; at: #atCache put: (self makeAtCacheFor: arrNew size: 2 fmt: 3 fixed: 2 isPut: 0) ].
	self addCase: 'send_at_put_arr_new' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { arrNew. self smi: 1. self smi: 999 }; at: #atCache put: (self makeAtCacheFor: arrNew size: 2 fmt: 3 fixed: 2 isPut: 1) ].
	self addCase: 'send_at_put_arr_old_wb' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { arrOld. self smi: 1. arrNew }; at: #atCache put: (self makeAtCacheFor: arrOld size: 2 fmt: 2 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_arr_old_rem' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { arrOldRem. self smi: 1. arrNew }; at: #atCache put: (self makeAtCacheFor: arrOldRem size: 2 fmt: 2 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_arr_perm_wb' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { arrPerm. self smi: 1. arrOld }; at: #atCache put: (self makeAtCacheFor: arrPerm size: 2 fmt: 2 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_arr_immut' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { arrImmut. self smi: 1. self smi: 5 }; at: #atCache put: (self makeAtCacheFor: arrImmut size: 2 fmt: 2 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_ba_ok' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { baNew. self smi: 2. self smi: 128 }; at: #atCache put: (self makeAtCacheFor: baNew size: 3 fmt: 16 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_ba_oob' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { baNew. self smi: 2. self smi: 256 }; at: #atCache put: (self makeAtCacheFor: baNew size: 3 fmt: 16 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_str_ok' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { strNew. self smi: 2. self class charOop: $Z asciiValue };
			at: #atCache put: (self makeAtCacheFor: strNew size: 5 fmt: 48 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_str_badval' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { strNew. self smi: 2. self smi: 65 };
			at: #atCache put: (self makeAtCacheFor: strNew size: 5 fmt: 48 fixed: 0 isPut: 1) ].
	self addCase: 'send_at_put_miss' cName: 'bc_send_at_put' with: [ :c |
		c at: #stack put: { arrNew. self smi: 1. self smi: 5 } ]
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> addSpecialObjectSendCases [

	| arrNew arrOld strNew nonPtObj ptObj fwd8 fwd0 hiddenRoots bf25 |
	self addSpecialAtAndAtPutCases.
	arrNew := self fixture: #arrNew.
	arrOld := self fixture: #arrOld.
	strNew := self fixture: #strNew.
	nonPtObj := self fixture: #nonPtObj.
	ptObj := self fixture: #ptObj.
	fwd8 := self fixture: #fwd8.
	fwd0 := self fixture: #fwd0.
	hiddenRoots := self fixture: #hiddenRoots.
	bf25 := self fixture: #bf25.
	self addCase: 'send_size_arr' cName: 'bc_send_size' with: [ :c | c at: #stack put: { arrNew } ].
	self addCase: 'send_size_arr_ovf' cName: 'bc_send_size' with: [ :c | c at: #stack put: { self fixture: #arrOverflow } ].
	self addCase: 'send_size_str' cName: 'bc_send_size' with: [ :c | c at: #stack put: { strNew } ].
	self addCase: 'send_size_str_ovf' cName: 'bc_send_size' with: [ :c | c at: #stack put: { self fixture: #strOverflow } ].
	self addCase: 'send_size_other' cName: 'bc_send_size' with: [ :c | c at: #stack put: { nonPtObj } ].
	self addCase: 'send_size_fwd' cName: 'bc_send_size' with: [ :c | c at: #stack put: { fwd8 } ].
	self addCase: 'send_size_imm' cName: 'bc_send_size' with: [ :c | c at: #stack put: { self smi: 1 } ].
	self addCase: 'send_ident_t' cName: 'bc_send_identical' with: [ :c | c at: #stack put: { arrNew. arrNew } ].
	self addCase: 'send_ident_f' cName: 'bc_send_identical' with: [ :c | c at: #stack put: { arrNew. arrOld } ].
	self addCase: 'send_ident_fwd' cName: 'bc_send_identical' with: [ :c | c at: #stack put: { arrNew. fwd8 } ].
	self addCase: 'send_not_ident_t' cName: 'bc_send_not_identical' with: [ :c | c at: #stack put: { arrNew. arrOld } ].
	self addCase: 'send_not_ident_f' cName: 'bc_send_not_identical' with: [ :c | c at: #stack put: { self smi: 7. self smi: 7 } ].
	self addCase: 'send_not_ident_fwd' cName: 'bc_send_not_identical' with: [ :c | c at: #stack put: { fwd0. arrNew } ].
	self addCase: 'send_class_smi' cName: 'bc_send_class' with: [ :c | c at: #stack put: { self smi: 12 }; at: #hiddenRootsObj put: hiddenRoots ].
	self addCase: 'send_class_char' cName: 'bc_send_class' with: [ :c | c at: #stack put: { self class charOop: 65 }; at: #hiddenRootsObj put: hiddenRoots ].
	self addCase: 'send_class_sfloat' cName: 'bc_send_class' with: [ :c | c at: #stack put: { self sfloat: 1.0 }; at: #hiddenRootsObj put: hiddenRoots ].
	self addCase: 'send_class_arr' cName: 'bc_send_class' with: [ :c | c at: #stack put: { arrNew }; at: #hiddenRootsObj put: hiddenRoots ].
	self addCase: 'send_class_fwd' cName: 'bc_send_class' with: [ :c | c at: #stack put: { fwd8 }; at: #hiddenRootsObj put: hiddenRoots ].
	self addCase: 'send_value0' cName: 'bc_send_value_0' with: [ :c | c at: #stack put: { self nilObj } ].
	self addCase: 'send_value1' cName: 'bc_send_value_1' with: [ :c | c at: #stack put: { self nilObj. self smi: 5 } ].
	self addCase: 'send_make_point_smi' cName: 'bc_send_make_point' with: [ :c | c at: #stack put: { self smi: 3. self smi: 4 } ].
	self addCase: 'send_make_point_sfloat' cName: 'bc_send_make_point' with: [ :c | c at: #stack put: { self sfloat: 1.5. bf25 } ].
	self addCase: 'send_make_point_non_num' cName: 'bc_send_make_point' with: [ :c | c at: #stack put: { self nilObj. self smi: 4 } ].
	self addCase: 'send_make_point_no_hdr' cName: 'bc_send_make_point' with: [ :c | c at: #stack put: { self smi: 3. self smi: 4 }; at: #pointHeader put: 0 ].
	self addCase: 'send_make_point_eden_full' cName: 'bc_send_make_point' with: [ :c |
		c at: #stack put: { self smi: 3. self smi: 4 }; at: #freeStart put: self class defaultScavengeThreshold ].
	self addCase: 'send_point_x_ok' cName: 'bc_send_point_x' with: [ :c | c at: #stack put: { ptObj } ].
	self addCase: 'send_point_x_non_pt' cName: 'bc_send_point_x' with: [ :c | c at: #stack put: { nonPtObj } ].
	self addCase: 'send_point_x_no_hdr' cName: 'bc_send_point_x' with: [ :c | c at: #stack put: { ptObj }; at: #pointHeader put: 0 ].
	self addCase: 'send_point_y_ok' cName: 'bc_send_point_y' with: [ :c | c at: #stack put: { ptObj } ].
	self addCase: 'send_point_y_fwd' cName: 'bc_send_point_y' with: [ :c | c at: #stack put: { fwd8 } ].
	self addCase: 'send_special_0' cName: 'bc_send_special' with: [ :c | c at: #immSlot put: 19 ].
	self addCase: 'send_special_1' cName: 'bc_send_special' with: [ :c | c at: #immSlot put: 24 ]
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> alloc: nbytes inSpace: spaceString [

	| aligned addr |
	aligned := (nbytes + 7) bitAnd: -8.
	spaceString = 'new' ifTrue: [
		addr := newCur.
		newCur := newCur + aligned.
		newCur <= self class defaultFreeStart ifFalse: [
			self error: 'NewSpace test objects overlap default Eden' ].
		^ addr ].
	spaceString = 'perm' ifTrue: [
		addr := permCur.
		permCur := permCur + aligned.
		^ addr ].
	addr := oldCur.
	oldCur := oldCur + aligned.
	^ addr
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> arithAndComparisonPairSpecs [

	^ self arithPairSpecs , self comparisonPairSpecs
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> arithPairSpecs [

	| bf15 bf25 bfZero bfNzero bfInf bfNinf bfNan bfNnan bfSnan bfHuge bfExp895 bfExp8960 sfExp1151 bfExp1152 fwd8 big33 |
	bf15 := self fixture: #bf15.
	bf25 := self fixture: #bf25.
	bfZero := self fixture: #bfZero.
	bfNzero := self fixture: #bfNzero.
	bfInf := self fixture: #bfInf.
	bfNinf := self fixture: #bfNinf.
	bfNan := self fixture: #bfNan.
	bfNnan := self fixture: #bfNnan.
	bfSnan := self fixture: #bfSnan.
	bfHuge := self fixture: #bfHuge.
	bfExp895 := self fixture: #bfExp895.
	bfExp8960 := self fixture: #bfExp8960.
	sfExp1151 := self fixture: #sfExp1151.
	bfExp1152 := self fixture: #bfExp1152.
	fwd8 := self fixture: #fwd8.
	big33 := 1 bitShift: 33.
	^ {
		  { 'add'. 'bc_send_add'. {
			    { self smi: 10. self smi: 25 }. { self smi: self class smiMax. self smi: 1 }. { self smi: self class smiMin. self smi: -1 }.
			    { self sfloat: 1.5. self sfloat: 2.25 }. { self smi: 3. self sfloat: 0.5 }. { self sfloat: 0.5. self smi: 3 }.
			    { bf15. bf25 }. { bfHuge. bfHuge }. { bfNan. self sfloat: 1.0 }. { bfNnan. self sfloat: 1.0 }.
			    { bfSnan. self sfloat: 1.0 }. { bfInf. bfNinf }. { self sfloat: 0.0. bfNzero }.
			    { self nilObj. self smi: 1 }. { fwd8. self smi: 1 } } }.
		  { 'sub'. 'bc_send_sub'. {
			    { self smi: 25. self smi: 10 }. { self smi: self class smiMin. self smi: 1 }. { self smi: self class smiMax. self smi: -1 }.
			    { self sfloat: 1.5. self sfloat: 2.25 }. { self smi: 3. bf15 }. { bfInf. bfInf }.
			    { bfExp895. bfZero }. { bfExp8960. bfZero }. { self nilObj. self smi: 1 } } }.
		  { 'mul'. 'bc_send_mul'. {
			    { self smi: 6. self smi: 7 }. { self smi: self class smiMax. self smi: 2 }. { self smi: self class smiMin. self smi: -1 }.
			    { self smi: 0. self smi: self class smiMin }. { self smi: (1 bitShift: 30). self smi: (1 bitShift: 30) }.
			    { self sfloat: 1.5. self sfloat: -2.0 }. { bfHuge. bfHuge }. { bfExp895. bfExp895 }.
			    { sfExp1151. self sfloat: 2.0 }. { self nilObj. self smi: 2 } } }.
		  { 'div'. 'bc_send_div'. {
			    { self smi: 21. self smi: 7 }. { self smi: 21. self smi: -7 }. { self smi: -21. self smi: 7 }. { self smi: -21. self smi: -7 }.
			    { self smi: 22. self smi: 7 }. { self smi: 21. self smi: 0 }. { self smi: self class smiMin. self smi: -1 }.
			    { self smi: big33 * 3. self smi: 3 }. { self smi: big33 + 1. self smi: 2 }.
			    { self sfloat: 7.5. self sfloat: 2.5 }. { self sfloat: 1.0. self sfloat: 0.0 }. { self sfloat: 0.0. self sfloat: 0.0 }.
			    { bf15. bfZero }. { bfExp1152. self sfloat: 0.5 }. { self nilObj. self smi: 2 } } }.
		  { 'mod'. 'bc_send_mod'. {
			    { self smi: 10. self smi: 3 }. { self smi: -10. self smi: 3 }. { self smi: 10. self smi: -3 }. { self smi: -10. self smi: -3 }.
			    { self smi: 9. self smi: 3 }. { self smi: -9. self smi: 3 }. { self smi: 10. self smi: 0 }. { self smi: self class smiMin. self smi: -1 }.
			    { self smi: big33 + 5. self smi: 7 }. { self smi: big33 negated - 5. self smi: 7 }. { self nilObj. self smi: 3 } } }.
		  { 'intdiv'. 'bc_send_intdiv'. {
			    { self smi: 10. self smi: 3 }. { self smi: -10. self smi: 3 }. { self smi: 10. self smi: -3 }. { self smi: -10. self smi: -3 }.
			    { self smi: 9. self smi: 3 }. { self smi: -9. self smi: -3 }. { self smi: 10. self smi: 0 }. { self smi: self class smiMin. self smi: -1 }.
			    { self smi: big33 + 5. self smi: 3 }. { self smi: big33 negated - 5. self smi: 3 }. { self nilObj. self smi: 3 } } }.
		  { 'bitand'. 'bc_send_bitand'. {
			    { self smi: 16rF0F0. self smi: 16r0FF0 }. { self smi: -1. self smi: 16r55 }. { self nilObj. self smi: 1 } } }.
		  { 'bitor'. 'bc_send_bitor'. {
			    { self smi: 16rF000. self smi: 16r00FF }. { self smi: -8. self smi: 3 }. { self nilObj. self smi: 1 } } }.
		  { 'bitshift'. 'bc_send_bitshift'. {
			    { self smi: 1. self smi: 0 }. { self smi: 1. self smi: 59 }. { self smi: 1. self smi: 60 }. { self smi: -1. self smi: 60 }.
			    { self smi: 0. self smi: 61 }. { self smi: -16. self smi: -2 }. { self smi: -1. self smi: -61 }. { self smi: 1. self smi: -62 }.
			    { self smi: self class smiMax. self smi: 1 }. { self nilObj. self smi: 1 } } } }
]

{ #category : 'building' }
LLVMSimCDiffCaseBuilder >> buildAllCasesForHandlers: handlers seed: seedInteger randCases: randCount [

	cToSt := Dictionary new.
	handlers do: [ :pair | cToSt at: pair first put: pair second ].
	cases := OrderedCollection new.
	self initializeFixtures.
	baseMem64 := mem64 copy.
	baseMem8 := mem8 copy.
	self
		addPushCases;
		addReturnAndNopCases;
		addArithAndComparisonCases;
		addSpecialObjectSendCases;
		addLiteralAndSuperSendCases;
		addJumpStoreAndPopCases;
		addPass2JitHelperCases;
		addFusedComparisonAndNilCases;
		addFusedTempAndImmCases;
		verifyFullHandlerCoverage;
		addRandomCasesCount: randCount seed: seedInteger.
	^ cases asArray
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildArray: slots flags: flags space: spaceString [

	^ self
		  buildObjClassIndex: 51
		  format: 2
		  slots: slots
		  flags: flags
		  space: spaceString
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildBoxedFloat: aNumber space: spaceString [

	^ self buildBoxedFloatBits: (self class doubleToU64: aNumber) space: spaceString
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildBoxedFloatBits: bitsInteger space: spaceString [

	^ self
		  buildObjClassIndex: 34
		  format: 10
		  slots: { bitsInteger }
		  flags: 0
		  space: spaceString
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildBytesClassIndex: classIdx data: byteArray flags: flags space: spaceString [

	| blen wordSlots odd fmt allocSlots oop hdr |
	blen := byteArray size.
	wordSlots := (blen + 7) // 8.
	odd := (wordSlots * 8) - blen.
	fmt := 16 + odd.
	allocSlots := wordSlots max: 1.
	oop := self alloc: 8 + (allocSlots * 8) inSpace: spaceString.
	hdr := (((wordSlots bitShift: 56) bitOr: (fmt bitShift: 24)) bitOr: classIdx) bitOr: flags.
	mem64 at: oop put: hdr.
	0 to: allocSlots - 1 do: [ :i | mem64 at: oop + 8 + (i * 8) put: 0 ].
	1 to: blen do: [ :i | mem8 at: oop + 8 + (i - 1) put: (byteArray at: i) ].
	^ oop
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildClassSuper: superOop tag: classTag space: spaceString [

	| oop hdr |
	oop := self alloc: 32 inSpace: spaceString.
	hdr := (((3 bitShift: 56) bitOr: ((classTag bitAnd: 16r3FFFFF) bitShift: 32))
		        bitOr: (1 bitShift: 24)) bitOr: 70.
	mem64
		at: oop put: hdr;
		at: oop + 8 put: (self class u64: superOop);
		at: oop + 16 put: 0;
		at: oop + 24 put: 0.
	^ oop
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildForwarder: fwdClassIdx space: spaceString [

	^ self
		  buildObjClassIndex: fwdClassIdx
		  format: 0
		  slots: #( 0 )
		  flags: 0
		  space: spaceString
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildHiddenRoots: classMapDict [

	| maxMaj pages |
	maxMaj := 0.
	classMapDict keysDo: [ :ci | maxMaj := maxMaj max: (ci bitShift: -10) ].
	pages := OrderedCollection new.
	0 to: maxMaj do: [ :maj |
		| base page |
		base := self alloc: 16 + (1024 * 8) inSpace: 'old'.
		mem64 at: base put: ((16rFF bitShift: 56) bitOr: 1024).
		page := base + 8.
		mem64 at: page put: (((255 bitShift: 56) bitOr: (2 bitShift: 24)) bitOr: 51).
		classMapDict keysAndValuesDo: [ :ci :clsOop |
			(ci bitShift: -10) = maj ifTrue: [
				| minor |
				minor := ci bitAnd: 1023.
				mem64 at: page + 8 + (minor * 8) put: (self class u64: clsOop) ] ].
		pages add: page ].
	^ self buildArray: pages asArray flags: 0 space: 'old'
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildObjClassIndex: classIdx format: fmt slots: slots flags: flags space: spaceString [

	| n allocSlots oop hdr |
	n := slots size.
	allocSlots := n max: 1.
	n >= 255
		ifTrue: [
			| base |
			base := self alloc: 16 + (allocSlots * 8) inSpace: spaceString.
			mem64 at: base put: ((16rFF bitShift: 56) bitOr: n).
			oop := base + 8.
			hdr := (((255 bitShift: 56) bitOr: (fmt bitShift: 24)) bitOr: classIdx) bitOr: flags.
			mem64 at: oop put: hdr ]
		ifFalse: [
			oop := self alloc: 8 + (allocSlots * 8) inSpace: spaceString.
			hdr := (((n bitShift: 56) bitOr: (fmt bitShift: 24)) bitOr: classIdx) bitOr: flags.
			mem64 at: oop put: hdr ].
	n = 0 ifTrue: [ mem64 at: oop + 8 put: 0 ].
	1 to: n do: [ :i |
		mem64 at: oop + 8 + ((i - 1) * 8) put: (self class u64: (slots at: i)) ].
	^ oop
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> buildOverflowObjClassIndex: classIdx format: fmt declaredSlots: declaredSlots space: spaceString [

	| base oop hdr |
	base := self alloc: 32 inSpace: spaceString.
	mem64 at: base put: ((16rFF bitShift: 56) bitOr: declaredSlots).
	oop := base + 8.
	hdr := ((255 bitShift: 56) bitOr: (fmt bitShift: 24)) bitOr: classIdx.
	mem64
		at: oop put: hdr;
		at: oop + 8 put: 0.
	^ oop
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> chooseFrom: aSequence [

	^ aSequence at: (self nextRandBelow: aSequence size) + 1
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> comparisonPairSpecs [

	| bf15 bfNzero bfInf bfNan |
	bf15 := self fixture: #bf15.
	bfNzero := self fixture: #bfNzero.
	bfInf := self fixture: #bfInf.
	bfNan := self fixture: #bfNan.
	^ {
		  { 'lt'. 'bc_send_lt'. {
			    { self smi: 1. self smi: 2 }. { self smi: 2. self smi: 2 }. { self smi: 3. self smi: 2 }.
			    { self sfloat: 1.0. self sfloat: 2.0 }. { bfNan. self sfloat: 1.0 }. { self sfloat: 0.0. bfNzero }.
			    { self smi: 1. self sfloat: 1.5 }. { self nilObj. self smi: 1 } } }.
		  { 'gt'. 'bc_send_gt'. {
			    { self smi: 3. self smi: 2 }. { self smi: 2. self smi: 2 }. { self sfloat: 2.0. self sfloat: 1.0 }.
			    { bfNan. self sfloat: 1.0 }. { self nilObj. self smi: 1 } } }.
		  { 'le'. 'bc_send_le'. {
			    { self smi: 2. self smi: 2 }. { self smi: 3. self smi: 2 }. { self sfloat: 0.0. bfNzero }.
			    { bfNan. bfNan }. { self nilObj. self smi: 1 } } }.
		  { 'ge'. 'bc_send_ge'. {
			    { self smi: 2. self smi: 2 }. { self smi: 1. self smi: 2 }. { bfInf. self sfloat: 1.0 }.
			    { bfNan. self sfloat: 1.0 }. { self nilObj. self smi: 1 } } }.
		  { 'eq'. 'bc_send_eq'. {
			    { self smi: 5. self smi: 5 }. { self smi: 5. self smi: 6 }. { self sfloat: 0.0. bfNzero }. { bfNan. bfNan }.
			    { self smi: 2. self sfloat: 2.0 }. { bf15. self sfloat: 1.5 }. { self nilObj. self smi: 1 } } }.
		  { 'ne'. 'bc_send_ne'. {
			    { self smi: 5. self smi: 5 }. { self smi: 5. self smi: 6 }. { self sfloat: 0.0. bfNzero }. { bfNan. bfNan }.
			    { self smi: 2. self sfloat: 2.5 }. { self nilObj. self smi: 1 } } } }
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> defaultCaseNamed: caseId cName: cName stSel: stSel [

	| d |
	d := Dictionary new: 24.
	d
		at: #caseId put: caseId;
		at: #cName put: cName;
		at: #stSel put: stSel;
		at: #mode put: 'pass1Tos1';
		at: #receiver put: self nilObj;
		at: #method put: 0;
		at: #methodHeader put: 0;
		at: #immSlot put: 0;
		at: #immI32 put: 0;
		at: #immI321 put: 0;
		at: #frameHasContext put: 0;
		at: #frameContext put: 0;
		at: #hiddenRootsObj put: 0;
		at: #freeStart put: self class defaultFreeStart;
		at: #scavengeThreshold put: self class defaultScavengeThreshold;
		at: #pointHeader put: self class defaultPointHeader;
		at: #bytecodeBytes put: (ByteArray new: 16 withAll: 0);
		at: #stack put: #(  );
		at: #temps put: Dictionary new;
		at: #fpTemps put: Dictionary new;
		at: #literals put: Dictionary new;
		at: #mem64 put: baseMem64;
		at: #mem8 put: baseMem8;
		at: #atCache put: Dictionary new.
	^ d
]

{ #category : 'private - fixtures' }
LLVMSimCDiffCaseBuilder >> fixture: aSymbol [

	^ fixtures at: aSymbol
]

{ #category : 'initialization' }
LLVMSimCDiffCaseBuilder >> initWellKnownObjects [

	mem64
		at: self class nilObj put: 1;
		at: self class nilObj + 8 put: 0;
		at: self class falseObj put: 2;
		at: self class falseObj + 8 put: 0;
		at: self class trueObj put: 3;
		at: self class trueObj + 8 put: 0
]

{ #category : 'initialization' }
LLVMSimCDiffCaseBuilder >> initialize [

	super initialize.
	oldCur := 16r10001000.
	newCur := 16r00100000.
	permCur := 16r20000000000.
	mem64 := Dictionary new.
	mem8 := Dictionary new.
	fixtures := Dictionary new.
	cToSt := Dictionary new.
	cases := OrderedCollection new.
	rngState := 1.
	self initWellKnownObjects
]

{ #category : 'private - fixtures' }
LLVMSimCDiffCaseBuilder >> initializeClassAndMethodFixtures [

	| clsSmi clsChar clsSfloat clsArr clsSuper clsSub clsNilSuper clsBadEmpty assocCls assocNilSup assocFwdCls assocEmptyCls cmHdr cbHdr hrMap |
	clsSmi := self buildArray: #(  ) flags: 0 space: 'old'.
	clsChar := self buildArray: #(  ) flags: 0 space: 'old'.
	clsSfloat := self buildArray: #(  ) flags: 0 space: 'old'.
	clsArr := self buildArray: #(  ) flags: 0 space: 'old'.
	clsSuper := self buildClassSuper: self nilObj tag: 777 space: 'old'.
	clsSub := self buildClassSuper: clsSuper tag: 778 space: 'old'.
	clsNilSuper := self buildClassSuper: self nilObj tag: 779 space: 'old'.
	clsBadEmpty := self buildObjClassIndex: 70 format: 1 slots: #(  ) flags: 0 space: 'old'.
	assocCls := self buildObjClassIndex: 60 format: 1 slots: { self smi: 1. clsSub } flags: 0 space: 'old'.
	assocNilSup := self buildObjClassIndex: 60 format: 1 slots: { self smi: 1. clsNilSuper } flags: 0 space: 'old'.
	assocFwdCls := self buildObjClassIndex: 60 format: 1 slots: { self smi: 1. self fixture: #fwd8 } flags: 0 space: 'old'.
	assocEmptyCls := self buildObjClassIndex: 60 format: 1 slots: { self smi: 1. clsBadEmpty } flags: 0 space: 'old'.
	hrMap := Dictionary new
		         at: 1 put: clsSmi;
		         at: 2 put: clsChar;
		         at: 4 put: clsSfloat;
		         at: 51 put: clsArr;
		         yourself.
	fixtures at: #hiddenRoots put: (self buildHiddenRoots: hrMap).
	cmHdr := self smi: ((1 bitShift: 59) bitOr: 3).
	fixtures
		at: #cmHdr put: cmHdr;
		at: #cmObj put: (self buildObjClassIndex: 62 format: 24 slots: { cmHdr. self smi: 11. self smi: 22. assocCls } flags: 0 space: 'old');
		at: #cmNilSup put: (self buildObjClassIndex: 62 format: 24 slots: { cmHdr. self smi: 11. self smi: 22. assocNilSup } flags: 0 space: 'old');
		at: #cmFwdCls put: (self buildObjClassIndex: 62 format: 24 slots: { cmHdr. self smi: 11. self smi: 22. assocFwdCls } flags: 0 space: 'old');
		at: #cmEmptyCls put: (self buildObjClassIndex: 62 format: 24 slots: { cmHdr. self smi: 11. self smi: 22. assocEmptyCls } flags: 0 space: 'old').
	cbHdr := self smi: ((2 bitShift: 24) bitOr: 1).
	fixtures
		at: #cbObj put: (self buildObjClassIndex: 62 format: 24 slots: { cbHdr. self nilObj } flags: 0 space: 'old');
		at: #ctxObj put: (self buildObjClassIndex: 36 format: 3 slots: { self nilObj. self smi: 1. self smi: 0 } flags: 0 space: 'new');
		at: #tempVecNew put: (self buildArray: { self smi: 55. self smi: 66. self smi: 77 } flags: 0 space: 'new');
		at: #tempVecOld put: (self buildArray: { self smi: 55. self smi: 66. self smi: 77 } flags: 0 space: 'old');
		at: #tempVecImmut put: (self buildArray: { self smi: 55. self smi: 66 } flags: (1 bitShift: 23) space: 'new')
]

{ #category : 'private - fixtures' }
LLVMSimCDiffCaseBuilder >> initializeFixtures [

	self
		initializeObjectFixtures;
		initializeFloatFixtures;
		initializeClassAndMethodFixtures
]

{ #category : 'private - fixtures' }
LLVMSimCDiffCaseBuilder >> initializeFloatFixtures [

	| sf896 sf1151 |
	fixtures
		at: #bf15 put: (self buildBoxedFloat: 1.5 space: 'old');
		at: #bf25 put: (self buildBoxedFloat: 2.5 space: 'old');
		at: #bfZero put: (self buildBoxedFloat: 0.0 space: 'old');
		at: #bfNzero put: (self buildBoxedFloatBits: 16r8000000000000000 space: 'old');
		at: #bfInf put: (self buildBoxedFloatBits: 16r7FF0000000000000 space: 'old');
		at: #bfNinf put: (self buildBoxedFloatBits: 16rFFF0000000000000 space: 'old');
		at: #bfNan put: (self buildBoxedFloatBits: 16r7FF8000000000000 space: 'old');
		at: #bfNnan put: (self buildBoxedFloatBits: 16rFFF8000000000000 space: 'old');
		at: #bfSnan put: (self buildBoxedFloatBits: 16r7FF0000000000001 space: 'old');
		at: #bfDenorm put: (self buildBoxedFloatBits: 16r0000000000000001 space: 'old');
		at: #bfHuge put: (self buildBoxedFloat: 1.0e300 space: 'old');
		at: #bfExp895 put: (self buildBoxedFloatBits: (895 bitShift: 52) space: 'old');
		at: #bfExp8960 put: (self buildBoxedFloatBits: (896 bitShift: 52) space: 'old').
	sf896 := self class sfloatFromBits: ((896 bitShift: 52) bitOr: 1).
	sf1151 := self class sfloatFromBits: ((1151 bitShift: 52) bitOr: 16r000FFFFFFFFFFFFF).
	(sf896 isNil or: [ sf1151 isNil ]) ifTrue: [
		self error: 'SmallFloat64 boundary encoding failed' ].
	fixtures
		at: #sfExp896 put: sf896;
		at: #sfExp1151 put: sf1151;
		at: #bfExp1152 put: (self buildBoxedFloatBits: (1152 bitShift: 52) space: 'old')
]

{ #category : 'private - fixtures' }
LLVMSimCDiffCaseBuilder >> initializeObjectFixtures [

	| remBit immutBit |
	remBit := 1 bitShift: 29.
	immutBit := 1 bitShift: 23.
	fixtures
		at: #rcvrNew put: (self buildObjClassIndex: 65 format: 1 slots: { self smi: 100. self smi: 200. self smi: 300. self smi: 400 } flags: 0 space: 'new');
		at: #rcvrOld put: (self buildObjClassIndex: 65 format: 1 slots: { self smi: 10. self smi: 20. self smi: 30 } flags: 0 space: 'old');
		at: #rcvrOldRem put: (self buildObjClassIndex: 65 format: 1 slots: { self smi: 10. self smi: 20 } flags: remBit space: 'old');
		at: #rcvrPerm put: (self buildObjClassIndex: 65 format: 1 slots: { self smi: 10. self smi: 20 } flags: 0 space: 'perm');
		at: #rcvrImmut put: (self buildObjClassIndex: 65 format: 1 slots: { self smi: 10. self smi: 20 } flags: immutBit space: 'new');
		at: #rcvrCtx put: (self buildObjClassIndex: 36 format: 3 slots: { self nilObj. self smi: 1. self smi: 0 } flags: 0 space: 'new');
		at: #assocVal put: (self buildObjClassIndex: 60 format: 1 slots: { self smi: 1. self smi: 777 } flags: 0 space: 'old');
		at: #fwd8 put: (self buildForwarder: 8 space: 'old');
		at: #fwd0 put: (self buildForwarder: 0 space: 'old');
		at: #arrNew put: (self buildObjClassIndex: 51 format: 3 slots: { self smi: 10. self smi: 20. self smi: 30. self smi: 40 } flags: 0 space: 'new');
		at: #arrOld put: (self buildArray: { self nilObj. self smi: 2 } flags: 0 space: 'old');
		at: #arrOldRem put: (self buildArray: { self nilObj. self smi: 2 } flags: remBit space: 'old');
		at: #arrPerm put: (self buildArray: { self nilObj. self smi: 2 } flags: 0 space: 'perm');
		at: #arrImmut put: (self buildArray: { self smi: 1. self smi: 2 } flags: immutBit space: 'new');
		at: #arrOverflow put: (self buildOverflowObjClassIndex: 51 format: 2 declaredSlots: 300 space: 'old');
		at: #baNew put: (self buildBytesClassIndex: 50 data: #[ 10 20 255 ] flags: 0 space: 'new');
		at: #strNew put: (self buildBytesClassIndex: 52 data: 'ABCDE' asByteArray flags: 0 space: 'new');
		at: #strOverflow put: (self buildOverflowObjClassIndex: 52 format: 18 declaredSlots: 300 space: 'old');
		at: #ptObj put: (self buildObjClassIndex: 54 format: 1 slots: { self smi: 11. self smi: 22 } flags: 0 space: 'new');
		at: #nonPtObj put: (self buildObjClassIndex: 70 format: 1 slots: { self smi: 11. self smi: 22 } flags: 0 space: 'old')
]

{ #category : 'heap builder' }
LLVMSimCDiffCaseBuilder >> makeAtCacheFor: rcvr size: size fmt: fmt fixed: fixed isPut: isPut [

	| base |
	base := (((self class u64: rcvr) bitShift: -1) bitAnd: 252)
		        + (isPut = 1 ifTrue: [ 256 ] ifFalse: [ 0 ]).
	^ Dictionary new
		  at: base + 1 put: (self class u64: rcvr);
		  at: base + 2 put: (self class u64: size);
		  at: base + 3 put: (self class u64: fmt);
		  at: base + 4 put: (self class u64: fixed);
		  yourself
]

{ #category : 'accessing' }
LLVMSimCDiffCaseBuilder >> mem64 [

	^ mem64
]

{ #category : 'accessing' }
LLVMSimCDiffCaseBuilder >> mem8 [

	^ mem8
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> nextRandBelow: upperBound [

	^ self nextRandU64 \\ upperBound
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> nextRandU64 [

	| z |
	rngState := (rngState + 16r9E3779B97F4A7C15) bitAnd: 16rFFFFFFFFFFFFFFFF.
	z := rngState.
	z := ((z bitXor: (z bitShift: -30)) * 16rBF58476D1CE4E5B9) bitAnd: 16rFFFFFFFFFFFFFFFF.
	z := ((z bitXor: (z bitShift: -27)) * 16r94D049BB133111EB) bitAnd: 16rFFFFFFFFFFFFFFFF.
	^ (z bitXor: (z bitShift: -31)) bitAnd: 16rFFFFFFFFFFFFFFFF
]

{ #category : 'private - helpers' }
LLVMSimCDiffCaseBuilder >> nilObj [

	^ self class nilObj
]

{ #category : 'private - helpers' }
LLVMSimCDiffCaseBuilder >> padFourDigits: anInteger [

	| s |
	s := anInteger asString.
	[ s size < 4 ] whileTrue: [ s := '0' , s ].
	^ s
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> randomOopPoolFromSmiPool: smiPool [

	| out |
	out := OrderedCollection new: 64.
	smiPool do: [ :v | out add: (self smi: v) ].
	out
		add: (self sfloat: 0.0);
		add: (self class sfloatFromBits: 16r8000000000000000);
		add: (self sfloat: 1.0);
		add: (self sfloat: -1.0);
		add: (self sfloat: 1.5);
		add: (self sfloat: -0.25);
		add: (self fixture: #sfExp896);
		add: (self fixture: #sfExp1151);
		add: (self fixture: #bf15);
		add: (self fixture: #bf25);
		add: (self fixture: #bfZero);
		add: (self fixture: #bfNzero);
		add: (self fixture: #bfInf);
		add: (self fixture: #bfNinf);
		add: (self fixture: #bfNan);
		add: (self fixture: #bfNnan);
		add: (self fixture: #bfSnan);
		add: (self fixture: #bfDenorm);
		add: (self fixture: #bfHuge);
		add: (self fixture: #bfExp895);
		add: (self fixture: #bfExp8960);
		add: (self fixture: #bfExp1152);
		add: self nilObj;
		add: self class trueObj;
		add: self class falseObj;
		add: (self class charOop: 65);
		add: (self fixture: #arrNew);
		add: (self fixture: #fwd8);
		add: (self fixture: #fwd0).
	^ out asArray
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> randomSmiPool [

	^ #( 0 1 -1 2 -2 3 -3 7 -7 16 -16 59 60 61 -61 -62 ) , {
		  (1 bitShift: 31) - 1. 1 bitShift: 31. (1 bitShift: 31) negated.
		  (1 bitShift: 32) - 1. 1 bitShift: 32. (1 bitShift: 32) + 1.
		  (1 bitShift: 32) negated - 1. (1 bitShift: 32) negated.
		  1 bitShift: 59. (1 bitShift: 59) negated.
		  self class smiMax. self class smiMax - 1.
		  self class smiMin. self class smiMin + 1 }
]

{ #category : 'private - random cases' }
LLVMSimCDiffCaseBuilder >> seedRng: anInteger [

	rngState := anInteger bitAnd: 16rFFFFFFFFFFFFFFFF.
	rngState = 0 ifTrue: [ rngState := 16r9E3779B97F4A7C15 ]
]

{ #category : 'private - helpers' }
LLVMSimCDiffCaseBuilder >> sfloat: aNumber [

	^ self class sfloat: aNumber
]

{ #category : 'private - helpers' }
LLVMSimCDiffCaseBuilder >> smi: anInteger [

	^ self class smi: anInteger
]

{ #category : 'private - case building' }
LLVMSimCDiffCaseBuilder >> verifyFullHandlerCoverage [

	| covered missing |
	covered := Set new.
	cases do: [ :c | covered add: (c at: #cName) ].
	missing := (cToSt keys reject: [ :k | covered includes: k ]) asArray sorted.
	missing isEmpty ifFalse: [
		self error: 'Missing targeted coverage for handlers: ' , (', ' join: missing) ]
]

"
C-vs-Smalltalk Simulator Differential Harness (`LLVMSimCDiffHarness`).

Executes `LLVMIRBytecodeSimulator` over `cases.txt`, parses `RES` result streams
from compiled `bytecodes.c` (production `-O2` and UBSan `-O0`) and Smalltalk,
verifies 100% coverage of all 126 `bc_*` handlers, enforces Design Invariant 3
(zero stack/heap/temp/eden mutations prior to cold or send fallbacks), and compares
every case 1-for-1 across continuation, IEEE-754 float bits / NaN canonicalization,
freeStart, stack, temps, fpTemps, mutated NewSpace/OldSpace/PermSpace bytes,
513-word AtCache, and ordered `vm_*` intrinsic trace events.
"
Class {
	#name : 'LLVMSimCDiffHarness',
	#superclass : 'Object',
	#category : 'LLVM-VMBackend',
	#package : 'LLVM-VMBackend'
}

{ #category : 'nan canonicalization' }
LLVMSimCDiffHarness class >> canonicalizeContinuation: contString normalizeNan: normalizeNanBoolean [

	| bits |
	normalizeNanBoolean ifFalse: [ ^ contString ].
	bits := self extractColdFloatBoxHexBits: contString.
	(bits notNil and: [ self isNanU64: bits ]) ifTrue: [
		^ 'coldFloatBox(NaN)' ].
	^ contString
]

{ #category : 'nan canonicalization' }
LLVMSimCDiffHarness class >> canonicalizeTrace: traceString normalizeNan: normalizeNanBoolean [

	| parts |
	(normalizeNanBoolean not or: [ (traceString includesSubstring: 'coldFloatBox(0x') not ])
		ifTrue: [ ^ traceString ].
	parts := self splitString: traceString on: $;.
	^ ';' join: (parts collect: [ :ev |
		   self canonicalizeContinuation: ev normalizeNan: true ])
]

{ #category : 'verification' }
LLVMSimCDiffHarness class >> checkHandlerCoverageOfCases: casesCollection againstHandlers: handlers [

	| covered missing |
	covered := Set new.
	casesCollection do: [ :c | covered add: (c at: #cName) ].
	missing := OrderedCollection new.
	handlers do: [ :entry |
		| cname |
		cname := entry isString ifTrue: [ entry ] ifFalse: [ entry first ].
		(covered includes: cname) ifFalse: [ missing add: cname ] ].
	^ missing isEmpty
		  ifTrue: [ #(  ) ]
		  ifFalse: [
			  { 'Missing handler coverage (' , missing size asString , '/' , handlers size asString
			    , ' uncovered): ' , (', ' join: missing asArray sorted) } ]
]

{ #category : 'verification' }
LLVMSimCDiffHarness class >> checkInvariant3ForCase: caseOrCName result: resultDict [

	| cName rawEvents events cont contKind muts |
	cName := caseOrCName isString
		         ifTrue: [ caseOrCName ]
		         ifFalse: [ caseOrCName at: #cName ].
	rawEvents := self splitString: (resultDict at: #trace) on: $;.
	events := rawEvents reject: [ :e | e isEmpty ].
	events isEmpty ifTrue: [ ^ 'empty trace' ].
	cont := resultDict at: #cont.
	contKind := self prefixBeforeParen: cont.
	muts := OrderedCollection new.
	1 to: events size - 1 do: [ :idx |
		| ev name |
		ev := events at: idx.
		name := self prefixBeforeParen: ev.
		(self mutatingEventNames includes: name)
			ifTrue: [ muts add: ev ]
			ifFalse: [
				(name = 'vm_alloc_eden_try' and: [ (ev endsWith: '->0') not ]) ifTrue: [
					muts add: ev ] ] ].
	(self coldContinuationKinds includes: contKind) ifTrue: [
		contKind = 'coldFloatBox'
			ifTrue: [
				muts asArray = #( 'vm_stack_drop(2)' ) ifFalse: [
					^ 'Invariant 3 violation before coldFloatBox: mutations=' , muts asArray printString ] ]
			ifFalse: [
				muts isEmpty ifFalse: [
					^ 'Invariant 3 violation before ' , contKind , ': mutations=' , muts asArray printString ] ].
		^ nil ].
	(self sendContinuationKinds includes: contKind) ifTrue: [
		(cName = 'bc_fused_push_rcvr_send_pic_0' or: [ cName = 'bc_fused_push_temp_send_pic_0' ])
			ifTrue: [
				(muts size = 1 and: [ muts first beginsWith: 'vm_stack_push(' ]) ifFalse: [
					^ 'Invariant 3 violation in ' , cName , ': mutations=' , muts asArray printString ] ]
			ifFalse: [
				muts isEmpty ifFalse: [
					^ 'Invariant 3 violation before ' , contKind , ': mutations=' , muts asArray printString ] ] ].
	^ nil
]

{ #category : 'constants' }
LLVMSimCDiffHarness class >> coldContinuationKinds [

	^ #( 'coldGeneric' 'coldArithMixed' 'coldFloatBox'
	     'coldMarryThisContext' 'coldMarryForClosure' 'coldContextIvar' )
]

{ #category : 'verification' }
LLVMSimCDiffHarness class >> compareCase: caseDict lhsLabel: lhsLabel lhsResult: a rhsLabel: rhsLabel rhsResult: b normalizeNan: normalizeNanBoolean into: errors [

	| caseId cName diffs inv1 inv2 |
	caseId := caseDict at: #caseId.
	cName := caseDict at: #cName.
	diffs := OrderedCollection new.
	(self canonicalizeContinuation: (a at: #cont) normalizeNan: normalizeNanBoolean)
		~= (self canonicalizeContinuation: (b at: #cont) normalizeNan: normalizeNanBoolean) ifTrue: [
		diffs add: 'cont: ' , lhsLabel , '=' , (a at: #cont) , ' vs ' , rhsLabel , '=' , (b at: #cont) ].
	(a at: #freeStart) ~= (b at: #freeStart) ifTrue: [
		diffs add: 'freeStart: ' , lhsLabel , '=' , (a at: #freeStart) , ' vs ' , rhsLabel , '=' , (b at: #freeStart) ].
	(a at: #stack) ~= (b at: #stack) ifTrue: [
		diffs add: 'stack: ' , lhsLabel , '=[' , (a at: #stack) , '] vs ' , rhsLabel , '=[' , (b at: #stack) , ']' ].
	(a at: #temps) ~= (b at: #temps) ifTrue: [
		diffs add: 'temps: ' , lhsLabel , '=[' , (a at: #temps) , '] vs ' , rhsLabel , '=[' , (b at: #temps) , ']' ].
	(a at: #fpTemps) ~= (b at: #fpTemps) ifTrue: [
		diffs add: 'fpTemps: ' , lhsLabel , '=[' , (a at: #fpTemps) , '] vs ' , rhsLabel , '=[' , (b at: #fpTemps) , ']' ].
	(a at: #dirtyMem) ~= (b at: #dirtyMem) ifTrue: [
		diffs add: 'dirtyMem: ' , lhsLabel , '=[' , (a at: #dirtyMem) , '] vs ' , rhsLabel , '=[' , (b at: #dirtyMem) , ']' ].
	(a at: #atCache) ~= (b at: #atCache) ifTrue: [
		diffs add: 'atCache: ' , lhsLabel , '=[' , (a at: #atCache) , '] vs ' , rhsLabel , '=[' , (b at: #atCache) , ']' ].
	(self canonicalizeTrace: (a at: #trace) normalizeNan: normalizeNanBoolean)
		~= (self canonicalizeTrace: (b at: #trace) normalizeNan: normalizeNanBoolean) ifTrue: [
		diffs add: 'trace:' , String lf , '    ' , lhsLabel , ': ' , (a at: #trace)
			, String lf , '    ' , rhsLabel , ': ' , (b at: #trace) ].
	diffs isEmpty ifFalse: [
		errors add: '[' , caseId , ' (' , cName , ')]' , String lf , '  ' , ((String lf , '  ') join: diffs) ].
	inv1 := self checkInvariant3ForCase: caseDict result: a.
	inv1 ifNotNil: [
		errors add: '[' , caseId , ' (' , cName , ')] ' , lhsLabel , ' ' , inv1 ].
	inv2 := self checkInvariant3ForCase: caseDict result: b.
	inv2 ifNotNil: [
		errors add: '[' , caseId , ' (' , cName , ')] ' , rhsLabel , ' ' , inv2 ]
]

{ #category : 'verification' }
LLVMSimCDiffHarness class >> compareCases: casesCollection lhsLabel: lhsLabel lhsResults: lhsDict rhsLabel: rhsLabel rhsResults: rhsDict normalizeNan: normalizeNanBoolean [

	| errors |
	errors := OrderedCollection new.
	casesCollection do: [ :c |
		| cid |
		cid := c at: #caseId.
		(lhsDict includesKey: cid)
			ifFalse: [ errors add: '[' , cid , '] missing from ' , lhsLabel ]
			ifTrue: [
				(rhsDict includesKey: cid)
					ifFalse: [ errors add: '[' , cid , '] missing from ' , rhsLabel ]
					ifTrue: [
						self
							compareCase: c
							lhsLabel: lhsLabel
							lhsResult: (lhsDict at: cid)
							rhsLabel: rhsLabel
							rhsResult: (rhsDict at: cid)
							normalizeNan: normalizeNanBoolean
							into: errors ] ] ].
	^ errors asArray
]

{ #category : 'nan canonicalization' }
LLVMSimCDiffHarness class >> extractColdFloatBoxHexBits: contString [

	| acc |
	contString size = 32 ifFalse: [ ^ nil ].
	((contString beginsWith: 'coldFloatBox(0x') and: [ (contString at: 32) == $) ])
		ifFalse: [ ^ nil ].
	acc := 0.
	16 to: 31 do: [ :i |
		| c digit |
		c := contString at: i.
		digit := (c >= $0 and: [ c <= $9 ])
			         ifTrue: [ c asciiValue - 48 ]
			         ifFalse: [
				         (c >= $a and: [ c <= $f ])
					         ifTrue: [ c asciiValue - 87 ]
					         ifFalse: [ ^ nil ] ].
		acc := (acc bitShift: 4) + digit ].
	^ acc
]

{ #category : 'simulator formatting' }
LLVMSimCDiffHarness class >> formatContinuation: aContinuation [

	| k a |
	k := aContinuation kind asString.
	a := aContinuation arguments.
	k = 'coldFloatBox' ifTrue: [
		^ 'coldFloatBox(' , (self formatHex16: (LLVMSimCDiffCaseBuilder doubleToU64: a first)) , ')' ].
	^ String streamContents: [ :ws |
		  ws
			  nextPutAll: k;
			  nextPut: $(.
		  a do: [ :el | ws nextPutAll: el asString ] separatedBy: [ ws nextPut: $, ].
		  ws nextPut: $) ]
]

{ #category : 'simulator formatting' }
LLVMSimCDiffHarness class >> formatHex16: u64Val [

	| s |
	s := ((u64Val bitAnd: 16rFFFFFFFFFFFFFFFF) printStringBase: 16) asLowercase.
	[ s size < 16 ] whileTrue: [ s := '0' , s ].
	^ '0x' , s
]

{ #category : 'simulator formatting' }
LLVMSimCDiffHarness class >> formatTrace: traceCollection [

	| contClass |
	contClass := Smalltalk globals at: #LLVMIRContinuation ifAbsent: [ nil ].
	^ String streamContents: [ :ws |
		  traceCollection
			  do: [ :ev |
				  (contClass notNil and: [ ev result isKindOf: contClass ])
					  ifTrue: [ ws nextPutAll: (self formatContinuation: ev result) ]
					  ifFalse: [
						  ws
							  nextPutAll: ev name;
							  nextPut: $(.
						  ev arguments do: [ :el | ws nextPutAll: el asString ] separatedBy: [ ws nextPut: $, ].
						  ws nextPut: $).
						  ev result ifNotNil: [
							  ws
								  nextPutAll: '->';
								  nextPutAll: ev result asString ] ] ]
			  separatedBy: [ ws nextPut: $; ] ]
]

{ #category : 'nan canonicalization' }
LLVMSimCDiffHarness class >> isNanU64: bitsInteger [

	^ ((bitsInteger bitShift: -52) bitAnd: 16r7FF) = 16r7FF
		  and: [ (bitsInteger bitAnd: 16rFFFFFFFFFFFFF) ~= 0 ]
]

{ #category : 'loading' }
LLVMSimCDiffHarness class >> loadTonelFile: aFileReference [

	| ref defs loader |
	ref := aFileReference asFileReference.
	ref exists ifFalse: [
		self error: 'Missing Tonel file: ' , ref fullName ].
	defs := ref readStreamDo: [ :rs | TonelParser parseStream: rs ].
	loader := MCPackageLoader new.
	defs do: [ :def | loader addDefinition: def ].
	loader load.
	defs do: [ :def |
		def isClassDefinition ifTrue: [
			| cls |
			cls := Smalltalk globals at: def className ifAbsent: [ nil ].
			(cls notNil and: [ cls class includesSelector: #initialize ]) ifTrue: [
				cls initialize ] ] ]
]

{ #category : 'loading' }
LLVMSimCDiffHarness class >> loadVMMakerSimulationFromRepoRoot: aFileReference [

	| vmDir |
	MCCacheRepository uniqueInstance directory:
		(FileLocator imageDirectory / 'package-cache') ensureCreateDirectory.
	vmDir := aFileReference asFileReference / 'smalltalksrc' / 'VMMaker'.
	self vmMakerSimulationFileNames do: [ :fname |
		self loadTonelFile: vmDir / fname ]
]

{ #category : 'constants' }
LLVMSimCDiffHarness class >> mutatingEventNames [

	^ #( 'vm_stack_push' 'vm_stack_pop' 'vm_stack_drop' 'vm_stack_drop_dyn'
	     'vm_stack_replace_top' 'vm_mem_stq' 'vm_mem_stb'
	     'vm_set_temp' 'vm_set_temp_dyn' 'vm_set_temp_fp_off' )
]

{ #category : 'parsing' }
LLVMSimCDiffHarness class >> parseByteArrayFromHex: hexString [

	| ba |
	ba := ByteArray new: hexString size // 2.
	1 to: ba size do: [ :i |
		ba at: i put: (self parseHex64: (hexString copyFrom: (i * 2) - 1 to: i * 2)) ].
	^ ba
]

{ #category : 'parsing' }
LLVMSimCDiffHarness class >> parseCaseHeadersFromFile: aFileReference [

	^ self parseCaseHeadersFromString: aFileReference asFileReference contents
]

{ #category : 'parsing' }
LLVMSimCDiffHarness class >> parseCaseHeadersFromString: casesText [

	| out |
	out := OrderedCollection new.
	casesText linesDo: [ :line |
		(line beginsWith: 'CASE' , String tab) ifTrue: [
			| parts |
			parts := self splitString: line on: Character tab.
			parts size = 5 ifFalse: [
				self error: 'Malformed CASE header line: ' , line ].
			out add: (Dictionary new
					 at: #caseId put: (parts at: 2);
					 at: #cName put: (parts at: 3);
					 at: #stSel put: (parts at: 4);
					 at: #mode put: (parts at: 5);
					 yourself) ] ].
	^ out asArray
]

{ #category : 'parsing' }
LLVMSimCDiffHarness class >> parseHex64: aString [

	| acc n |
	n := aString size.
	n = 0 ifTrue: [ self error: 'Empty hex string' ].
	acc := 0.
	1 to: n do: [ :i |
		| c digit |
		c := aString at: i.
		digit := (c >= $0 and: [ c <= $9 ])
			         ifTrue: [ c asciiValue - 48 ]
			         ifFalse: [
				         (c >= $a and: [ c <= $f ])
					         ifTrue: [ c asciiValue - 87 ]
					         ifFalse: [
						         (c >= $A and: [ c <= $F ])
							         ifTrue: [ c asciiValue - 55 ]
							         ifFalse: [ self error: 'Invalid hex digit in: ' , aString ] ] ].
		acc := (acc bitShift: 4) + digit ].
	^ acc
]

{ #category : 'parsing' }
LLVMSimCDiffHarness class >> parseResultsFromFile: aFileReference [

	^ self parseResultsFromString: aFileReference asFileReference contents
]

{ #category : 'parsing' }
LLVMSimCDiffHarness class >> parseResultsFromString: resultsText [

	| out prefix |
	out := Dictionary new.
	prefix := 'RES' , String tab.
	resultsText linesDo: [ :raw |
		(raw beginsWith: prefix) ifTrue: [
			| parts cid rec |
			parts := self splitString: raw on: Character tab.
			parts size = 10 ifFalse: [
				self error: 'Malformed RES line (' , parts size asString , ' fields): '
					, (raw first: (120 min: raw size)) ].
			cid := parts at: 2.
			(out includesKey: cid) ifTrue: [
				self error: 'Duplicate case_id in results: ' , cid ].
			rec := Dictionary new: 10.
			rec
				at: #caseId put: cid;
				at: #cont put: (parts at: 3);
				at: #freeStart put: (parts at: 4);
				at: #stack put: (parts at: 5);
				at: #temps put: (parts at: 6);
				at: #fpTemps put: (parts at: 7);
				at: #dirtyMem put: (parts at: 8);
				at: #atCache put: (parts at: 9);
				at: #trace put: (parts at: 10).
			out at: cid put: rec ] ].
	^ out
]

{ #category : 'private' }
LLVMSimCDiffHarness class >> prefixBeforeParen: aString [

	| idx |
	idx := aString indexOf: $(.
	^ idx = 0
		  ifTrue: [ aString ]
		  ifFalse: [ aString copyFrom: 1 to: idx - 1 ]
]

{ #category : 'cli phases' }
LLVMSimCDiffHarness class >> runPreparePhaseWithOptions: opts [

	| repoRoot handlers seed randCases casesOut mockOut stOut existingCases skipSt dumpOnly cases |
	repoRoot := (opts at: #repoRoot) asFileReference.
	handlers := LLVMSimCDiffCaseBuilder parseHandlersFromRepoRoot: repoRoot.
	seed := opts at: #seed ifAbsent: [ LLVMSimCDiffCaseBuilder defaultSeed ].
	randCases := opts at: #randCases ifAbsent: [ LLVMSimCDiffCaseBuilder defaultRandCases ].
	dumpOnly := opts at: #dumpCasesOnly ifAbsent: [ false ].
	casesOut := opts at: #casesOutPath ifAbsent: [ nil ].
	existingCases := opts at: #existingCasesPath ifAbsent: [ nil ].
	mockOut := opts at: #mockOutPath ifAbsent: [ nil ].
	stOut := opts at: #stResultsOutPath ifAbsent: [ nil ].
	skipSt := opts at: #skipStRun ifAbsent: [ false ].
	(existingCases isNil or: [ existingCases isEmpty ]) ifTrue: [
		cases := LLVMSimCDiffCaseBuilder
			         buildAllCasesForHandlers: handlers
			         seed: seed
			         randCases: randCases.
		casesOut ifNotNil: [
			LLVMSimCDiffCaseBuilder serializeCases: cases toFile: casesOut ] ].
	dumpOnly ifTrue: [ ^ cases size ].
	mockOut ifNotNil: [
		LLVMSimCDiffCMockEmitter emitForHandlers: handlers toFile: mockOut ].
	skipSt ifFalse: [
		| inputCasesPath |
		(opts at: #skipLoadVMMaker ifAbsent: [ false ]) ifFalse: [
			self loadVMMakerSimulationFromRepoRoot: repoRoot ].
		inputCasesPath := (existingCases notNil and: [ existingCases isEmpty not ])
			                  ifTrue: [ existingCases ]
			                  ifFalse: [ casesOut ].
		self runSimulatorOnCasesFile: inputCasesPath toResultsFile: stOut ].
	^ handlers size
]

{ #category : 'simulator execution' }
LLVMSimCDiffHarness class >> runSimulatorOnCasesFile: casesFileRef toResultsFile: outFileRef [

	| outRef text |
	text := self runSimulatorOnCasesText: casesFileRef asFileReference contents.
	outRef := outFileRef asFileReference.
	outRef ensureDelete.
	outRef writeStreamDo: [ :ws | ws nextPutAll: text ]
]

{ #category : 'simulator execution' }
LLVMSimCDiffHarness class >> runSimulatorOnCasesText: casesText [

	^ String streamContents: [ :ws |
		  self new runSimulatorOnCasesText: casesText writingToStream: ws ]
]

{ #category : 'cli phases' }
LLVMSimCDiffHarness class >> runVerifyPhaseWithOptions: opts [

	| repoRoot handlers cases cProd cUbsan stRes normNan errors ubsanPath |
	repoRoot := (opts at: #repoRoot) asFileReference.
	handlers := LLVMSimCDiffCaseBuilder parseHandlersFromRepoRoot: repoRoot.
	cases := self parseCaseHeadersFromFile: (opts at: #casesPath).
	cProd := self parseResultsFromFile: (opts at: #cProdResultsPath).
	ubsanPath := opts at: #cUbsanResultsPath ifAbsent: [ '' ].
	cUbsan := (ubsanPath notNil and: [ ubsanPath isEmpty not ])
		          ifTrue: [ self parseResultsFromFile: ubsanPath ]
		          ifFalse: [ nil ].
	stRes := self parseResultsFromFile: (opts at: #stResultsPath).
	normNan := opts at: #normalizeNan ifAbsent: [ false ].
	errors := self
		          verifyHandlers: handlers
		          cases: cases
		          cProdResults: cProd
		          cUbsanResultsOrNil: cUbsan
		          stResults: stRes
		          normalizeNan: normNan.
	^ Dictionary new
		  at: #errors put: errors;
		  at: #caseCount put: cases size;
		  at: #coveredCount put: (cases collect: [ :c | c at: #cName ]) asSet size;
		  at: #handlerCount put: handlers size;
		  at: #hasUbsan put: cUbsan notNil;
		  yourself
]

{ #category : 'constants' }
LLVMSimCDiffHarness class >> sendContinuationKinds [

	^ #( 'sendSelector' 'sendSuper' 'sendClosureValue' 'sendPic' 'sendPicSpecial' )
]

{ #category : 'private' }
LLVMSimCDiffHarness class >> splitString: aString on: delimiterChar [

	| out start n |
	out := OrderedCollection new.
	n := aString size.
	start := 1.
	1 to: n do: [ :i |
		(aString at: i) == delimiterChar ifTrue: [
			out add: (aString copyFrom: start to: i - 1).
			start := i + 1 ] ].
	out add: (aString copyFrom: start to: n).
	^ out asArray
]

{ #category : 'verification' }
LLVMSimCDiffHarness class >> verifyHandlers: handlers cases: casesCollection cProdResults: cProdDict cUbsanResultsOrNil: cUbsanDictOrNil stResults: stDict normalizeNan: normalizeNanBoolean [

	| errors |
	errors := OrderedCollection new.
	errors addAll: (self checkHandlerCoverageOfCases: casesCollection againstHandlers: handlers).
	errors addAll: (self
			 compareCases: casesCollection
			 lhsLabel: 'C-O2'
			 lhsResults: cProdDict
			 rhsLabel: 'Smalltalk'
			 rhsResults: stDict
			 normalizeNan: normalizeNanBoolean).
	cUbsanDictOrNil ifNotNil: [
		errors addAll: (self
				 compareCases: casesCollection
				 lhsLabel: 'C-O2'
				 lhsResults: cProdDict
				 rhsLabel: 'C-UBSan'
				 rhsResults: cUbsanDictOrNil
				 normalizeNan: normalizeNanBoolean) ].
	^ errors asArray
]

{ #category : 'constants' }
LLVMSimCDiffHarness class >> vmMakerSimulationFileNames [

	^ #(
		'LLVMIRSpur64Constants.class.st'
		'LLVMIRFloatBits.class.st'
		'LLVMIRContinuation.class.st'
		'LLVMIRTraceEvent.class.st'
		'LLVMIRAtCacheView.class.st'
		'LLVMIRSimulatedMemory.class.st'
		'LLVMIRObjectBuilder.class.st'
		'LLVMIRBytecodes.class.st'
		'LLVMIRCCodeGenerator.class.st'
		'LLVMIRBytecodeSimulator.class.st'
	)
]

{ #category : 'private - simulator execution' }
LLVMSimCDiffHarness >> applyCaseConfigTag: tag parts: parts toSimulator: sim initBytes: initBytes [

	tag = 'SET' ifTrue: [ ^ self applySetParts: parts toSimulator: sim ].
	tag = 'BYTES' ifTrue: [
		| hex |
		hex := parts size >= 2 ifTrue: [ parts second ] ifFalse: [ '' ].
		^ sim bytecodeBytes: (self class parseByteArrayFromHex: hex) ].
	tag = 'STACK' ifTrue: [
		(parts size >= 2 and: [ parts second isEmpty not ]) ifTrue: [
			parts second substrings do: [ :tok | sim push: tok asInteger ] ].
		^ self ].
	tag = 'TEMPS' ifTrue: [
		(parts size >= 2 and: [ parts second isEmpty not ]) ifTrue: [
			parts second substrings do: [ :tok |
				| kv |
				kv := self class splitString: tok on: $:.
				sim temps at: kv first asInteger + 1 put: kv second asInteger ] ].
		^ self ].
	tag = 'FPTEMPS' ifTrue: [
		(parts size >= 2 and: [ parts second isEmpty not ]) ifTrue: [
			parts second substrings do: [ :tok |
				| kv |
				kv := self class splitString: tok on: $:.
				sim fpTemps at: kv first asInteger put: kv second asInteger ] ].
		^ self ].
	tag = 'LITS' ifTrue: [
		(parts size >= 2 and: [ parts second isEmpty not ]) ifTrue: [
			| lits |
			lits := Array new: 64 withAll: 0.
			parts second substrings do: [ :tok |
				| kv |
				kv := self class splitString: tok on: $:.
				lits at: kv first asInteger + 1 put: kv second asInteger ].
			sim literals: lits ].
		^ self ].
	tag = 'MEM64' ifTrue: [ ^ self applyMem64Parts: parts toSimulator: sim initBytes: initBytes ].
	tag = 'MEM8' ifTrue: [ ^ self applyMem8Parts: parts toSimulator: sim initBytes: initBytes ].
	tag = 'ATCACHE' ifTrue: [
		(parts size >= 2 and: [ parts second isEmpty not ]) ifTrue: [
			parts second substrings do: [ :tok |
				| kv |
				kv := self class splitString: tok on: $:.
				sim atCache at: kv first asInteger + 1 put: (self class parseHex64: kv second) ] ] ]
]

{ #category : 'private - simulator execution' }
LLVMSimCDiffHarness >> applyMem64Parts: parts toSimulator: sim initBytes: initBytes [

	(parts size >= 2 and: [ parts second isEmpty not ]) ifFalse: [ ^ self ].
	parts second substrings do: [ :tok |
		| kv addr v |
		kv := self class splitString: tok on: $:.
		addr := self class parseHex64: kv first.
		v := self class parseHex64: kv second.
		sim memory stq: addr off: 0 val: v.
		0 to: 7 do: [ :bi |
			initBytes at: addr + bi put: ((v bitShift: bi * -8) bitAnd: 16rFF) ] ]
]

{ #category : 'private - simulator execution' }
LLVMSimCDiffHarness >> applyMem8Parts: parts toSimulator: sim initBytes: initBytes [

	(parts size >= 2 and: [ parts second isEmpty not ]) ifFalse: [ ^ self ].
	parts second substrings do: [ :tok |
		| kv addr v |
		kv := self class splitString: tok on: $:.
		addr := self class parseHex64: kv first.
		v := (self class parseHex64: kv second) bitAnd: 16rFF.
		sim memory stb: addr off: 0 val: v.
		initBytes at: addr put: v ]
]

{ #category : 'private - simulator execution' }
LLVMSimCDiffHarness >> applySetParts: parts toSimulator: sim [

	sim receiver: (parts at: 2) asInteger.
	sim method: (parts at: 3) asInteger header: (parts at: 4) asInteger.
	sim immSlot: (parts at: 5) asInteger.
	sim immI32: (parts at: 6) asInteger.
	sim immI321: (parts at: 7) asInteger.
	sim frameHasContext: (parts at: 8) asInteger = 1.
	sim frameContext: (parts at: 9) asInteger.
	sim hiddenRootsObj: (parts at: 10) asInteger.
	sim freeStart: (parts at: 11) asInteger.
	sim scavengeThreshold: (parts at: 12) asInteger.
	sim pointHeader: (parts at: 13) asInteger
]

{ #category : 'private - simulator execution' }
LLVMSimCDiffHarness >> collectDirtyAddressesForSimulator: sim initBytes: initBytes [

	| writtenAddrs |
	writtenAddrs := Set new.
	sim trace do: [ :ev |
		ev name = 'vm_mem_stq' ifTrue: [
			| addr |
			addr := ev arguments first + ev arguments second.
			0 to: 7 do: [ :bi | writtenAddrs add: addr + bi ] ].
		ev name = 'vm_mem_stb' ifTrue: [
			writtenAddrs add: ev arguments first + ev arguments second ] ].
	initBytes keysAndValuesDo: [ :addr :origByte |
		(sim memory ldbu: addr off: 0) ~= origByte ifTrue: [
			writtenAddrs add: addr ] ].
	^ writtenAddrs asArray sorted
]

{ #category : 'private - simulator execution' }
LLVMSimCDiffHarness >> emitResultLineForCaseId: caseId selector: stSel simulator: sim initBytes: initBytes on: out [

	| cont dirtySorted fpSorted first |
	cont := [ sim runHandler: stSel ]
		        on: Error
		        do: [ :caseEx |
			        self error: 'Case [' , caseId , '] (' , stSel asString , '): ' , caseEx description ].
	dirtySorted := self collectDirtyAddressesForSimulator: sim initBytes: initBytes.
	out
		nextPutAll: 'RES'; tab;
		nextPutAll: caseId; tab;
		nextPutAll: (self class formatContinuation: cont); tab;
		nextPutAll: sim freeStart asString; tab.
	sim stack do: [ :v | out nextPutAll: v asString ] separatedBy: [ out nextPut: $, ].
	out tab.
	1 to: 32 do: [ :i |
		i > 1 ifTrue: [ out nextPut: $, ].
		out nextPutAll: (sim temps at: i) asString ].
	out tab.
	fpSorted := sim fpTemps keys asArray sorted.
	fpSorted
		do: [ :k |
			out
				nextPutAll: k asString;
				nextPut: $:;
				nextPutAll: (sim fpTemps at: k) asString ]
		separatedBy: [ out nextPut: $, ].
	out tab.
	dirtySorted
		do: [ :addr |
			| bv hs |
			bv := sim memory ldbu: addr off: 0.
			hs := (bv printStringBase: 16) asLowercase.
			hs size < 2 ifTrue: [ hs := '0' , hs ].
			out
				nextPutAll: (addr printStringBase: 16) asLowercase;
				nextPut: $:;
				nextPutAll: hs ]
		separatedBy: [ out nextPut: $, ].
	out tab.
	first := true.
	1 to: 513 do: [ :i |
		(sim atCache at: i) ~= 0 ifTrue: [
			first ifFalse: [ out nextPut: $, ].
			first := false.
			out
				nextPutAll: (i - 1) asString;
				nextPut: $:;
				nextPutAll: ((sim atCache at: i) printStringBase: 16) asLowercase ] ].
	out
		tab;
		nextPutAll: (self class formatTrace: sim trace);
		lf
]

{ #category : 'simulator execution' }
LLVMSimCDiffHarness >> runSimulatorOnCasesText: casesText writingToStream: out [

	| simClass sim caseId stSel initBytes |
	simClass := Smalltalk globals at: #LLVMIRBytecodeSimulator ifAbsent: [
		            self error: 'LLVMIRBytecodeSimulator is not loaded in this image' ].
	casesText linesDo: [ :line |
		line isEmpty ifFalse: [
			| parts tag |
			parts := self class splitString: line on: Character tab.
			tag := parts first.
			tag = 'CASE'
				ifTrue: [
					caseId := parts second.
					stSel := parts fourth asSymbol.
					sim := simClass new.
					sim mode: parts fifth asSymbol.
					initBytes := Dictionary new ]
				ifFalse: [
					tag = 'END'
						ifTrue: [
							self
								emitResultLineForCaseId: caseId
								selector: stSel
								simulator: sim
								initBytes: initBytes
								on: out ]
						ifFalse: [
							self
								applyCaseConfigTag: tag
								parts: parts
								toSimulator: sim
								initBytes: initBytes ] ] ] ]
]

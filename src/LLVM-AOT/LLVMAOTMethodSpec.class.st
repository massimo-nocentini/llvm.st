"
I am an image-independent offline Pass-3 AOT method descriptor parsed and strictly validated from a serialized profile JSON Dictionary record (`fromProfileRecord:`), matching `validate_profile_entry_schema` and `parse_known_send_literals` in `pharo-vm/src/llvmir/tools/lower_pass3_aot.py`.

I allow `LLVMAOTProfileCompiler` and `LLVMAOTSliceLowering` to compile curated and domain profiles (`aot_core_profile.json`, `aot_batteries_m6.json`) even when target classes are not loaded in the host Pharo image.
"
Class {
	#name : 'LLVMAOTMethodSpec',
	#superclass : 'Object',
	#instVars : [
		'name',
		'id',
		'className',
		'isClassSide',
		'selector',
		'headerOop',
		'bytecodes',
		'bcStart',
		'fnv1a64',
		'numArgs',
		'numTemps',
		'numLiterals',
		'aotTarget',
		'unroll',
		'vectorize',
		'fastMath',
		'branchless',
		'stackAllocClasses',
		'specializations',
		'knownSendMap'
	],
	#category : 'LLVM-AOT',
	#package : 'LLVM-AOT'
}

{ #category : 'constants' }
LLVMAOTMethodSpec class >> allowedSpecKeys [

	^ #( 'types' 'unroll' 'vectorize' 'fastMath' 'branchless' 'stackAlloc' 'sources' )
]

{ #category : 'constants' }
LLVMAOTMethodSpec class >> allowedSpecTypes [

	^ #( 'SmallInteger' 'SmallFloat64' 'Array' 'ByteArray' 'ByteString' 'Float32Array' 'Float64Array' 'WordArray' )
]

{ #category : 'constants' }
LLVMAOTMethodSpec class >> allowedTargets [

	^ #( 'all' 'native' 'wasm' )
]

{ #category : 'instance creation' }
LLVMAOTMethodSpec class >> fromProfileRecord: aDictionary [

	^ self fromProfileRecord: aDictionary warningStream: nil
]

{ #category : 'instance creation' }
LLVMAOTMethodSpec class >> fromProfileRecord: aDictionary warningStream: aStreamOrNil [

	^ self new
		  initializeFromProfileRecord: aDictionary
		  warningStream: aStreamOrNil;
		  yourself
]

{ #category : 'constants' }
LLVMAOTMethodSpec class >> maxBytecodeLength [

	^ 1024
]

{ #category : 'constants' }
LLVMAOTMethodSpec class >> maxSpecializations [

	^ 4
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> aotTarget [

	^ aotTarget
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> bcStart [

	^ bcStart
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> branchless [

	^ branchless == true
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> bytecodes [

	^ bytecodes
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> className [

	^ className
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> displayName [

	^ name
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> fastMath [

	^ fastMath == true
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> fnv1a64 [

	^ fnv1a64
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> headerOop [

	^ headerOop
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> id [

	^ id
]

{ #category : 'testing' }
LLVMAOTMethodSpec >> isAOTMethodSpec [

	^ true
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> isClassSide [

	^ isClassSide == true
]

{ #category : 'testing' }
LLVMAOTMethodSpec >> isCompiledBlock [

	^ false
]

{ #category : 'testing' }
LLVMAOTMethodSpec >> isCompiledMethod [

	^ false
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> knownSendMap [

	^ knownSendMap
]

{ #category : 'polymorphic compatibility' }
LLVMAOTMethodSpec >> literalAt: oneBasedIndex [

	^ nil
]

{ #category : 'polymorphic compatibility' }
LLVMAOTMethodSpec >> methodClass [

	^ nil
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> name [

	^ name
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> numArgs [

	^ numArgs
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> numLiterals [

	^ numLiterals
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> numTemps [

	^ numTemps
]

{ #category : 'polymorphic compatibility' }
LLVMAOTMethodSpec >> pragmas [

	^ #(  )
]

{ #category : 'printing' }
LLVMAOTMethodSpec >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: (name ifNil: [ '<unnamed>' ]);
		nextPut: $)
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> selector [

	^ selector
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> specializations [

	^ specializations
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> stackAllocClasses [

	^ stackAllocClasses ifNil: [ #(  ) ]
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> unroll [

	^ unroll
]

{ #category : 'accessing' }
LLVMAOTMethodSpec >> vectorize [

	^ vectorize == true
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> emitWarning: aString to: aStreamOrNil [

	aStreamOrNil
		ifNotNil: [ :stream |
			stream nextPutAll: aString.
			(stream respondsTo: #flush) ifTrue: [ stream flush ].
			^ self ].
	[
		Stdio stderr
			nextPutAll: aString;
			flush ]
		on: Error
		do: [ :ignore | ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> hexDigitValue: aCharacter [

	| cp |
	cp := aCharacter codePoint.
	(cp between: 48 and: 57) ifTrue: [ ^ cp - 48 ].
	(cp between: 65 and: 70) ifTrue: [ ^ cp - 55 ].
	(cp between: 97 and: 102) ifTrue: [ ^ cp - 87 ].
	^ -1
]

{ #category : 'initialization' }
LLVMAOTMethodSpec >> initializeFromProfileRecord: aDictionary warningStream: aStreamOrNil [

	| rawName rawId label |
	aDictionary isDictionary ifFalse: [
		self error: 'Profile method entry must be a Dictionary' ].

	rawName := aDictionary at: 'name' ifAbsent: [ nil ].
	rawId := aDictionary at: 'id' ifAbsent: [ nil ].
	label := (rawName isString and: [ rawName isNotEmpty ])
		         ifTrue: [ rawName ]
		         ifFalse: [
			         (rawId isString and: [ rawId isNotEmpty ])
				         ifTrue: [ rawId ]
				         ifFalse: [ '<unnamed>' ] ].

	self validateNameAndIdFrom: aDictionary label: label.
	self validateBytecodesFrom: aDictionary label: label.
	self validateHeaderAndHashFrom: aDictionary label: label.
	self validateTargetAndLoopHintsFrom: aDictionary label: label.
	self validateSpecializationsFrom: aDictionary label: label.
	knownSendMap := self parseKnownSendLiteralsFrom: aDictionary label: label warningStream: aStreamOrNil
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> isListCollection: anObject [

	^ (self isSequenceableNonString: anObject) and: [ (anObject isKindOf: ByteArray) not ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> isNonBoolInteger: anObject [

	^ (anObject isKindOf: Boolean) not and: [ anObject isInteger ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> isSequenceableNonString: anObject [

	^ anObject isCollection and: [ anObject isSequenceable and: [ anObject isString not ] ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> isStrictString: anObject [

	^ anObject isString and: [ anObject isSymbol not ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> isValidMethodId: aString [

	(self isStrictString: aString) ifFalse: [ ^ false ].
	aString isEmpty ifTrue: [ ^ false ].
	^ aString allSatisfy: [ :ch |
		  | cp |
		  cp := ch codePoint.
		  (cp between: 48 and: 57)
			  or: [ (cp between: 65 and: 90)
			  or: [ (cp between: 97 and: 122) or: [ cp = 95 ] ] ] ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> parseCanonicalArgIndex: aString numArgs: maxArgs label: label [

	| idx |
	(self isStrictString: aString) ifFalse: [
		self error: 'Invalid specialization key ' , aString printString , ' in ' , label , ' (must be str)' ].
	(aString isNotEmpty and: [
		 (aString allSatisfy: [ :ch | ch codePoint between: 48 and: 57 ]) and: [
			 aString size = 1 or: [ aString first ~= $0 ] ] ]) ifFalse: [
		self error:
			'Invalid specialization arg index ' , aString printString , ' in ' , label
			, ' (must be canonical ASCII decimal integer)' ].
	idx := aString asInteger.
	(idx >= 0 and: [ idx < maxArgs ]) ifFalse: [
		self error:
			'Invalid specialization arg index ' , aString printString , ' in ' , label
			, ' (num_args=' , maxArgs asString , ')' ].
	^ idx
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> parseKnownSendLiteralsFrom: aDictionary label: label warningStream: aStreamOrNil [
	"All-or-nothing validation matching parse_known_send_literals in lower_pass3_aot.py:189-228."

	| rawKsels parsed kselOk |
	rawKsels := aDictionary at: 'known_send_literals' ifAbsent: [ nil ].
	rawKsels ifNil: [ ^ Dictionary new ].

	kselOk := self isListCollection: rawKsels.
	parsed := Dictionary new.
	kselOk ifTrue: [
		rawKsels do: [ :item |
			kselOk ifTrue: [
				((self isListCollection: item) and: [ item size = 2 ])
					ifTrue: [
						| lidx sname selSym pair |
						lidx := item first.
						sname := item second.
						((self isNonBoolInteger: lidx) and: [
							 lidx >= 0 and: [
								 lidx < numLiterals and: [ self isStrictString: sname ] ] ])
							ifTrue: [
								selSym := Symbol findInterned: sname.
								pair := selSym ifNotNil: [
									        LLVMAOTRuntimeABI knownSendKindForSelector: selSym ].
								pair
									ifNotNil: [
										((parsed includesKey: lidx) and: [ (parsed at: lidx) first ~~ selSym ])
											ifTrue: [ kselOk := false ]
											ifFalse: [ parsed at: lidx put: { selSym. pair key. pair value } ] ]
									ifNil: [ kselOk := false ] ]
							ifFalse: [ kselOk := false ] ]
					ifFalse: [ kselOk := false ] ] ] ].

	kselOk ifTrue: [ ^ parsed ].
	self
		emitWarning: 'WARNING: dropping malformed known_send_literals in ' , label , Character lf asString
		to: aStreamOrNil.
	^ Dictionary new
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> parseMethodName: aMethodNameString [

	| trimmed idx clsPart selPart |
	trimmed := aMethodNameString trimBoth.
	idx := trimmed findString: '>>#'.
	idx > 0
		ifTrue: [
			clsPart := (trimmed copyFrom: 1 to: idx - 1) trimBoth.
			selPart := (trimmed copyFrom: idx + 3 to: trimmed size) trimBoth.
			(clsPart endsWith: ' class')
				ifTrue: [
					isClassSide := true.
					className := (clsPart copyFrom: 1 to: clsPart size - 6) trimBoth ]
				ifFalse: [
					(clsPart endsWith: ' classTrait')
						ifTrue: [
							isClassSide := true.
							className := (clsPart copyFrom: 1 to: clsPart size - 11) trimBoth ]
						ifFalse: [
							isClassSide := false.
							className := clsPart ] ].
			selector := selPart asSymbol ]
		ifFalse: [
			isClassSide := false.
			className := ''.
			selector := trimmed asSymbol ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> parseUint64Field: rawValue named: fieldName label: label [

	| val |
	(self isStrictString: rawValue)
		ifTrue: [
			| s |
			s := rawValue trimBoth.
			(s size >= 2 and: [ s first = $0 and: [ s second = $x or: [ s second = $X ] ] ]) ifTrue: [
				s := s copyFrom: 3 to: s size ].
			s isEmpty ifTrue: [
				self error: 'Invalid ' , fieldName , ' ' , rawValue printString , ' in ' , label ].
			val := 0.
			1 to: s size do: [ :i |
				| d |
				d := self hexDigitValue: (s at: i).
				d < 0 ifTrue: [
					self error: 'Invalid ' , fieldName , ' ' , rawValue printString , ' in ' , label ].
				val := (val bitShift: 4) + d.
				val > 16rFFFFFFFFFFFFFFFF ifTrue: [
					self error: fieldName , ' out of uint64 range (' , rawValue printString , ') in ' , label ] ] ]
		ifFalse: [
			(self isNonBoolInteger: rawValue)
				ifTrue: [ val := rawValue ]
				ifFalse: [
					self error: 'Invalid ' , fieldName , ' ' , rawValue printString , ' in ' , label ] ].

	(val >= 0 and: [ val <= 16rFFFFFFFFFFFFFFFF ]) ifFalse: [
		self error: fieldName , ' out of uint64 range (' , rawValue printString , ') in ' , label ].
	^ val
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> validateBytecodesFrom: aDictionary label: label [

	| rawBC bcLen ba |
	(aDictionary includesKey: 'bytecodes') ifFalse: [
		self error: 'Missing bytecodes in ' , label ].
	rawBC := aDictionary at: 'bytecodes'.
	(self isSequenceableNonString: rawBC) ifFalse: [
		self error: 'Missing or non-list bytecodes in ' , label ].
	bcLen := rawBC size.
	(bcLen >= 1 and: [ bcLen <= self class maxBytecodeLength ]) ifFalse: [
		self error:
			'Invalid bytecode length ' , bcLen asString , ' in ' , label
			, ' (must be 1..' , self class maxBytecodeLength asString , ')' ].
	ba := ByteArray new: bcLen.
	1 to: bcLen do: [ :i |
		| b |
		b := rawBC at: i.
		((self isNonBoolInteger: b) and: [ b >= 0 and: [ b <= 255 ] ]) ifFalse: [
			self error:
				'Invalid bytecode value ' , b printString , ' at index ' , (i - 1) asString , ' in ' , label ].
		ba at: i put: b ].
	bytecodes := ba.

	(aDictionary includesKey: 'bc_len') ifTrue: [
		| rawBcLen |
		rawBcLen := aDictionary at: 'bc_len'.
		((self isNonBoolInteger: rawBcLen) and: [ rawBcLen = bcLen ]) ifFalse: [
			self error:
				'Inconsistent bc_len ' , rawBcLen printString , ' (expected ' , bcLen asString , ') in ' , label ] ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> validateHeaderAndHashFrom: aDictionary label: label [

	| expHash |
	(aDictionary includesKey: 'header_oop') ifFalse: [
		self error: 'Missing header_oop in ' , label ].
	headerOop := self
		             parseUint64Field: (aDictionary at: 'header_oop')
		             named: 'header_oop'
		             label: label.
	((headerOop bitAnd: 7) = 1 and: [
		 (headerOop bitShift: -63) = 1 and: [ (headerOop bitAnd: 16r80000) = 0 ] ]) ifFalse: [
		self error:
			'Invalid Spur64 pure SistaV1 header_oop ' , (aDictionary at: 'header_oop') printString
			, ' in ' , label , ' (need Smi tag=1, signFlag=1, hasPrim=0)' ].

	numArgs := (headerOop bitShift: -27) bitAnd: 16rF.
	numTemps := (headerOop bitShift: -21) bitAnd: 16r3F.
	numLiterals := (headerOop bitShift: -3) bitAnd: 16r7FFF.
	bcStart := (headerOop bitAnd: 16r3FFF8) + 16.

	{
		('num_args' -> numArgs).
		('num_temps' -> numTemps).
		('num_literals' -> numLiterals).
		('bc_start' -> bcStart) } do: [ :pair |
		(aDictionary includesKey: pair key) ifTrue: [
			| got |
			got := aDictionary at: pair key.
			((self isNonBoolInteger: got) and: [ got = pair value ]) ifFalse: [
				self error:
					'Inconsistent ' , pair key , ' ' , got printString , ' (header_oop has '
					, pair value asString , ') in ' , label ] ] ].

	(aDictionary includesKey: 'fnv1a_64') ifFalse: [
		self error: 'Missing fnv1a_64 in ' , label ].
	fnv1a64 := self
		           parseUint64Field: (aDictionary at: 'fnv1a_64')
		           named: 'fnv1a_64'
		           label: label.
	expHash := LLVMAOTRuntimeABI fnv1a64ForHeaderOop: headerOop bytecodes: bytecodes.
	fnv1a64 = expHash ifFalse: [
		self error:
			'Inconsistent fnv1a_64 ' , (aDictionary at: 'fnv1a_64') printString
			, ' (expected ' , (LLVMAOTRuntimeABI hex64: expHash) , ') in ' , label ]
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> validateNameAndIdFrom: aDictionary label: label [

	| rawName rawId |
	(aDictionary includesKey: 'name') ifFalse: [
		self error: 'Missing or invalid name in ' , label ].
	rawName := aDictionary at: 'name'.
	((self isStrictString: rawName) and: [ rawName trimBoth isNotEmpty ]) ifFalse: [
		self error: 'Missing or invalid name ' , rawName printString , ' in ' , label ].
	name := rawName.
	self parseMethodName: name.

	(aDictionary includesKey: 'id') ifFalse: [
		self error: 'Missing or invalid id in ' , label ].
	rawId := aDictionary at: 'id'.
	(self isValidMethodId: rawId) ifFalse: [
		self error:
			'Missing or invalid id ' , rawId printString , ' in ' , label
			, ' (must match ^[A-Za-z0-9_]+$)' ].
	id := rawId
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> validateSingleSpecialization: sp atIndex: spIdx label: label [

	| allowedKeys typesDict |
	sp isDictionary ifFalse: [
		self error: 'Invalid specialization[' , (spIdx - 1) asString , '] in ' , label , ' (must be dict)' ].
	allowedKeys := self class allowedSpecKeys.
	sp keysDo: [ :k |
		((self isStrictString: k) and: [ allowedKeys includes: k ]) ifFalse: [
			self error:
				'Unknown key ' , k printString , ' in specialization[' , (spIdx - 1) asString
				, '] of ' , label ] ].

	(sp includesKey: 'types') ifFalse: [
		self error:
			'specialization[' , (spIdx - 1) asString , '] must have non-empty dict ''types'' in ' , label ].
	typesDict := sp at: 'types'.
	(typesDict isDictionary and: [ typesDict isNotEmpty ]) ifFalse: [
		self error:
			'specialization[' , (spIdx - 1) asString , '] must have non-empty dict ''types'' in ' , label ].

	typesDict keysAndValuesDo: [ :k :v |
		(self isStrictString: k) ifFalse: [
			self error: 'Invalid specialization key ' , k printString , ' in ' , label , ' (must be str)' ].
		((self isStrictString: v) and: [ self class allowedSpecTypes includes: v ]) ifFalse: [
			self error: 'Invalid specialization type ' , v printString , ' in ' , label ].
		k = 'self' ifFalse: [
			self parseCanonicalArgIndex: k numArgs: numArgs label: label ] ].

	(sp includesKey: 'unroll') ifTrue: [
		| spU |
		spU := sp at: 'unroll'.
		((self isNonBoolInteger: spU) and: [ spU between: 1 and: 32 ]) ifFalse: [
			self error: 'Invalid specialization unroll ' , spU printString , ' in ' , label ] ].

	(sp includesKey: 'vectorize') ifTrue: [
		| spV |
		spV := sp at: 'vectorize'.
		(spV == true or: [ spV == false ]) ifFalse: [
			self error: 'Invalid specialization vectorize ' , spV printString , ' in ' , label , ' (must be bool)' ] ].

	(sp includesKey: 'fastMath') ifTrue: [
		| spFM |
		spFM := sp at: 'fastMath'.
		(spFM == true or: [ spFM == false ]) ifFalse: [
			self error: 'Invalid specialization fastMath ' , spFM printString , ' in ' , label , ' (must be bool)' ] ].

	(sp includesKey: 'branchless') ifTrue: [
		| spBL |
		spBL := sp at: 'branchless'.
		(spBL == true or: [ spBL == false ]) ifFalse: [
			self error: 'Invalid specialization branchless ' , spBL printString , ' in ' , label , ' (must be bool)' ] ].

	(sp includesKey: 'sources') ifTrue: [
		| spS |
		spS := sp at: 'sources'.
		((self isListCollection: spS) and: [
			 spS allSatisfy: [ :x | self isStrictString: x ] ]) ifFalse: [
			self error:
				'Invalid specialization sources ' , spS printString , ' in ' , label
				, ' (must be list of str)' ] ].

	^ sp copy
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> validateSpecializationsFrom: aDictionary label: label [

	| rawSpecs validated |
	(aDictionary includesKey: 'specializations') ifFalse: [
		specializations := #(  ).
		^ self ].
	rawSpecs := aDictionary at: 'specializations'.
	(self isListCollection: rawSpecs) ifFalse: [
		self error: 'Invalid specializations ' , rawSpecs printString , ' in ' , label , ' (must be list)' ].
	validated := OrderedCollection new: rawSpecs size.
	rawSpecs withIndexDo: [ :sp :spIdx |
		validated add: (self validateSingleSpecialization: sp atIndex: spIdx label: label) ].
	validated size > self class maxSpecializations ifTrue: [
		validated := validated copyFrom: 1 to: self class maxSpecializations ].
	specializations := validated asArray
]

{ #category : 'private - validation' }
LLVMAOTMethodSpec >> validateTargetAndLoopHintsFrom: aDictionary label: label [

	aotTarget := 'all'.
	(aDictionary includesKey: 'aot_target') ifTrue: [
		| rawTgt |
		rawTgt := aDictionary at: 'aot_target'.
		((self isStrictString: rawTgt) and: [ self class allowedTargets includes: rawTgt ]) ifFalse: [
			self error: 'Invalid aot_target ' , rawTgt printString , ' for method ' , label ].
		aotTarget := rawTgt ].

	unroll := nil.
	(aDictionary includesKey: 'aot_unroll') ifTrue: [
		| rawU |
		rawU := aDictionary at: 'aot_unroll'.
		((self isNonBoolInteger: rawU) and: [ rawU between: 1 and: 32 ]) ifFalse: [
			self error: 'Invalid aot_unroll ' , rawU printString , ' in ' , label ].
		unroll := rawU ].

	vectorize := false.
	(aDictionary includesKey: 'aot_vectorize') ifTrue: [
		| rawV |
		rawV := aDictionary at: 'aot_vectorize'.
		(rawV == true or: [ rawV == false ]) ifFalse: [
			self error: 'Invalid aot_vectorize ' , rawV printString , ' in ' , label , ' (must be bool)' ].
		vectorize := rawV ].

	fastMath := false.
	(aDictionary includesKey: 'aot_fast_math')
		ifTrue: [
			| rawFM |
			rawFM := aDictionary at: 'aot_fast_math'.
			(rawFM == true or: [ rawFM == false ]) ifFalse: [
				self error: 'Invalid aot_fast_math ' , rawFM printString , ' in ' , label , ' (must be bool)' ].
			fastMath := rawFM ]
		ifFalse: [
			(aDictionary includesKey: 'fastMath') ifTrue: [
				| rawFM |
				rawFM := aDictionary at: 'fastMath'.
				(rawFM == true or: [ rawFM == false ]) ifFalse: [
					self error: 'Invalid fastMath ' , rawFM printString , ' in ' , label , ' (must be bool)' ].
				fastMath := rawFM ] ].

	branchless := false.
	(aDictionary includesKey: 'aot_branchless')
		ifTrue: [
			| rawBL |
			rawBL := aDictionary at: 'aot_branchless'.
			(rawBL == true or: [ rawBL == false ]) ifFalse: [
				self error: 'Invalid aot_branchless ' , rawBL printString , ' in ' , label , ' (must be bool)' ].
			branchless := rawBL ]
		ifFalse: [
			(aDictionary includesKey: 'branchless') ifTrue: [
				| rawBL |
				rawBL := aDictionary at: 'branchless'.
				(rawBL == true or: [ rawBL == false ]) ifFalse: [
					self error: 'Invalid branchless ' , rawBL printString , ' in ' , label , ' (must be bool)' ].
				branchless := rawBL ] ].

	stackAllocClasses := #(  ).
	(aDictionary includesKey: 'aot_stack_alloc')
		ifTrue: [
			| rawSA |
			rawSA := aDictionary at: 'aot_stack_alloc'.
			((self isListCollection: rawSA) and: [
				 rawSA allSatisfy: [ :c | #( 'Point' 'Rectangle' ) includes: c asString ] ])
				ifFalse: [
					self error: 'Invalid aot_stack_alloc ' , rawSA printString , ' in ' , label ].
			stackAllocClasses := (rawSA collect: [ :c | c asSymbol ]) asArray ]
		ifFalse: [
			(aDictionary includesKey: 'stackAlloc') ifTrue: [
				| rawSA |
				rawSA := aDictionary at: 'stackAlloc'.
				((self isListCollection: rawSA) and: [
					 rawSA allSatisfy: [ :c | #( 'Point' 'Rectangle' ) includes: c asString ] ])
					ifFalse: [
						self error: 'Invalid stackAlloc ' , rawSA printString , ' in ' , label ].
				stackAllocClasses := (rawSA collect: [ :c | c asSymbol ]) asArray ] ]
]

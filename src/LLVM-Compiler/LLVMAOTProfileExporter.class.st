"
I discover `<llvmAot>` / `<llvmAot: #native|#wasm|#all>` methods, validate them with `LLVMAOTEligibility`, deduplicate by `(header_oop, bytecodes)`, and export a deterministic Pass 3 Offline Whole-Method AOT profile JSON directly consumable by `pharo-vm/src/llvmir/tools/lower_pass3_aot.py` (or mergeable via `extract_aot_profile.py --merge-profile`).

```smalltalk
exporter := LLVMCompiler exportAOTProfileForTarget: #all sourceTag: 'my-app'.
exporter entries.        ""Eligible, deduplicated AOT method dictionaries""
exporter skipped.        ""Skipped methods with reasons (e.g. >512 bytes, unsupported opcodes)""
exporter toJSONString.   ""Exact format_version 1 JSON schema""
exporter writeToFileNamed: 'my_aot_profile.json'.
```

I have zero external JSON library dependencies and enforce `pharo-vm`'s 512-entry `g_aot_htab` limit.
"
Class {
	#name : 'LLVMAOTProfileExporter',
	#superclass : 'Object',
	#instVars : [
		'target',
		'sourceTag',
		'description',
		'maxEntries',
		'nativeCount',
		'wasmCount',
		'entries',
		'skipped'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forMethods: aMethodCollection [

	^ self
		  forMethods: aMethodCollection
		  target: #all
		  sourceTag: 'pharo'
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forMethods: aMethodCollection target: aTargetSymbol sourceTag: aTagString [

	^ self new
		  target: aTargetSymbol;
		  sourceTag: aTagString;
		  collectFromMethods: aMethodCollection;
		  yourself
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forSystem [

	^ self forSystemTarget: #all sourceTag: 'pharo'
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forSystemTarget: aTargetSymbol [

	^ self forSystemTarget: aTargetSymbol sourceTag: 'pharo'
]

{ #category : 'instance creation' }
LLVMAOTProfileExporter class >> forSystemTarget: aTargetSymbol sourceTag: aTagString [

	^ self new
		  target: aTargetSymbol;
		  sourceTag: aTagString;
		  collectFromSystem;
		  yourself
]

{ #category : 'constants' }
LLVMAOTProfileExporter class >> maxEntries [
	"Hard Pass 3 AOT table cap in pharo-vm (runtime_bridge.inc asserts llvmir_aot_table_count <= 512)"

	^ 512
]

{ #category : 'formatting' }
LLVMAOTProfileExporter class >> methodDisplayNameFor: aCompiledMethod [

	| cls |
	cls := aCompiledMethod methodClass.
	cls ifNil: [ ^ 'nil>>#' , aCompiledMethod selector asString ].
	^ (cls isClassSide
		   ifTrue: [ cls instanceSide name asString , ' class' ]
		   ifFalse: [ cls name asString ]) , '>>#' , aCompiledMethod selector asString
]

{ #category : 'formatting' }
LLVMAOTProfileExporter class >> sanitizeIdFor: aMethodName index: zeroBasedIndex [
	"Mirror pharo-vm/src/llvmir/tools/extract_aot_profile.py>>sanitize_id(name, idx)"

	| sanitized inSep idxStr |
	sanitized := String streamContents: [ :s |
		             inSep := true.
		             aMethodName do: [ :ch |
			             (ch isAlphaNumeric and: [ ch codePoint < 128 ])
				             ifTrue: [
					             s nextPut: ch.
					             inSep := false ]
				             ifFalse: [
					             inSep ifFalse: [
						             s nextPut: $_.
						             inSep := true ] ] ] ].
	[ sanitized isNotEmpty and: [ sanitized last = $_ ] ] whileTrue: [
		sanitized := sanitized allButLast ].
	sanitized size > 48 ifTrue: [ sanitized := sanitized copyFrom: 1 to: 48 ].
	idxStr := zeroBasedIndex asString.
	[ idxStr size < 3 ] whileTrue: [ idxStr := '0' , idxStr ].
	^ 'm' , idxStr , '_' , sanitized
]

{ #category : 'collecting' }
LLVMAOTProfileExporter >> collectFromMethods: aMethodCollection [
	"Validate, filter by target, and deduplicate aMethodCollection in deterministic display-name order.
	Methods without an <llvmAot> pragma passed explicitly to forMethods: default to target #all."

	| sorted byKey order |
	self validateRequestedTarget.
	entries := OrderedCollection new.
	skipped := OrderedCollection new.
	nativeCount := 0.
	wasmCount := 0.
	byKey := Dictionary new.
	order := OrderedCollection new.

	sorted := aMethodCollection asArray sorted: [ :a :b |
		          (self class methodDisplayNameFor: a) <= (self class methodDisplayNameFor: b) ].

	sorted do: [ :method |
		self
			processMethod: method
			byKey: byKey
			order: order ].

	order withIndexDo: [ :key :idx |
		| entry |
		entry := byKey at: key.
		entry at: 'id' put: (self class sanitizeIdFor: (entry at: 'name') index: idx - 1).
		entries add: entry ]
]

{ #category : 'collecting' }
LLVMAOTProfileExporter >> collectFromSystem [
	"Discover all installed local methods bearing <llvmAot> or <llvmAot:> on classes and traits registered in Smalltalk globals"

	| selectors discovered |
	selectors := LLVMAOTPragmaPlugin pragmaSelectors.
	discovered := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(method pragmas anySatisfy: [ :p | selectors includes: p selector ]) ifTrue: [
					discovered add: method ] ] ] ].
	self collectFromMethods: discovered
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> description [

	^ description
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> description: aString [

	description := aString
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> entries [

	^ entries copy
]

{ #category : 'initialization' }
LLVMAOTProfileExporter >> initialize [

	super initialize.
	target := #all.
	sourceTag := 'pharo'.
	description := 'Declarative <llvmAot> methods exported by llvm.st for Pass 3 Offline Whole-Method AOT'.
	maxEntries := self class maxEntries.
	nativeCount := 0.
	wasmCount := 0.
	entries := OrderedCollection new.
	skipped := OrderedCollection new
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> maxEntries [

	^ maxEntries
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> maxEntries: anInteger [

	maxEntries := anInteger
]

{ #category : 'private' }
LLVMAOTProfileExporter >> mergeTarget: existingTarget with: newTarget [

	existingTarget == newTarget ifTrue: [ ^ existingTarget ].
	^ #all
]

{ #category : 'private' }
LLVMAOTProfileExporter >> methodMatchesRequestedTarget: declaredTarget [

	target == #all ifTrue: [ ^ true ].
	^ declaredTarget == #all or: [ declaredTarget == target ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> processMethod: aCompiledMethod byKey: byKey order: order [

	| invalidReason declaredTarget report headerOop headerHex bytecodes key name existing |
	invalidReason := nil.
	declaredTarget := LLVMAOTPragmaPlugin
		                  aotTargetForMethod: aCompiledMethod
		                  ifInvalid: [ :msg |
			                  invalidReason := msg.
			                  nil ].
	invalidReason ifNotNil: [
		skipped add: aCompiledMethod -> invalidReason.
		^ self ].
	declaredTarget ifNil: [ declaredTarget := #all ].
	(self methodMatchesRequestedTarget: declaredTarget) ifFalse: [ ^ self ].

	report := LLVMAOTEligibility check: aCompiledMethod.
	report isEligible ifFalse: [
		skipped add: aCompiledMethod -> ('; ' join: report reasons).
		^ self ].

	headerOop := ((aCompiledMethod header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 1.
	headerHex := '0x' , (headerOop printStringBase: 16 length: 16 padded: true) asLowercase.
	bytecodes := ByteArray new: aCompiledMethod endPC - aCompiledMethod initialPC + 1.
	aCompiledMethod initialPC to: aCompiledMethod endPC do: [ :i |
		bytecodes at: i - aCompiledMethod initialPC + 1 put: (aCompiledMethod at: i) ].
	key := headerHex -> bytecodes.
	name := self class methodDisplayNameFor: aCompiledMethod.

	existing := byKey at: key ifAbsent: [ nil ].
	existing
		ifNotNil: [
			| aliases prevTarget mergedTarget |
			aliases := existing at: 'aliases'.
			prevTarget := (existing at: 'aot_target' ifAbsent: [ #all ]) asSymbol.
			mergedTarget := self mergeTarget: prevTarget with: declaredTarget.
			mergedTarget ~= prevTarget ifTrue: [
				(prevTarget == #native and: [ wasmCount >= maxEntries ]) ifTrue: [
					skipped add:
						aCompiledMethod -> ('Pass 3 AOT wasm target limit (' , maxEntries asString , ' methods) exceeded').
					^ self ].
				(prevTarget == #wasm and: [ nativeCount >= maxEntries ]) ifTrue: [
					skipped add:
						aCompiledMethod -> ('Pass 3 AOT native target limit (' , maxEntries asString , ' methods) exceeded').
					^ self ].
				prevTarget == #native ifTrue: [ wasmCount := wasmCount + 1 ].
				prevTarget == #wasm ifTrue: [ nativeCount := nativeCount + 1 ].
				existing removeKey: 'aot_target' ifAbsent: [  ] ].
			(aliases includes: name) ifFalse: [ aliases add: name ] ]
		ifNil: [
			| entry effectiveTag needsNative needsWasm |
			needsNative := declaredTarget == #all or: [ declaredTarget == #native ].
			needsWasm := declaredTarget == #all or: [ declaredTarget == #wasm ].
			((needsNative and: [ nativeCount >= maxEntries ]) or: [
				 needsWasm and: [ wasmCount >= maxEntries ] ]) ifTrue: [
				skipped add:
					aCompiledMethod -> ('Pass 3 AOT per-target profile limit (' , maxEntries asString , ' methods) exceeded').
				^ self ].
			needsNative ifTrue: [ nativeCount := nativeCount + 1 ].
			needsWasm ifTrue: [ wasmCount := wasmCount + 1 ].
			effectiveTag := sourceTag ifNil: [ 'pharo' ].
			entry := Dictionary new.
			entry at: 'name' put: name.
			entry at: 'header_oop' put: headerHex.
			entry at: 'num_args' put: aCompiledMethod numArgs.
			entry at: 'num_temps' put: aCompiledMethod numTemps.
			entry at: 'num_literals' put: aCompiledMethod numLiterals.
			entry at: 'bc_start' put: (headerOop bitAnd: 16r3FFF8) + 16.
			entry at: 'bc_len' put: bytecodes size.
			entry at: 'fnv1a_64' put: report contentHashHex.
			entry at: 'bytecodes' put: bytecodes.
			entry at: 'sources' put: (OrderedCollection with: effectiveTag).
			entry at: 'aliases' put: (OrderedCollection with: name).
			declaredTarget == #all ifFalse: [
				entry at: 'aot_target' put: declaredTarget asString ].
			byKey at: key put: entry.
			order add: key ]
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> skipped [

	^ skipped copy
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> sourceTag [

	^ sourceTag
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> sourceTag: aString [

	sourceTag := aString
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> target [

	^ target
]

{ #category : 'accessing' }
LLVMAOTProfileExporter >> target: aSymbol [

	target := aSymbol
]

{ #category : 'exporting' }
LLVMAOTProfileExporter >> toJSONString [
	"Serialize the profile in exact pharo-vm Pass 3 AOT format_version 1 JSON schema"

	^ String streamContents: [ :s |
		  s
			  nextPutAll: '{'; lf;
			  nextPutAll: '  "format_version": 1,'; lf;
			  nextPutAll: '  "description": '.
		  self writeJSONString: (description ifNil: [ '' ]) on: s.
		  s
			  nextPutAll: ','; lf;
			  nextPutAll: '  "method_count": ';
			  print: entries size;
			  nextPutAll: ','; lf;
			  nextPutAll: '  "methods": ['.
		  entries isEmpty ifFalse: [ s lf ].
		  entries withIndexDo: [ :entry :idx |
			  self writeEntry: entry on: s.
			  idx < entries size ifTrue: [ s nextPut: $, ].
			  s lf ].
		  entries isEmpty
			  ifTrue: [ s nextPutAll: ']'; lf ]
			  ifFalse: [ s nextPutAll: '  ]'; lf ].
		  s nextPutAll: '}'; lf ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> validateRequestedTarget [

	(LLVMAOTPragmaPlugin validTargets includes: target) ifFalse: [
		self error: 'Invalid AOT export target: expected #all, #native, or #wasm, got ' , target printString ]
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeEntry: entry on: s [

	| bytecodes sources aliases |
	s nextPutAll: '    {'; lf.
	s nextPutAll: '      "name": '.
	self writeJSONString: (entry at: 'name') on: s.
	s nextPutAll: ','; lf.
	s nextPutAll: '      "header_oop": '.
	self writeJSONString: (entry at: 'header_oop') on: s.
	s nextPutAll: ','; lf.
	s nextPutAll: '      "num_args": '; print: (entry at: 'num_args'); nextPutAll: ','; lf.
	s nextPutAll: '      "num_temps": '; print: (entry at: 'num_temps'); nextPutAll: ','; lf.
	s nextPutAll: '      "num_literals": '; print: (entry at: 'num_literals'); nextPutAll: ','; lf.
	s nextPutAll: '      "bc_start": '; print: (entry at: 'bc_start'); nextPutAll: ','; lf.
	s nextPutAll: '      "bc_len": '; print: (entry at: 'bc_len'); nextPutAll: ','; lf.
	s nextPutAll: '      "fnv1a_64": '.
	self writeJSONString: (entry at: 'fnv1a_64') on: s.
	s nextPutAll: ','; lf.
	s nextPutAll: '      "bytecodes": ['; lf.
	bytecodes := entry at: 'bytecodes'.
	bytecodes withIndexDo: [ :b :i |
		s nextPutAll: '        '; print: b.
		i < bytecodes size ifTrue: [ s nextPut: $, ].
		s lf ].
	s nextPutAll: '      ],'; lf.
	s nextPutAll: '      "sources": ['; lf.
	sources := entry at: 'sources'.
	sources withIndexDo: [ :src :i |
		s nextPutAll: '        '.
		self writeJSONString: src on: s.
		i < sources size ifTrue: [ s nextPut: $, ].
		s lf ].
	s nextPutAll: '      ],'; lf.
	s nextPutAll: '      "aliases": ['; lf.
	aliases := entry at: 'aliases'.
	aliases withIndexDo: [ :al :i |
		s nextPutAll: '        '.
		self writeJSONString: al on: s.
		i < aliases size ifTrue: [ s nextPut: $, ].
		s lf ].
	s nextPutAll: '      ],'; lf.
	(entry includesKey: 'aot_target') ifTrue: [
		s nextPutAll: '      "aot_target": '.
		self writeJSONString: (entry at: 'aot_target') on: s.
		s nextPutAll: ','; lf ].
	s nextPutAll: '      "id": '.
	self writeJSONString: (entry at: 'id') on: s.
	s lf.
	s nextPutAll: '    }'
]

{ #category : 'private' }
LLVMAOTProfileExporter >> writeJSONString: aString on: aStream [

	aStream nextPut: $".
	aString do: [ :ch |
		| cp |
		cp := ch codePoint.
		ch = $"
			ifTrue: [ aStream nextPutAll: '\"' ]
			ifFalse: [
				ch = $\
					ifTrue: [ aStream nextPutAll: '\\' ]
					ifFalse: [
						cp = 10
							ifTrue: [ aStream nextPutAll: '\n' ]
							ifFalse: [
								cp = 13
									ifTrue: [ aStream nextPutAll: '\r' ]
									ifFalse: [
										cp = 9
											ifTrue: [ aStream nextPutAll: '\t' ]
											ifFalse: [
												cp < 32
													ifTrue: [
														aStream
															nextPutAll: '\u';
															nextPutAll: (cp printStringBase: 16 length: 4 padded: true) asLowercase ]
													ifFalse: [ aStream nextPut: ch ] ] ] ] ] ] ].
	aStream nextPut: $"
]

{ #category : 'exporting' }
LLVMAOTProfileExporter >> writeToFileNamed: aFilePath [
	"Write JSON atomically via a sibling temp file so partial writes never corrupt aFilePath"

	| ref tmpRef moved |
	ref := aFilePath asFileReference.
	ref parent ensureCreateDirectory.
	tmpRef := ref parent / ('.' , ref basename , '.tmp_' , 1000000 atRandom asString).
	moved := false.
	[
		tmpRef ensureDelete.
		tmpRef writeStreamDo: [ :s | s nextPutAll: self toJSONString ].
		ref ensureDelete.
		tmpRef moveTo: ref.
		moved := true ]
		ensure: [ moved ifFalse: [ tmpRef ensureDelete ] ].
	^ ref
]

"
I audit Pass 3 Offline Whole-Method AOT profile JSON files (exported by `LLVMAOTProfileExporter` for `pharo-vm/src/llvmir/tools/lower_pass3_aot.py`) against live curated and `<llvmAot>` methods in a Pharo image.

I have zero external JSON library dependencies (embedding a strict RFC 8259 recursive-descent JSON parser for AOT profile JSON) and detect:
- bytecode or method-header drift (including after `<llvmInlineSelf:>` helper edits trigger automatic recompilation);
- duplicate `(header_oop, bytecodes)` entries in the profile JSON;
- `fnv1a_64` hash inconsistency and derived header/bytecode field mismatches (`num_args`, `num_temps`, `num_literals`, `bc_start`, `bc_len` when present);
- specialization and loop-hint metadata drift (`aot_target`, `aot_unroll`, `aot_vectorize`, and `specializations` `{types, unroll, vectorize}`, strictly checking integer `unroll` and boolean `vectorize`, ignoring `sources`/`aliases`/`id`);
- ineligible or malformed `<llvmAot>` methods (e.g. exceeding 1024 bytes after inlining or carrying primitives);
- unreferenced profile entries (e.g. curated VM kernel methods without `<llvmAot>` pragmas or deleted `<llvmAot>` methods; these appear in `unreferenced` without failing `isClean`).

Important: `forTarget:` must match the target the profile was exported with (`#all` for a combined profile such as `aot_core_profile.json`, `#wasm` for a `--target wasm` profile, `#native` for a `--target native` profile), because `#native` and `#wasm` bytecode-identical twins merge into a single `'all'` entry with combined specializations when exported with `#all`.

```smalltalk
auditor := LLVMCompiler auditAOTProfileFile: 'my_aot_profile.json'.
auditor := LLVMCompiler auditAOTProfileFile: 'my_wasm_aot_profile.json' forTarget: #wasm.
auditor isClean.        ""true when drifted isEmpty and ineligible isEmpty""
auditor matchRate.      ""0.0..100.0 (100.0 when 0 eligible methods)""
auditor matched.
auditor drifted.
auditor ineligible.
auditor unreferenced.
```
"
Class {
	#name : 'LLVMAOTProfileAuditor',
	#superclass : 'Object',
	#instVars : [
		'target',
		'includeCurated',
		'matched',
		'drifted',
		'ineligible',
		'unreferenced',
		'profileMethodCount',
		'curatedCheckedCount',
		'curatedMatchedCount',
		'pragmaCheckedCount',
		'pragmaMatchedCount',
		'minMatchRate',
		'jsonSource',
		'jsonPos',
		'jsonSize',
		'jsonDepth'
	],
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditCuratedAndPragmasFileNamed: aFilePath target: aTargetSymbol minMatchRate: aThresholdPercent [
	"Audit all curated methods installed in the live image AND all <llvmAot*> pragma methods matching aTargetSymbol against the profile JSON file at aFilePath"

	^ self new
		  auditCuratedAndPragmasFileNamed: aFilePath
		  target: aTargetSymbol
		  minMatchRate: aThresholdPercent;
		  yourself
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditCuratedAndPragmasJSONString: aJSONString target: aTargetSymbol minMatchRate: aThresholdPercent [
	"Audit all curated methods installed in the live image AND all <llvmAot*> pragma methods matching aTargetSymbol against aJSONString"

	^ self new
		  auditCuratedAndPragmasJSONString: aJSONString
		  target: aTargetSymbol
		  minMatchRate: aThresholdPercent;
		  yourself
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditCuratedFileNamed: aFilePath [

	^ self auditCuratedFileNamed: aFilePath minMatchRate: 95.0
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditCuratedFileNamed: aFilePath minMatchRate: aThresholdPercent [
	"Audit all eligible curated methods (LLVMAOTProfileExporter curatedMethodSpecs) installed in the live image against the profile JSON file at aFilePath"

	^ self new
		  auditCuratedFileNamed: aFilePath minMatchRate: aThresholdPercent;
		  yourself
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditCuratedJSONString: aJSONString [

	^ self auditCuratedJSONString: aJSONString minMatchRate: 95.0
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditCuratedJSONString: aJSONString minMatchRate: aThresholdPercent [
	"Audit all eligible curated methods (LLVMAOTProfileExporter curatedMethodSpecs) installed in the live image against aJSONString"

	^ self new
		  auditCuratedJSONString: aJSONString minMatchRate: aThresholdPercent;
		  yourself
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditFileNamed: aFilePath [

	^ self auditFileNamed: aFilePath forTarget: #all
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditFileNamed: aFilePath forTarget: aTargetSymbol [

	^ self new
		  auditFileNamed: aFilePath forTarget: aTargetSymbol;
		  yourself
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditFileNamed: aFilePath methods: aMethodCollection [

	^ self
		  auditFileNamed: aFilePath
		  methods: aMethodCollection
		  target: #all
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditFileNamed: aFilePath methods: aMethodCollection target: aTargetSymbol [

	^ self new
		  auditFileNamed: aFilePath
		  methods: aMethodCollection
		  target: aTargetSymbol;
		  yourself
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditJSONString: aJSONString [

	^ self auditJSONString: aJSONString forTarget: #all
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditJSONString: aJSONString forTarget: aTargetSymbol [

	^ self new
		  auditJSONString: aJSONString forTarget: aTargetSymbol;
		  yourself
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditJSONString: aJSONString methods: aMethodCollection [

	^ self
		  auditJSONString: aJSONString
		  methods: aMethodCollection
		  target: #all
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor class >> auditJSONString: aJSONString methods: aMethodCollection target: aTargetSymbol [

	^ self new
		  auditJSONString: aJSONString
		  methods: aMethodCollection
		  target: aTargetSymbol;
		  yourself
]

{ #category : 'workload' }
LLVMAOTProfileAuditor class >> expectedWorkloadSum [
	"Deterministic checksum produced by runWorkloadCheck (matching the former Python reference EXPECTED_WORKLOAD_SUM)"

	^ 78174
]

{ #category : 'constants' }
LLVMAOTProfileAuditor class >> maxJSONNestingDepth [

	^ 64
]

{ #category : 'parsing' }
LLVMAOTProfileAuditor class >> parseJSONString: aJSONString [
	"Parse a strict RFC 8259 JSON string into Pharo objects (Dictionary, OrderedCollection, String, Integer/Float, Boolean, nil)"

	^ self new parseJSONString: aJSONString
]

{ #category : 'workload' }
LLVMAOTProfileAuditor class >> runWorkloadCheck [
	"Execute the reproducible Collections, Streams, Geometry, Benchmark, and OpalCompiler workload and answer its checksum integer (expectedWorkloadSum = 78174)"

	| dict set pts sum stream compiled |
	dict := Dictionary new: 256.
	1 to: 200 do: [ :i | dict at: i put: i * 3 + 1 ].
	sum := 0.
	1 to: 200 do: [ :i | sum := sum + (dict at: i ifAbsent: [ 0 ]) ].
	set := Set new.
	1 to: 100 do: [ :i | set add: i \\ 37 ].
	pts := (1 to: 100) collect: [ :i | i @ (i * 2) + (3 @ 4) ].
	pts do: [ :p | sum := sum + p x + p y ].
	stream := WriteStream on: (String new: 256).
	1 to: 40 do: [ :i |
		stream
			nextPutAll: 'item_';
			print: i;
			space ].
	compiled := 0.
	(Point methods first: (20 min: Point methods size)) do: [ :m |
		m methodClass compiler
			source: m sourceCode;
			compile.
		compiled := compiled + 1 ].
	^ sum + 12 benchFib + 1 benchmark + stream contents size + compiled
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditCuratedAndPragmasFileNamed: aFilePath target: aTargetSymbol minMatchRate: aThresholdPercent [

	| contents |
	contents := self readProfileFileNamed: aFilePath.
	^ self
		  auditCuratedAndPragmasJSONString: contents
		  target: aTargetSymbol
		  minMatchRate: aThresholdPercent
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditCuratedAndPragmasJSONString: aJSONString target: aTargetSymbol minMatchRate: aThresholdPercent [

	| profile |
	self validateTarget: aTargetSymbol.
	profile := self parseJSONString: aJSONString.
	target := aTargetSymbol.
	minMatchRate := aThresholdPercent.
	^ self
		  auditProfile: profile
		  includeCurated: true
		  includePragmas: true
		  target: aTargetSymbol
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditCuratedFileNamed: aFilePath minMatchRate: aThresholdPercent [

	| contents |
	contents := self readProfileFileNamed: aFilePath.
	^ self auditCuratedJSONString: contents minMatchRate: aThresholdPercent
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditCuratedJSONString: aJSONString minMatchRate: aThresholdPercent [

	| profile |
	profile := self parseJSONString: aJSONString.
	target := #all.
	minMatchRate := aThresholdPercent.
	^ self
		  auditProfile: profile
		  includeCurated: true
		  includePragmas: false
		  target: #all
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditFileNamed: aFilePath [

	^ self auditFileNamed: aFilePath forTarget: #all
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditFileNamed: aFilePath forTarget: aTargetSymbol [

	| contents |
	contents := self readProfileFileNamed: aFilePath.
	^ self auditJSONString: contents forTarget: aTargetSymbol
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditFileNamed: aFilePath methods: aMethodCollection target: aTargetSymbol [

	| contents |
	contents := self readProfileFileNamed: aFilePath.
	^ self
		  auditJSONString: contents
		  methods: aMethodCollection
		  target: aTargetSymbol
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditJSONString: aJSONString [

	^ self auditJSONString: aJSONString forTarget: #all
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditJSONString: aJSONString forTarget: aTargetSymbol [

	| profile exporter |
	self validateTarget: aTargetSymbol.
	profile := self parseJSONString: aJSONString.
	exporter := LLVMAOTProfileExporter
		            forSystemTarget: aTargetSymbol
		            sourceTag: 'audit'.
	target := aTargetSymbol.
	^ self auditProfile: profile againstExporter: exporter
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditJSONString: aJSONString methods: aMethodCollection target: aTargetSymbol [

	| profile exporter |
	self validateTarget: aTargetSymbol.
	profile := self parseJSONString: aJSONString.
	exporter := LLVMAOTProfileExporter
		            forMethods: aMethodCollection
		            target: aTargetSymbol
		            sourceTag: 'audit'.
	target := aTargetSymbol.
	^ self auditProfile: profile againstExporter: exporter
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditProfile: aProfileDict againstExporter: anExporter [

	| methods profileByKey profileEntries referencedKeys |
	aProfileDict isDictionary ifFalse: [
		self error: 'AOT profile JSON root must be a JSON object' ].
	(aProfileDict at: 'format_version' ifAbsent: [
		 self error: 'AOT profile JSON missing "format_version"' ]) = 1
		ifFalse: [
			self error:
				'Unsupported AOT profile format_version: '
				, (aProfileDict at: 'format_version') printString ].
	methods := aProfileDict at: 'methods' ifAbsent: [
		           self error: 'AOT profile JSON missing "methods" array' ].
	(methods isCollection and: [ methods isSequenceable and: [ methods isString not ] ]) ifFalse: [
		self error: 'AOT profile JSON "methods" field must be an array' ].

	matched := OrderedCollection new.
	drifted := OrderedCollection new.
	ineligible := OrderedCollection new.
	unreferenced := OrderedCollection new.
	includeCurated := false.
	profileMethodCount := methods size.
	curatedCheckedCount := 0.
	curatedMatchedCount := 0.
	pragmaCheckedCount := anExporter entries size + anExporter skipped size.
	pragmaMatchedCount := 0.

	profileByKey := Dictionary new.
	profileEntries := OrderedCollection new.
	methods do: [ :profEntry |
		| key |
		key := self profileEntryKeyFor: profEntry.
		(profileByKey includesKey: key)
			ifTrue: [
				drifted add: (Dictionary new
						 at: 'name' put: (profEntry at: 'name' ifAbsent: [ '<unnamed>' ]);
						 at: 'header_oop' put: key key;
						 at: 'fnv1a_64' put: (profEntry at: 'fnv1a_64' ifAbsent: [ nil ]);
						 at: 'reason' put: 'duplicate entry in profile';
						 at: 'entry' put: nil;
						 at: 'profile_entry' put: profEntry;
						 yourself) ]
			ifFalse: [
				profileByKey at: key put: profEntry.
				profileEntries add: key -> profEntry ] ].

	anExporter skipped do: [ :assoc |
		| skipName |
		skipName := assoc key isCompiledMethod
			            ifTrue: [ LLVMAOTProfileExporter methodDisplayNameFor: assoc key ]
			            ifFalse: [ assoc key asString ].
		ineligible add: (Dictionary new
				 at: 'method' put: assoc key;
				 at: 'name' put: skipName;
				 at: 'reason' put: assoc value;
				 yourself) ].

	referencedKeys := Set new.
	anExporter entries do: [ :expEntry |
		| headerInt headerHex key profEntry |
		headerInt := self parseUint64: (expEntry at: 'header_oop').
		headerHex := self formatHex64: headerInt.
		key := headerHex -> (expEntry at: 'bytecodes').
		profEntry := profileByKey at: key ifAbsent: [ nil ].
		profEntry
			ifNil: [
				drifted add: (Dictionary new
						 at: 'name' put: (expEntry at: 'name');
						 at: 'header_oop' put: (expEntry at: 'header_oop');
						 at: 'fnv1a_64' put: (expEntry at: 'fnv1a_64');
						 at: 'reason' put: 'missing from profile (bytecode/header drifted)';
						 at: 'entry' put: expEntry;
						 at: 'profile_entry' put: nil;
						 yourself) ]
			ifNotNil: [
				| reasons |
				referencedKeys add: key.
				reasons := self
					           compareExportedEntry: expEntry
					           withProfileEntry: profEntry
					           headerInt: headerInt.
				reasons isEmpty
					ifTrue: [
						pragmaMatchedCount := pragmaMatchedCount + 1.
						matched add: (Dictionary new
								 at: 'name' put: (expEntry at: 'name');
								 at: 'header_oop' put: (expEntry at: 'header_oop');
								 at: 'fnv1a_64' put: (expEntry at: 'fnv1a_64');
								 at: 'entry' put: expEntry;
								 at: 'profile_entry' put: profEntry;
								 yourself) ]
					ifFalse: [
						drifted add: (Dictionary new
								 at: 'name' put: (expEntry at: 'name');
								 at: 'header_oop' put: (expEntry at: 'header_oop');
								 at: 'fnv1a_64' put: (expEntry at: 'fnv1a_64');
								 at: 'reason' put: ('; ' join: reasons);
								 at: 'entry' put: expEntry;
								 at: 'profile_entry' put: profEntry;
								 yourself) ] ] ].

	profileEntries do: [ :assoc |
		(referencedKeys includes: assoc key) ifFalse: [
			unreferenced add: assoc value ] ].
	^ self
]

{ #category : 'auditing' }
LLVMAOTProfileAuditor >> auditProfile: aProfileDict includeCurated: includeCuratedFlag includePragmas: includePragmas target: aTargetSymbol [

	| methods profileByKey profileEntries referencedKeys |
	aProfileDict isDictionary ifFalse: [
		self error: 'AOT profile JSON root must be a JSON object' ].
	(aProfileDict at: 'format_version' ifAbsent: [
		 self error: 'AOT profile JSON missing "format_version"' ]) = 1
		ifFalse: [
			self error:
				'Unsupported AOT profile format_version: '
				, (aProfileDict at: 'format_version') printString ].
	methods := aProfileDict at: 'methods' ifAbsent: [
		           self error: 'AOT profile JSON missing "methods" array' ].
	(methods isCollection and: [ methods isSequenceable and: [ methods isString not ] ]) ifFalse: [
		self error: 'AOT profile JSON "methods" field must be an array' ].

	matched := OrderedCollection new.
	drifted := OrderedCollection new.
	ineligible := OrderedCollection new.
	unreferenced := OrderedCollection new.
	includeCurated := includeCuratedFlag == true.
	profileMethodCount := methods size.
	curatedCheckedCount := 0.
	curatedMatchedCount := 0.
	pragmaCheckedCount := 0.
	pragmaMatchedCount := 0.

	profileByKey := Dictionary new.
	profileEntries := OrderedCollection new.
	methods do: [ :profEntry |
		| key |
		key := self profileEntryKeyFor: profEntry.
		(profileByKey includesKey: key)
			ifTrue: [
				drifted add: (Dictionary new
						 at: 'name' put: (profEntry at: 'name' ifAbsent: [ '<unnamed>' ]);
						 at: 'header_oop' put: key key;
						 at: 'fnv1a_64' put: (profEntry at: 'fnv1a_64' ifAbsent: [ nil ]);
						 at: 'reason' put: 'duplicate entry in profile';
						 at: 'entry' put: nil;
						 at: 'profile_entry' put: profEntry;
						 yourself) ]
			ifFalse: [
				profileByKey at: key put: profEntry.
				profileEntries add: key -> profEntry ] ].

	referencedKeys := Set new.

	includeCurated ifTrue: [
		LLVMAOTProfileExporter resolveCuratedMethods do: [ :cm |
			| report |
			report := LLVMAOTEligibility check: cm.
			report isEligible ifTrue: [
				| headerInt headerHex bytecodes key name expHashHex profEntry |
				curatedCheckedCount := curatedCheckedCount + 1.
				headerInt := ((cm header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 16r8000000000000001.
				headerHex := self formatHex64: headerInt.
				bytecodes := ByteArray new: cm endPC - cm initialPC + 1.
				cm initialPC to: cm endPC do: [ :i |
					bytecodes at: i - cm initialPC + 1 put: (cm at: i) ].
				key := headerHex -> bytecodes.
				name := LLVMAOTProfileExporter methodDisplayNameFor: cm.
				expHashHex := report contentHashHex.
				profEntry := profileByKey at: key ifAbsent: [ nil ].
				profEntry
					ifNil: [
						drifted add: (Dictionary new
								 at: 'name' put: name;
								 at: 'kind' put: 'curated';
								 at: 'header_oop' put: headerHex;
								 at: 'fnv1a_64' put: expHashHex;
								 at: 'reason' put: 'missing from profile (curated bytecode/header drifted)';
								 at: 'entry' put: nil;
								 at: 'profile_entry' put: nil;
								 yourself) ]
					ifNotNil: [
						| reasons |
						referencedKeys add: key.
						reasons := self
							           compareCuratedBytecodes: bytecodes
							           withProfileEntry: profEntry
							           headerInt: headerInt
							           knownSendLiterals: (LLVMAOTProfileExporter extractKnownSendLiteralsFrom: cm).
						reasons isEmpty
							ifTrue: [
								curatedMatchedCount := curatedMatchedCount + 1.
								matched add: (Dictionary new
										 at: 'name' put: name;
										 at: 'kind' put: 'curated';
										 at: 'header_oop' put: headerHex;
										 at: 'fnv1a_64' put: expHashHex;
										 at: 'entry' put: nil;
										 at: 'profile_entry' put: profEntry;
										 yourself) ]
							ifFalse: [
								drifted add: (Dictionary new
										 at: 'name' put: name;
										 at: 'kind' put: 'curated';
										 at: 'header_oop' put: headerHex;
										 at: 'fnv1a_64' put: expHashHex;
										 at: 'reason' put: ('; ' join: reasons);
										 at: 'entry' put: nil;
										 at: 'profile_entry' put: profEntry;
										 yourself) ] ] ] ] ].

	includePragmas ifTrue: [
		| pragmaExporter |
		pragmaExporter := LLVMAOTProfileExporter
			                  forSystemTarget: aTargetSymbol
			                  sourceTag: 'audit'.
		pragmaCheckedCount := pragmaExporter entries size + pragmaExporter skipped size.
		pragmaExporter skipped do: [ :assoc |
			| skipName |
			skipName := assoc key isCompiledMethod
				            ifTrue: [ LLVMAOTProfileExporter methodDisplayNameFor: assoc key ]
				            ifFalse: [ assoc key asString ].
			ineligible add: (Dictionary new
					 at: 'method' put: assoc key;
					 at: 'name' put: skipName;
					 at: 'reason' put: assoc value;
					 yourself) ].
		pragmaExporter entries do: [ :expEntry |
			| headerInt headerHex key profEntry |
			headerInt := self parseUint64: (expEntry at: 'header_oop').
			headerHex := self formatHex64: headerInt.
			key := headerHex -> (expEntry at: 'bytecodes').
			profEntry := profileByKey at: key ifAbsent: [ nil ].
			profEntry
				ifNil: [
					drifted add: (Dictionary new
							 at: 'name' put: (expEntry at: 'name');
							 at: 'kind' put: 'pragma';
							 at: 'header_oop' put: (expEntry at: 'header_oop');
							 at: 'fnv1a_64' put: (expEntry at: 'fnv1a_64');
							 at: 'reason' put: 'missing from profile (bytecode/header drifted)';
							 at: 'entry' put: expEntry;
							 at: 'profile_entry' put: nil;
							 yourself) ]
				ifNotNil: [
					| reasons |
					referencedKeys add: key.
					reasons := self
						           compareExportedEntry: expEntry
						           withProfileEntry: profEntry
						           headerInt: headerInt.
					reasons isEmpty
						ifTrue: [
							pragmaMatchedCount := pragmaMatchedCount + 1.
							matched add: (Dictionary new
									 at: 'name' put: (expEntry at: 'name');
									 at: 'kind' put: 'pragma';
									 at: 'header_oop' put: (expEntry at: 'header_oop');
									 at: 'fnv1a_64' put: (expEntry at: 'fnv1a_64');
									 at: 'entry' put: expEntry;
									 at: 'profile_entry' put: profEntry;
									 yourself) ]
						ifFalse: [
							drifted add: (Dictionary new
									 at: 'name' put: (expEntry at: 'name');
									 at: 'kind' put: 'pragma';
									 at: 'header_oop' put: (expEntry at: 'header_oop');
									 at: 'fnv1a_64' put: (expEntry at: 'fnv1a_64');
									 at: 'reason' put: ('; ' join: reasons);
									 at: 'entry' put: expEntry;
									 at: 'profile_entry' put: profEntry;
									 yourself) ] ] ] ].

	profileEntries do: [ :assoc |
		(referencedKeys includes: assoc key) ifFalse: [
			unreferenced add: assoc value ] ].
	^ self
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> canonicalSpecSortKeyFor: aNormSpec [

	| types sortedKeys |
	types := aNormSpec at: 'types'.
	sortedKeys := types keys asArray sorted: [ :a :b | a <= b ].
	^ String streamContents: [ :s |
		  sortedKeys withIndexDo: [ :k :i |
			  i > 1 ifTrue: [ s nextPut: $, ].
			  s
				  nextPutAll: k;
				  nextPut: $=;
				  nextPutAll: (types at: k) ].
		  s
			  nextPut: $|;
			  nextPutAll: (aNormSpec at: 'unroll') printString;
			  nextPut: $|;
			  nextPutAll: (aNormSpec at: 'vectorize') printString;
			  nextPut: $|;
			  nextPutAll: (aNormSpec at: 'fastMath') printString;
			  nextPut: $|;
			  nextPutAll: (aNormSpec at: 'branchless') printString ]
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> compareCuratedBytecodes: aByteArray withProfileEntry: profEntry headerInt: headerInt knownSendLiterals: liveKsels [
	"Verify hash, derived header/bytecode fields, aot_target = 'all', and unified known_send_literals subset validity for a matched curated profile entry"

	| reasons expectedHashInt expectedHash profHash profHashInt numLits profTarget |
	reasons := OrderedCollection new.
	expectedHashInt := LLVMAOTEligibility
		                   fnv1a64ForHeaderOop: headerInt
		                   bytecodes: aByteArray.
	expectedHash := self formatHex64: expectedHashInt.
	profHash := profEntry at: 'fnv1a_64' ifAbsent: [ nil ].
	profHashInt := self parseUint64: profHash ifInvalid: [ nil ].
	(profHashInt notNil and: [ profHashInt = expectedHashInt ]) ifFalse: [
		reasons add:
			'fnv1a_64 mismatch (expected ' , expectedHash , ', profile has '
			, profHash printString , ')' ].

	numLits := (headerInt bitShift: -3) bitAnd: 16r7FFF.
	{
		('num_args' -> ((headerInt bitShift: -27) bitAnd: 16rF)).
		('num_temps' -> ((headerInt bitShift: -21) bitAnd: 16r3F)).
		('num_literals' -> numLits).
		('bc_start' -> ((headerInt bitAnd: 16r3FFF8) + 16)).
		('bc_len' -> aByteArray size) } do: [ :pair |
		(profEntry includesKey: pair key) ifTrue: [
			| actual |
			actual := profEntry at: pair key.
			(actual isInteger and: [ actual = pair value ]) ifFalse: [
				reasons add:
					pair key , ' mismatch (expected ' , pair value asString
					, ', profile has ' , actual printString , ')' ] ] ].

	profTarget := self normalizedAotTargetFor: profEntry.
	profTarget = 'all' ifFalse: [
		reasons add:
			'metadata/specialization mismatch: aot_target differs (image=all, profile='
			, profTarget , ')' ].

	self
		validateProfileKnownSendLiterals: profEntry
		againstLive: liveKsels
		numLiterals: numLits
		reasons: reasons.
	^ reasons
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> compareExportedEntry: expEntry withProfileEntry: profEntry headerInt: headerInt [

	| reasons expectedHashInt expectedHash expHashInt profHash profHashInt numLits expTarget profTarget expUnroll profUnroll expSpecs profSpecs |
	reasons := OrderedCollection new.

	expectedHashInt := LLVMAOTEligibility
		                   fnv1a64ForHeaderOop: headerInt
		                   bytecodes: (expEntry at: 'bytecodes').
	expectedHash := self formatHex64: expectedHashInt.
	expHashInt := self parseUint64: (expEntry at: 'fnv1a_64') ifInvalid: [ nil ].
	profHash := profEntry at: 'fnv1a_64' ifAbsent: [ nil ].
	profHashInt := self parseUint64: profHash ifInvalid: [ nil ].
	(profHashInt notNil and: [
		 profHashInt = expectedHashInt and: [ expHashInt = expectedHashInt ] ])
		ifFalse: [
			reasons add:
				'fnv1a_64 mismatch (expected ' , expectedHash , ', profile has '
				, profHash printString , ')' ].

	numLits := (headerInt bitShift: -3) bitAnd: 16r7FFF.
	{
		('num_args' -> ((headerInt bitShift: -27) bitAnd: 16rF)).
		('num_temps' -> ((headerInt bitShift: -21) bitAnd: 16r3F)).
		('num_literals' -> numLits).
		('bc_start' -> ((headerInt bitAnd: 16r3FFF8) + 16)).
		('bc_len' -> (expEntry at: 'bytecodes') size) } do: [ :pair |
		(profEntry includesKey: pair key) ifTrue: [
			| actual |
			actual := profEntry at: pair key.
			(actual isInteger and: [ actual = pair value ]) ifFalse: [
				reasons add:
					pair key , ' mismatch (expected ' , pair value asString
					, ', profile has ' , actual printString , ')' ] ] ].

	expTarget := self normalizedAotTargetFor: expEntry.
	profTarget := self normalizedAotTargetFor: profEntry.
	expTarget = profTarget ifFalse: [
		reasons add:
			'metadata/specialization mismatch: aot_target differs (image='
			, expTarget , ', profile=' , profTarget , ')' ].

	expUnroll := expEntry at: 'aot_unroll' ifAbsent: [ nil ].
	profUnroll := profEntry at: 'aot_unroll' ifAbsent: [ nil ].
	(profUnroll notNil and: [ profUnroll isInteger not ])
		ifTrue: [
			reasons add:
				'metadata/specialization mismatch: aot_unroll must be an integer, got '
				, profUnroll printString ]
		ifFalse: [
			expUnroll = profUnroll ifFalse: [
				reasons add:
					'metadata/specialization mismatch: aot_unroll differs (image='
					, expUnroll printString , ', profile=' , profUnroll printString , ')' ] ].

	#( 'aot_vectorize' 'aot_fast_math' 'aot_branchless' ) do: [ :key |
		| expFlag profFlag |
		expFlag := (expEntry at: key ifAbsent: [ false ]) == true.
		profFlag := profEntry at: key ifAbsent: [ false ].
		(profFlag isKindOf: Boolean)
			ifFalse: [
				reasons add:
					'metadata/specialization mismatch: ' , key , ' must be a boolean, got '
					, profFlag printString ]
			ifTrue: [
				expFlag = profFlag ifFalse: [
					reasons add:
						'metadata/specialization mismatch: ' , key , ' differs (image='
						, expFlag printString , ', profile=' , profFlag printString , ')' ] ] ].

	expSpecs := self normalizedSpecializationsFor: expEntry.
	profSpecs := self normalizedSpecializationsFor: profEntry.
	expSpecs = profSpecs ifFalse: [
		reasons add: 'metadata/specialization mismatch: specializations differ' ].

	self
		validateProfileKnownSendLiterals: profEntry
		againstLive: (expEntry at: 'known_send_literals' ifAbsent: [ #(  ) ])
		numLiterals: numLits
		reasons: reasons.

	^ reasons
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> curatedCheckedCount [

	^ curatedCheckedCount
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> curatedMatchRate [

	curatedCheckedCount = 0 ifTrue: [ ^ 100.0 ].
	^ (curatedMatchedCount * 100.0) / curatedCheckedCount
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> curatedMatchedCount [

	^ curatedMatchedCount
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> drifted [

	^ drifted copy
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> formatHex64: anInteger [

	^ '0x' , (anInteger printStringBase: 16 length: 16 padded: true) asLowercase
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> hexDigitValue: aCharacter [

	| cp |
	cp := aCharacter codePoint.
	(cp >= 48 and: [ cp <= 57 ]) ifTrue: [ ^ cp - 48 ].
	(cp >= 65 and: [ cp <= 70 ]) ifTrue: [ ^ cp - 55 ].
	(cp >= 97 and: [ cp <= 102 ]) ifTrue: [ ^ cp - 87 ].
	^ -1
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> includeCurated [

	^ includeCurated
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> ineligible [

	^ ineligible copy
]

{ #category : 'initialization' }
LLVMAOTProfileAuditor >> initialize [

	super initialize.
	target := #all.
	includeCurated := false.
	matched := OrderedCollection new.
	drifted := OrderedCollection new.
	ineligible := OrderedCollection new.
	unreferenced := OrderedCollection new.
	profileMethodCount := 0.
	curatedCheckedCount := 0.
	curatedMatchedCount := 0.
	pragmaCheckedCount := 0.
	pragmaMatchedCount := 0.
	minMatchRate := 100.0.
	jsonPos := 0.
	jsonSize := 0.
	jsonDepth := 0
]

{ #category : 'testing' }
LLVMAOTProfileAuditor >> isClean [

	^ drifted isEmpty and: [ ineligible isEmpty ]
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> jsonError: aMessage [

	self error: 'Malformed AOT profile JSON: ' , aMessage
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> matchRate [

	| total |
	total := matched size + drifted size.
	total = 0 ifTrue: [ ^ 100.0 ].
	^ (matched size * 100.0) / total
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> matched [

	^ matched copy
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> minMatchRate [

	^ minMatchRate
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> normalizedAotTargetFor: anEntryDict [

	| raw |
	(anEntryDict includesKey: 'aot_target') ifFalse: [ ^ 'all' ].
	raw := anEntryDict at: 'aot_target'.
	raw isString ifFalse: [ ^ '<invalid:' , raw printString , '>' ].
	^ raw asString
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> validateProfileKnownSendLiterals: profEntry againstLive: liveKsels numLiterals: numLits reasons: reasons [
	"Unified M7 known_send_literals audit rule across pragma and curated paths:
	- Key absent from profile entry -> compatible (pre-M7 profiles pass);
	- Key present with nil or malformed shape -> drift ('malformed known_send_literals');
	- Key present and valid -> every (idx, selector) pair in the profile entry must be present in liveKsels (subset check so multi-image intersections pass while stale/wrong selectors drift)."

	| raw validated liveSet |
	(profEntry includesKey: 'known_send_literals') ifFalse: [ ^ self ].
	raw := profEntry at: 'known_send_literals'.
	validated := raw ifNotNil: [
		             LLVMAOTProfileExporter
			             validateKnownSendLiterals: raw
			             numLiterals: numLits ].
	validated ifNil: [
		reasons add: 'metadata/specialization mismatch: malformed known_send_literals'.
		^ self ].
	liveSet := ((liveKsels ifNil: [ #(  ) ]) collect: [ :pair | pair first -> pair second ]) asSet.
	(validated allSatisfy: [ :pair | liveSet includes: pair first -> pair second ]) ifFalse: [
		reasons add: 'metadata/specialization mismatch: known_send_literals drift' ]
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> normalizedSpecializationsFor: anEntryDict [
	"A specialization without fastMath inherits aot_fast_math of its entry"

	| rawSpecs normalized |
	rawSpecs := anEntryDict at: 'specializations' ifAbsent: [ nil ].
	rawSpecs ifNil: [ ^ #(  ) ].
	(rawSpecs isCollection and: [ rawSpecs isSequenceable and: [ rawSpecs isString not ] ]) ifFalse: [
		^ #invalidSpecializations ].
	normalized := OrderedCollection new: rawSpecs size.
	rawSpecs do: [ :spec |
		| rawTypes typesCopy unrollVal norm |
		spec isDictionary ifFalse: [ ^ #invalidSpecializations ].
		rawTypes := spec at: 'types' ifAbsent: [ nil ].
		rawTypes isDictionary ifFalse: [ ^ #invalidSpecializations ].
		typesCopy := Dictionary new: rawTypes size.
		rawTypes keysAndValuesDo: [ :k :v |
			(k isString and: [ v isString ]) ifFalse: [
				^ #invalidSpecializations ].
			typesCopy at: k asString put: v asString ].
		unrollVal := spec at: 'unroll' ifAbsent: [ nil ].
		(unrollVal notNil and: [ unrollVal isInteger not ]) ifTrue: [
			^ #invalidSpecializations ].
		norm := Dictionary new
			        at: 'types' put: typesCopy;
			        at: 'unroll' put: unrollVal;
			        at: 'vectorize' put: (spec at: 'vectorize' ifAbsent: [ false ]);
			        at: 'fastMath' put: (spec
					         at: 'fastMath'
					         ifAbsent: [ (anEntryDict at: 'aot_fast_math' ifAbsent: [ false ]) == true ]);
			        at: 'branchless' put: (spec at: 'branchless' ifAbsent: [ false ]);
			        yourself.
		#( 'vectorize' 'fastMath' 'branchless' ) do: [ :key |
			((norm at: key) isKindOf: Boolean) ifFalse: [ ^ #invalidSpecializations ] ].
		normalized add: norm ].
	^ (normalized asArray sorted: [ :a :b |
		   (self canonicalSpecSortKeyFor: a) <= (self canonicalSpecSortKeyFor: b) ])
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseFourHexDigits [

	| val |
	jsonPos + 3 > jsonSize ifTrue: [
		self jsonError: 'Truncated \uXXXX escape at position ' , jsonPos asString ].
	val := 0.
	4 timesRepeat: [
		| d |
		d := self hexDigitValue: (jsonSource at: jsonPos).
		d < 0 ifTrue: [
			self jsonError:
				'Invalid hex digit in \uXXXX escape at position ' , jsonPos asString ].
		val := (val bitShift: 4) + d.
		jsonPos := jsonPos + 1 ].
	^ val
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseUint64: aValue [

	^ self parseUint64: aValue ifInvalid: [
		  self error:
			  'Expected 0x-prefixed hex string or 64-bit unsigned integer, got '
			  , aValue printString ]
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseUint64: aValue ifInvalid: aBlock [

	| val |
	aValue isInteger ifTrue: [
		(aValue >= 0 and: [ aValue <= 16rFFFFFFFFFFFFFFFF ]) ifTrue: [
			^ aValue ].
		^ aBlock value ].
	aValue isString ifFalse: [ ^ aBlock value ].
	(aValue size >= 3 and: [
		 (aValue at: 1) = $0 and: [
			 (aValue at: 2) = $x or: [ (aValue at: 2) = $X ] ] ])
		ifFalse: [ ^ aBlock value ].
	val := 0.
	3 to: aValue size do: [ :i |
		| d |
		d := self hexDigitValue: (aValue at: i).
		d < 0 ifTrue: [ ^ aBlock value ].
		val := (val bitShift: 4) + d.
		val > 16rFFFFFFFFFFFFFFFF ifTrue: [ ^ aBlock value ] ].
	^ val
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONArray [

	| arr |
	jsonDepth >= self class maxJSONNestingDepth ifTrue: [
		self jsonError: 'Nesting depth exceeded' ].
	jsonDepth := jsonDepth + 1.
	jsonPos := jsonPos + 1. "consume $["
	self skipJSONWhitespace.
	arr := OrderedCollection new.
	(jsonPos <= jsonSize and: [ (jsonSource at: jsonPos) = $] ]) ifTrue: [
		jsonPos := jsonPos + 1.
		jsonDepth := jsonDepth - 1.
		^ arr ].
	[ true ] whileTrue: [
		| ch |
		arr add: self parseJSONValue.
		self skipJSONWhitespace.
		jsonPos > jsonSize ifTrue: [
			self jsonError: 'Unterminated array' ].
		ch := jsonSource at: jsonPos.
		ch = $] ifTrue: [
			jsonPos := jsonPos + 1.
			jsonDepth := jsonDepth - 1.
			^ arr ].
		ch = $, ifFalse: [
			self jsonError:
				'Expected , or ] in array at position ' , jsonPos asString ].
		jsonPos := jsonPos + 1 ]
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONLiteral: aLiteral value: aValue [

	| endPos |
	endPos := jsonPos + aLiteral size - 1.
	endPos > jsonSize ifTrue: [
		self jsonError: 'Unexpected end of input while reading ' , aLiteral ].
	1 to: aLiteral size do: [ :i |
		(jsonSource at: jsonPos + i - 1) = (aLiteral at: i) ifFalse: [
			self jsonError:
				'Invalid token at position ' , jsonPos asString , ' (expected ' , aLiteral , ')' ] ].
	jsonPos := endPos + 1.
	^ aValue
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONNumber [

	| startPos neg intStart intEnd intVal ch isFloat fracStart fracEnd hasExp expNeg expMag hasNonZero firstNonZeroPos expVal effectiveExp normalized |
	startPos := jsonPos.
	neg := false.
	(jsonSource at: jsonPos) = $- ifTrue: [
		neg := true.
		jsonPos := jsonPos + 1 ].
	jsonPos > jsonSize ifTrue: [
		self jsonError: 'Unexpected end of input in number at position ' , startPos asString ].
	ch := jsonSource at: jsonPos.
	(ch >= $0 and: [ ch <= $9 ]) ifFalse: [
		self jsonError: 'Invalid number at position ' , startPos asString ].

	intStart := jsonPos.
	intVal := 0.
	hasNonZero := false.
	firstNonZeroPos := 0.
	ch = $0
		ifTrue: [
			jsonPos := jsonPos + 1.
			(jsonPos <= jsonSize and: [
				 | nextCh |
				 nextCh := jsonSource at: jsonPos.
				 nextCh >= $0 and: [ nextCh <= $9 ] ]) ifTrue: [
				self jsonError:
					'Leading zero not permitted in JSON number at position ' , startPos asString ] ]
		ifFalse: [
			hasNonZero := true.
			firstNonZeroPos := 1.
			[ jsonPos <= jsonSize and: [
				  ch := jsonSource at: jsonPos.
				  ch >= $0 and: [ ch <= $9 ] ] ] whileTrue: [
				intVal := intVal * 10 + (ch codePoint - 48).
				jsonPos := jsonPos + 1 ] ].
	intEnd := jsonPos - 1.

	isFloat := false.
	fracStart := nil.
	fracEnd := nil.
	(jsonPos <= jsonSize and: [ (jsonSource at: jsonPos) = $. ]) ifTrue: [
		| fracDigits |
		isFloat := true.
		jsonPos := jsonPos + 1.
		fracStart := jsonPos.
		fracDigits := 0.
		[ jsonPos <= jsonSize and: [
			  ch := jsonSource at: jsonPos.
			  ch >= $0 and: [ ch <= $9 ] ] ] whileTrue: [
			fracDigits := fracDigits + 1.
			(hasNonZero not and: [ ch ~= $0 ]) ifTrue: [
				hasNonZero := true.
				firstNonZeroPos := fracDigits negated ].
			jsonPos := jsonPos + 1 ].
		fracDigits = 0 ifTrue: [
			self jsonError:
				'Expected digit after decimal point at position ' , jsonPos asString ].
		fracEnd := jsonPos - 1 ].

	hasExp := false.
	expNeg := false.
	expMag := 0.
	(jsonPos <= jsonSize and: [
		 ch := jsonSource at: jsonPos.
		 ch = $e or: [ ch = $E ] ]) ifTrue: [
		| expDigits |
		isFloat := true.
		hasExp := true.
		jsonPos := jsonPos + 1.
		(jsonPos <= jsonSize and: [
			 ch := jsonSource at: jsonPos.
			 ch = $+ or: [ ch = $- ] ]) ifTrue: [
			expNeg := ch = $-.
			jsonPos := jsonPos + 1 ].
		expDigits := 0.
		[ jsonPos <= jsonSize and: [
			  ch := jsonSource at: jsonPos.
			  ch >= $0 and: [ ch <= $9 ] ] ] whileTrue: [
			expDigits := expDigits + 1.
			expMag < 10000000 ifTrue: [
				expMag := expMag * 10 + (ch codePoint - 48) ].
			jsonPos := jsonPos + 1 ].
		expDigits = 0 ifTrue: [
			self jsonError:
				'Expected digit in exponent at position ' , jsonPos asString ] ].

	isFloat ifFalse: [
		^ neg
			  ifTrue: [ intVal negated ]
			  ifFalse: [ intVal ] ].

	hasNonZero ifFalse: [
		^ neg
			  ifTrue: [ Float negativeZero ]
			  ifFalse: [ 0.0 ] ].

	expVal := expNeg
		          ifTrue: [ expMag negated ]
		          ifFalse: [ expMag ].
	effectiveExp := expVal + (firstNonZeroPos > 0
			                 ifTrue: [ intEnd - intStart ]
			                 ifFalse: [ firstNonZeroPos ]).
	effectiveExp > 400 ifTrue: [
		^ neg
			  ifTrue: [ Float negativeInfinity ]
			  ifFalse: [ Float infinity ] ].
	effectiveExp < -400 ifTrue: [
		^ neg
			  ifTrue: [ Float negativeZero ]
			  ifFalse: [ 0.0 ] ].

	normalized := String streamContents: [ :s |
		              neg ifTrue: [ s nextPut: $- ].
		              (expVal > 400 or: [ expVal < -400 ])
			              ifTrue: [
				              | sigDigits |
				              sigDigits := String streamContents: [ :ds |
					                           intStart to: intEnd do: [ :i |
						                           ds nextPut: (jsonSource at: i) ].
					                           fracStart ifNotNil: [
						                           fracStart to: fracEnd do: [ :i |
							                           ds nextPut: (jsonSource at: i) ] ] ].
				              sigDigits := sigDigits
					                           copyFrom: (sigDigits findFirst: [ :c | c ~= $0 ])
					                           to: sigDigits size.
				              s nextPut: sigDigits first.
				              sigDigits size > 1 ifTrue: [
					              s
						              nextPut: $.;
						              nextPutAll: (sigDigits copyFrom: 2 to: sigDigits size) ].
				              effectiveExp ~= 0 ifTrue: [
					              s
						              nextPut: $e;
						              print: effectiveExp ] ]
			              ifFalse: [
				              s nextPutAll: (jsonSource copyFrom: intStart to: intEnd).
				              fracStart ifNotNil: [
					              s
						              nextPut: $.;
						              nextPutAll: (jsonSource copyFrom: fracStart to: fracEnd) ].
				              hasExp ifTrue: [
					              s
						              nextPut: $e;
						              print: expVal ] ] ].
	^ Float readFrom: normalized readStream
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONObject [

	| dict |
	jsonDepth >= self class maxJSONNestingDepth ifTrue: [
		self jsonError: 'Nesting depth exceeded' ].
	jsonDepth := jsonDepth + 1.
	jsonPos := jsonPos + 1. "consume ${"
	self skipJSONWhitespace.
	dict := Dictionary new.
	(jsonPos <= jsonSize and: [ (jsonSource at: jsonPos) = $} ]) ifTrue: [
		jsonPos := jsonPos + 1.
		jsonDepth := jsonDepth - 1.
		^ dict ].
	[ true ] whileTrue: [
		| key val ch |
		self skipJSONWhitespace.
		(jsonPos <= jsonSize and: [ (jsonSource at: jsonPos) = $" ]) ifFalse: [
			self jsonError:
				'Expected string key in object at position ' , jsonPos asString ].
		key := self parseJSONStringLiteral.
		self skipJSONWhitespace.
		(jsonPos <= jsonSize and: [ (jsonSource at: jsonPos) = $: ]) ifFalse: [
			self jsonError:
				'Expected : after object key at position ' , jsonPos asString ].
		jsonPos := jsonPos + 1.
		val := self parseJSONValue.
		dict at: key put: val.
		self skipJSONWhitespace.
		jsonPos > jsonSize ifTrue: [
			self jsonError: 'Unterminated object' ].
		ch := jsonSource at: jsonPos.
		ch = $} ifTrue: [
			jsonPos := jsonPos + 1.
			jsonDepth := jsonDepth - 1.
			^ dict ].
		ch = $, ifFalse: [
			self jsonError:
				'Expected , or } in object at position ' , jsonPos asString ].
		jsonPos := jsonPos + 1 ]
]

{ #category : 'parsing' }
LLVMAOTProfileAuditor >> parseJSONString: aJSONString [

	| result |
	aJSONString isString ifFalse: [
		self jsonError: 'Expected JSON string, got ' , aJSONString printString ].
	jsonSource := aJSONString.
	jsonPos := 1.
	jsonSize := aJSONString size.
	jsonDepth := 0.
	^ [
		self skipJSONWhitespace.
		jsonPos > jsonSize ifTrue: [ self jsonError: 'Empty JSON input' ].
		result := self parseJSONValue.
		self skipJSONWhitespace.
		jsonPos <= jsonSize ifTrue: [
			self jsonError:
				'Unexpected trailing content at position ' , jsonPos asString ].
		result ]
		ensure: [
			jsonSource := nil.
			jsonPos := 0.
			jsonSize := 0.
			jsonDepth := 0 ]
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONStringLiteral [

	jsonPos := jsonPos + 1. "consume opening $"
	^ String streamContents: [ :s |
		  | closed |
		  closed := false.
		  [ closed not and: [ jsonPos <= jsonSize ] ] whileTrue: [
			  | ch |
			  ch := jsonSource at: jsonPos.
			  jsonPos := jsonPos + 1.
			  ch = $"
				  ifTrue: [ closed := true ]
				  ifFalse: [
					  ch = $\
						  ifTrue: [ self parseJSONEscapeOn: s ]
						  ifFalse: [
							  ch codePoint < 32 ifTrue: [
								  self jsonError:
									  'Unescaped control character in string at position '
									  , (jsonPos - 1) asString ].
							  s nextPut: ch ] ] ].
		  closed ifFalse: [ self jsonError: 'Unterminated string literal' ] ]
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONEscapeOn: aStream [

	| esc |
	jsonPos > jsonSize ifTrue: [
		self jsonError: 'Unterminated escape sequence in string' ].
	esc := jsonSource at: jsonPos.
	jsonPos := jsonPos + 1.
	esc = $" ifTrue: [ aStream nextPut: $". ^ self ].
	esc = $\ ifTrue: [ aStream nextPut: $\. ^ self ].
	esc = $/ ifTrue: [ aStream nextPut: $/. ^ self ].
	esc = $b ifTrue: [ aStream nextPut: (Character codePoint: 8). ^ self ].
	esc = $f ifTrue: [ aStream nextPut: (Character codePoint: 12). ^ self ].
	esc = $n ifTrue: [ aStream nextPut: Character lf. ^ self ].
	esc = $r ifTrue: [ aStream nextPut: Character cr. ^ self ].
	esc = $t ifTrue: [ aStream nextPut: Character tab. ^ self ].
	esc = $u ifTrue: [ ^ self parseJSONUnicodeEscapeOn: aStream ].
	self jsonError:
		'Invalid escape sequence \' , esc asString , ' at position '
		, (jsonPos - 1) asString
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONUnicodeEscapeOn: aStream [

	| codeUnit |
	codeUnit := self parseFourHexDigits.
	(codeUnit >= 16rD800 and: [ codeUnit <= 16rDBFF ]) ifTrue: [
		| low cp |
		(jsonPos + 1 <= jsonSize and: [
			 (jsonSource at: jsonPos) = $\ and: [ (jsonSource at: jsonPos + 1) = $u ] ])
			ifFalse: [
				self jsonError:
					'High surrogate without following \uXXXX low surrogate at position '
					, jsonPos asString ].
		jsonPos := jsonPos + 2.
		low := self parseFourHexDigits.
		(low >= 16rDC00 and: [ low <= 16rDFFF ]) ifFalse: [
			self jsonError:
				'Invalid UTF-16 low surrogate at position ' , jsonPos asString ].
		cp := 16r10000 + ((codeUnit - 16rD800) bitShift: 10) + (low - 16rDC00).
		aStream nextPut: (Character codePoint: cp).
		^ self ].
	(codeUnit >= 16rDC00 and: [ codeUnit <= 16rDFFF ]) ifTrue: [
		self jsonError:
			'Unexpected lone UTF-16 low surrogate at position ' , jsonPos asString ].
	aStream nextPut: (Character codePoint: codeUnit)
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> parseJSONValue [

	| ch |
	self skipJSONWhitespace.
	jsonPos > jsonSize ifTrue: [
		self jsonError: 'Unexpected end of JSON input' ].
	ch := jsonSource at: jsonPos.
	ch = ${ ifTrue: [ ^ self parseJSONObject ].
	ch = $[ ifTrue: [ ^ self parseJSONArray ].
	ch = $" ifTrue: [ ^ self parseJSONStringLiteral ].
	ch = $t ifTrue: [ ^ self parseJSONLiteral: 'true' value: true ].
	ch = $f ifTrue: [ ^ self parseJSONLiteral: 'false' value: false ].
	ch = $n ifTrue: [ ^ self parseJSONLiteral: 'null' value: nil ].
	(ch = $- or: [ ch >= $0 and: [ ch <= $9 ] ]) ifTrue: [
		^ self parseJSONNumber ].
	self jsonError:
		'Unexpected character ' , ch printString , ' at position '
		, jsonPos asString
]

{ #category : 'testing' }
LLVMAOTProfileAuditor >> passesMinMatchRate [

	^ self passesMinMatchRate: (minMatchRate ifNil: [ 100.0 ])
]

{ #category : 'testing' }
LLVMAOTProfileAuditor >> passesMinMatchRate: aThresholdPercent [
	"Answer true when there are 0 ineligible pragma methods, 0 duplicate profile entries, all checked pragma methods match (pragmaMatchedCount = pragmaCheckedCount), and when curated auditing was requested, at least one curated method was checked and curatedMatchRate >= aThresholdPercent."

	| hasDupEntries |
	ineligible isEmpty ifFalse: [ ^ false ].
	hasDupEntries := drifted anySatisfy: [ :d |
		                 (d at: 'reason' ifAbsent: [ '' ]) = 'duplicate entry in profile' ].
	hasDupEntries ifTrue: [ ^ false ].
	pragmaMatchedCount = pragmaCheckedCount ifFalse: [ ^ false ].
	includeCurated == true ifTrue: [
		curatedCheckedCount = 0 ifTrue: [ ^ false ].
		^ self curatedMatchRate >= aThresholdPercent ].
	^ self matchRate >= aThresholdPercent
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> pragmaCheckedCount [

	^ pragmaCheckedCount
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> pragmaMatchRate [

	pragmaCheckedCount = 0 ifTrue: [ ^ 100.0 ].
	^ (pragmaMatchedCount * 100.0) / pragmaCheckedCount
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> pragmaMatchedCount [

	^ pragmaMatchedCount
]

{ #category : 'printing' }
LLVMAOTProfileAuditor >> printOn: aStream [

	super printOn: aStream.
	aStream
		nextPut: $(;
		nextPutAll: (self isClean
				 ifTrue: [ 'clean' ]
				 ifFalse: [ 'DRIFTED' ]);
		nextPutAll: ', target=';
		nextPutAll: target asString;
		nextPutAll: ', matched=';
		print: matched size;
		nextPutAll: ', drifted=';
		print: drifted size;
		nextPutAll: ', ineligible=';
		print: ineligible size;
		nextPutAll: ', unreferenced=';
		print: unreferenced size;
		nextPutAll: ', matchRate=';
		nextPutAll: (self matchRate printShowingDecimalPlaces: 1);
		nextPutAll: '%)'
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> profileEntryKeyFor: profEntry [

	| headerVal headerInt headerHex rawBC bcBytes |
	profEntry isDictionary ifFalse: [
		self error: 'AOT profile JSON method entry must be an object' ].
	headerVal := profEntry at: 'header_oop' ifAbsent: [
		             self error: 'AOT profile JSON method entry missing "header_oop"' ].
	headerInt := self parseUint64: headerVal.
	headerHex := self formatHex64: headerInt.
	rawBC := profEntry at: 'bytecodes' ifAbsent: [
		         self error: 'AOT profile JSON method entry missing "bytecodes"' ].
	(rawBC isCollection and: [ rawBC isSequenceable and: [ rawBC isString not ] ]) ifFalse: [
		self error: 'AOT profile JSON method entry "bytecodes" must be an array' ].
	bcBytes := ByteArray new: rawBC size.
	1 to: rawBC size do: [ :i |
		| b |
		b := rawBC at: i.
		(b isInteger and: [ b >= 0 and: [ b <= 255 ] ]) ifFalse: [
			self error:
				'AOT profile JSON bytecode element must be an integer 0..255, got '
				, b printString ].
		bcBytes at: i put: b ].
	^ headerHex -> bcBytes
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> profileMethodCount [

	^ profileMethodCount
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> readProfileFileNamed: aFilePath [

	| ref |
	ref := aFilePath asFileReference.
	ref exists ifFalse: [
		self error: 'AOT profile file not found: ' , aFilePath asString ].
	^ ref contents
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> skipJSONWhitespace [

	[ jsonPos <= jsonSize ] whileTrue: [
		| cp |
		cp := (jsonSource at: jsonPos) codePoint.
		(cp = 32 or: [ cp = 9 or: [ cp = 10 or: [ cp = 13 ] ] ])
			ifTrue: [ jsonPos := jsonPos + 1 ]
			ifFalse: [ ^ self ] ]
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> target [

	^ target
]

{ #category : 'accessing' }
LLVMAOTProfileAuditor >> unreferenced [

	^ unreferenced copy
]

{ #category : 'private' }
LLVMAOTProfileAuditor >> validateTarget: aTargetSymbol [

	(LLVMAOTPragmaPlugin validTargets includes: aTargetSymbol) ifFalse: [
		self error:
			'Invalid AOT audit target: expected #all, #native, or #wasm, got '
			, aTargetSymbol printString ]
]

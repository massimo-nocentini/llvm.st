"
I test `LLVMAOTProfileAuditor` and the `LLVMCompiler` AOT profile audit convenience APIs, including clean round-trips, post-`<llvmInlineSelf:>` helper-edit drift, specialization/loop-hint drift, ineligible method reporting, unreferenced entries, and strict JSON parsing error handling.
"
Class {
	#name : 'LLVMAOTProfileAuditorTest',
	#superclass : 'TestCase',
	#instVars : [
		'previouslyInstalledPlugins',
		'temporaryGlobalClasses',
		'temporaryFiles'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'helpers' }
LLVMAOTProfileAuditorTest >> newNamedSubclassOf: aSuperclass named: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMAOTProfileAuditorTest >> removeTemporaryPackageIfEmpty [

	| org pkg |
	org := (Smalltalk globals
		        at: #PackageOrganizer
		        ifAbsent: [ Smalltalk globals at: #RPackageOrganizer ifAbsent: [ nil ] ])
		       ifNotNil: [ :cls | cls default ].
	org ifNil: [ ^ self ].
	pkg := org packageNamed: 'LLVM-Compiler-Tests-Temp' ifAbsent: [ nil ].
	(pkg notNil and: [ pkg isEmpty ]) ifTrue: [ org removePackage: pkg ]
]

{ #category : 'running' }
LLVMAOTProfileAuditorTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	temporaryGlobalClasses := OrderedCollection new.
	temporaryFiles := OrderedCollection new
]

{ #category : 'running' }
LLVMAOTProfileAuditorTest >> tearDown [

	temporaryFiles ifNotNil: [
		temporaryFiles do: [ :ref | ref ensureDelete ] ].
	temporaryFiles := nil.
	temporaryGlobalClasses ifNotNil: [
		temporaryGlobalClasses reverseDo: [ :cls |
			(Smalltalk globals at: cls name ifAbsent: [ nil ]) == cls ifTrue: [
				cls removeFromSystem ] ] ].
	temporaryGlobalClasses := nil.
	self removeTemporaryPackageIfEmpty.
	LLVMCompiler uninstall.
	previouslyInstalledPlugins ifNotNil: [
		previouslyInstalledPlugins do: #install ].
	previouslyInstalledPlugins := nil.
	super tearDown
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testCleanRoundTripUnreferencedAndFacadeAPIs [
	"Exporting <llvmAot> methods and auditing via LLVMAOTProfileAuditor and LLVMCompiler facade gives 100% clean match, ignoring sources/aliases/id and reporting extra profile entries as unreferenced"

	| cls methods exporter json fileRef auditor sysAuditor wasmAuditor emptyAuditor |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditRoundTripFixture.
	cls compile: 'addOne: x
	<llvmAot>
	^ x + 1'.
	cls compile: 'nativeLoop: a
	<llvmAot: #native>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	cls compile: '\\ other
	<llvmAot: #wasm>
	^ other + 2'.

	methods := { cls >> #addOne:. cls >> #nativeLoop:. cls >> #'\\' }.
	exporter := LLVMAOTProfileExporter forMethods: methods target: #all sourceTag: 'release-v1'.
	json := exporter toJSONString.

	"Direct JSON audit against explicit methods (sourceTag differs: 'release-v1' vs 'audit')"
	auditor := LLVMAOTProfileAuditor auditJSONString: json methods: methods target: #all.
	self assert: auditor isClean.
	self assert: auditor matchRate equals: 100.0.
	self assert: auditor matched size equals: 3.
	self assert: auditor drifted isEmpty.
	self assert: auditor ineligible isEmpty.
	self assert: auditor unreferenced isEmpty.
	self assert: (auditor printString includesSubstring: 'clean').
	self assert: (auditor printString includesSubstring: '100.0%').

	"Auditing only a subset of methods reports the remaining profile entries as unreferenced while staying clean"
	wasmAuditor := LLVMAOTProfileAuditor
		               auditJSONString: json
		               methods: methods
		               target: #wasm.
	self assert: wasmAuditor isClean.
	self assert: wasmAuditor matchRate equals: 100.0.
	self assert: wasmAuditor matched size equals: 2.
	self assert: wasmAuditor unreferenced size equals: 1.
	self assert: ((wasmAuditor unreferenced first at: 'name') includesSubstring: 'nativeLoop:').

	"File round-trip via LLVMCompiler facade (system-wide export + audit)"
	fileRef := FileLocator temp / ('llvm_aot_audit_test_' , 100000 atRandom asString , '.json').
	temporaryFiles add: fileRef.
	LLVMCompiler exportAOTProfileTo: fileRef fullName.

	sysAuditor := LLVMCompiler auditAOTProfileFile: fileRef fullName.
	self assert: sysAuditor isClean.
	self assert: sysAuditor matchRate equals: 100.0.
	self assert: sysAuditor matched size >= 3.

	sysAuditor := LLVMCompiler auditAOTProfileFile: fileRef fullName forTarget: #native.
	self assert: sysAuditor isClean.
	self assert: sysAuditor matchRate equals: 100.0.

	sysAuditor := LLVMCompiler auditAOTProfileJSON: fileRef contents forTarget: #wasm.
	self assert: sysAuditor isClean.
	self assert: sysAuditor matchRate equals: 100.0.

	"0 eligible methods -> matchRate = 100.0 and clean"
	emptyAuditor := LLVMAOTProfileAuditor
		                auditJSONString: json
		                methods: #(  )
		                target: #all.
	self assert: emptyAuditor isClean.
	self assert: emptyAuditor matchRate equals: 100.0.
	self assert: emptyAuditor matched isEmpty.
	self assert: emptyAuditor unreferenced size equals: 3
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testDuplicateEntriesStrictTypesAndDerivedFields [
	"Verify duplicate profile entries are flagged as drift, float/non-boolean hint types are rejected, integer header_oop and fnv1a_64 values are normalized, and derived header/bytecode fields are checked when present"

	| cls cm exporter entry json dupJSON auditor floatUnrollJSON badVecJSON intHeaderJSON headerInt hashInt unpaddedHash minimalJSON tamperedDerivedJSON |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditStrictFixture.
	cls compile: 'loopSum: a
	<llvmAot>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	cls compile: 'typedLoop: a
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.

	cm := cls >> #loopSum:.
	exporter := LLVMAOTProfileExporter
		            forMethods: { cm }
		            target: #all
		            sourceTag: 'strict-test'.
	entry := exporter entries first.
	json := exporter toJSONString.

	"1. Duplicate (header_oop, bytecodes) entries in profile JSON are flagged as drift, not filed silently as unreferenced"
	dupJSON := '{"format_version": 1, "methods": ['
	           , (self jsonEntryStringFrom: entry) , ', '
	           , (self jsonEntryStringFrom: entry) , ']}'.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: dupJSON
		           methods: { cm }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor matched size equals: 1.
	self assert: auditor drifted size equals: 1.
	self assert: auditor unreferenced isEmpty.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'duplicate entry in profile').

	"Duplicate unreferenced entries are also flagged as drift"
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: dupJSON
		           methods: #(  )
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: auditor unreferenced size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'duplicate entry in profile').

	"2. Reject float 4.0 for top-level aot_unroll and non-boolean values ('true', 1) for aot_vectorize"
	floatUnrollJSON := json copyReplaceAll: '"aot_unroll": 4' with: '"aot_unroll": 4.0'.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: floatUnrollJSON
		           methods: { cm }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'aot_unroll must be an integer').

	#( '"true"' '1' 'null' ) do: [ :badVec |
		badVecJSON := json copyReplaceAll: '"aot_vectorize": true' with: '"aot_vectorize": ' , badVec.
		auditor := LLVMAOTProfileAuditor
			           auditJSONString: badVecJSON
			           methods: { cm }
			           target: #all.
		self deny: auditor isClean.
		self assert: auditor drifted size equals: 1.
		self assert: ((auditor drifted first at: 'reason') includesSubstring: 'aot_vectorize must be a boolean') ].

	"Also reject float unroll and non-boolean vectorize inside specializations"
	exporter := LLVMAOTProfileExporter
		            forMethods: { cls >> #typedLoop: }
		            target: #all
		            sourceTag: 'strict-spec'.
	json := exporter toJSONString.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: (json copyReplaceAll: '"unroll": 4' with: '"unroll": 4.0')
		           methods: { cls >> #typedLoop: }
		           target: #all.
	self deny: auditor isClean.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'specializations differ').

	#( '"true"' '1' ) do: [ :badVec |
		auditor := LLVMAOTProfileAuditor
			           auditJSONString: (json copyReplaceAll: '"vectorize": true' with: '"vectorize": ' , badVec)
			           methods: { cls >> #typedLoop: }
			           target: #all.
		self deny: auditor isClean.
		self assert: ((auditor drifted first at: 'reason') includesSubstring: 'specializations differ') ].

	"3. Accept integer header_oop, integer fnv1a_64, and unpadded hex fnv1a_64"
	headerInt := ((cm header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 1.
	hashInt := (LLVMCompiler aotEligibilityFor: cm) contentHash.
	unpaddedHash := '0x' , (hashInt printStringBase: 16) asLowercase.
	intHeaderJSON := String streamContents: [ :s |
		                 s
			                 nextPutAll: '{"format_version": 1, "methods": [{';
			                 nextPutAll: '"header_oop": '; print: headerInt;
			                 nextPutAll: ', "fnv1a_64": '; print: hashInt;
			                 nextPutAll: ', "aot_unroll": 4, "aot_vectorize": true, "bytecodes": [';
			                 nextPutAll: (', ' join: ((entry at: 'bytecodes') asArray collect: #asString));
			                 nextPutAll: ']}]}' ].
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: intHeaderJSON
		           methods: { cm }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matched size equals: 1.

	minimalJSON := String streamContents: [ :s |
		               s
			               nextPutAll: '{"format_version": 1, "methods": [{';
			               nextPutAll: '"header_oop": "0x'; nextPutAll: (headerInt printStringBase: 16) asUppercase;
			               nextPutAll: '", "fnv1a_64": "'; nextPutAll: unpaddedHash;
			               nextPutAll: '", "aot_unroll": 4, "aot_vectorize": true, "bytecodes": [';
			               nextPutAll: (', ' join: ((entry at: 'bytecodes') asArray collect: #asString));
			               nextPutAll: ']}]}' ].
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: minimalJSON
		           methods: { cm }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matched size equals: 1.

	"4. Verify derived fields (num_args, num_temps, num_literals, bc_start, bc_len) match when present"
	exporter := LLVMAOTProfileExporter
		            forMethods: { cm }
		            target: #all
		            sourceTag: 'derived-test'.
	json := exporter toJSONString.
	#( 'num_args' 'num_temps' 'num_literals' 'bc_start' 'bc_len' ) do: [ :field |
		| origVal |
		origVal := entry at: field.
		tamperedDerivedJSON := json
			                       copyReplaceAll: '"' , field , '": ' , origVal asString
			                       with: '"' , field , '": ' , (origVal + 1) asString.
		auditor := LLVMAOTProfileAuditor
			           auditJSONString: tamperedDerivedJSON
			           methods: { cm }
			           target: #all.
		self deny: auditor isClean.
		self assert: auditor drifted size equals: 1.
		self assert: ((auditor drifted first at: 'reason') includesSubstring: field , ' mismatch') ]
]

{ #category : 'helpers' }
LLVMAOTProfileAuditorTest >> jsonEntryStringFrom: anEntryDict [

	| exporter json startIdx endIdx |
	exporter := LLVMAOTProfileExporter new.
	json := String streamContents: [ :s |
		        exporter
			        writeEntry: anEntryDict
			        on: s ].
	startIdx := json indexOf: ${.
	endIdx := json lastIndexOf: $}.
	^ json copyFrom: startIdx to: endIdx
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testIneligibleMethodsReported [
	"Methods carrying <llvmAot> that exceed 512 bytes or carry a primitive are recorded in ineligible and mark the audit not clean"

	| cls bigSource cmBig cmPrim cmGood exporter json auditor onlyIneligibleAuditor |
	"Leave plugins uninstalled so we can install a <primitive: 1> + <llvmAot> method simulating an existing image method"
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditIneligibleFixture.

	bigSource := String streamContents: [ :s |
		             s
			             nextPutAll: 'tooLarge: x'; cr;
			             tab; nextPutAll: '<llvmAot>'; cr;
			             tab; nextPutAll: '| acc |'; cr;
			             tab; nextPutAll: 'acc := x.'; cr.
		             1 to: 180 do: [ :i |
			             s tab; nextPutAll: 'acc := acc + '; print: i; nextPutAll: '.'; cr ].
		             s tab; nextPutAll: '^ acc' ].
	cls compile: bigSource.
	cls compile: 'primMethod: x
	<primitive: 1>
	<llvmAot>
	^ x + 1'.
	cls compile: 'smallGood: x
	<llvmAot>
	^ x + 1'.

	cmBig := cls >> #tooLarge:.
	cmPrim := cls >> #primMethod:.
	cmGood := cls >> #smallGood:.
	self assert: (LLVMCompiler aotEligibilityFor: cmBig) bytecodeSize > 512.

	exporter := LLVMAOTProfileExporter
		            forMethods: { cmBig. cmPrim. cmGood }
		            target: #all
		            sourceTag: 'inelig-test'.
	self assert: exporter entries size equals: 1.
	self assert: exporter skipped size equals: 2.
	json := exporter toJSONString.

	auditor := LLVMAOTProfileAuditor
		           auditJSONString: json
		           methods: { cmBig. cmPrim. cmGood }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor matched size equals: 1.
	self assert: auditor drifted isEmpty.
	self assert: auditor ineligible size equals: 2.
	self assert: auditor matchRate equals: 100.0.
	self assert: (auditor ineligible anySatisfy: [ :entry |
			 (entry at: 'method') == cmBig and: [
				 (entry at: 'reason') includesSubstring: '512' ] ]).
	self assert: (auditor ineligible anySatisfy: [ :entry |
			 (entry at: 'method') == cmPrim and: [
				 (entry at: 'reason') includesSubstring: 'primitive' ] ]).

	"Auditing only an ineligible method: 0 eligible methods -> matchRate = 100.0, isClean = false"
	onlyIneligibleAuditor := LLVMAOTProfileAuditor
		                         auditJSONString: '{"format_version": 1, "methods": []}'
		                         methods: { cmBig }
		                         target: #all.
	self deny: onlyIneligibleAuditor isClean.
	self assert: onlyIneligibleAuditor matchRate equals: 100.0.
	self assert: onlyIneligibleAuditor ineligible size equals: 1
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testJSONParserAndMalformedInputErrors [
	"Verify strict recursive-descent JSON parser escapes/types and clean Error signaling on malformed JSON or profile structure"

	| parsed badInputs |
	parsed := LLVMAOTProfileAuditor parseJSONString:
		          '{"str": "a\"b\\c\/d\b\f\n\r\t\u0041\uD83D\uDE00", "int": -42, "zero": 0, "negZeroInt": -0, "big": 123456789012, "flt": 3.5e1, "upperExp": 1E5, "plusExp": 1.5e+3, "negUpperExp": -2.5E-1, "negZero": -0.0, "hugePos": 1e999999999, "hugeNeg": -1e999999999, "tinyPos": 1e-999999999, "tinyNeg": -1e-999999999, "zeroHugeExp": 0e999999999, "negZeroHugeExp": -0e999999999, "t": true, "f": false, "n": null, "arr": [1, {}, []]}'.
	self assert: (parsed at: 'str') equals:
		('a"b\c/d'
		 , (String with: (Character codePoint: 8) with: (Character codePoint: 12))
		 , String lf , String cr , String tab , 'A'
		 , (String with: (Character codePoint: 16r1F600))).
	self assert: (parsed at: 'int') equals: -42.
	self assert: (parsed at: 'zero') equals: 0.
	self assert: (parsed at: 'negZeroInt') equals: 0.
	self assert: (parsed at: 'negZeroInt') isInteger.
	self assert: (parsed at: 'big') equals: 123456789012.
	self assert: (parsed at: 'flt') equals: 35.0.
	self assert: (parsed at: 'upperExp') equals: 100000.0.
	self assert: (parsed at: 'upperExp') isFloat.
	self assert: (parsed at: 'plusExp') equals: 1500.0.
	self assert: (parsed at: 'negUpperExp') equals: -0.25.
	self assert: (parsed at: 'negZero') equals: 0.0.
	self assert: (parsed at: 'negZero') signBit equals: 1.
	self assert: (parsed at: 'hugePos') equals: Float infinity.
	self assert: (parsed at: 'hugeNeg') equals: Float negativeInfinity.
	self assert: (parsed at: 'tinyPos') equals: 0.0.
	self assert: (parsed at: 'tinyPos') signBit equals: 0.
	self assert: (parsed at: 'tinyNeg') equals: 0.0.
	self assert: (parsed at: 'tinyNeg') signBit equals: 1.
	self assert: (parsed at: 'zeroHugeExp') equals: 0.0.
	self assert: (parsed at: 'zeroHugeExp') signBit equals: 0.
	self assert: (parsed at: 'negZeroHugeExp') equals: 0.0.
	self assert: (parsed at: 'negZeroHugeExp') signBit equals: 1.
	self assert: (parsed at: 't') equals: true.
	self assert: (parsed at: 'f') equals: false.
	self assert: (parsed at: 'n') isNil.
	self assert: (parsed at: 'arr') size equals: 3.

	badInputs := {
		             ''.
		             '   '.
		             '{'.
		             '{"a": 1'.
		             '{"a": 1,}'.
		             '{a: 1}'.
		             '[1, 2,]'.
		             '[1 2]'.
		             '"unterminated'.
		             '"bad \q escape"'.
		             '"bad \u123Z"'.
		             '"lone \uD800"'.
		             ('"raw' , String lf , 'newline"').
		             '01'.
		             '-'.
		             '1.'.
		             '1e'.
		             '1e+'.
		             '1E-'.
		             '{} extra'.
		             'tru'.
		             'nul' }.
	badInputs do: [ :bad |
		self should: [ LLVMAOTProfileAuditor parseJSONString: bad ] raise: Error ].

	"Structurally invalid profile JSON"
	self should: [ LLVMAOTProfileAuditor auditJSONString: '[]' methods: #(  ) target: #all ] raise: Error.
	self should: [ LLVMAOTProfileAuditor auditJSONString: '{"methods": []}' methods: #(  ) target: #all ] raise: Error.
	self should: [ LLVMAOTProfileAuditor auditJSONString: '{"format_version": 2, "methods": []}' methods: #(  ) target: #all ] raise: Error.
	self should: [ LLVMAOTProfileAuditor auditJSONString: '{"format_version": 1}' methods: #(  ) target: #all ] raise: Error.
	self should: [ LLVMAOTProfileAuditor auditJSONString: '{"format_version": 1, "methods": [{"header_oop": "not_hex", "bytecodes": [1]}]}' methods: #(  ) target: #all ] raise: Error.
	self should: [ LLVMAOTProfileAuditor auditJSONString: '{"format_version": 1, "methods": [{"header_oop": "0x0000000000000001", "bytecodes": [999]}]}' methods: #(  ) target: #all ] raise: Error.

	"Missing file and invalid target"
	self should: [ LLVMAOTProfileAuditor auditFileNamed: '/tmp/nonexistent_llvm_aot_profile_999999.json' ] raise: Error.
	self should: [ LLVMAOTProfileAuditor auditJSONString: '{"format_version": 1, "methods": []}' methods: #(  ) target: #gpu ] raise: Error
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testNativeAndWasmBytecodeTwinsTargetMatching [
	"When a #native method and a #wasm method share identical (header_oop, bytecodes), exporting and auditing with the matching target (#all, #wasm, or #native) passes 100% clean"

	| cls methods allExp wasmExp nativeExp allAud wasmAud nativeAud mismatchedAud |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditTargetTwinsFixture.
	cls compile: 'nativeTwin: x
	<llvmAot: #native>
	<llvmAotType: #x as: #SmallInteger>
	^ x + 1'.
	cls compile: 'wasmTwin: x
	<llvmAot: #wasm>
	<llvmAotType: #x as: #SmallFloat64>
	^ x + 1'.

	methods := { cls >> #nativeTwin:. cls >> #wasmTwin: }.

	"#all export merges both twins into 1 entry with aot_target omitted ('all') and 2 specializations -> #all audit passes 100%"
	allExp := LLVMAOTProfileExporter forMethods: methods target: #all sourceTag: 'twins-all'.
	self assert: allExp entries size equals: 1.
	self deny: (allExp entries first includesKey: 'aot_target').
	self assert: (allExp entries first at: 'specializations') size equals: 2.
	allAud := LLVMAOTProfileAuditor
		          auditJSONString: allExp toJSONString
		          methods: methods
		          target: #all.
	self assert: allAud isClean.
	self assert: allAud matchRate equals: 100.0.
	self assert: allAud matched size equals: 1.
	self assert: allAud unreferenced isEmpty.

	"#wasm export keeps only wasmTwin: (aot_target='wasm', 1 specialization) -> #wasm audit passes 100%"
	wasmExp := LLVMAOTProfileExporter forMethods: methods target: #wasm sourceTag: 'twins-wasm'.
	self assert: wasmExp entries size equals: 1.
	self assert: (wasmExp entries first at: 'aot_target') equals: 'wasm'.
	self assert: (wasmExp entries first at: 'specializations') size equals: 1.
	wasmAud := LLVMAOTProfileAuditor
		           auditJSONString: wasmExp toJSONString
		           methods: methods
		           target: #wasm.
	self assert: wasmAud isClean.
	self assert: wasmAud matchRate equals: 100.0.
	self assert: wasmAud matched size equals: 1.
	self assert: wasmAud unreferenced isEmpty.

	"#native export keeps only nativeTwin: (aot_target='native', 1 specialization) -> #native audit passes 100%"
	nativeExp := LLVMAOTProfileExporter forMethods: methods target: #native sourceTag: 'twins-native'.
	self assert: nativeExp entries size equals: 1.
	self assert: (nativeExp entries first at: 'aot_target') equals: 'native'.
	self assert: (nativeExp entries first at: 'specializations') size equals: 1.
	nativeAud := LLVMAOTProfileAuditor
		             auditJSONString: nativeExp toJSONString
		             methods: methods
		             target: #native.
	self assert: nativeAud isClean.
	self assert: nativeAud matchRate equals: 100.0.
	self assert: nativeAud matched size equals: 1.
	self assert: nativeAud unreferenced isEmpty.

	"Auditing the #all merged twin profile with a mismatched #wasm target flags the target/specialization divergence"
	mismatchedAud := LLVMAOTProfileAuditor
		                 auditJSONString: allExp toJSONString
		                 methods: methods
		                 target: #wasm.
	self deny: mismatchedAud isClean.
	self assert: mismatchedAud drifted size equals: 1
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testPostInlineSelfHelperEditDrift [
	"Editing a helper inlined via <llvmInlineSelf:> triggers automatic caller recompilation, which LLVMAOTProfileAuditor detects as bytecode drift against the previously exported profile"

	| cls oldJSON newJSON auditor |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditInlineDriftFixture.
	cls compile: 'step: x
	^ x * 2 + 1'.
	cls compile: 'accumulate: n
	<llvmInlineSelf: #(step:)>
	<llvmAot>
	<llvmAotType: #n as: #SmallInteger>
	| acc |
	acc := 0.
	1 to: n do: [ :i | acc := acc + (self step: i) ].
	^ acc'.

	self assert: (cls new accumulate: 5) equals: 35.

	oldJSON := (LLVMAOTProfileExporter
		            forMethods: { cls >> #accumulate: }
		            target: #all
		            sourceTag: 'before-edit') toJSONString.

	auditor := LLVMAOTProfileAuditor
		           auditJSONString: oldJSON
		           methods: { cls >> #accumulate: }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matchRate equals: 100.0.
	self assert: auditor matched size equals: 1.

	"Edit helper step: -> LLVMInlineSelfPlugin automatically recompiles accumulate:"
	cls compile: 'step: x
	^ x * 3 + 2'.
	self assert: (cls new accumulate: 5) equals: 55.

	"Audit against the stale profile -> drift detected!"
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: oldJSON
		           methods: { cls >> #accumulate: }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: auditor matched isEmpty.
	self assert: auditor matchRate equals: 0.0.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'missing from profile').
	self assert: (auditor printString includesSubstring: 'DRIFTED').

	"Re-exporting resolves drift cleanly"
	newJSON := (LLVMAOTProfileExporter
		            forMethods: { cls >> #accumulate: }
		            target: #all
		            sourceTag: 'after-edit') toJSONString.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: newJSON
		           methods: { cls >> #accumulate: }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matchRate equals: 100.0
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testSpecializationLoopHintAndHashDrift [
	"Changing <llvmAotUnroll:>, <llvmAotType:as:>, <llvmAotVectorize>, <llvmAot:> target, or corrupting fnv1a_64 is detected as drift even when bytecodes are identical"

	| cls oldJSON auditor origHash tamperedJSON |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditSpecDriftFixture.
	cls compile: 'sumBytes: a
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotUnroll: 4>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.

	oldJSON := (LLVMAOTProfileExporter
		            forMethods: { cls >> #sumBytes: }
		            target: #all
		            sourceTag: 'v1') toJSONString.
	origHash := (LLVMCompiler aotEligibilityFor: cls >> #sumBytes:) contentHashHex.

	auditor := LLVMAOTProfileAuditor
		           auditJSONString: oldJSON
		           methods: { cls >> #sumBytes: }
		           target: #all.
	self assert: auditor isClean.

	"1. Change <llvmAotUnroll: 4> -> <llvmAotUnroll: 2> (identical bytecodes)"
	cls compile: 'sumBytes: a
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotUnroll: 2>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	self assert: (LLVMCompiler aotEligibilityFor: cls >> #sumBytes:) contentHashHex equals: origHash.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: oldJSON
		           methods: { cls >> #sumBytes: }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'metadata/specialization mismatch').

	"2. Add <llvmAotVectorize> while keeping unroll 4 (identical bytecodes)"
	cls compile: 'sumBytes: a
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: oldJSON
		           methods: { cls >> #sumBytes: }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'metadata/specialization mismatch').

	"3. Remove <llvmAotType: #a as: #ByteArray> (moves unroll to top-level aot_unroll)"
	cls compile: 'sumBytes: a
	<llvmAot>
	<llvmAotUnroll: 4>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: oldJSON
		           methods: { cls >> #sumBytes: }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'metadata/specialization mismatch').

	"4. Change target from <llvmAot> (#all) to <llvmAot: #native>"
	cls compile: 'sumBytes: a
	<llvmAot: #native>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotUnroll: 4>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: oldJSON
		           methods: { cls >> #sumBytes: }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'aot_target').

	"5. Restore original pragmas, tamper with fnv1a_64 in JSON"
	cls compile: 'sumBytes: a
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	<llvmAotUnroll: 4>
	| s |
	s := 0.
	1 to: a size do: [ :i | s := s + (a at: i) ].
	^ s'.
	tamperedJSON := oldJSON copyReplaceAll: origHash with: '0x0000000000000000'.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: tamperedJSON
		           methods: { cls >> #sumBytes: }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'fnv1a_64 mismatch')
]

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

	"Reject explicit null for aot_target instead of treating it as 'all'"
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: (json copyReplaceAll: '"aot_unroll":' with: '"aot_target": null, "aot_unroll":')
		           methods: { cm }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'aot_target differs').
	self assert: ((auditor drifted first at: 'reason') includesSubstring: '<invalid:nil>').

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
	headerInt := ((cm header bitShift: 3) bitAnd: 16rFFFFFFFFFFFFFFFF) bitOr: 16r8000000000000001.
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
	"Methods carrying <llvmAot> that exceed 1024 bytes or carry a primitive are recorded in ineligible and mark the audit not clean"

	| cls bigSource cmBig cmPrim cmGood exporter json auditor onlyIneligibleAuditor |
	"Leave plugins uninstalled so we can install a <primitive: 1> + <llvmAot> method simulating an existing image method"
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditIneligibleFixture.

	bigSource := String streamContents: [ :s |
		             s
			             nextPutAll: 'tooLarge: x'; cr;
			             tab; nextPutAll: '<llvmAot>'; cr;
			             tab; nextPutAll: '| acc |'; cr;
			             tab; nextPutAll: 'acc := x.'; cr.
		             270 timesRepeat: [
			             s tab; nextPutAll: 'acc := acc + 1.'; cr ].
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
	self assert: (LLVMCompiler aotEligibilityFor: cmBig) bytecodeSize > 1024.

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
				 (entry at: 'reason') includesSubstring: '1024' ] ]).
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
	self should: [ LLVMAOTProfileAuditor auditFileNamed: (FileLocator temp / 'nonexistent_llvm_aot_profile_999999.json') fullName ] raise: Error.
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
LLVMAOTProfileAuditorTest >> testRecordsOfAMethodAuditTellTheirKind [
	"An audit of explicit methods labels its matched and drifted records 'pragma', as the audit of curated and pragma methods does"

	| cls methods json auditor |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditKindFixture.
	cls compile: 'addOne: x
	<llvmAot>
	^ x + 1'.
	cls compile: 'addTwo: x
	<llvmAot>
	^ x + 2'.
	methods := { cls >> #addOne:. cls >> #addTwo: }.
	json := (LLVMAOTProfileExporter
		         forMethods: { cls >> #addOne: }
		         target: #all
		         sourceTag: 'kind-test') toJSONString.

	auditor := LLVMAOTProfileAuditor auditJSONString: json methods: methods target: #all.
	self
		assert: (auditor matched collect: [ :each | (each at: 'name') -> (each at: 'kind' ifAbsent: [ nil ]) ]) asArray
		equals: { 'LLVMAOTAuditKindFixture>>#addOne:' -> 'pragma' }.
	self
		assert: (auditor drifted collect: [ :each | (each at: 'name') -> (each at: 'kind' ifAbsent: [ nil ]) ]) asArray
		equals: { 'LLVMAOTAuditKindFixture>>#addTwo:' -> 'pragma' }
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

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testKnownSendLiteralsDriftAndMalformedShapes [
	"Unified M7 known_send_literals audit rule across pragma and curated paths:
	- absent key -> compatible (pre-M7 backward compatibility);
	- strict subset (including []) -> compatible (multi-image intersections);
	- non-subset stale pair -> drifted ('known_send_literals drift');
	- null or malformed shape -> drifted ('malformed known_send_literals')."

	| cls cm exporter json auditor strippedJSON subsetJSON emptyKselJSON alteredJSON badKselSnippets curatedExp curatedEntry targetLitIdx staleSel staleCuratedJSON malformedCuratedJSON subsetCuratedJSON |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditKselFixture.
	cls compile: 'xorClamp: a with: b
	<llvmAot>
	<llvmAotType: #a as: #SmallInteger>
	<llvmAotType: #b as: #SmallInteger>
	^ ((a bitXor: b) min: 100) max: 0'.
	cm := cls >> #xorClamp:with:.

	exporter := LLVMAOTProfileExporter
		            forMethods: { cm }
		            target: #all
		            sourceTag: 'ksel-audit'.
	self assert: (exporter entries first includesKey: 'known_send_literals').
	self assert: (exporter entries first at: 'known_send_literals') size >= 2.
	json := exporter toJSONString.

	"1. Clean round-trip passes 100%"
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: json
		           methods: { cm }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matched size equals: 1.

	"2. Pre-M7 backward compatibility: absent known_send_literals key is clean"
	strippedJSON := String streamContents: [ :s |
		                | entryCopy |
		                entryCopy := exporter entries first copy.
		                entryCopy removeKey: 'known_send_literals'.
		                s nextPutAll: '{"format_version": 1, "methods": ['.
		                s nextPutAll: (self jsonEntryStringFrom: entryCopy).
		                s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: strippedJSON
		           methods: { cm }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matched size equals: 1.
	self assert: auditor drifted isEmpty.

	"3. Strict subset (multi-image intersection) and sticky empty [] both pass cleanly"
	subsetJSON := String streamContents: [ :s |
		              | entryCopy |
		              entryCopy := exporter entries first copy.
		              entryCopy
			              at: 'known_send_literals'
			              put: { (entryCopy at: 'known_send_literals') first }.
		              s nextPutAll: '{"format_version": 1, "methods": ['.
		              s nextPutAll: (self jsonEntryStringFrom: entryCopy).
		              s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: subsetJSON
		           methods: { cm }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matched size equals: 1.

	emptyKselJSON := String streamContents: [ :s |
		                 | entryCopy |
		                 entryCopy := exporter entries first copy.
		                 entryCopy at: 'known_send_literals' put: #(  ).
		                 s nextPutAll: '{"format_version": 1, "methods": ['.
		                 s nextPutAll: (self jsonEntryStringFrom: entryCopy).
		                 s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: emptyKselJSON
		           methods: { cm }
		           target: #all.
	self assert: auditor isClean.
	self assert: auditor matched size equals: 1.

	"4. Non-subset stale known_send_literals on a pragma method flags drift"
	alteredJSON := json copyReplaceAll: '"bitXor:"' with: '"byteAt:"'.
	auditor := LLVMAOTProfileAuditor
		           auditJSONString: alteredJSON
		           methods: { cm }
		           target: #all.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'known_send_literals drift').

	"5. Malformed known_send_literals shapes (including null and selector/class-binding literal slots) are rejected as malformed drift"
	badKselSnippets := {
		                   'null'.
		                   '"not-a-list"'.
		                   '[[0]]'.
		                   '[[true, "bitXor:"]]'.
		                   '[[-1, "bitXor:"]]'.
		                   ('[[' , (cm numLiterals - 2) asString , ', "bitXor:"]]').
		                   ('[[' , (cm numLiterals - 1) asString , ', "bitXor:"]]').
		                   '[[999, "bitXor:"]]'.
		                   '[[0, "notWhitelisted:"]]'.
		                   '[[0, "bitXor:"], [0, "min:"]]' }.
	badKselSnippets do: [ :badSnippet |
		| badJSON |
		badJSON := String streamContents: [ :s |
			           | entryCopy entryStr |
			           entryCopy := exporter entries first copy.
			           entryCopy removeKey: 'known_send_literals'.
			           entryStr := self jsonEntryStringFrom: entryCopy.
			           entryStr := entryStr copyReplaceAll: '"id":' with: '"known_send_literals": ' , badSnippet , ', "id":'.
			           s nextPutAll: '{"format_version": 1, "methods": ['; nextPutAll: entryStr; nextPutAll: ']}' ].
		auditor := LLVMAOTProfileAuditor
			           auditJSONString: badJSON
			           methods: { cm }
			           target: #all.
		self deny: auditor isClean.
		self assert: auditor drifted size equals: 1.
		self assert: ((auditor drifted first at: 'reason') includesSubstring: 'malformed known_send_literals') ].

	"6. Curated path enforces the exact same rule: stale non-subset drifts, null/malformed drifts, strict subset [] is clean"
	curatedExp := LLVMAOTProfileExporter forCuratedSystemSourceTag: 'curated-ksel'.
	curatedEntry := curatedExp entries detect: [ :e | (e at: 'num_literals') >= 3 ].
	targetLitIdx := 0.
	staleSel := ((curatedEntry at: 'known_send_literals') anySatisfy: [ :p | p first = targetLitIdx and: [ p second = 'min:' ] ])
		            ifTrue: [ 'max:' ]
		            ifFalse: [ 'min:' ].

	staleCuratedJSON := String streamContents: [ :s |
		                    s nextPutAll: '{"format_version": 1, "methods": ['.
		                    curatedExp entries withIndexDo: [ :e :i |
			                    | copy |
			                    i > 1 ifTrue: [ s nextPutAll: ', ' ].
			                    copy := e copy.
			                    e == curatedEntry ifTrue: [
				                    copy at: 'known_send_literals' put: { { targetLitIdx. staleSel } } ].
			                    s nextPutAll: (self jsonEntryStringFrom: copy) ].
		                    s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditCuratedJSONString: staleCuratedJSON
		           minMatchRate: 100.0.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'known_send_literals drift').

	malformedCuratedJSON := String streamContents: [ :s |
		                        s nextPutAll: '{"format_version": 1, "methods": ['.
		                        curatedExp entries withIndexDo: [ :e :i |
			                        | copy entryStr |
			                        i > 1 ifTrue: [ s nextPutAll: ', ' ].
			                        copy := e copy.
			                        e == curatedEntry
				                        ifTrue: [
					                        copy removeKey: 'known_send_literals' ifAbsent: [  ].
					                        entryStr := (self jsonEntryStringFrom: copy)
						                                    copyReplaceAll: '"id":'
						                                    with: '"known_send_literals": null, "id":'.
					                        s nextPutAll: entryStr ]
				                        ifFalse: [ s nextPutAll: (self jsonEntryStringFrom: copy) ] ].
		                        s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditCuratedJSONString: malformedCuratedJSON
		           minMatchRate: 100.0.
	self deny: auditor isClean.
	self assert: auditor drifted size equals: 1.
	self assert: ((auditor drifted first at: 'reason') includesSubstring: 'malformed known_send_literals').

	subsetCuratedJSON := String streamContents: [ :s |
		                     s nextPutAll: '{"format_version": 1, "methods": ['.
		                     curatedExp entries withIndexDo: [ :e :i |
			                     | copy |
			                     i > 1 ifTrue: [ s nextPutAll: ', ' ].
			                     copy := e copy.
			                     copy at: 'known_send_literals' put: #(  ).
			                     s nextPutAll: (self jsonEntryStringFrom: copy) ].
		                     s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditCuratedJSONString: subsetCuratedJSON
		           minMatchRate: 100.0.
	self assert: auditor isClean.
	self assert: auditor curatedMatchRate equals: 100.0
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testCuratedAndPragmaAuditGateAndThresholds [
	"Verify self-contained curated-only and curated+pragma audit gates, threshold checks, legacy no-ksel compatibility, and pragma drift/ineligibility failure"

	| curatedExp curatedJSON fileRef auditor legacyCuratedJSON droppedCuratedJSON cls combinedExp combinedJSON driftedPragmaJSON |
	LLVMCompiler install.
	curatedExp := LLVMAOTProfileExporter forCuratedSystemSourceTag: 'self-test'.
	self assert: curatedExp entries size > 50.
	curatedJSON := curatedExp toJSONString.

	"1. Curated audit against freshly exported curated profile passes 100%"
	auditor := LLVMAOTProfileAuditor
		           auditCuratedJSONString: curatedJSON
		           minMatchRate: 95.0.
	self assert: auditor isClean.
	self assert: auditor curatedCheckedCount > 50.
	self assert: auditor curatedMatchedCount equals: auditor curatedCheckedCount.
	self assert: auditor curatedMatchRate equals: 100.0.
	self assert: auditor pragmaCheckedCount equals: 0.
	self assert: auditor pragmaMatchedCount equals: 0.
	self assert: (auditor passesMinMatchRate: 95.0).
	self assert: (auditor passesMinMatchRate: 100.0).
	self assert: auditor passesMinMatchRate.

	"File variant matches JSON variant"
	fileRef := FileLocator temp / ('llvm_aot_curated_audit_' , 100000 atRandom asString , '.json').
	temporaryFiles add: fileRef.
	curatedExp writeToFileNamed: fileRef fullName.
	auditor := LLVMAOTProfileAuditor
		           auditCuratedFileNamed: fileRef fullName
		           minMatchRate: 95.0.
	self assert: auditor isClean.
	self assert: auditor curatedMatchRate equals: 100.0.

	"2. Backward compatibility: curated profile entries WITHOUT known_send_literals still match 100%"
	legacyCuratedJSON := String streamContents: [ :s |
		                     s nextPutAll: '{"format_version": 1, "methods": ['.
		                     curatedExp entries withIndexDo: [ :e :i |
			                     | copy |
			                     i > 1 ifTrue: [ s nextPutAll: ', ' ].
			                     copy := e copy.
			                     copy removeKey: 'known_send_literals' ifAbsent: [  ].
			                     s nextPutAll: (self jsonEntryStringFrom: copy) ].
		                     s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditCuratedJSONString: legacyCuratedJSON
		           minMatchRate: 95.0.
	self assert: auditor isClean.
	self assert: auditor curatedMatchRate equals: 100.0.

	"3. Dropping 1 curated entry yields <100% but >=95% match rate"
	droppedCuratedJSON := String streamContents: [ :s |
		                      | kept |
		                      kept := curatedExp entries allButFirst.
		                      s nextPutAll: '{"format_version": 1, "methods": ['.
		                      kept withIndexDo: [ :e :i |
			                      i > 1 ifTrue: [ s nextPutAll: ', ' ].
			                      s nextPutAll: (self jsonEntryStringFrom: e) ].
		                      s nextPutAll: ']}' ].
	auditor := LLVMAOTProfileAuditor
		           auditCuratedJSONString: droppedCuratedJSON
		           minMatchRate: 95.0.
	self deny: auditor isClean.
	self assert: auditor curatedMatchedCount < auditor curatedCheckedCount.
	self assert: auditor drifted isNotEmpty.
	self assert: (auditor passesMinMatchRate: 95.0).
	self deny: (auditor passesMinMatchRate: 100.0).

	"4. Curated + pragma combined audit"
	cls := self newNamedSubclassOf: Object named: #LLVMAOTAuditCuratedPragmaFixture.
	cls compile: 'hotKernel: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 4>
	^ x * 3 + 7'.

	combinedExp := LLVMAOTProfileExporter
		               forCuratedAndPragmaSystemTarget: #all
		               sourceTag: 'combined-audit'.
	combinedJSON := combinedExp toJSONString.
	combinedExp writeToFileNamed: fileRef fullName.

	auditor := LLVMAOTProfileAuditor
		           auditCuratedAndPragmasFileNamed: fileRef fullName
		           target: #all
		           minMatchRate: 95.0.
	self assert: auditor isClean.
	self assert: auditor curatedMatchRate equals: 100.0.
	self assert: auditor pragmaCheckedCount >= 1.
	self assert: auditor pragmaMatchedCount equals: auditor pragmaCheckedCount.
	self assert: (auditor passesMinMatchRate: 95.0).

	"5. Drifted pragma fails passesMinMatchRate: even when curated match rate is 100%"
	driftedPragmaJSON := combinedJSON copyReplaceAll: '"unroll": 4' with: '"unroll": 2'.
	auditor := LLVMAOTProfileAuditor
		           auditCuratedAndPragmasJSONString: driftedPragmaJSON
		           target: #all
		           minMatchRate: 95.0.
	self assert: auditor curatedMatchRate equals: 100.0.
	self assert: auditor pragmaMatchedCount < auditor pragmaCheckedCount.
	self deny: (auditor passesMinMatchRate: 95.0).

	"6. Ineligible pragma fails passesMinMatchRate: even when curated match rate is 100%"
	LLVMCompiler uninstall.
	cls compile: 'badPrim: x
	<primitive: 1>
	<llvmAot>
	^ x + 1'.
	auditor := LLVMAOTProfileAuditor
		           auditCuratedAndPragmasJSONString: combinedJSON
		           target: #all
		           minMatchRate: 95.0.
	self assert: auditor curatedMatchRate equals: 100.0.
	self assert: auditor ineligible size >= 1.
	self deny: (auditor passesMinMatchRate: 95.0).

	"7. Curated entry narrowed to aot_target 'wasm' or 'native' drifts"
	#( 'wasm' 'native' ) do: [ :narrowTarget |
		| narrowedJSON |
		narrowedJSON := String streamContents: [ :s |
			                s nextPutAll: '{"format_version": 1, "methods": ['.
			                curatedExp entries withIndexDo: [ :e :i |
				                | copy |
				                i > 1 ifTrue: [ s nextPutAll: ', ' ].
				                copy := e copy.
				                i = 1 ifTrue: [ copy at: 'aot_target' put: narrowTarget ].
				                s nextPutAll: (self jsonEntryStringFrom: copy) ].
			                s nextPutAll: ']}' ].
		auditor := LLVMAOTProfileAuditor
			           auditCuratedJSONString: narrowedJSON
			           minMatchRate: 100.0.
		self deny: auditor isClean.
		self assert: auditor drifted size equals: 1.
		self assert: ((auditor drifted first at: 'reason') includesSubstring: 'aot_target differs') ].

	"8. passesMinMatchRate: fails when includeCurated is true but 0 curated methods were checked"
	auditor := LLVMAOTProfileAuditor
		           auditCuratedJSONString: '{"format_version": 1, "methods": []}'
		           minMatchRate: 95.0.
	self assert: auditor includeCurated.
	auditor instVarNamed: #curatedCheckedCount put: 0.
	auditor instVarNamed: #curatedMatchedCount put: 0.
	auditor instVarNamed: #drifted put: OrderedCollection new.
	self deny: (auditor passesMinMatchRate: 95.0).
	self deny: (auditor passesMinMatchRate: 0.0)
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testWorkloadCheckReturnsExpectedChecksum [
	"LLVMAOTProfileAuditor runWorkloadCheck reproduces the exact former Python reference workload checksum (78174)"

	self assert: LLVMAOTProfileAuditor expectedWorkloadSum equals: 78174.
	self assert: LLVMAOTProfileAuditor runWorkloadCheck equals: 78174
]

{ #category : 'tests' }
LLVMAOTProfileAuditorTest >> testFastMathAndBranchlessDrift [
	"These pragmas are not in the bytecodes, so only the comparison of the hints sees that a method changed"

	| clsA clsB source json audit types hints |
	clsA := self newNamedSubclassOf: Object named: #LLVMAOTAuditFlagsFixture.
	clsB := self newNamedSubclassOf: Object named: #LLVMAOTAuditFlagsTwinFixture.
	source := [ :pragmas :selector |
	          'f: a g: b
	<llvmAot>
	' , pragmas , '
	^ (a + b) ' , selector , ' a' ].
	types := '<llvmAotType: #a as: #SmallFloat64> '.
	hints := #( '' '<llvmFastMath>' '<llvmBranchless>' '<llvmFastMath> <llvmBranchless>' ).
	{ ''. types } do: [ :level |
		hints do: [ :old |
			clsA compile: (source value: level , old value: '-').
			json := (LLVMAOTProfileExporter forMethods: { (clsA >> #f:g:) }) toJSONString.
			hints do: [ :new |
				clsA compile: (source value: level , new value: '-').
				audit := LLVMAOTProfileAuditor auditJSONString: json methods: { (clsA >> #f:g:) }.
				self assert: audit isClean equals: old = new ] ] ].

	"Two methods with the same bytecodes share one entry: fast math only if both allow it, branchless if one wants it"
	clsA compile: (source value: types , '<llvmFastMath>' value: '-').
	clsB compile: (source value: types , '<llvmBranchless>' value: '*').
	json := (LLVMAOTProfileExporter forMethods: { (clsA >> #f:g:). (clsB >> #f:g:) }) toJSONString.
	audit := LLVMAOTProfileAuditor
		         auditJSONString: json
		         methods: { (clsB >> #f:g:). (clsA >> #f:g:) }.
	self assert: audit isClean.
	clsB compile: (source value: types value: '*').
	audit := LLVMAOTProfileAuditor
		         auditJSONString: json
		         methods: { (clsA >> #f:g:). (clsB >> #f:g:) }.
	self deny: audit isClean
]

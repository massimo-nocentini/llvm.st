"
I test `LLVMAOTPragmaPlugin`, `LLVMAOTProfileExporter`, and the `LLVMCompiler` declarative `<llvmAot>` discovery & JSON export APIs.
"
Class {
	#name : 'LLVMAOTProfileExporterTest',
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
LLVMAOTProfileExporterTest >> makeSyntheticHeaderOopArgs: numArgs temps: numTemps literals: numLits [

	| hd |
	hd := (1 bitShift: 63)
	      bitOr: (((numArgs bitAnd: 16rF) bitShift: 27)
	      bitOr: (((numTemps bitAnd: 16r3F) bitShift: 21)
	      bitOr: (((numLits bitAnd: 16r7FFF) bitShift: 3) bitOr: 1))).
	^ hd
]

{ #category : 'helpers' }
LLVMAOTProfileExporterTest >> makeSyntheticProfileEntryNamed: aName bytecodes: bcArray args: numArgs temps: numTemps literals: numLits extra: extraDict [

	| hd hdHex bc hashInt hashHex entry |
	hd := self
		      makeSyntheticHeaderOopArgs: numArgs
		      temps: numTemps
		      literals: numLits.
	hdHex := '0x' , (hd printStringBase: 16 length: 16 padded: true) asLowercase.
	bc := bcArray asByteArray.
	hashInt := LLVMAOTEligibility fnv1a64ForHeaderOop: hd bytecodes: bc.
	hashHex := '0x' , (hashInt printStringBase: 16 length: 16 padded: true) asLowercase.
	entry := Dictionary new
		         at: 'name' put: aName;
		         at: 'header_oop' put: hdHex;
		         at: 'num_args' put: numArgs;
		         at: 'num_temps' put: numTemps;
		         at: 'num_literals' put: numLits;
		         at: 'bc_start' put: (hd bitAnd: 16r3FFF8) + 16;
		         at: 'bc_len' put: bc size;
		         at: 'fnv1a_64' put: hashHex;
		         at: 'bytecodes' put: bc asArray;
		         yourself.
	extraDict ifNotNil: [
		extraDict keysAndValuesDo: [ :k :v | entry at: k put: v ] ].
	^ entry
]

{ #category : 'helpers' }
LLVMAOTProfileExporterTest >> makeSyntheticProfileJSONWithEntries: entryDicts [

	| exporter |
	exporter := LLVMAOTProfileExporter new.
	^ String streamContents: [ :s |
		  s
			  nextPutAll: '{"format_version": 1, "method_count": ';
			  print: entryDicts size;
			  nextPutAll: ', "methods": ['.
		  entryDicts withIndexDo: [ :e :i |
			  i > 1 ifTrue: [ s nextPutAll: ', ' ].
			  exporter writeJSONValue: e indent: 0 on: s ].
		  s nextPutAll: ']}' ]
]

{ #category : 'helpers' }
LLVMAOTProfileExporterTest >> newNamedSubclassOf: aSuperclass named: aSymbol classVarNames: cvarNames [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol
		        sharedVariables: cvarNames;
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMAOTProfileExporterTest >> removeTemporaryPackageIfEmpty [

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
LLVMAOTProfileExporterTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	temporaryGlobalClasses := OrderedCollection new.
	temporaryFiles := OrderedCollection new
]

{ #category : 'running' }
LLVMAOTProfileExporterTest >> tearDown [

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
LLVMAOTProfileExporterTest >> testCombinedTailRecursiveAndAotPragma [
	"A method carrying both <llvmTailRecursive> and <llvmAot> is transformed into a loop and exported as Pass-3-AOT-eligible"

	| cls cm exporter entry |
	LLVMCompiler install.
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTCombinedFixture
		       classVarNames: #(  ).
	cls compile: 'sum: n acc: acc
	<llvmTailRecursive>
	<llvmAot>
	n = 0 ifTrue: [ ^ acc ].
	^ self sum: n - 1 acc: acc + n'.
	cm := cls >> #sum:acc:.
	self assert: (cls new sum: 100000 acc: 0) equals: 5000050000.
	self assert: (LLVMCompiler aotEligibilityFor: cm) hasBackwardJump.
	self assert: (LLVMCompiler aotAnnotatedMethods includes: cm).

	exporter := LLVMAOTProfileExporter forMethods: { cm } target: #all sourceTag: 'test'.
	self assert: exporter entries size equals: 1.
	self assert: exporter skipped isEmpty.
	entry := exporter entries first.
	self assert: (entry at: 'name') equals: 'LLVMAOTCombinedFixture>>#sum:acc:'.
	self deny: (entry includesKey: 'aot_target')
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testDeduplicationMergesAliasesAndWidensTarget [
	"Two methods with identical (header_oop, bytecodes) deduplicate into one entry, collecting aliases and widening #native + #wasm to #all"

	| clsA clsB cmA cmB exporter entry |
	clsA := self
		        newNamedSubclassOf: Object
		        named: #LLVMAOTDedupAFixture
		        classVarNames: #(  ).
	clsB := self
		        newNamedSubclassOf: Object
		        named: #LLVMAOTDedupBFixture
		        classVarNames: #(  ).
	clsA compile: 'inc: x
	<llvmAot: #native>
	^ x + 1'.
	clsB compile: 'inc: x
	<llvmAot: #wasm>
	^ x + 1'.
	cmA := clsA >> #inc:.
	cmB := clsB >> #inc:.

	exporter := LLVMAOTProfileExporter forMethods: { cmA. cmB } target: #all sourceTag: 'dedup'.
	self assert: exporter entries size equals: 1.
	entry := exporter entries first.
	self assert: (entry at: 'aliases') size equals: 2.
	self assert: ((entry at: 'aliases') includes: 'LLVMAOTDedupAFixture>>#inc:').
	self assert: ((entry at: 'aliases') includes: 'LLVMAOTDedupBFixture>>#inc:').
	"Merging #native and #wasm widens aot_target to #all (omitted)"
	self deny: (entry includesKey: 'aot_target')
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testDiscoveryAndTargetFiltering [

	| cls allMethods nativeMethods wasmMethods expAll expNative expWasm |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTTargetFixture
		       classVarNames: #(  ).
	cls compile: 'forAll: x
	<llvmAot>
	^ x + 1'.
	cls compile: 'forNative: x
	<llvmAot: #native>
	^ x - 1'.
	cls compile: 'forWasm: x
	<llvmAot: #wasm>
	^ x * x'.
	cls class compile: 'classKernel: x
	<llvmAot: #all>
	^ x + x + 1'.

	allMethods := LLVMCompiler aotAnnotatedMethods.
	nativeMethods := LLVMCompiler aotAnnotatedMethodsForTarget: #native.
	wasmMethods := LLVMCompiler aotAnnotatedMethodsForTarget: #wasm.

	self assert: (allMethods includes: cls >> #forAll:).
	self assert: (allMethods includes: cls >> #forNative:).
	self assert: (allMethods includes: cls >> #forWasm:).
	self assert: (allMethods includes: cls class >> #classKernel:).

	self assert: (nativeMethods includes: cls >> #forAll:).
	self assert: (nativeMethods includes: cls >> #forNative:).
	self deny: (nativeMethods includes: cls >> #forWasm:).

	self assert: (wasmMethods includes: cls >> #forAll:).
	self assert: (wasmMethods includes: cls >> #forWasm:).
	self deny: (wasmMethods includes: cls >> #forNative:).

	expAll := LLVMCompiler exportAOTProfileForTarget: #all sourceTag: 'p-test'.
	expNative := LLVMCompiler exportAOTProfileForTarget: #native sourceTag: 'p-test'.
	expWasm := LLVMCompiler exportAOTProfileForTarget: #wasm sourceTag: 'p-test'.
	self assert: (expAll entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTTargetFixture>>#forWasm:' and: [ (e at: 'aot_target') = 'wasm' ] ]).
	self assert: (expAll entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTTargetFixture>>#forNative:' and: [ (e at: 'aot_target') = 'native' ] ]).
	self assert: (expAll entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTTargetFixture class>>#classKernel:' ]).
	self deny: (expNative entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTTargetFixture>>#forWasm:' ]).
	self deny: (expWasm entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTTargetFixture>>#forNative:' ])
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testInvalidAndPrimitiveAotPragmasSignalCompileErrors [
	"LLVMAOTPragmaPlugin validates targets, duplicate pragmas, and primitives via Opal error notices (honoring failBlock: and permitFaulty:)"

	| cls errClass failedResult faultyMethod |
	cls := Object newAnonymousSubclass.
	errClass := LLVMPragmaPlugin compileErrorClass.

	self
		should: [
			LLVMAOTPragmaPlugin
				compile: 'badTarget: x
	<llvmAot: #gpu>
	^ x + 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMAOTPragmaPlugin
				compile: 'dupAot: x
	<llvmAot>
	<llvmAot: #wasm>
	^ x + 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMAOTPragmaPlugin
				compile: 'primAot: x
	<primitive: 1>
	<llvmAot>
	^ x + 1'
				in: cls ]
		raise: errClass.

	failedResult := cls compiler
		                addParsePlugin: LLVMAOTPragmaPlugin;
		                requestor: OCMockRequestor new;
		                failBlock: [ :notice | #failed -> notice ];
		                source: 'badTarget: x
	<llvmAot: #gpu>
	^ x + 1';
		                compile.
	self assert: failedResult key equals: #failed.
	self assert: (failedResult value messageText includesSubstring: '#gpu').

	faultyMethod := cls compiler
		                addParsePlugin: LLVMAOTPragmaPlugin;
		                permitFaulty: true;
		                source: 'badTarget: x
	<llvmAot: #gpu>
	^ x + 1';
		                compile.
	self assert: faultyMethod isCompiledMethod
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testJSONExportEscapingSanitizeIdAndFileWrite [
	"JSON output escapes backslashes (e.g. selector \\), formats sanitizeId matching the former Python reference, and writes cleanly to disk"

	| cls cm exporter json fileRef |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTJsonFixture
		       classVarNames: #(  ).
	cls compile: '\\ other
	<llvmAot: #wasm>
	^ other + 1'.
	cm := cls >> #'\\'.

	self
		assert: (LLVMAOTProfileExporter sanitizeIdFor: 'Integer>>#gcd:' index: 0)
		equals: 'm000_Integer_gcd'.
	self
		assert: (LLVMAOTProfileExporter sanitizeIdFor: 'Point class>>#x:y:' index: 12)
		equals: 'm012_Point_class_x_y'.

	exporter := LLVMAOTProfileExporter forMethods: { cm } target: #all sourceTag: 'json-test'.
	json := exporter toJSONString.
	self assert: (json includesSubstring: '"format_version": 1').
	self assert: (json includesSubstring: '"method_count": 1').
	self assert: (json includesSubstring: '"LLVMAOTJsonFixture>>#\\\\"').
	self assert: (json includesSubstring: '"aot_target": "wasm"').
	self assert: (json includesSubstring: '"fnv1a_64": "' , (LLVMCompiler aotEligibilityFor: cm) contentHashHex , '"').

	fileRef := FileLocator temp / ('llvm_aot_export_test_' , 100000 atRandom asString , '.json').
	temporaryFiles add: fileRef.
	exporter writeToFileNamed: fileRef fullName.
	self assert: fileRef exists.
	self assert: fileRef contents equals: json
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testMergeDoesNotRelaxASpecializationThatTheOtherProfileLacks [
	"An entry without a specialization uses its method-level fast math for those types. So a merge of a relaxed typed entry with a strict entry that has no specialization must give a strict specialization, in both orders."

	| relaxed strict merged |
	relaxed := self makeSyntheticProfileJSONWithEntries: {
			           (self
				            makeSyntheticProfileEntryNamed: 'FastMerge>>#relaxed:'
				            bytecodes: #( 64 81 96 92 )
				            args: 1
				            temps: 1
				            literals: 2
				            extra: (Dictionary new
						             at: 'aot_fast_math' put: true;
						             at: 'specializations' put: { (Dictionary new
								              at: 'types' put: (Dictionary new at: '0' put: 'SmallFloat64'; yourself);
								              at: 'fastMath' put: true;
								              yourself) };
						             yourself)) }.
	strict := self makeSyntheticProfileJSONWithEntries: {
			          (self
				           makeSyntheticProfileEntryNamed: 'FastMerge>>#strict:'
				           bytecodes: #( 64 81 96 92 )
				           args: 1
				           temps: 1
				           literals: 2
				           extra: nil) }.
	merged := { { relaxed. strict }. { strict. relaxed }. { relaxed. relaxed } } collect: [ :profiles |
		          (LLVMAOTProfileExporter mergeProfileJSONStrings: profiles) entries first ].
	self
		assert: (merged collect: [ :entry | entry at: 'aot_fast_math' ifAbsent: [ false ] ])
		equals: #( false false true ).
	self
		assert: (merged collect: [ :entry |
				 (entry at: 'specializations') first at: 'fastMath' ifAbsent: [ false ] ])
		equals: #( false false true )
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testMergeOfAProfileWithItselfChangesNothing [
	"A merge starts from a neutral state: one copy of a profile with every kind of hint comes out as it went in, and a second copy adds nothing"

	| types profile once methodsOf |
	types := [ :argIndex :typeName | Dictionary new at: argIndex put: typeName; yourself ].
	profile := self makeSyntheticProfileJSONWithEntries: {
			           (self
				            makeSyntheticProfileEntryNamed: 'SelfMerge>>#hints:with:'
				            bytecodes: #( 64 65 96 92 )
				            args: 2
				            temps: 2
				            literals: 4
				            extra: (Dictionary new
						             at: 'sources' put: #( 'a' 'b' );
						             at: 'aliases' put: #( 'Other>>#alias:with:' 'SelfMerge>>#hints:with:' );
						             at: 'aot_target' put: 'native';
						             at: 'aot_unroll' put: 4;
						             at: 'aot_vectorize' put: true;
						             at: 'aot_fast_math' put: true;
						             at: 'aot_branchless' put: true;
						             at: 'known_send_literals' put: #( #( 0 'bitXor:' ) );
						             at: 'specializations' put: {
								             (Dictionary new
									              at: 'types' put: (types value: '0' value: 'ByteArray');
									              at: 'unroll' put: 8;
									              at: 'vectorize' put: true;
									              at: 'fastMath' put: false;
									              at: 'sources' put: #( 'a' );
									              yourself).
								             (Dictionary new
									              at: 'types' put: (types value: '1' value: 'SmallFloat64');
									              at: 'fastMath' put: true;
									              at: 'branchless' put: true;
									              at: 'sources' put: #( 'b' );
									              yourself) };
						             yourself)).
			           (self
				            makeSyntheticProfileEntryNamed: 'SelfMerge>>#plain'
				            bytecodes: #( 232 1 92 )
				            args: 0
				            temps: 0
				            literals: 2
				            extra: (Dictionary new
						             at: 'sources' put: #( 'a' );
						             at: 'aliases' put: #( 'SelfMerge>>#plain' );
						             yourself)) }.
	once := LLVMAOTProfileExporter mergeProfileJSONStrings: { profile }.
	methodsOf := [ :json |
	             ((LLVMAOTProfileAuditor parseJSONString: json) at: 'methods') collect: [ :each |
		             each removeKey: 'id' ifAbsent: [  ].
		             each ] ].
	self
		assert: (methodsOf value: once toJSONString) asSet
		equals: (methodsOf value: profile) asSet.
	self
		assert: (LLVMAOTProfileExporter mergeProfileJSONStrings: { profile. profile }) toJSONString
		equals: once toJSONString
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testSkippedIneligibleAndMalformedMethodsRecorded [
	"Methods with unsupported opcodes (storeIntoLiteralVariable) or malformed <llvmAot:> pragmas compiled while plugin was uninstalled are recorded in skipped"

	| cls cmStore cmBad exporter |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTSkipFixture
		       classVarNames: #( #Counter ).
	cls compile: 'bump
	<llvmAot>
	Counter := (Counter ifNil: [ 0 ]) + 1.
	^ Counter'.
	cls compile: 'bad: x
	<llvmAot: #invalidTarget>
	^ x + 1'.
	cmStore := cls >> #bump.
	cmBad := cls >> #bad:.

	exporter := LLVMAOTProfileExporter forMethods: { cmStore. cmBad } target: #all sourceTag: 'skip-test'.
	self assert: exporter entries isEmpty.
	self assert: exporter skipped size equals: 2.
	self assert: (exporter skipped anySatisfy: [ :assoc |
			 assoc key == cmStore and: [ assoc value includesSubstring: 'Unsupported SistaV1 opcode' ] ]).
	self assert: (exporter skipped anySatisfy: [ :assoc |
			 assoc key == cmBad and: [ assoc value includesSubstring: '#invalidTarget' ] ])
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testEdgeCasesPerTargetCapSanitizeIdAndControlCharEscaping [
	"Verify per-target maxEntries cap, sanitizeIdFor: edge cases, control-char JSON escaping, invalid target error, and nil description/sourceTag safety"

	| cls cmN1 cmN2 cmW1 exporter json longName |
	self
		should: [ LLVMCompiler aotAnnotatedMethodsForTarget: #gpu ]
		raise: Error.
	self
		should: [ LLVMAOTProfileExporter forMethods: #(  ) target: #gpu sourceTag: 'x' ]
		raise: Error.

	"sanitizeIdFor: empty, >48 chars, and non-ASCII"
	self assert: (LLVMAOTProfileExporter sanitizeIdFor: ':::' index: 0) equals: 'm000_'.
	longName := 'VeryLongClassNameForTestingTruncationBehavior>>#veryLongSelectorNameHere:withMoreArgs:'.
	self assert: (LLVMAOTProfileExporter sanitizeIdFor: longName index: 7) size equals: 5 + 48.
	self
		assert: (LLVMAOTProfileExporter sanitizeIdFor: 'Café>>#λx' index: 2)
		equals: 'm002_Caf_x'.

	"Per-target cap: maxEntries = 1 allows 1 native + 1 wasm, skipping a 2nd native"
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTCapFixture
		       classVarNames: #(  ).
	cls compile: 'n1: x
	<llvmAot: #native>
	^ x + 1'.
	cls compile: 'n2: x
	<llvmAot: #native>
	^ x - 1'.
	cls compile: 'w1: x
	<llvmAot: #wasm>
	^ x * x'.
	cmN1 := cls >> #n1:.
	cmN2 := cls >> #n2:.
	cmW1 := cls >> #w1:.

	exporter := LLVMAOTProfileExporter new
		            maxEntries: 1;
		            sourceTag: nil;
		            description: ('Line1' , String lf , String tab , 'Quote"End');
		            collectFromMethods: { cmN1. cmN2. cmW1 };
		            yourself.
	self assert: exporter entries size equals: 2.
	self assert: exporter skipped size equals: 1.
	self assert: exporter skipped first key == cmN2.
	self assert: (exporter skipped first value includesSubstring: 'exceeds maxEntries cap (1').

	json := exporter toJSONString.
	self assert: (json includesSubstring: '"Line1\n\tQuote\"End"').
	self assert: (json includesSubstring: '"pharo"').

	"Empty sourceTag falls back to 'pharo' during both live collection and mergeProfileJSON:, while nil/empty defaultSourceTag falls back to 'merged'"
	exporter := LLVMAOTProfileExporter new
		            sourceTag: '';
		            collectFromMethods: { cmN1 };
		            yourself.
	self assert: (exporter entries first at: 'sources') equals: #( 'pharo' ).

	json := self makeSyntheticProfileJSONWithEntries: {
			        (self
				         makeSyntheticProfileEntryNamed: 'TagFallback>>#m:'
				         bytecodes: #( 64 81 96 92 )
				         args: 1
				         temps: 1
				         literals: 2
				         extra: nil) }.
	exporter := LLVMAOTProfileExporter new
		            sourceTag: '';
		            mergeProfileJSON: json;
		            yourself.
	self assert: (exporter entries first at: 'sources') equals: #( 'pharo' ).

	exporter := LLVMAOTProfileExporter new
		            mergeProfileJSON: json defaultSourceTag: nil;
		            yourself.
	self assert: (exporter entries first at: 'sources') equals: #( 'merged' ).

	exporter := LLVMAOTProfileExporter new
		            mergeProfileJSON: json defaultSourceTag: '';
		            yourself.
	self assert: (exporter entries first at: 'sources') equals: #( 'merged' )
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testKnownSendLiteralsKindsExtractionAndJSONPlacement [
	"Verify exact 11 M7 Layer B whitelisted known-send selectors, 0-based literal extraction, and JSON field placement (after specializations, before id)"

	| kinds cls cm exporter entry json specPos kselPos idPos expectedSels |
	LLVMCompiler install.
	kinds := LLVMAOTProfileExporter knownSendKinds.
	self assert: kinds size equals: 11.
	expectedSels := #( #byteAt: #basicAt: #basicAt:put: #byteAt:put: #bitXor: #min: #max: #between:and: #sqrt #squared #asFloat ).
	self assert: kinds keys asArray equals: expectedSels.
	expectedSels withIndexDo: [ :sel :idx |
		| pair |
		pair := kinds at: sel.
		self assert: pair first equals: idx - 1.
		self assert: pair second equals: (sel occurrencesOf: $:) ].

	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTKnownSendFixture
		       classVarNames: #(  ).
	cls compile: 'mixBytes: a with: b
	<llvmAot>
	<llvmAotType: #a as: #ByteString>
	<llvmAotType: #b as: #SmallInteger>
	| x |
	x := (a byteAt: 1) bitXor: b.
	^ (x min: 255) max: 0'.
	cls compile: 'plainAdd: x
	<llvmAot>
	^ x + 1'.
	cm := cls >> #mixBytes:with:.

	exporter := LLVMAOTProfileExporter
		            forMethods: { cm. cls >> #plainAdd: }
		            target: #all
		            sourceTag: 'm7-test'.
	self assert: exporter entries size equals: 2.
	entry := exporter entries detect: [ :e | (e at: 'name') includesSubstring: 'mixBytes:with:' ].
	self assert: (entry includesKey: 'known_send_literals').
	self
		assert: ((entry at: 'known_send_literals') collect: #second) asSet
		equals: #( 'byteAt:' 'bitXor:' 'min:' 'max:' ) asSet.
	(entry at: 'known_send_literals') do: [ :pair |
		self assert: ((cm literalAt: pair first + 1) asString) equals: pair second ].

	"Live method without whitelisted selectors emits sticky empty known_send_literals (#()) so cross-image merges block false ksels"
	self
		assert: ((exporter entries detect: [ :e | (e at: 'name') includesSubstring: 'plainAdd:' ]) at: 'known_send_literals')
		equals: #(  ).

	"JSON serialization places known_send_literals immediately after specializations and before id"
	json := (LLVMAOTProfileExporter forMethods: { cm } target: #all sourceTag: 'm7-test') toJSONString.
	specPos := json findString: '"specializations"'.
	kselPos := json findString: '"known_send_literals"'.
	idPos := json findString: '"id"'.
	self assert: specPos > 0.
	self assert: kselPos > specPos.
	self assert: idPos > kselPos
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testKnownSendLiteralsNormalizationAndMalformedDrop [
	"Valid unsorted/duplicate known_send_literals are sorted & deduplicated; empty list [] is preserved as sticky empty #(); malformed shapes (including null and selector/class-binding slots numLiterals-2..numLiterals-1) drop the field with a warning without rejecting the entry"

	| exporter bc rawValid norm err rawEmpty normEmpty badCases |
	exporter := LLVMAOTProfileExporter new.
	bc := #( 64 65 144 66 145 64 146 92 ).
	rawValid := self
		            makeSyntheticProfileEntryNamed: 'M7Norm>>#a:b:c:'
		            bytecodes: bc
		            args: 3
		            temps: 3
		            literals: 6
		            extra: (Dictionary new
				             at: 'known_send_literals'
				             put: #( #( 3 'between:and:' ) #( 0 'bitXor:' ) #( 0 'bitXor:' ) #( 1 'min:' ) );
				             yourself).
	err := nil.
	norm := exporter validateAndNormalizeProfileEntry: rawValid ifInvalid: [ :m | err := m. nil ].
	self assert: err isNil.
	self assert: exporter warnings isEmpty.
	self
		assert: (norm at: 'known_send_literals')
		equals: #( #( 0 'bitXor:' ) #( 1 'min:' ) #( 3 'between:and:' ) ).

	rawEmpty := self
		            makeSyntheticProfileEntryNamed: 'M7Norm>>#empty:'
		            bytecodes: bc
		            args: 3
		            temps: 3
		            literals: 6
		            extra: (Dictionary new
				             at: 'known_send_literals' put: #(  );
				             yourself).
	normEmpty := exporter validateAndNormalizeProfileEntry: rawEmpty ifInvalid: [ :m | err := m. nil ].
	self assert: err isNil.
	self assert: exporter warnings isEmpty.
	self assert: (normEmpty at: 'known_send_literals') equals: #(  ).

	badCases := {
		            nil.
		            'not-a-list'.
		            #( #( 0 ) ).
		            { { true. 'bitXor:' } }.
		            #( #( -1 'bitXor:' ) ).
		            #( #( 4 'bitXor:' ) ).
		            #( #( 5 'bitXor:' ) ).
		            #( #( 6 'bitXor:' ) ).
		            #( #( 0 'notWhitelisted:' ) ).
		            #( #( 0 'bitXor:' ) #( 0 'min:' ) ) }.
	badCases do: [ :bad |
		| eb nb |
		err := nil.
		eb := self
			      makeSyntheticProfileEntryNamed: 'M7Bad>>#x:y:z:'
			      bytecodes: bc
			      args: 3
			      temps: 3
			      literals: 6
			      extra: (Dictionary new
					       at: 'known_send_literals' put: bad;
					       yourself).
		nb := exporter validateAndNormalizeProfileEntry: eb ifInvalid: [ :m | err := m. nil ].
		self assert: err isNil.
		self deny: (nb includesKey: 'known_send_literals') ].
	self assert: exporter warnings isNotEmpty.
	self assert: exporter warnings size equals: badCases size
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testMergeSixPermutationsByteIdenticalDeterminism [
	"Merging 3 overlapping profiles [A, B, C] across all 6 permutations produces byte-identical JSON for aot_unroll conflict drop, aot_vectorize union, specializations, known_send_literals intersection (with absent = no opinion), sources, aliases, canonical name, and 4-spec cap"

	| bc eA eB eC jsonA jsonB jsonC perms outputs parsed m specs disjointA disjointB disjointC disjointOutputs |
	bc := #( 64 65 144 66 145 64 146 92 ).
	eA := self
		      makeSyntheticProfileEntryNamed: 'KernelA>>#sum:b:c:'
		      bytecodes: bc
		      args: 3
		      temps: 3
		      literals: 8
		      extra: (Dictionary new
				       at: 'sources' put: #( 'p1' );
				       at: 'aliases' put: #( 'KernelA>>#sum:b:c:' );
				       at: 'aot_unroll' put: 4;
				       at: 'aot_vectorize' put: true;
				       at: 'known_send_literals' put: #( #( 0 'bitXor:' ) #( 1 'min:' ) #( 2 'max:' ) );
				       at: 'specializations' put: {
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
								        at: 'unroll' put: 4;
								        at: 'vectorize' put: true;
								        at: 'sources' put: #( 'p1' );
								        yourself).
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'Array'; yourself);
								        at: 'unroll' put: 2;
								        at: 'sources' put: #( 'p1' );
								        yourself) };
				       yourself).
	eB := self
		      makeSyntheticProfileEntryNamed: 'KernelB>>#sum:b:c:'
		      bytecodes: bc
		      args: 3
		      temps: 3
		      literals: 8
		      extra: (Dictionary new
				       at: 'sources' put: #( 'p2' );
				       at: 'aliases' put: #( 'KernelB>>#sum:b:c:' );
				       at: 'aot_unroll' put: 8;
				       at: 'aot_vectorize' put: false;
				       at: 'known_send_literals' put: #( #( 0 'bitXor:' ) #( 2 'max:' ) #( 3 'between:and:' ) );
				       at: 'specializations' put: {
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
								        at: 'unroll' put: 4;
								        at: 'vectorize' put: true;
								        at: 'sources' put: #( 'p2' );
								        yourself).
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'Array'; yourself);
								        at: 'unroll' put: 8;
								        at: 'sources' put: #( 'p2' );
								        yourself).
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'ByteString'; at: 'self' put: 'SmallInteger'; yourself);
								        at: 'unroll' put: 4;
								        at: 'sources' put: #( 'p2' );
								        yourself).
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'WordArray'; yourself);
								        at: 'sources' put: #( 'p2' );
								        yourself) };
				       yourself).
	"C has NO known_send_literals (absent = no opinion), repeats unroll 4 (must stay dropped!), and adds a 5th specialization to exercise the 4-spec cap"
	eC := self
		      makeSyntheticProfileEntryNamed: 'KernelC>>#sum:b:c:'
		      bytecodes: bc
		      args: 3
		      temps: 3
		      literals: 8
		      extra: (Dictionary new
				       at: 'sources' put: #( 'p3' );
				       at: 'aliases' put: #( 'KernelC>>#sum:b:c:' );
				       at: 'aot_unroll' put: 4;
				       at: 'aot_vectorize' put: true;
				       at: 'specializations' put: {
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself);
								        at: 'unroll' put: 4;
								        at: 'vectorize' put: true;
								        at: 'sources' put: #( 'p3' );
								        yourself).
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'Array'; yourself);
								        at: 'unroll' put: 2;
								        at: 'sources' put: #( 'p3' );
								        yourself).
						       (Dictionary new
								        at: 'types' put: (Dictionary new at: '0' put: 'Float64Array'; yourself);
								        at: 'sources' put: #( 'p3' );
								        yourself) };
				       yourself).

	jsonA := self makeSyntheticProfileJSONWithEntries: { eA }.
	jsonB := self makeSyntheticProfileJSONWithEntries: { eB }.
	jsonC := self makeSyntheticProfileJSONWithEntries: { eC }.

	perms := {
		         { jsonA. jsonB. jsonC }.
		         { jsonA. jsonC. jsonB }.
		         { jsonB. jsonA. jsonC }.
		         { jsonB. jsonC. jsonA }.
		         { jsonC. jsonA. jsonB }.
		         { jsonC. jsonB. jsonA } }.
	outputs := perms collect: [ :perm |
		           (LLVMAOTProfileExporter
			            mergeProfileJSONStrings: perm
			            maxEntries: 512
			            description: '6-perm test') toJSONString ].

	2 to: 6 do: [ :i |
		self assert: (outputs at: i) equals: outputs first ].

	parsed := LLVMAOTProfileAuditor parseJSONString: outputs first.
	self assert: (parsed at: 'method_count') equals: 1.
	m := (parsed at: 'methods') first.
	self assert: (m at: 'name') equals: 'KernelA>>#sum:b:c:'.
	self assert: (m at: 'sources') asArray equals: #( 'p1' 'p2' 'p3' ).
	self assert: (m at: 'aliases') asArray equals: #( 'KernelA>>#sum:b:c:' 'KernelB>>#sum:b:c:' 'KernelC>>#sum:b:c:' ).
	self deny: (m includesKey: 'aot_unroll').
	self assert: (m at: 'aot_vectorize') equals: true.
	self
		assert: ((m at: 'known_send_literals') collect: #asArray) asArray
		equals: #( #( 0 'bitXor:' ) #( 2 'max:' ) ).
	"5 distinct specs capped deterministically to top 4 (2-arg spec first, then Array, ByteArray, Float64Array; WordArray dropped)"
	specs := m at: 'specializations'.
	self assert: specs size equals: 4.
	self assert: ((specs at: 1) at: 'types') equals: (Dictionary new at: 'self' put: 'SmallInteger'; at: '0' put: 'ByteString'; yourself).
	self assert: ((specs at: 2) at: 'types') equals: (Dictionary new at: '0' put: 'Array'; yourself).
	self deny: ((specs at: 2) includesKey: 'unroll').
	self assert: ((specs at: 3) at: 'types') equals: (Dictionary new at: '0' put: 'ByteArray'; yourself).
	self assert: ((specs at: 3) at: 'unroll') equals: 4.
	self assert: ((specs at: 3) at: 'vectorize') equals: true.
	self assert: ((specs at: 4) at: 'types') equals: (Dictionary new at: '0' put: 'Float64Array'; yourself).

	"Disjoint known_send_literals intersection stays empty across all 6 permutations even when 3rd entry matches 1st"
	disjointA := self makeSyntheticProfileJSONWithEntries: {
			             (self makeSyntheticProfileEntryNamed: 'D>>#m:b:c:' bytecodes: bc args: 3 temps: 3 literals: 8
					              extra: (Dictionary new at: 'known_send_literals' put: #( #( 0 'bitXor:' ) ); yourself)) }.
	disjointB := self makeSyntheticProfileJSONWithEntries: {
			             (self makeSyntheticProfileEntryNamed: 'D>>#m:b:c:' bytecodes: bc args: 3 temps: 3 literals: 8
					              extra: (Dictionary new at: 'known_send_literals' put: #( #( 1 'min:' ) ); yourself)) }.
	disjointC := self makeSyntheticProfileJSONWithEntries: {
			             (self makeSyntheticProfileEntryNamed: 'D>>#m:b:c:' bytecodes: bc args: 3 temps: 3 literals: 8
					              extra: (Dictionary new at: 'known_send_literals' put: #( #( 0 'bitXor:' ) ); yourself)) }.
	disjointOutputs := {
		                   { disjointA. disjointB. disjointC }.
		                   { disjointA. disjointC. disjointB }.
		                   { disjointB. disjointA. disjointC }.
		                   { disjointB. disjointC. disjointA }.
		                   { disjointC. disjointA. disjointB }.
		                   { disjointC. disjointB. disjointA } } collect: [ :perm |
		                   | exp |
		                   exp := LLVMAOTProfileExporter
			                          mergeProfileJSONStrings: perm
			                          maxEntries: 512
			                          description: 'disjoint'.
		                   self assert: (exp entries first at: 'known_send_literals') equals: #(  ).
		                   exp toJSONString ].
	2 to: 6 do: [ :i |
		self assert: (disjointOutputs at: i) equals: disjointOutputs first ]
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testMergeSchemaValidation1024ByteCapAnd512EntryCap [
	"Verify 1024-byte cap acceptance/rejection, invalid specialization/hint schema rejection, and per-target 512-entry cap during profile merging"

	| exporter badSpecs okLens bc1025 entry1025 err merged512Entries wasmEntry extraNativeEntry json512 jsonExtra expCap |
	exporter := LLVMAOTProfileExporter new.

	"1024-byte cap: 513, 514, 1024 accepted; 1025 rejected"
	okLens := #( 513 514 1024 ).
	okLens do: [ :len |
		| bc e norm |
		bc := (ByteArray new: len withAll: 95)
			      at: len put: 88;
			      yourself.
		self assert: (LLVMAOTEligibility checkBytecodes: bc) isEligible.
		e := self
			     makeSyntheticProfileEntryNamed: 'M8Cap>>#len' , len asString
			     bytecodes: bc
			     args: 0
			     temps: 1
			     literals: 4
			     extra: nil.
		err := nil.
		norm := exporter validateAndNormalizeProfileEntry: e ifInvalid: [ :m | err := m. nil ].
		self assert: err isNil.
		self assert: (norm at: 'bc_len') equals: len ].

	bc1025 := (ByteArray new: 1025 withAll: 95)
		          at: 1025 put: 88;
		          yourself.
	self deny: (LLVMAOTEligibility checkBytecodes: bc1025) isEligible.
	entry1025 := self
		             makeSyntheticProfileEntryNamed: 'M8Cap>>#len1025'
		             bytecodes: bc1025
		             args: 0
		             temps: 1
		             literals: 4
		             extra: nil.
	err := nil.
	exporter validateAndNormalizeProfileEntry: entry1025 ifInvalid: [ :m | err := m. nil ].
	self assert: err notNil.
	self assert: (err includesSubstring: '1024').

	"Reject invalid schema cases (invalid types, non-ASCII/leading-zero arg keys, bad unroll/vectorize, unknown keys)"
	badSpecs := {
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: (Dictionary new at: '0' put: 'Float'; yourself); yourself) }; yourself).
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: Dictionary new; yourself) }; yourself).
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: (Dictionary new at: '1' put: 'SmallInteger'; yourself); yourself) }; yourself).
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: (Dictionary new at: '-1' put: 'SmallInteger'; yourself); yourself) }; yourself).
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: (Dictionary new at: '00' put: 'SmallInteger'; yourself); yourself) }; yourself).
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: (Dictionary new at: (String with: (Character codePoint: 16r00B2)) put: 'SmallInteger'; yourself); yourself) }; yourself).
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: (Dictionary new at: (String with: (Character codePoint: 16r0661)) put: 'SmallInteger'; yourself); yourself) }; yourself).
		            (Dictionary new at: 'aot_unroll' put: 0; yourself).
		            (Dictionary new at: 'aot_unroll' put: 33; yourself).
		            (Dictionary new at: 'aot_unroll' put: true; yourself).
		            (Dictionary new at: 'aot_unroll' put: '4'; yourself).
		            (Dictionary new at: 'aot_vectorize' put: 1; yourself).
		            (Dictionary new at: 'aot_vectorize' put: 'true'; yourself).
		            (Dictionary new at: 'specializations' put: { (Dictionary new at: 'types' put: (Dictionary new at: '0' put: 'ByteArray'; yourself); at: 'extra_bogus' put: 1; yourself) }; yourself) }.
	badSpecs do: [ :extra |
		| badEntry norm |
		err := nil.
		badEntry := self
			            makeSyntheticProfileEntryNamed: 'Bad>>#m:'
			            bytecodes: #( 64 81 96 92 )
			            args: 1
			            temps: 1
			            literals: 2
			            extra: extra.
		norm := exporter validateAndNormalizeProfileEntry: badEntry ifInvalid: [ :m | err := m. nil ].
		self assert: norm isNil.
		self assert: err notNil ].

	"Per-target 512-entry cap: 512 native + 1 wasm accepted, 513th native skipped"
	merged512Entries := (0 to: 511) collect: [ :i |
		                    | bc |
		                    bc := { 232. i bitAnd: 255. 232. (i bitShift: -8) bitAnd: 255. 96. 92 }.
		                    self
			                    makeSyntheticProfileEntryNamed: 'Cap>>#m' , i asString
			                    bytecodes: bc
			                    args: 0
			                    temps: 0
			                    literals: 2
			                    extra: (Dictionary new at: 'aot_target' put: 'native'; yourself) ].
	wasmEntry := self
		             makeSyntheticProfileEntryNamed: 'Cap>>#wasmOk:'
		             bytecodes: #( 64 81 96 92 )
		             args: 1
		             temps: 1
		             literals: 2
		             extra: (Dictionary new at: 'aot_target' put: 'wasm'; yourself).
	extraNativeEntry := self
		                    makeSyntheticProfileEntryNamed: 'Cap>>#nativeOver:'
		                    bytecodes: #( 64 80 96 92 )
		                    args: 1
		                    temps: 1
		                    literals: 2
		                    extra: (Dictionary new at: 'aot_target' put: 'native'; yourself).

	json512 := self makeSyntheticProfileJSONWithEntries: merged512Entries.
	jsonExtra := self makeSyntheticProfileJSONWithEntries: { wasmEntry. extraNativeEntry }.
	expCap := LLVMAOTProfileExporter
		          mergeProfileJSONStrings: { json512. jsonExtra }
		          maxEntries: 512
		          description: 'cap test'.
	self assert: expCap entries size equals: 513.
	self assert: expCap skipped size equals: 1.
	self assert: expCap skipped first key equals: 'Cap>>#nativeOver:'.
	self assert: (expCap skipped first value includesSubstring: '512')
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testCuratedMethodSpecsAndCuratedPragmaExport [
	"Verify curatedMethodSpecs registry completeness, class-side entries, curated ordering, and curated+pragma combined export"

	| specs specSet cls curatedExp combinedExp combinedWasmExp names benchIdx pointPlusIdx fileRef mergedExp |
	LLVMCompiler install.
	specs := LLVMAOTProfileExporter curatedMethodSpecs.
	self assert: specs size equals: 210.
	self assert: specs first equals: #( 'Integer' false #benchmark ).
	self assert: specs second equals: #( 'Integer' false #benchFib ).
	self assert: (specs includes: #( 'Point' true #x:y: )).
	self assert: (specs includes: #( 'Margin' true #fromNumber: )).
	self assert: (specs includes: #( 'Rectangle' true #origin:corner: )).
	self assert: (specs includes: #( 'Association' true #key:value: )).
	"No duplicates in curatedMethodSpecs"
	specSet := (specs collect: [ :sp | sp first , ':' , sp second asString , ':' , sp third asString ]) asSet.
	self assert: specSet size equals: specs size.

	curatedExp := LLVMAOTProfileExporter forCuratedSystemSourceTag: 'curated-test'.
	self assert: curatedExp entries size > 50.
	names := curatedExp entries collect: [ :e | e at: 'name' ].
	benchIdx := names indexOf: 'Integer>>#benchmark'.
	pointPlusIdx := names indexOf: 'Point>>#+'.
	self assert: benchIdx > 0.
	self assert: pointPlusIdx > benchIdx.

	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTCuratedPlusPragmaFixture
		       classVarNames: #(  ).
	cls compile: 'nativeOnly: x
	<llvmAot: #native>
	^ x + 11'.
	cls compile: 'wasmOnly: x
	<llvmAot: #wasm>
	^ x * x + 22'.

	combinedExp := LLVMAOTProfileExporter
		               forCuratedAndPragmaSystemTarget: #all
		               sourceTag: 'combined-test'.
	self assert: (combinedExp entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTCuratedPlusPragmaFixture>>#nativeOnly:' ]).
	self assert: (combinedExp entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTCuratedPlusPragmaFixture>>#wasmOnly:' ]).
	self assert: (combinedExp entries anySatisfy: [ :e | (e at: 'name') = 'Integer>>#benchmark' ]).

	combinedWasmExp := LLVMAOTProfileExporter
		                   forCuratedAndPragmaSystemTarget: #wasm
		                   sourceTag: 'combined-wasm'.
	self assert: (combinedWasmExp entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTCuratedPlusPragmaFixture>>#wasmOnly:' ]).
	self deny: (combinedWasmExp entries anySatisfy: [ :e | (e at: 'name') = 'LLVMAOTCuratedPlusPragmaFixture>>#nativeOnly:' ]).

	"File merge round-trip via mergeProfileFileNamed:"
	fileRef := FileLocator temp / ('llvm_aot_curated_merge_' , 100000 atRandom asString , '.json').
	temporaryFiles add: fileRef.
	curatedExp writeToFileNamed: fileRef fullName.
	mergedExp := LLVMAOTProfileExporter new
		             mergeProfileFileNamed: fileRef fullName;
		             yourself.
	self assert: mergedExp entries size equals: curatedExp entries size
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testOverCapSixPermutationsAndLivePlusJSONOrderDeterminism [
	"Merging 5 entries across 3 profiles with maxEntries = 3 (including a #native + #wasm twin widening to #all) yields byte-identical JSON across all 6 permutations, and live + JSON-only merges sort JSON-only entries deterministically after live order"

	| e1 e2Native e2Wasm e3 e4 e5 p1 p2 p3 perms outputs parsed methods cls cmLive jsonA jsonB expAB expBA |
	e1 := self
		      makeSyntheticProfileEntryNamed: 'CapOrd>>#a1'
		      bytecodes: #( 232 1 92 )
		      args: 0
		      temps: 0
		      literals: 2
		      extra: (Dictionary new at: 'sources' put: #( 's1' ); yourself).
	e2Native := self
		            makeSyntheticProfileEntryNamed: 'CapOrd>>#b2'
		            bytecodes: #( 232 2 92 )
		            args: 0
		            temps: 0
		            literals: 2
		            extra: (Dictionary new
				             at: 'aot_target' put: 'native';
				             at: 'sources' put: #( 's1' );
				             yourself).
	e2Wasm := self
		          makeSyntheticProfileEntryNamed: 'CapOrd>>#b2'
		          bytecodes: #( 232 2 92 )
		          args: 0
		          temps: 0
		          literals: 2
		          extra: (Dictionary new
				           at: 'aot_target' put: 'wasm';
				           at: 'sources' put: #( 's2' );
				           yourself).
	e3 := self
		      makeSyntheticProfileEntryNamed: 'CapOrd>>#c3'
		      bytecodes: #( 232 3 92 )
		      args: 0
		      temps: 0
		      literals: 2
		      extra: (Dictionary new at: 'sources' put: #( 's2' ); yourself).
	e4 := self
		      makeSyntheticProfileEntryNamed: 'CapOrd>>#d4'
		      bytecodes: #( 232 4 92 )
		      args: 0
		      temps: 0
		      literals: 2
		      extra: (Dictionary new at: 'sources' put: #( 's3' ); yourself).
	e5 := self
		      makeSyntheticProfileEntryNamed: 'CapOrd>>#e5'
		      bytecodes: #( 232 5 92 )
		      args: 0
		      temps: 0
		      literals: 2
		      extra: (Dictionary new at: 'sources' put: #( 's3' ); yourself).

	p1 := self makeSyntheticProfileJSONWithEntries: { e5. e2Native }.
	p2 := self makeSyntheticProfileJSONWithEntries: { e3. e2Wasm }.
	p3 := self makeSyntheticProfileJSONWithEntries: { e4. e1 }.

	perms := {
		         { p1. p2. p3 }.
		         { p1. p3. p2 }.
		         { p2. p1. p3 }.
		         { p2. p3. p1 }.
		         { p3. p1. p2 }.
		         { p3. p2. p1 } }.
	outputs := perms collect: [ :perm |
		           | exp |
		           exp := LLVMAOTProfileExporter
			                  mergeProfileJSONStrings: perm
			                  maxEntries: 3
			                  description: 'over-cap 6-perm'.
		           self assert: exp entries size equals: 3.
		           self assert: exp skipped size equals: 2.
		           self assert: (exp skipped allSatisfy: [ :assoc |
				            assoc value includesSubstring: 'exceeds maxEntries cap (3' ]).
		           exp toJSONString ].
	2 to: 6 do: [ :i |
		self assert: (outputs at: i) equals: outputs first ].

	parsed := LLVMAOTProfileAuditor parseJSONString: outputs first.
	methods := parsed at: 'methods'.
	self assert: (methods collect: [ :m | m at: 'name' ]) asArray equals: #( 'CapOrd>>#a1' 'CapOrd>>#b2' 'CapOrd>>#c3' ).
	self assert: (methods collect: [ :m | m at: 'id' ]) asArray equals: #( 'm000_CapOrd_a1' 'm001_CapOrd_b2' 'm002_CapOrd_c3' ).
	"b2 was widened cleanly from native + wasm -> all (aot_target omitted)"
	self deny: ((methods at: 2) includesKey: 'aot_target').
	self assert: ((methods at: 2) at: 'sources') asArray equals: #( 's1' 's2' ).

	"Live image entries come first in image order; appended JSON-only entries are sorted deterministically regardless of merge order"
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTLivePlusJSONOrderFixture
		       classVarNames: #(  ).
	cls compile: 'zLive: x
	<llvmAot>
	^ x + 1'.
	cmLive := cls >> #zLive:.
	jsonA := self makeSyntheticProfileJSONWithEntries: { e3 }.
	jsonB := self makeSyntheticProfileJSONWithEntries: { e1 }.

	expAB := (LLVMAOTProfileExporter forMethods: { cmLive } target: #all sourceTag: 'live')
		         mergeProfileJSON: jsonA defaultSourceTag: 'jA';
		         mergeProfileJSON: jsonB defaultSourceTag: 'jB';
		         yourself.
	expBA := (LLVMAOTProfileExporter forMethods: { cmLive } target: #all sourceTag: 'live')
		         mergeProfileJSON: jsonB defaultSourceTag: 'jB';
		         mergeProfileJSON: jsonA defaultSourceTag: 'jA';
		         yourself.
	self assert: expAB toJSONString equals: expBA toJSONString.
	self
		assert: (expAB entries collect: [ :e | e at: 'name' ]) asArray
		equals: #( 'LLVMAOTLivePlusJSONOrderFixture>>#zLive:' 'CapOrd>>#a1' 'CapOrd>>#c3' )
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testStickyEmptyKnownSendLiteralsAssociativeRoundTrip [
	"Empty known_send_literals [] is sticky across JSON round-trips so incremental merges are strictly associative, live methods with 0 whitelisted literals block false ksels, and pre-M7 absent keys remain no-opinion"

	| bc jsonA jsonB jsonC onePass abJSON abThenC bcJSON aThenBC cls cmZero liveExp twinEntry twinJSON mergedLive preM7A preM7B preM7Merged preM7PlusA |
	bc := #( 64 65 144 92 ).
	jsonA := self makeSyntheticProfileJSONWithEntries: {
			         (self makeSyntheticProfileEntryNamed: 'Assoc>>#m:' bytecodes: bc args: 2 temps: 2 literals: 6
					          extra: (Dictionary new
							           at: 'sources' put: #( 'pA' );
							           at: 'aliases' put: #( 'Assoc>>#m:' );
							           at: 'known_send_literals' put: #( #( 0 'min:' ) );
							           yourself)) }.
	jsonB := self makeSyntheticProfileJSONWithEntries: {
			         (self makeSyntheticProfileEntryNamed: 'Assoc>>#m:' bytecodes: bc args: 2 temps: 2 literals: 6
					          extra: (Dictionary new
							           at: 'sources' put: #( 'pB' );
							           at: 'aliases' put: #( 'Assoc>>#m:' );
							           at: 'known_send_literals' put: #( #( 0 'max:' ) );
							           yourself)) }.
	jsonC := self makeSyntheticProfileJSONWithEntries: {
			         (self makeSyntheticProfileEntryNamed: 'Assoc>>#m:' bytecodes: bc args: 2 temps: 2 literals: 6
					          extra: (Dictionary new
							           at: 'sources' put: #( 'pC' );
							           at: 'aliases' put: #( 'Assoc>>#m:' );
							           at: 'known_send_literals' put: #( #( 0 'min:' ) );
							           yourself)) }.

	onePass := (LLVMAOTProfileExporter
		            mergeProfileJSONStrings: { jsonA. jsonB. jsonC }
		            maxEntries: 512
		            description: 'assoc') toJSONString.
	self assert: (onePass includesSubstring: '"known_send_literals": []').

	abJSON := (LLVMAOTProfileExporter
		           mergeProfileJSONStrings: { jsonA. jsonB }
		           maxEntries: 512
		           description: 'assoc') toJSONString.
	self assert: (abJSON includesSubstring: '"known_send_literals": []').
	abThenC := (LLVMAOTProfileExporter
		            mergeProfileJSONStrings: { abJSON. jsonC }
		            maxEntries: 512
		            description: 'assoc') toJSONString.
	self assert: abThenC equals: onePass.

	bcJSON := (LLVMAOTProfileExporter
		           mergeProfileJSONStrings: { jsonB. jsonC }
		           maxEntries: 512
		           description: 'assoc') toJSONString.
	self assert: (bcJSON includesSubstring: '"known_send_literals": []').
	aThenBC := (LLVMAOTProfileExporter
		            mergeProfileJSONStrings: { jsonA. bcJSON }
		            maxEntries: 512
		            description: 'assoc') toJSONString.
	self assert: aThenBC equals: onePass.

	"Live method with 0 whitelisted literals merges as empty Set (NOT nil) and blocks false ksel from a twin"
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMAOTZeroKselLiveFixture
		       classVarNames: #(  ).
	cls compile: 'noKsel: x
	<llvmAot>
	^ x hash + 1'.
	cmZero := cls >> #noKsel:.
	self assert: cmZero numLiterals >= 3.
	liveExp := LLVMAOTProfileExporter forMethods: { cmZero } target: #all sourceTag: 'live-zero'.
	self assert: (liveExp entries first at: 'known_send_literals') equals: #(  ).

	twinEntry := liveExp entries first copy.
	twinEntry at: 'known_send_literals' put: #( #( 0 'min:' ) ).
	twinEntry at: 'bytecodes' put: (twinEntry at: 'bytecodes') asArray.
	twinEntry at: 'sources' put: #( 'twin' ).
	twinEntry removeKey: 'id' ifAbsent: [  ].
	twinJSON := self makeSyntheticProfileJSONWithEntries: { twinEntry }.

	mergedLive := (LLVMAOTProfileExporter forMethods: { cmZero } target: #all sourceTag: 'live-zero')
		              mergeProfileJSON: twinJSON defaultSourceTag: 'twin';
		              yourself.
	self assert: (mergedLive entries first at: 'known_send_literals') equals: #(  ).

	"Pre-M7 entries lacking known_send_literals remain absent (nil = no opinion)"
	preM7A := self makeSyntheticProfileJSONWithEntries: {
			          (self makeSyntheticProfileEntryNamed: 'PreM7>>#m:' bytecodes: bc args: 2 temps: 2 literals: 6
					           extra: (Dictionary new at: 'sources' put: #( 'old1' ); yourself)) }.
	preM7B := self makeSyntheticProfileJSONWithEntries: {
			          (self makeSyntheticProfileEntryNamed: 'PreM7>>#m:' bytecodes: bc args: 2 temps: 2 literals: 6
					           extra: (Dictionary new at: 'sources' put: #( 'old2' ); yourself)) }.
	preM7Merged := LLVMAOTProfileExporter
		               mergeProfileJSONStrings: { preM7A. preM7B }
		               maxEntries: 512
		               description: 'pre-m7'.
	self deny: (preM7Merged entries first includesKey: 'known_send_literals').

	preM7PlusA := LLVMAOTProfileExporter
		              mergeProfileJSONStrings: { preM7A. jsonA }
		              maxEntries: 512
		              description: 'pre-m7-plus'.
	self assert: (preM7PlusA entries first at: 'known_send_literals') equals: #( #( 0 'min:' ) )
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testFastMathIsDroppedWhenImageHasPlainTwin [
	"A static entry is found by header and bytecodes only, so a plain twin would run the relaxed code."

	| fast plain body exporter |
	fast := self
		        newNamedSubclassOf: Object
		        named: #LLVMAOTFastTwinFixture
		        classVarNames: #(  ).
	plain := self
		         newNamedSubclassOf: Object
		         named: #LLVMAOTPlainTwinFixture
		         classVarNames: #(  ).
	body := '
	| s |
	s := 0.0.
	1 to: arr size do: [ :i | s := s + (arr at: i) ].
	^ s'.
	fast compile: 'twinSum: arr
	<llvmAot>
	<llvmFastMath>
	<llvmAotVectorize>
	<llvmAotType: #arr as: #Float64Array>' , body.

	exporter := LLVMAOTProfileExporter forMethods: { fast >> #twinSum: } target: #all sourceTag: 'twin'.
	self assert: (exporter entries first at: 'aot_fast_math').
	self assert: exporter warnings isEmpty.

	plain compile: 'twinSum: arr' , body.
	exporter := LLVMAOTProfileExporter forMethods: { fast >> #twinSum: } target: #all sourceTag: 'twin'.
	self deny: (exporter entries first at: 'aot_fast_math' ifAbsent: [ false ]).
	(exporter entries first at: 'specializations') do: [ :spec |
		self deny: (spec at: 'fastMath' ifAbsent: [ false ]) ].
	self assert: exporter warnings size equals: 1.

	plain compile: 'twinSum: arr
	<llvmFastMath>' , body.
	exporter := LLVMAOTProfileExporter forMethods: { fast >> #twinSum: } target: #all sourceTag: 'twin'.
	self assert: (exporter entries first at: 'aot_fast_math')
]

{ #category : 'tests' }
LLVMAOTProfileExporterTest >> testFastMathIsDroppedWhenAPlainTwinIsExportedToo [
	"The plain twin is not installed, so only the merge of the two exported methods can find it. Methods are merged in the order of their names."

	| plain plainMethod |
	plain := self
		         newNamedSubclassOf: Object
		         named: #LLVMAOTPlainTwinFixture
		         classVarNames: #(  ).
	plain compile: 'twinInc: x
	<llvmAot>
	^ x + 1.25'.
	plainMethod := plain >> #twinInc:.
	plain removeSelector: #twinInc:.
	#( #LLVMAOTFastTwinFixture #LLVMAOTRelaxedTwinFixture ) do: [ :fastName |
		| fast |
		fast := self newNamedSubclassOf: Object named: fastName classVarNames: #(  ).
		#( '' '
	<llvmAotType: #x as: #SmallFloat64>' ) do: [ :type |
			| exporter entry |
			fast compile: 'twinInc: x
	<llvmAot>
	<llvmFastMath>' , type , '
	^ x + 1.25'.
			exporter := LLVMAOTProfileExporter
				            forMethods: { fast >> #twinInc:. plainMethod }
				            target: #all
				            sourceTag: 'twin'.
			self assert: exporter entries size equals: 1.
			entry := exporter entries first.
			self deny: (entry includesKey: 'aot_fast_math').
			self assert: (entry includesKey: 'specializations') equals: type isNotEmpty.
			(entry at: 'specializations' ifAbsent: [ #(  ) ]) do: [ :spec |
				self deny: (spec includesKey: 'fastMath') ].
			self
				assert: exporter warnings asArray
				equals: { fastName
					, '>>#twinInc:: dropped <llvmFastMath>, because LLVMAOTPlainTwinFixture>>#twinInc: has the same bytecodes without this pragma' } ] ]
]

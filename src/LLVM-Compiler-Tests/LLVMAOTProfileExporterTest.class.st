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
LLVMAOTProfileExporterTest >> newNamedSubclassOf: aSuperclass named: aSymbol classVarNames: cvarNames [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol
		        sharedVariables: cvarNames;
		        package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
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
	"JSON output escapes backslashes (e.g. selector \\), formats sanitizeId like extract_aot_profile.py, and writes cleanly to disk"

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
	self assert: (exporter skipped first value includesSubstring: 'limit (1 methods) exceeded').

	json := exporter toJSONString.
	self assert: (json includesSubstring: '"Line1\n\tQuote\"End"').
	self assert: (json includesSubstring: '"pharo"')
]

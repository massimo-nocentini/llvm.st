"
I test Milestone M4b Pass 3 AOT specialization and loop hint pragmas (`<llvmAotType:as:>`, `<llvmAotUnroll:>`, `<llvmAotVectorize>`) across `LLVMAOTPragmaPlugin`, `LLVMAOTProfileExporter`, and `LLVMCompiler`.
"
Class {
	#name : 'LLVMAOTSpecializationTest',
	#superclass : 'TestCase',
	#instVars : [
		'previouslyInstalledPlugins',
		'temporaryGlobalClasses'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'helpers' }
LLVMAOTSpecializationTest >> newNamedSubclassOf: aSuperclass named: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMAOTSpecializationTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	temporaryGlobalClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMAOTSpecializationTest >> tearDown [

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
LLVMAOTSpecializationTest >> testCompositionWithInlineSelfTailRecursiveAndJit [
	"Pass 3 AOT type/loop hints compose cleanly with <llvmInlineSelf:>, <llvmTailRecursive>, and <llvmJit:>"

	| cls cm exporter entry spec hints |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTSpecComposeFixture.
	cls compile: 'step: acc with: n
	^ acc + n'.
	cls compile: 'sumTo: n acc: acc
	<llvmInlineSelf: #(step:with:)>
	<llvmTailRecursive>
	<llvmAot>
	<llvmAotType: #n as: #SmallInteger>
	<llvmAotType: #acc as: #SmallInteger>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	<llvmJit: #eager>
	n = 0 ifTrue: [ ^ acc ].
	^ self sumTo: n - 1 acc: (self step: acc with: n)'.

	cm := cls >> #sumTo:acc:.
	self assert: (cls new sumTo: 10000 acc: 0) equals: 50005000.
	self assert: (LLVMCompiler aotEligibilityFor: cm) isEligible.
	self assert: (LLVMCompiler aotEligibilityFor: cm) hasBackwardJump.
	self assert: (LLVMCompiler jitHintsFor: cm) equals: (Dictionary newFrom: { #mode -> #eager. #noOSR -> false }).

	hints := LLVMCompiler aotHintsFor: cm.
	self assert: (hints at: #target) equals: #all.
	self assert: (hints at: #types) equals: (Dictionary newFrom: { '0' -> 'SmallInteger'. '1' -> 'SmallInteger' }).
	self assert: (hints at: #unroll) equals: 4.
	self assert: (hints at: #vectorize).

	exporter := LLVMAOTProfileExporter forMethods: { cm } target: #all sourceTag: 'compose'.
	self assert: exporter entries size equals: 1.
	self assert: exporter skipped isEmpty.
	entry := exporter entries first.
	self deny: (entry includesKey: 'aot_unroll').
	self deny: (entry includesKey: 'aot_vectorize').
	self assert: (entry at: 'specializations') size equals: 1.
	spec := (entry at: 'specializations') first.
	self assert: (spec at: 'types') equals: (Dictionary newFrom: { '0' -> 'SmallInteger'. '1' -> 'SmallInteger' }).
	self assert: (spec at: 'unroll') equals: 4.
	self assert: (spec at: 'vectorize').
	self assert: (spec at: 'sources') equals: #( 'compose' )
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testDeduplicationOrderIndependentConflictDropping [
	"Merge semantics ('absent means no opinion'):
	- unroll: nil + 4 -> 4 (preserved in all orders); 4 + 4 -> 4; 4 + 8 + 4 -> conflict (dropped in all orders, never re-introduced);
	- vectorize: false/absent + true -> true (opt-in logical OR union in all orders).
	Applies identically to both top-level generic hints and per-specialization hints."

	| cls cmA cmB cmC cmPlain exp1 exp2 exp3 exp4 exp5 e1 e2 e3 cmS1 cmS2 cmS3 cmSPlain expS1 expS2 expS3 expS4 spec1 spec2 cmMix1 cmMix2 expMixA expMixB |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTSpecConflictFixture.

	"Untyped twins with identical bytecode: unroll 4+vec, unroll 8 (no vec), unroll 4+vec, and unhinted plain"
	cls compile: 'u1: x
	<llvmAot>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	^ x + 1'.
	cls compile: 'u2: x
	<llvmAot>
	<llvmAotUnroll: 8>
	^ x + 1'.
	cls compile: 'u3: x
	<llvmAot>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	^ x + 1'.
	cls compile: 'u4: x
	<llvmAot>
	^ x + 1'.
	cmA := cls >> #u1:.
	cmB := cls >> #u2:.
	cmC := cls >> #u3:.
	cmPlain := cls >> #u4:.

	"Conflicting unroll (4, 8, 4) drops aot_unroll order-independently; vectorize (true, false, true) is opt-in union -> true"
	exp1 := LLVMAOTProfileExporter forMethods: { cmA. cmB. cmC } target: #all sourceTag: 'c'.
	self assert: exp1 entries size equals: 1.
	e1 := exp1 entries first.
	self deny: (e1 includesKey: 'aot_unroll').
	self assert: (e1 at: 'aot_vectorize').

	"Reverse-name permutation (u0=8, u1=4+vec, u3=4+vec)"
	cls compile: 'u0: x
	<llvmAot>
	<llvmAotUnroll: 8>
	^ x + 1'.
	exp2 := LLVMAOTProfileExporter forMethods: { cls >> #u0:. cmA. cmC } target: #all sourceTag: 'c'.
	e2 := exp2 entries first.
	self deny: (e2 includesKey: 'aot_unroll').
	self assert: (e2 at: 'aot_vectorize').

	"Agreeing untyped twins (u1=4+vec, u3=4+vec) preserve both hints"
	exp3 := LLVMAOTProfileExporter forMethods: { cmA. cmC } target: #all sourceTag: 'c'.
	e3 := exp3 entries first.
	self assert: (e3 at: 'aot_unroll') equals: 4.
	self assert: (e3 at: 'aot_vectorize').

	"Unhinted + hinted merge (both name orders) preserves unroll=4 and vectorize=true (absent means no opinion!)"
	cls compile: 'u00: x
	<llvmAot>
	^ x + 1'.
	exp4 := LLVMAOTProfileExporter forMethods: { cmA. cmPlain } target: #all sourceTag: 'c'.
	exp5 := LLVMAOTProfileExporter forMethods: { cls >> #u00:. cmA } target: #all sourceTag: 'c'.
	{ exp4 entries first. exp5 entries first } do: [ :entry |
		self assert: (entry at: 'aot_unroll') equals: 4.
		self assert: (entry at: 'aot_vectorize') ].

	"Typed twins with identical types signature: unroll 4+vec, unroll 8 (no vec), unroll 4+vec, and unhinted typed"
	cls compile: 's1: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	^ x + 2'.
	cls compile: 's2: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 8>
	^ x + 2'.
	cls compile: 's3: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	^ x + 2'.
	cls compile: 's4: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	^ x + 2'.
	cls compile: 's0: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	^ x + 2'.
	cmS1 := cls >> #s1:.
	cmS2 := cls >> #s2:.
	cmS3 := cls >> #s3:.
	cmSPlain := cls >> #s4:.

	expS1 := LLVMAOTProfileExporter forMethods: { cmS1. cmS2. cmS3 } target: #all sourceTag: 'spec'.
	self assert: expS1 entries size equals: 1.
	spec1 := (expS1 entries first at: 'specializations') first.
	self assert: (spec1 at: 'types') equals: (Dictionary newFrom: { '0' -> 'SmallInteger' }).
	self deny: (spec1 includesKey: 'unroll').
	self assert: (spec1 at: 'vectorize').
	self assert: (spec1 at: 'sources') equals: #( 'spec' ).

	"Agreeing typed twins keep unroll and vectorize"
	expS2 := LLVMAOTProfileExporter forMethods: { cmS1. cmS3 } target: #all sourceTag: 'spec'.
	spec2 := (expS2 entries first at: 'specializations') first.
	self assert: (spec2 at: 'unroll') equals: 4.
	self assert: (spec2 at: 'vectorize').

	"Unhinted typed twin + hinted typed twin preserves unroll=4 and vectorize=true in both orders"
	expS3 := LLVMAOTProfileExporter forMethods: { cmS1. cmSPlain } target: #all sourceTag: 'spec'.
	expS4 := LLVMAOTProfileExporter forMethods: { cls >> #s0:. cmS1 } target: #all sourceTag: 'spec'.
	{ (expS3 entries first at: 'specializations') first. (expS4 entries first at: 'specializations') first } do: [ :sp |
		self assert: (sp at: 'unroll') equals: 4.
		self assert: (sp at: 'vectorize') ].

	"Mixed untyped (unroll=4) + typed (unroll=4) twins: typed twin has no opinion on generic aot_unroll, so BOTH generic aot_unroll=4 AND spec unroll=4 are preserved in both name orders"
	cls compile: 'm1: x
	<llvmAot>
	<llvmAotUnroll: 4>
	^ x + 3'.
	cls compile: 'm2: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 4>
	^ x + 3'.
	cls compile: 'm0: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 4>
	^ x + 3'.
	cmMix1 := cls >> #m1:.
	cmMix2 := cls >> #m2:.

	expMixA := LLVMAOTProfileExporter forMethods: { cmMix1. cmMix2 } target: #all sourceTag: 'mix'.
	expMixB := LLVMAOTProfileExporter forMethods: { cls >> #m0:. cmMix1 } target: #all sourceTag: 'mix'.
	{ expMixA entries first. expMixB entries first } do: [ :entry |
		self assert: (entry at: 'aot_unroll') equals: 4.
		self assert: (entry at: 'specializations') size equals: 1.
		self assert: ((entry at: 'specializations') first at: 'unroll') equals: 4 ]
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testDeduplicationSortsAndCapsSpecializationsAtFour [
	"Bytecode-identical twins with distinct specializations merge into one entry sorted by descending types size then canonical key, capped at 4"

	| cls methods exporter entry specs |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTSpecCapFixture.

	"5 bytecode-identical 2-arg methods with 5 distinct type specializations (including one 2-param spec)"
	cls compile: 'f1: a with: b
	<llvmAot>
	<llvmAotType: #a as: #SmallInteger>
	^ a + b'.
	cls compile: 'f2: a with: b
	<llvmAot>
	<llvmAotType: #a as: #SmallFloat64>
	^ a + b'.
	cls compile: 'f3: a with: b
	<llvmAot>
	<llvmAotType: #a as: #Array>
	^ a + b'.
	cls compile: 'f4: a with: b
	<llvmAot>
	<llvmAotType: #a as: #ByteArray>
	^ a + b'.
	cls compile: 'f5: a with: b
	<llvmAot>
	<llvmAotType: #a as: #ByteString>
	<llvmAotType: #b as: #SmallInteger>
	<llvmAotUnroll: 2>
	^ a + b'.

	methods := #( #f1:with: #f2:with: #f3:with: #f4:with: #f5:with: ) collect: [ :s | cls >> s ].
	exporter := LLVMAOTProfileExporter forMethods: methods target: #all sourceTag: 'cap'.
	self assert: exporter entries size equals: 1.
	entry := exporter entries first.
	self assert: (entry at: 'aliases') size equals: 5.
	specs := entry at: 'specializations'.
	self assert: specs size equals: 4.
	"1st: 2-param specialization (descending types size)"
	self
		assert: (specs first at: 'types')
		equals: (Dictionary newFrom: { '0' -> 'ByteString'. '1' -> 'SmallInteger' }).
	self assert: (specs first at: 'unroll') equals: 2.
	"Remaining 3: 1-param specializations sorted ascending by canonical key: Array, ByteArray, SmallFloat64 (SmallInteger dropped by cap=4)"
	self assert: (specs second at: 'types') equals: (Dictionary newFrom: { '0' -> 'Array' }).
	self assert: (specs third at: 'types') equals: (Dictionary newFrom: { '0' -> 'ByteArray' }).
	self assert: (specs fourth at: 'types') equals: (Dictionary newFrom: { '0' -> 'SmallFloat64' })
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testJSONExportTypedUntypedAndBackwardCompatibility [
	"Verify exact JSON output for typed, untyped loop-hinted, and plain <llvmAot> methods"

	| cls cmTyped cmLoop cmPlain expTyped expLoop expPlain jsonTyped jsonLoop jsonPlain selfIdx arg0Idx arg1Idx |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMAOTSpecJsonFixture.

	cls compile: 'loopOnly: n
	<llvmAot>
	<llvmAotUnroll: 8>
	<llvmAotVectorize>
	^ n + 1'.
	cls compile: 'plain: x
	<llvmAot>
	^ x + 1'.

	"Compile typedKernel on Object itself so #self as: #ByteArray is a valid subclass specialization"
	cmTyped := LLVMCompiler
		           compile: 'typedKernel: x with: y
	<llvmAot>
	<llvmAotType: #y as: #SmallFloat64>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotType: #self as: #ByteArray>
	<llvmAotUnroll: 4>
	<llvmAotVectorize>
	^ x + y'
		           in: Object.
	cmLoop := cls >> #loopOnly:.
	cmPlain := cls >> #plain:.

	"1. Typed method: emits specializations with deterministic key order (self, 0, 1) and no top-level aot_unroll/aot_vectorize"
	expTyped := LLVMAOTProfileExporter forMethods: { cmTyped } target: #all sourceTag: 'pharo'.
	self assert: expTyped entries size equals: 1.
	jsonTyped := expTyped toJSONString.
	self assert: (jsonTyped includesSubstring: '"specializations": [').
	self assert: (jsonTyped includesSubstring: '"unroll": 4').
	self assert: (jsonTyped includesSubstring: '"vectorize": true').
	self assert: (jsonTyped includesSubstring: '"sources": [').
	self deny: (jsonTyped includesSubstring: '"aot_unroll"').
	self deny: (jsonTyped includesSubstring: '"aot_vectorize"').
	selfIdx := jsonTyped findString: '"self": "ByteArray"'.
	arg0Idx := jsonTyped findString: '"0": "SmallInteger"'.
	arg1Idx := jsonTyped findString: '"1": "SmallFloat64"'.
	self assert: selfIdx > 0.
	self assert: arg0Idx > selfIdx.
	self assert: arg1Idx > arg0Idx.

	"2. Untyped loop-hinted method: emits top-level aot_unroll & aot_vectorize, no specializations"
	expLoop := LLVMAOTProfileExporter forMethods: { cmLoop } target: #all sourceTag: 'pharo'.
	self assert: expLoop entries size equals: 1.
	jsonLoop := expLoop toJSONString.
	self assert: (jsonLoop includesSubstring: '"aot_unroll": 8').
	self assert: (jsonLoop includesSubstring: '"aot_vectorize": true').
	self deny: (jsonLoop includesSubstring: '"specializations"').

	"3. Plain <llvmAot> method: zero new fields (backward compatible)"
	expPlain := LLVMAOTProfileExporter forMethods: { cmPlain } target: #all sourceTag: 'pharo'.
	self assert: expPlain entries size equals: 1.
	jsonPlain := expPlain toJSONString.
	self deny: (jsonPlain includesSubstring: '"specializations"').
	self deny: (jsonPlain includesSubstring: '"aot_unroll"').
	self deny: (jsonPlain includesSubstring: '"aot_vectorize"')
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testRefusalCasesSignalCompileErrorsAndHonorFailBlockAndPermitFaulty [
	"Every invalid <llvmAotType:as:>, <llvmAotUnroll:>, and <llvmAotVectorize> form signals an Opal error notice"

	| cls errClass badSources failedResult faultyMethod exporter |
	cls := Object newAnonymousSubclass.
	errClass := LLVMPragmaPlugin compileErrorClass.

	badSources := {
		"Missing <llvmAot> pragma"
		'noAotType: x
	<llvmAotType: #x as: #SmallInteger>
	^ x + 1'.
		'noAotUnroll: x
	<llvmAotUnroll: 4>
	^ x + 1'.
		'noAotVec: x
	<llvmAotVectorize>
	^ x + 1'.
		"Invalid type names (unknown, string, wrong case, integer)"
		'badTypeUnknown: x
	<llvmAot>
	<llvmAotType: #x as: #Object>
	^ x + 1'.
		'badTypeString: x
	<llvmAot>
	<llvmAotType: #x as: ''SmallInteger''>
	^ x + 1'.
		'badTypeCase: x
	<llvmAot>
	<llvmAotType: #x as: #smallInteger>
	^ x + 1'.
		'badTypeInt: x
	<llvmAot>
	<llvmAotType: #x as: 123>
	^ x + 1'.
		"Local temporary or unknown parameter name"
		'localTempParam: x
	<llvmAot>
	<llvmAotType: #tmp as: #SmallInteger>
	| tmp |
	tmp := x + 1.
	^ tmp'.
		'unknownParam: x
	<llvmAot>
	<llvmAotType: #missing as: #SmallInteger>
	^ x + 1'.
		"Non-symbol parameter (string or integer)"
		'stringParam: x
	<llvmAot>
	<llvmAotType: ''x'' as: #SmallInteger>
	^ x + 1'.
		'intParam: x
	<llvmAot>
	<llvmAotType: 0 as: #SmallInteger>
	^ x + 1'.
		"Duplicate <llvmAotType:as:> for same parameter"
		'dupArgType: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotType: #x as: #ByteArray>
	^ x + 1'.
		"Impossible #self type on anonymous subclass of Object"
		'badSelfAnon: x
	<llvmAot>
	<llvmAotType: #self as: #SmallInteger>
	^ x + 1'.
		"Invalid <llvmAotUnroll:> counts & duplicates"
		'unrollZero: x
	<llvmAot>
	<llvmAotUnroll: 0>
	^ x + 1'.
		'unrollNeg: x
	<llvmAot>
	<llvmAotUnroll: -1>
	^ x + 1'.
		'unrollTooBig: x
	<llvmAot>
	<llvmAotUnroll: 33>
	^ x + 1'.
		'unrollFloat: x
	<llvmAot>
	<llvmAotUnroll: 4.0>
	^ x + 1'.
		'unrollStr: x
	<llvmAot>
	<llvmAotUnroll: ''4''>
	^ x + 1'.
		'unrollSym: x
	<llvmAot>
	<llvmAotUnroll: #four>
	^ x + 1'.
		'unrollBool: x
	<llvmAot>
	<llvmAotUnroll: true>
	^ x + 1'.
		'dupUnroll: x
	<llvmAot>
	<llvmAotUnroll: 2>
	<llvmAotUnroll: 4>
	^ x + 1'.
		"Duplicate <llvmAotVectorize>"
		'dupVec: x
	<llvmAot>
	<llvmAotVectorize>
	<llvmAotVectorize>
	^ x + 1' }.

	badSources do: [ :src |
		self
			should: [ LLVMAOTPragmaPlugin compile: src in: cls ]
			raise: errClass ].

	"Impossible #self type on concrete class and on metaclass"
	self
		should: [
			LLVMAOTPragmaPlugin
				compile: 'badSelfByteArray
	<llvmAot>
	<llvmAotType: #self as: #SmallInteger>
	^ self size'
				in: ByteArray ]
		raise: errClass.
	self
		should: [
			LLVMAOTPragmaPlugin
				compile: 'badSelfMeta
	<llvmAot>
	<llvmAotType: #self as: #ByteArray>
	^ self'
				in: ByteArray class ]
		raise: errClass.
	self
		should: [
			LLVMAOTPragmaPlugin
				compile: 'dupSelfType
	<llvmAot>
	<llvmAotType: #self as: #ByteArray>
	<llvmAotType: #self as: #ByteArray>
	^ self size'
				in: ByteArray ]
		raise: errClass.

	"Verify failBlock: receives Opal error notice with clear message for local temporary"
	failedResult := cls compiler
		                addParsePlugin: LLVMAOTPragmaPlugin;
		                requestor: OCMockRequestor new;
		                failBlock: [ :notice | #failed -> notice ];
		                source: 'localTempParam: x
	<llvmAot>
	<llvmAotType: #tmp as: #SmallInteger>
	| tmp |
	tmp := x + 1.
	^ tmp';
		                compile.
	self assert: failedResult key equals: #failed.
	self assert: (failedResult value messageText includesSubstring: 'not #self or a method argument').

	"Verify permitFaulty: compiles a method whose hints are rejected on inspection and export"
	faultyMethod := cls compiler
		                addParsePlugin: LLVMAOTPragmaPlugin;
		                permitFaulty: true;
		                source: 'badUnroll: x
	<llvmAot>
	<llvmAotUnroll: 99>
	^ x + 1';
		                compile.
	self assert: faultyMethod isCompiledMethod.
	self assert: (LLVMAOTPragmaPlugin aotHintsForMethod: faultyMethod) isNil.
	self assert: (LLVMAOTPragmaPlugin typeHintsForMethod: faultyMethod) isEmpty.
	self assert: (LLVMAOTPragmaPlugin unrollCountForMethod: faultyMethod) isNil.
	self deny: (LLVMAOTPragmaPlugin isVectorizeMethod: faultyMethod).

	exporter := LLVMAOTProfileExporter forMethods: { faultyMethod } target: #all sourceTag: 'faulty'.
	self assert: exporter entries isEmpty.
	self assert: exporter skipped size equals: 1.
	self assert: (exporter skipped first value includesSubstring: '1..32')
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testSourcelessMethodHandling [
	"Sourceless method with named arg type hint is reported invalid/skipped; sourceless method with #self-only type hint still resolves"

	| cls cmArg cmSelf invalidMsg exporter |
	cls := self newNamedSubclassOf: Object named: #LLVMAOTSpecSourcelessFixture.

	cmArg := cls compiler
		         addParsePlugin: LLVMAOTPragmaPlugin;
		         source: 'argNoSrc: x
	<llvmAot>
	<llvmAotType: #x as: #SmallInteger>
	^ x + 1';
		         compile.
	cmArg removeProperty: #source.
	cls addSelectorSilently: #argNoSrc: withMethod: cmArg.
	self deny: (cls >> #argNoSrc:) hasSourceCode.

	invalidMsg := nil.
	self assert: (LLVMAOTPragmaPlugin
			 aotHintsForMethod: cls >> #argNoSrc:
			 ifInvalid: [ :msg |
				 invalidMsg := msg.
				 nil ]) isNil.
	self assert: (invalidMsg includesSubstring: 'sourceless').

	exporter := LLVMAOTProfileExporter forMethods: { cls >> #argNoSrc: } target: #all sourceTag: 'nosrc'.
	self assert: exporter entries isEmpty.
	self assert: exporter skipped size equals: 1.
	self assert: (exporter skipped first value includesSubstring: 'sourceless').

	"#self-only type hint does not require AST argument names"
	cmSelf := ByteArray compiler
		          addParsePlugin: LLVMAOTPragmaPlugin;
		          source: 'selfNoSrc
	<llvmAot>
	<llvmAotType: #self as: #ByteArray>
	^ self size';
		          compile.
	cmSelf removeProperty: #source.
	self deny: cmSelf hasSourceCode.
	self
		assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cmSelf)
		equals: (Dictionary newFrom: { 'self' -> 'ByteArray' })
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testValidTypesSelfSubclassAndLoopHints [
	"Valid <llvmAotType:as:> for all allowed types, #self exact & subclass, multiple args, and <llvmAotUnroll: 1|4|32> + <llvmAotVectorize>"

	| cmAllArgs cmSelfExact cmSelfSub cmSelfFloat cmSelfStr cmUnroll1 cmUnroll32 cmVec |
	self
		assert: LLVMAOTPragmaPlugin validTypeNames
		equals: #( #SmallInteger #SmallFloat64 #Array #ByteArray #ByteString #Float32Array #Float64Array #WordArray ).

	cmAllArgs := LLVMAOTPragmaPlugin
		             compile: 'allEight: a b: b c: c d: d e: e f: f g: g h: h
	<llvmAot>
	<llvmAotType: #a as: #SmallInteger>
	<llvmAotType: #b as: #SmallFloat64>
	<llvmAotType: #c as: #Array>
	<llvmAotType: #d as: #ByteArray>
	<llvmAotType: #e as: #ByteString>
	<llvmAotType: #f as: #Float32Array>
	<llvmAotType: #g as: #Float64Array>
	<llvmAotType: #h as: #WordArray>
	^ a'
		             in: Object.
	self
		assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cmAllArgs)
		equals: (Dictionary newFrom: {
				 '0' -> 'SmallInteger'.
				 '1' -> 'SmallFloat64'.
				 '2' -> 'Array'.
				 '3' -> 'ByteArray'.
				 '4' -> 'ByteString'.
				 '5' -> 'Float32Array'.
				 '6' -> 'Float64Array'.
				 '7' -> 'WordArray' }).

	"Exact class match for #self"
	cmSelfExact := LLVMAOTPragmaPlugin
		               compile: 'exactSelf: idx
	<llvmAot>
	<llvmAotType: #self as: #ByteArray>
	<llvmAotType: #idx as: #SmallInteger>
	^ idx'
		               in: ByteArray.
	self
		assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cmSelfExact)
		equals: (Dictionary newFrom: { 'self' -> 'ByteArray'. '0' -> 'SmallInteger' }).

	"Subclass match for #self (SequenceableCollection -> ByteArray, Float -> SmallFloat64, String -> ByteString)"
	cmSelfSub := LLVMAOTPragmaPlugin
		             compile: 'subSelf
	<llvmAot>
	<llvmAotType: #self as: #ByteArray>
	^ self size'
		             in: SequenceableCollection.
	self
		assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cmSelfSub)
		equals: (Dictionary newFrom: { 'self' -> 'ByteArray' }).

	cmSelfFloat := LLVMAOTPragmaPlugin
		               compile: 'subFloat
	<llvmAot>
	<llvmAotType: #self as: #SmallFloat64>
	^ self'
		               in: Float.
	self
		assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cmSelfFloat)
		equals: (Dictionary newFrom: { 'self' -> 'SmallFloat64' }).

	cmSelfStr := LLVMAOTPragmaPlugin
		             compile: 'subStr
	<llvmAot>
	<llvmAotType: #self as: #ByteString>
	^ self size'
		             in: String.
	self
		assert: (LLVMAOTPragmaPlugin typeHintsForMethod: cmSelfStr)
		equals: (Dictionary newFrom: { 'self' -> 'ByteString' }).

	"Boundary unroll values 1 (disable) and 32, plus <llvmAotVectorize>"
	cmUnroll1 := LLVMAOTPragmaPlugin
		             compile: 'unrollDisable: x
	<llvmAot>
	<llvmAotUnroll: 1>
	^ x + 1'
		             in: Object.
	self assert: (LLVMAOTPragmaPlugin unrollCountForMethod: cmUnroll1) equals: 1.
	self deny: (LLVMAOTPragmaPlugin isVectorizeMethod: cmUnroll1).

	cmUnroll32 := LLVMAOTPragmaPlugin
		              compile: 'unrollMax: x
	<llvmAot>
	<llvmAotUnroll: 32>
	^ x + 1'
		              in: Object.
	self assert: (LLVMAOTPragmaPlugin unrollCountForMethod: cmUnroll32) equals: 32.

	cmVec := LLVMAOTPragmaPlugin
		         compile: 'vecOnly: x
	<llvmAot: #native>
	<llvmAotVectorize>
	^ x + 1'
		         in: Object.
	self assert: (LLVMAOTPragmaPlugin isVectorizeMethod: cmVec).
	self assert: (LLVMAOTPragmaPlugin unrollCountForMethod: cmVec) isNil.
	self assert: ((LLVMCompiler aotHintsFor: cmVec) at: #target) equals: #native
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testSpecializationSortingNumericIndicesAndSelfFirst [
	"Regression M4: specialization sorting puts 'self' strictly before numeric argument indices, and compares numeric argument indices numerically (0 < 1 < 2 < 10, never lexicographic '10' < '2')"

	| cmSelf cm0 cm1 cm2 cm10 exp4 specs4 exp5 specs5 |
	cmSelf := LLVMAOTPragmaPlugin
		          compile: 'kSelf: a0 b: a1 c: a2 d: a3 e: a4 f: a5 g: a6 h: a7 i: a8 j: a9 k: a10
	<llvmAot>
	<llvmAotType: #self as: #ByteArray>
	^ a0'
		          in: Object.
	cm0 := LLVMAOTPragmaPlugin
		       compile: 'k0: a0 b: a1 c: a2 d: a3 e: a4 f: a5 g: a6 h: a7 i: a8 j: a9 k: a10
	<llvmAot>
	<llvmAotType: #a0 as: #Array>
	^ a0'
		       in: Object.
	cm1 := LLVMAOTPragmaPlugin
		       compile: 'k1: a0 b: a1 c: a2 d: a3 e: a4 f: a5 g: a6 h: a7 i: a8 j: a9 k: a10
	<llvmAot>
	<llvmAotType: #a1 as: #Array>
	^ a0'
		       in: Object.
	cm2 := LLVMAOTPragmaPlugin
		       compile: 'k2: a0 b: a1 c: a2 d: a3 e: a4 f: a5 g: a6 h: a7 i: a8 j: a9 k: a10
	<llvmAot>
	<llvmAotType: #a2 as: #SmallInteger>
	^ a0'
		       in: Object.
	cm10 := LLVMAOTPragmaPlugin
		        compile: 'k10: a0 b: a1 c: a2 d: a3 e: a4 f: a5 g: a6 h: a7 i: a8 j: a9 k: a10
	<llvmAot>
	<llvmAotType: #a10 as: #Array>
	^ a0'
		        in: Object.

	"4 specs: exact order must be 'self', '0', '2', '10'"
	exp4 := LLVMAOTProfileExporter
		        forMethods: { cm10. cm2. cm0. cmSelf }
		        target: #all
		        sourceTag: 'sort'.
	self assert: exp4 entries size equals: 1.
	specs4 := exp4 entries first at: 'specializations'.
	self assert: specs4 size equals: 4.
	self assert: (specs4 first at: 'types') equals: (Dictionary newFrom: { 'self' -> 'ByteArray' }).
	self assert: (specs4 second at: 'types') equals: (Dictionary newFrom: { '0' -> 'Array' }).
	self assert: (specs4 third at: 'types') equals: (Dictionary newFrom: { '2' -> 'SmallInteger' }).
	self assert: (specs4 fourth at: 'types') equals: (Dictionary newFrom: { '10' -> 'Array' }).

	"5 specs capped at 4: must keep 'self', '0', '1', '2' and drop '10' (not drop '2'!)"
	exp5 := LLVMAOTProfileExporter
		        forMethods: { cm10. cm2. cm1. cm0. cmSelf }
		        target: #all
		        sourceTag: 'cap'.
	self assert: exp5 entries size equals: 1.
	specs5 := exp5 entries first at: 'specializations'.
	self assert: specs5 size equals: 4.
	self assert: (specs5 first at: 'types') equals: (Dictionary newFrom: { 'self' -> 'ByteArray' }).
	self assert: (specs5 second at: 'types') equals: (Dictionary newFrom: { '0' -> 'Array' }).
	self assert: (specs5 third at: 'types') equals: (Dictionary newFrom: { '1' -> 'Array' }).
	self assert: (specs5 fourth at: 'types') equals: (Dictionary newFrom: { '2' -> 'SmallInteger' })
]

{ #category : 'tests' }
LLVMAOTSpecializationTest >> testTargetFilterSkipsInvalidHintsOnOtherTargets [
	"A method targeting #wasm with an invalid hint must NOT pollute skipped when exporting for #native"

	| cls badWasm expNative expWasm |
	cls := Object newAnonymousSubclass.
	badWasm := cls compiler
		           addParsePlugin: LLVMAOTPragmaPlugin;
		           permitFaulty: true;
		           source: 'wasmBad: x
	<llvmAot: #wasm>
	<llvmAotUnroll: 99>
	^ x + 1';
		           compile.

	expNative := LLVMAOTProfileExporter forMethods: { badWasm } target: #native sourceTag: 'filter'.
	self assert: expNative entries isEmpty.
	self assert: expNative skipped isEmpty.

	expWasm := LLVMAOTProfileExporter forMethods: { badWasm } target: #wasm sourceTag: 'filter'.
	self assert: expWasm entries isEmpty.
	self assert: expWasm skipped size equals: 1
]

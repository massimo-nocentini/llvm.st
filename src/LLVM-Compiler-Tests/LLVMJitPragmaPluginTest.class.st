"
I test `LLVMJitPragmaPlugin` and the `LLVMCompiler` Pass 2 JIT hint inspection APIs (`<llvmJit: #eager>`, `<llvmJit: #never>`, `<llvmJitNoOSR>`).
"
Class {
	#name : 'LLVMJitPragmaPluginTest',
	#superclass : 'TestCase',
	#instVars : [
		'previouslyInstalledPlugins',
		'temporaryGlobalClasses'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'helpers' }
LLVMJitPragmaPluginTest >> newNamedSubclassOf: aSuperclass named: aSymbol [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old | old removeFromSystem ].
	cls := (aSuperclass << aSymbol package: 'LLVM-Compiler-Tests-Temp') install.
	temporaryGlobalClasses add: cls.
	^ cls
]

{ #category : 'running' }
LLVMJitPragmaPluginTest >> setUp [

	super setUp.
	previouslyInstalledPlugins := LLVMCompiler plugins select: #isInstalled.
	LLVMCompiler uninstall.
	temporaryGlobalClasses := OrderedCollection new
]

{ #category : 'running' }
LLVMJitPragmaPluginTest >> tearDown [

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
LLVMJitPragmaPluginTest >> testInvalidAndDuplicateJitPragmasSignalCompileErrors [
	"Invalid <llvmJit:> modes and duplicate <llvmJit:> / <llvmJitNoOSR> pragmas attach Opal error notices honoring failBlock: and permitFaulty:"

	| cls errClass failedResult faultyMethod |
	cls := Object newAnonymousSubclass.
	errClass := LLVMPragmaPlugin compileErrorClass.

	self
		should: [
			LLVMJitPragmaPlugin
				compile: 'badMode: x
	<llvmJit: #always>
	^ x + 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMJitPragmaPlugin
				compile: 'nonSym: x
	<llvmJit: 1>
	^ x + 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMJitPragmaPlugin
				compile: 'dupMode: x
	<llvmJit: #eager>
	<llvmJit: #never>
	^ x + 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMJitPragmaPlugin
				compile: 'dupNoOSR: x
	<llvmJitNoOSR>
	<llvmJitNoOSR>
	^ x + 1'
				in: cls ]
		raise: errClass.

	failedResult := cls compiler
		                addParsePlugin: LLVMJitPragmaPlugin;
		                requestor: OCMockRequestor new;
		                failBlock: [ :notice | #failed -> notice ];
		                source: 'badMode: x
	<llvmJit: #always>
	^ x + 1';
		                compile.
	self assert: failedResult key equals: #failed.
	self assert: (failedResult value messageText includesSubstring: '#always').

	faultyMethod := cls compiler
		                addParsePlugin: LLVMJitPragmaPlugin;
		                permitFaulty: true;
		                source: 'badMode: x
	<llvmJit: #always>
	^ x + 1';
		                compile.
	self assert: faultyMethod isCompiledMethod.
	self assert: (LLVMJitPragmaPlugin jitModeForMethod: faultyMethod) isNil
]

{ #category : 'tests' }
LLVMJitPragmaPluginTest >> testValidJitPragmasDiscoveryAndComposition [
	"Valid <llvmJit: #eager>, <llvmJit: #never>, <llvmJitNoOSR>, and composition with <llvmTailRecursive> compile cleanly and are discoverable via LLVMCompiler"

	| cls annotated cmEager cmNever cmNoOsr cmCombo |
	LLVMCompiler install.
	cls := self newNamedSubclassOf: Object named: #LLVMJitHintsFixture.

	cls compile: 'eagerAdd: x
	<llvmJit: #eager>
	^ x + 1'.
	cls compile: 'neverSetup: x
	<llvmJit: #never>
	^ x * 2'.
	cls compile: 'noOsrLoop: n
	<llvmJitNoOSR>
	| s |
	s := 0.
	1 to: n do: [ :i | s := s + i ].
	^ s'.
	cls compile: 'eagerTailSum: n acc: acc
	<llvmTailRecursive>
	<llvmJit: #eager>
	<llvmJitNoOSR>
	n = 0 ifTrue: [ ^ acc ].
	^ self eagerTailSum: n - 1 acc: acc + n'.

	cmEager := cls >> #eagerAdd:.
	cmNever := cls >> #neverSetup:.
	cmNoOsr := cls >> #noOsrLoop:.
	cmCombo := cls >> #eagerTailSum:acc:.

	self assert: (LLVMCompiler jitHintsFor: cmEager) equals: (Dictionary newFrom: { #mode -> #eager. #noOSR -> false }).
	self assert: (LLVMCompiler jitHintsFor: cmNever) equals: (Dictionary newFrom: { #mode -> #never. #noOSR -> false }).
	self assert: (LLVMCompiler jitHintsFor: cmNoOsr) equals: (Dictionary newFrom: { #mode -> nil. #noOSR -> true }).
	self assert: (LLVMCompiler jitHintsFor: cmCombo) equals: (Dictionary newFrom: { #mode -> #eager. #noOSR -> true }).

	annotated := LLVMCompiler jitAnnotatedMethods.
	self assert: (annotated includes: cmEager).
	self assert: (annotated includes: cmNever).
	self assert: (annotated includes: cmNoOsr).
	self assert: (annotated includes: cmCombo).

	self assert: (cls new eagerAdd: 41) equals: 42.
	self assert: (cls new neverSetup: 21) equals: 42.
	self assert: (cls new noOsrLoop: 100) equals: 5050.
	self assert: (cls new eagerTailSum: 50000 acc: 0) equals: 1250025000
]

{ #category : 'tests' }
LLVMJitPragmaPluginTest >> testStringCapitalizedModesClassSideAndBlockPropagation [
	"String and capitalized modes must be rejected; class-side methods, #never + <llvmJitNoOSR>, and inner CompiledBlock hint propagation all work"

	| cls errClass cmClass cmBlockHolder innerBlock |
	errClass := LLVMPragmaPlugin compileErrorClass.
	cls := self newNamedSubclassOf: Object named: #LLVMJitExtraFixture.

	self
		should: [
			LLVMJitPragmaPlugin
				compile: 'strMode: x
	<llvmJit: ''eager''>
	^ x + 1'
				in: cls ]
		raise: errClass.

	self
		should: [
			LLVMJitPragmaPlugin
				compile: 'capMode: x
	<llvmJit: #Eager>
	^ x + 1'
				in: cls ]
		raise: errClass.

	LLVMCompiler install.
	cls class compile: 'classEager: x
	<llvmJit: #eager>
	^ x + 1'.
	cls compile: 'neverWithNoOsrAndBlock: n
	<llvmJit: #never>
	<llvmJitNoOSR>
	^ [ :x | x + n ]'.

	cmClass := cls class >> #classEager:.
	cmBlockHolder := cls >> #neverWithNoOsrAndBlock:.
	innerBlock := cmBlockHolder literals detect: [ :lit | lit isCompiledBlock ].

	self assert: (LLVMCompiler jitHintsFor: cmClass) equals: (Dictionary newFrom: { #mode -> #eager. #noOSR -> false }).
	self assert: (LLVMCompiler jitAnnotatedMethods includes: cmClass).
	self assert: (LLVMCompiler jitHintsFor: cmBlockHolder) equals: (Dictionary newFrom: { #mode -> #never. #noOSR -> true }).
	"Inner CompiledBlock inherits its home method's JIT hints, matching pharo-vm's outerCode walk"
	self assert: (LLVMCompiler jitHintsFor: innerBlock) equals: (Dictionary newFrom: { #mode -> #never. #noOSR -> true })
]

{ #category : 'tests' }
LLVMJitPragmaPluginTest >> testSpur64AdditionalMethodStateAndPragmaLayoutContract [
	"Verify the exact Spur64 slot layout assumed by pharo-vm/src/llvmir/src/jit_pass2.inc>>llvmir_jit_method_hints"

	| cls cm penult pragmas jitPragma |
	cls := Object newAnonymousSubclass.
	cm := LLVMJitPragmaPlugin
		      compile: 'layoutProbe
	<llvmJit: #eager>
	<llvmJitNoOSR>
	^ 42'
		      in: cls.
	penult := cm penultimateLiteral.
	self assert: penult class equals: AdditionalMethodState.
	self assert: AdditionalMethodState instSize equals: 2.
	self assert: AdditionalMethodState allInstVarNames equals: #( #method #selector ).
	self assert: AdditionalMethodState isVariable.
	self assert: (penult instVarAt: 1) identicalTo: cm.

	self assert: Pragma instSize equals: 4.
	self assert: Pragma allInstVarNames equals: #( #selector #arguments #lookupClass #method ).
	self deny: Pragma isVariable.

	pragmas := (1 to: penult basicSize)
		           collect: [ :i | penult basicAt: i ]
		           thenSelect: [ :el | el class == Pragma ].
	self assert: pragmas size equals: 2.
	jitPragma := pragmas detect: [ :p | (p instVarAt: 1) == #llvmJit: ].
	self assert: (jitPragma instVarAt: 4) identicalTo: cm.
	self assert: (jitPragma instVarAt: 2) class equals: Array.
	self assert: (jitPragma instVarAt: 2) size equals: 1.
	self assert: (jitPragma instVarAt: 2) first identicalTo: #eager.
	self assert: (jitPragma instVarAt: 2) first class equals: ByteSymbol
]

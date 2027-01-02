"
I verify the system-wide co-bootstrap discovery, dependency-safe recompilation, and summary APIs of `LLVMCompiler` (`tailRecursiveAnnotatedMethods`, `recompileAnnotatedMethods`, `recompileAnnotatedMethodsInClass:`, `recompileAnnotatedMethodsInPackage:`, `coBootstrapSummary`) across classes, class sides, traits, and packages.
"
Class {
	#name : 'LLVMCompilerCoBootstrapTest',
	#superclass : 'TestCase',
	#instVars : [
		'createdBehaviors',
		'wasCompilerInstalled',
		'wasInlineSubscribed',
		'savedCallerToHelpers'
	],
	#category : 'LLVM-Compiler-Tests',
	#package : 'LLVM-Compiler-Tests'
}

{ #category : 'helpers' }
LLVMCompilerCoBootstrapTest >> newNamedSubclassOf: aSuperclass named: aSymbol package: aPackageName [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		old removeFromSystem ].
	cls := (aSuperclass << aSymbol package: aPackageName) install.
	createdBehaviors add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMCompilerCoBootstrapTest >> newNamedTrait: aSymbol package: aPackageName [

	| tr |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		old removeFromSystem ].
	tr := (Trait << aSymbol package: aPackageName) install.
	createdBehaviors add: tr.
	^ tr
]

{ #category : 'helpers' }
LLVMCompilerCoBootstrapTest >> newNamedSubclassOf: aSuperclass named: aSymbol traits: aTraitArray package: aPackageName [

	| cls |
	(Smalltalk globals at: aSymbol ifAbsent: [ nil ]) ifNotNil: [ :old |
		old removeFromSystem ].
	cls := (aSuperclass << aSymbol
		        traits: aTraitArray;
		        package: aPackageName) install.
	createdBehaviors add: cls.
	^ cls
]

{ #category : 'helpers' }
LLVMCompilerCoBootstrapTest >> restoreSavedInlineSelfDependencies [

	savedCallerToHelpers ifNil: [ ^ self ].
	savedCallerToHelpers keysAndValuesDo: [ :callerAssoc :helpers |
		| cls sel |
		cls := callerAssoc key.
		sel := callerAssoc value.
		((createdBehaviors includes: cls instanceSide) not and: [
			 cls notNil and: [
				 cls isObsolete not and: [
					 (cls includesSelector: sel) and: [
						 (LLVMInlineSelfPlugin registryMutex critical: [
							  LLVMInlineSelfPlugin callerToHelpers includesKey: callerAssoc ]) not ] ] ] ])
			ifTrue: [
				LLVMInlineSelfPlugin
					registerCaller: sel
					in: cls
					helpers: helpers ] ]
]

{ #category : 'running' }
LLVMCompilerCoBootstrapTest >> setUp [

	super setUp.
	createdBehaviors := OrderedCollection new.
	wasCompilerInstalled := LLVMCompiler isInstalled.
	wasInlineSubscribed := LLVMInlineSelfPlugin isSubscribed.
	savedCallerToHelpers := Dictionary new.
	LLVMInlineSelfPlugin registryMutex critical: [
		LLVMInlineSelfPlugin callerToHelpers keysAndValuesDo: [ :k :v |
			savedCallerToHelpers at: k put: v copy ] ].
	LLVMCompiler uninstall
]

{ #category : 'running' }
LLVMCompilerCoBootstrapTest >> tearDown [

	createdBehaviors reverseDo: [ :each |
		(Smalltalk globals at: each name ifAbsent: [ nil ]) == each ifTrue: [
			[ each removeFromSystem ] on: Error do: [ :ignore | ] ] ].
	wasCompilerInstalled
		ifTrue: [
			LLVMCompiler install.
			LLVMCompiler recompileInlineSelfMethods.
			self restoreSavedInlineSelfDependencies ]
		ifFalse: [
			LLVMCompiler uninstall.
			wasInlineSubscribed == true ifTrue: [
				self restoreSavedInlineSelfDependencies.
				LLVMInlineSelfPlugin ensureSubscribed ] ].
	super tearDown
]

{ #category : 'tests' }
LLVMCompilerCoBootstrapTest >> testAnnotatedMethodQueriesFindClassSideAndTraitMethodsInNameOrder [

	| cls tr queries |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMCoBootQueryFixture
		       package: 'LLVM-Compiler-Tests-CoBootstrapTemp'.
	tr := self
		      newNamedTrait: #LLVMCoBootQueryTrait
		      package: 'LLVM-Compiler-Tests-CoBootstrapTemp'.
	queries := Dictionary new
		           at: #aotAnnotatedMethods put: 'aot: x <llvmAot> ^ x';
		           at: #jitAnnotatedMethods put: 'jit: x <llvmJit: #eager> ^ x';
		           at: #tailRecursiveAnnotatedMethods put: 'tail: x <llvmTailRecursive> ^ x';
		           at: #generatorAnnotatedMethods put: 'generator: x <llvmGenerator> self yield: x';
		           at: #callCCAnnotatedMethods put: 'callCC: x <llvmCallCC> ^ x';
		           yourself.
	queries keysAndValuesDo: [ :query :source |
		| names |
		{ tr. cls class. cls } do: [ :each | each compile: source ].
		names := (LLVMCompiler perform: query) collect: [ :each |
			         LLVMAOTProfileExporter methodDisplayNameFor: each ].
		self assert: names asArray equals: names asArray sort.
		self
			assert: (names select: [ :each | each beginsWith: 'LLVMCoBootQuery' ]) asArray
			equals: (#( 'LLVMCoBootQueryFixture class>>#' 'LLVMCoBootQueryFixture>>#' 'LLVMCoBootQueryTrait>>#' )
					 collect: [ :each | each , (source substrings: ' ') first ]) ]
]

{ #category : 'tests' }
LLVMCompilerCoBootstrapTest >> testCoBootstrapSummaryCountsAndInstallState [

	| baseline cls after summaryInstalled |
	self deny: LLVMCompiler isInstalled.
	baseline := LLVMCompiler coBootstrapSummary.
	self assert: (baseline isKindOf: Dictionary).
	self assert: (baseline at: #compilerInstalled) equals: false.
	#( #aotMethodCount #jitMethodCount #inlineSelfMethodCount #tailRecursiveMethodCount #generatorMethodCount ) do: [ :k |
		self assert: (baseline includesKey: k).
		self assert: ((baseline at: k) isInteger and: [ (baseline at: k) >= 0 ]) ].

	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMCoBootSummaryFixture
		       package: 'LLVM-Compiler-Tests-CoBootstrapTemp'.
	cls compile: 'aotOne: x
	<llvmAot>
	^ x + 1'.
	cls compile: 'jitOne: x
	<llvmJit: #eager>
	^ x + 2'.
	cls compile: 'leafOne: x
	^ x + 3'.
	cls compile: 'inlineOne: x
	<llvmInlineSelf: #(leafOne:) mode: #unchecked>
	^ (self leafOne: x) * 2'.
	cls compile: 'tailOne: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self tailOne: n - 1 acc: acc + n'.

	cls compile: 'generatorOne: n
	<llvmGenerator>
	1 to: n do: [ :i | self yield: i ]'.

	after := LLVMCompiler coBootstrapSummary.
	self assert: (after at: #compilerInstalled) equals: false.
	self assert: (after at: #aotMethodCount) equals: (baseline at: #aotMethodCount) + 1.
	self assert: (after at: #jitMethodCount) equals: (baseline at: #jitMethodCount) + 1.
	self assert: (after at: #inlineSelfMethodCount) equals: (baseline at: #inlineSelfMethodCount) + 1.
	self assert: (after at: #tailRecursiveMethodCount) equals: (baseline at: #tailRecursiveMethodCount) + 1.
	self assert: (after at: #generatorMethodCount) equals: (baseline at: #generatorMethodCount) + 1.

	LLVMCompiler install.
	summaryInstalled := LLVMCompiler coBootstrapSummary.
	self assert: (summaryInstalled at: #compilerInstalled) equals: true.
	LLVMCompiler uninstall.
	self assert: (LLVMCompiler coBootstrapSummary at: #compilerInstalled) equals: false
]

{ #category : 'tests' }
LLVMCompilerCoBootstrapTest >> testRecompileAnnotatedMethodsInClassPackageAndSystem [

	| pkgName userPkgName cls tr userCls beforeCaller beforeCombined beforeTail beforeClassTail beforePlain recompiled afterCaller afterCombined afterTail afterClassTail pkgRecompiled sysRecompiled trRecompiled origTraitSource origTraitHasPtr origTraitClassSource mcTr mcUser modifiedCount |
	self deny: LLVMCompiler isInstalled.
	pkgName := 'LLVM-Compiler-Tests-CoBootstrapTemp'.
	userPkgName := 'LLVM-Compiler-Tests-CoBootstrapUserTemp'.
	cls := self newNamedSubclassOf: Object named: #LLVMCoBootRecompileFixture package: pkgName.
	tr := self newNamedTrait: #TLLVMCoBootTailTrait package: pkgName.
	userCls := self
		           newNamedSubclassOf: Object
		           named: #LLVMCoBootTraitUserFixture
		           traits: { tr }
		           package: userPkgName.

	"Compile callers before helpers WITHOUT LLVMCompiler installed (simulating vanilla load)"
	cls
		compile: 'aCaller: x
	<llvmInlineSelf: #(midHelper:) mode: #unchecked>
	^ (self midHelper: x) + 10'
		classified: #'co-boot-inline'.
	cls
		compile: 'midHelper: x
	<llvmInlineSelf: #(zLeaf:) mode: #unchecked>
	^ (self zLeaf: x) * 2'
		classified: #'co-boot-inline'.
	cls
		compile: 'zLeaf: x
	^ x + 1'
		classified: #'co-boot-helpers'.
	cls
		compile: 'combinedLoop: n acc: acc
	<llvmInlineSelf: #(zLeaf:) mode: #unchecked>
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self combinedLoop: n - 1 acc: acc + (self zLeaf: n)'
		classified: #'co-boot-combined'.
	cls
		compile: 'pureTailSum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self pureTailSum: n - 1 acc: acc + n'
		classified: #'co-boot-tail'.
	cls class
		compile: 'classTailSum: n acc: acc
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ acc ].
	^ self classTailSum: n - 1 acc: acc + n'
		classified: #'co-boot-class-tail'.
	cls
		compile: 'plainMethod: x
	^ x + 42'
		classified: #'co-boot-plain'.
	tr
		compile: 'traitTailSum: n acc: acc
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ acc ].
	^ self traitTailSum: n - 1 acc: acc + n'
		classified: #'co-boot-trait'.
	tr classSide
		compile: 'traitClassTailSum: n acc: acc
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ acc ].
	^ self traitClassTailSum: n - 1 acc: acc + n'
		classified: #'co-boot-trait-class'.

	beforeCaller := cls >> #aCaller:.
	beforeCombined := cls >> #combinedLoop:acc:.
	beforeTail := cls >> #pureTailSum:acc:.
	beforeClassTail := cls class >> #classTailSum:acc:.
	beforePlain := cls >> #plainMethod:.

	"Before recompiling: plain uninlined sends and non-rewritten recursion"
	self assert: (beforeCaller literals includes: #midHelper:).
	self assert: (beforeCombined literals includes: #zLeaf:).
	self assert: (beforeTail literals includes: #pureTailSum:acc:).

	"1. Per-class recompileAnnotatedMethodsInClass: handles inlineSelf + tailRecursive without duplicate work"
	recompiled := LLVMCompiler recompileAnnotatedMethodsInClass: cls.
	"5 annotated methods on cls + cls class: aCaller:, midHelper:, combinedLoop:acc:, pureTailSum:acc:, classTailSum:acc:"
	self assert: recompiled size equals: 5.
	self
		assert: (recompiled indexOf: (cls >> #midHelper:))
			< (recompiled indexOf: (cls >> #aCaller:)).

	afterCaller := cls >> #aCaller:.
	afterCombined := cls >> #combinedLoop:acc:.
	afterTail := cls >> #pureTailSum:acc:.
	afterClassTail := cls class >> #classTailSum:acc:.

	self deny: afterCaller == beforeCaller.
	self deny: afterCombined == beforeCombined.
	self deny: afterTail == beforeTail.
	self deny: afterClassTail == beforeClassTail.
	"Untouched plain method keeps identical CompiledMethod object"
	self assert: (cls >> #plainMethod:) == beforePlain.

	"Inlining materialized; unchecked tail recursion eliminates self-send literal"
	self deny: (afterCaller literals includes: #midHelper:).
	self deny: (afterCaller literals includes: #zLeaf:).
	self deny: (afterCombined literals includes: #zLeaf:).
	self deny: (afterClassTail literals includes: #classTailSum:acc:).

	"Protocols preserved"
	self assert: afterCaller protocolName equals: #'co-boot-inline'.
	self assert: afterCombined protocolName equals: #'co-boot-combined'.
	self assert: afterTail protocolName equals: #'co-boot-tail'.
	self assert: afterClassTail protocolName equals: #'co-boot-class-tail'.

	"Deep tail recursion executes in O(1) stack with exact results"
	self assert: (cls new aCaller: 4) equals: 20.
	self assert: (cls new combinedLoop: 10000 acc: 0) equals: 50015000.
	self assert: (cls new pureTailSum: 50000 acc: 0) equals: 1250025000.
	self assert: (cls classTailSum: 50000 acc: 0) equals: 1250025000.
	self assert: (cls new plainMethod: 8) equals: 50.

	"2. Trait recompilation updates trait and trait users silently, preserving sourceCode/sourcePointer and leaving MCWorkingCopy clean"
	origTraitSource := (tr >> #traitTailSum:acc:) sourceCode.
	origTraitHasPtr := (tr >> #traitTailSum:acc:) hasSourcePointer.
	origTraitClassSource := (tr classSide >> #traitClassTailSum:acc:) sourceCode.
	mcTr := (Smalltalk globals at: #MCWorkingCopy ifAbsent: [ nil ]) ifNotNil: [ :mc |
		        mc allWorkingCopies detect: [ :wc | wc packageName = pkgName ] ifNone: [ nil ] ].
	mcUser := (Smalltalk globals at: #MCWorkingCopy ifAbsent: [ nil ]) ifNotNil: [ :mc |
		          mc allWorkingCopies detect: [ :wc | wc packageName = userPkgName ] ifNone: [ nil ] ].
	mcTr ifNotNil: [ mcTr modified: false ].
	mcUser ifNotNil: [ mcUser modified: false ].

	modifiedCount := 0.
	(Smalltalk globals at: #MethodModified ifAbsent: [ nil ]) ifNotNil: [ :mmCls |
		SystemAnnouncer uniqueInstance
			when: mmCls
			do: [ :ann | modifiedCount := modifiedCount + 1 ]
			for: self ].
	[ trRecompiled := LLVMCompiler recompileAnnotatedMethodsInClass: tr ]
		ensure: [ SystemAnnouncer uniqueInstance unsubscribe: self ].

	self assert: trRecompiled size equals: 2.
	self assert: modifiedCount equals: 0.
	mcTr ifNotNil: [ self deny: mcTr modified ].
	mcUser ifNotNil: [ self deny: mcUser modified ].

	self deny: ((tr >> #traitTailSum:acc:) literals includes: #traitTailSum:acc:).
	self deny: ((userCls >> #traitTailSum:acc:) literals includes: #traitTailSum:acc:).
	self deny: ((tr classSide >> #traitClassTailSum:acc:) literals includes: #traitClassTailSum:acc:).
	self deny: ((userCls classSide >> #traitClassTailSum:acc:) literals includes: #traitClassTailSum:acc:).

	self assert: (tr >> #traitTailSum:acc:) sourceCode equals: origTraitSource.
	self assert: (userCls >> #traitTailSum:acc:) sourceCode equals: origTraitSource.
	self assert: (tr >> #traitTailSum:acc:) hasSourcePointer equals: origTraitHasPtr.
	self assert: (userCls >> #traitTailSum:acc:) hasSourcePointer equals: origTraitHasPtr.
	self assert: (userCls classSide >> #traitClassTailSum:acc:) sourceCode equals: origTraitClassSource.

	self assert: (tr >> #traitTailSum:acc:) protocolName equals: #'co-boot-trait'.
	self assert: (userCls >> #traitTailSum:acc:) protocolName equals: #'co-boot-trait'.
	self assert: (tr classSide >> #traitClassTailSum:acc:) protocolName equals: #'co-boot-trait-class'.
	self assert: (userCls new traitTailSum: 50000 acc: 0) equals: 1250025000.
	self assert: (userCls traitClassTailSum: 50000 acc: 0) equals: 1250025000.

	"3. Package-scoped recompile (String and Symbol) and unknown package error"
	cls
		compile: 'pureTailSum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self pureTailSum: n - 1 acc: acc + n'
		classified: #'co-boot-tail'.
	pkgRecompiled := LLVMCompiler recompileAnnotatedMethodsInPackage: pkgName.
	self assert: (pkgRecompiled includes: (cls >> #pureTailSum:acc:)).
	self assert: (pkgRecompiled includes: (cls >> #aCaller:)).
	self assert: (pkgRecompiled includes: (tr >> #traitTailSum:acc:)).
	self assert: (cls >> #pureTailSum:acc:) protocolName equals: #'co-boot-tail'.
	self assert: (cls new pureTailSum: 50000 acc: 0) equals: 1250025000.

	pkgRecompiled := LLVMCompiler recompileAnnotatedMethodsInPackage: pkgName asSymbol.
	self assert: (pkgRecompiled includes: (cls >> #pureTailSum:acc:)).
	self
		should: [ LLVMCompiler recompileAnnotatedMethodsInPackage: 'NoSuchLLVMCoBootPkg_999999' ]
		raise: Error.

	"4. System-wide recompileAnnotatedMethods and nil safety"
	cls
		compile: 'pureTailSum: n acc: acc
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ acc ].
	^ self pureTailSum: n - 1 acc: acc + n'
		classified: #'co-boot-tail'.
	sysRecompiled := LLVMCompiler recompileAnnotatedMethods.
	self assert: (sysRecompiled includes: (cls >> #pureTailSum:acc:)).
	self assert: (sysRecompiled includes: (cls >> #aCaller:)).
	self assert: (cls new pureTailSum: 50000 acc: 0) equals: 1250025000.
	self assert: (LLVMCompiler recompileAnnotatedMethodsInClass: nil) isEmpty
]

{ #category : 'tests' }
LLVMCompilerCoBootstrapTest >> testRecompiledMethodKeepsItsSourceReference [
	"A recompiled method has the source pointer of the old method, or its source property when there is no pointer. This applies to a class, to a trait, and to a caller that is recompiled because a helper changed."

	| cls tr code |
	code := 'down: n
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ 7 ].
	^ self down: n - 1'.
	cls := self newNamedSubclassOf: Object named: #LLVMCoBootSourceFixture package: 'LLVM-Compiler-Tests-Temp'.
	tr := self newNamedTrait: #LLVMCoBootSourceTrait package: 'LLVM-Compiler-Tests-Temp'.
	{
		(cls -> [ LLVMCompiler recompileMethodWithPlugins: cls >> #down: ]).
		(tr -> [ LLVMCompiler recompileMethodWithPlugins: tr >> #down: ]).
		(cls -> [ LLVMInlineSelfPlugin recompileMethodForDependentCaller: #down: in: cls ]) } do: [ :route |
		| behavior old new pointer |
		behavior := route key.
		behavior compile: code.
		old := behavior >> #down:.
		pointer := old sourcePointer.
		route value value.
		new := behavior >> #down:.
		self deny: new == old.
		self assert: new sourcePointer equals: pointer.
		self assert: new sourceCode equals: code.

		new sourcePointer: 0.
		new propertyAt: #source put: code.
		route value value.
		self deny: behavior >> #down: == new.
		self deny: (behavior >> #down:) hasSourcePointer.
		self assert: (behavior >> #down: propertyAt: #source) equals: code ]
]

{ #category : 'tests' }
LLVMCompilerCoBootstrapTest >> testTailRecursiveAnnotatedMethodsDiscoveryAndSorting [

	| cls tr methods names |
	cls := self
		       newNamedSubclassOf: Object
		       named: #LLVMCoBootTailListFixture
		       package: 'LLVM-Compiler-Tests-CoBootstrapTemp'.
	tr := self
		      newNamedTrait: #TLLVMCoBootTailListTrait
		      package: 'LLVM-Compiler-Tests-CoBootstrapTemp'.

	cls compile: 'bDefault: n
	<llvmTailRecursive>
	n = 0 ifTrue: [ ^ 0 ].
	^ self bDefault: n - 1'.
	cls compile: 'aChecked: n
	<llvmTailRecursive: #checked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self aChecked: n - 1'.
	cls class compile: 'cUnchecked: n
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self cUnchecked: n - 1'.
	cls compile: 'dPlain: n ^ n'.
	cls compile: 'eInvalid: n
	<llvmTailRecursive: #bogus>
	^ n'.
	tr compile: 'tUnchecked: n
	<llvmTailRecursive: #unchecked>
	n = 0 ifTrue: [ ^ 0 ].
	^ self tUnchecked: n - 1'.

	methods := LLVMCompiler tailRecursiveAnnotatedMethods.
	self assert: (methods includes: (cls >> #aChecked:)).
	self assert: (methods includes: (cls >> #bDefault:)).
	self assert: (methods includes: (cls class >> #cUnchecked:)).
	self assert: (methods includes: (tr >> #tUnchecked:)).
	self deny: (methods includes: (cls >> #dPlain:)).
	self deny: (methods includes: (cls >> #eInvalid:)).

	names := methods collect: [ :m | LLVMAOTProfileExporter methodDisplayNameFor: m ].
	1 to: names size - 1 do: [ :i |
		self assert: (names at: i) <= (names at: i + 1) ]
]

{ #category : 'tests' }
LLVMCompilerCoBootstrapTest >> testRecompileAnnotatedMethodsIncludesGenerators [
	"A generator compiled before the plugins are there sends the undefined message yield:, until one of the three forms compiles it again"

	| pkgName cls source recompile |
	self deny: LLVMCompiler isInstalled.
	pkgName := 'LLVM-Compiler-Tests-CoBootstrapTemp'.
	cls := self newNamedSubclassOf: Object named: #LLVMCoBootGeneratorFixture package: pkgName.
	source := 'numbers: n
	<llvmGenerator>
	1 to: n do: [ :i | self yield: i ]'.
	recompile := [ :aBlock |
	             | recompiled |
	             { cls. cls class } do: [ :each | each compile: source ].
	             self should: [ cls new numbers: 3 ] raise: MessageNotUnderstood.
	             recompiled := aBlock value.
	             self assert: (recompiled includes: cls >> #numbers:).
	             self assert: (recompiled includes: cls class >> #numbers:).
	             { cls new. cls } do: [ :each |
		             self assert: (each numbers: 3) asArray equals: #( 1 2 3 ) ] ].
	recompile value: [ LLVMCompiler recompileAnnotatedMethodsInClass: cls ].
	recompile value: [ LLVMCompiler recompileAnnotatedMethodsInPackage: pkgName ].
	recompile value: [ LLVMCompiler recompileAnnotatedMethods ]
]

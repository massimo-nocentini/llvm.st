"
I am the facade for the `<llvm*>` OpalCompiler plugins of `llvm.st`, targeting the unified LLVM IR JIT + AOT Pharo VM backend (Pass 1 interpreter, Pass 2 Copy-and-Patch JIT, Pass 3 Offline Whole-Method AOT, and Stage 3 SIMD).

```smalltalk
LLVMCompiler install.        ""Register all <llvm*> parse plugins (no-op on methods without <llvm*> pragmas)""
LLVMCompiler isInstalled.
LLVMCompiler uninstall.      ""Unregister all <llvm*> parse plugins""
LLVMCompiler compile: source in: MyClass.
LLVMCompiler aotEligibilityFor: Integer >> #gcd:.
LLVMCompiler aotAnnotatedMethods.
LLVMCompiler jitAnnotatedMethods.
LLVMCompiler inlineSelfAnnotatedMethods.
LLVMCompiler callCCAnnotatedMethods.
LLVMCompiler tailRecursiveAnnotatedMethods.
LLVMCompiler generatorAnnotatedMethods.
LLVMCompiler recompileInlineSelfMethods.
LLVMCompiler recompileInlineSelfMethodsInPackage: 'MyPackage'.
LLVMCompiler recompileInlineSelfMethodsInClass: MyClass.
LLVMCompiler recompileAnnotatedMethods.
LLVMCompiler recompileAnnotatedMethodsInPackage: 'MyPackage'.
LLVMCompiler recompileAnnotatedMethodsInClass: MyClass.
LLVMCompiler coBootstrapSummary.
LLVMCompiler exportAOTProfileTo: 'my_aot_profile.json'.
LLVMCompiler auditAOTProfileFile: 'my_aot_profile.json'.
```

Classes can also opt in locally without touching global compiler defaults:

```smalltalk
MyClass class >> compiler
	^ LLVMCompiler configureCompiler: super compiler
```
"
Class {
	#name : 'LLVMCompiler',
	#superclass : 'Object',
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'analysis' }
LLVMCompiler class >> aotAnnotatedMethods [
	"Answer all installed local methods on registered classes and traits carrying a valid <llvmAot> or <llvmAot:> pragma"

	^ self aotAnnotatedMethodsForTarget: #all
]

{ #category : 'analysis' }
LLVMCompiler class >> aotAnnotatedMethodsForTarget: aTargetSymbol [
	"Answer all installed local methods on registered classes and traits carrying a valid <llvmAot> pragma applicable to aTargetSymbol (#all, #native, or #wasm)"

	| result |
	(LLVMAOTPragmaPlugin validTargets includes: aTargetSymbol) ifFalse: [
		self error: 'Invalid AOT target: expected #all, #native, or #wasm, got ' , aTargetSymbol printString ].
	result := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(LLVMAOTPragmaPlugin method: method matchesTarget: aTargetSymbol) ifTrue: [
					result add: method ] ] ] ].
	^ result sorted: [ :a :b |
		  (LLVMAOTProfileExporter methodDisplayNameFor: a)
		  <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ]
]

{ #category : 'analysis' }
LLVMCompiler class >> aotEligibilityFor: aCompiledMethod [
	"Inspect aCompiledMethod against pharo-vm Pass 3 Offline Whole-Method AOT eligibility rules and answer an LLVMAOTEligibility report"

	^ LLVMAOTEligibility check: aCompiledMethod
]

{ #category : 'analysis' }
LLVMCompiler class >> aotHintsFor: aCompiledMethod [
	"Answer a Dictionary describing validated Pass 3 AOT pragma hints on aCompiledMethod (#target, #types, #unroll, #vectorize), or nil if malformed"

	^ LLVMAOTPragmaPlugin aotHintsForMethod: aCompiledMethod
]

{ #category : 'auditing' }
LLVMCompiler class >> auditAOTProfileFile: aFilePath [
	"Audit all <llvmAot> methods in the image against the Pass 3 AOT profile JSON file at aFilePath and answer an LLVMAOTProfileAuditor"

	^ LLVMAOTProfileAuditor auditFileNamed: aFilePath
]

{ #category : 'auditing' }
LLVMCompiler class >> auditAOTProfileFile: aFilePath forTarget: aTargetSymbol [
	"Audit all <llvmAot> methods matching aTargetSymbol (#all, #native, or #wasm) against the Pass 3 AOT profile JSON file at aFilePath and answer an LLVMAOTProfileAuditor. aTargetSymbol must match the target the profile was exported with."

	^ LLVMAOTProfileAuditor auditFileNamed: aFilePath forTarget: aTargetSymbol
]

{ #category : 'auditing' }
LLVMCompiler class >> auditAOTProfileJSON: aJSONString forTarget: aTargetSymbol [
	"Audit all <llvmAot> methods matching aTargetSymbol (#all, #native, or #wasm) against aJSONString and answer an LLVMAOTProfileAuditor. aTargetSymbol must match the target the profile was exported with."

	^ LLVMAOTProfileAuditor auditJSONString: aJSONString forTarget: aTargetSymbol
]

{ #category : 'exporting' }
LLVMCompiler class >> exportAOTProfileForTarget: aTargetSymbol sourceTag: aTagString [
	"Build and answer an LLVMAOTProfileExporter for all <llvmAot> methods matching aTargetSymbol (#all, #native, or #wasm)"

	^ LLVMAOTProfileExporter
		  forSystemTarget: aTargetSymbol
		  sourceTag: aTagString
]

{ #category : 'exporting' }
LLVMCompiler class >> exportAOTProfileTo: aFilePath [
	"Export all eligible <llvmAot> methods in the image to aFilePath as Pass 3 AOT profile JSON and answer the exporter"

	^ (self exportAOTProfileForTarget: #all sourceTag: 'pharo')
		  writeToFileNamed: aFilePath;
		  yourself
]

{ #category : 'analysis' }
LLVMCompiler class >> callCCAnnotatedMethods [
	"Answer all installed local methods on registered classes and traits carrying a valid <llvmCallCC> pragma"

	| result |
	result := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(LLVMCallCCPlugin isCallCCMethod: method) ifTrue: [
					result add: method ] ] ] ].
	^ result sorted: [ :a :b |
		  (LLVMAOTProfileExporter methodDisplayNameFor: a)
		  <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ]
]

{ #category : 'analysis' }
LLVMCompiler class >> coBootstrapSummary [
	"Answer a Dictionary summarizing LLVMCompiler installation state and counts of installed <llvm*>-annotated local methods in the image."

	^ Dictionary new
		  at: #compilerInstalled put: self isInstalled;
		  at: #aotMethodCount put: self aotAnnotatedMethods size;
		  at: #jitMethodCount put: self jitAnnotatedMethods size;
		  at: #inlineSelfMethodCount put: self inlineSelfAnnotatedMethods size;
		  at: #callCCMethodCount put: self callCCAnnotatedMethods size;
		  at: #tailRecursiveMethodCount put: self tailRecursiveAnnotatedMethods size;
		  at: #generatorMethodCount put: self generatorAnnotatedMethods size;
		  yourself
]

{ #category : 'accessing' }
LLVMCompiler class >> compilationContextClass [
	"OCCompilationContext in Pharo 14+, CompilationContext in Pharo 12-13"

	^ LLVMPragmaPlugin compilationContextClass
]

{ #category : 'compiling' }
LLVMCompiler class >> compile: aSourceString in: aBehavior [
	"Compile aSourceString in aBehavior with all <llvm*> parse plugins enabled and answer the CompiledMethod"

	^ (self configureCompiler: aBehavior compiler)
		  source: aSourceString;
		  compile
]

{ #category : 'compiling' }
LLVMCompiler class >> configureCompiler: anOpalCompiler [
	"Add all <llvm*> parse plugins to anOpalCompiler without duplicates and answer it"

	self plugins do: [ :plugin |
		(anOpalCompiler compilationContext astParseTransformPlugins includes: plugin)
			ifFalse: [ anOpalCompiler addParsePlugin: plugin ] ].
	^ anOpalCompiler
]

{ #category : 'analysis' }
LLVMCompiler class >> generatorAnnotatedMethods [
	"Answer all installed local methods on registered classes and traits carrying <llvmGenerator>"

	| result |
	result := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(LLVMGeneratorPlugin isGeneratorMethod: method) ifTrue: [
					result add: method ] ] ] ].
	^ result sorted: [ :a :b |
		  (LLVMAOTProfileExporter methodDisplayNameFor: a)
		  <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ]
]

{ #category : 'analysis' }
LLVMCompiler class >> inlineSelfAnnotatedMethods [
	"Answer all installed local methods on registered classes and traits carrying a valid <llvmInlineSelf:> or <llvmInlineSelf:mode:> pragma"

	| result |
	result := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(LLVMInlineSelfPlugin inlineSelfSpecForMethod: method) ifNotNil: [
					result add: method ] ] ] ].
	^ result sorted: [ :a :b |
		  (LLVMAOTProfileExporter methodDisplayNameFor: a)
		  <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ]
]

{ #category : 'installing' }
LLVMCompiler class >> install [
	"Register all <llvm*> OpalCompiler parse plugins system-wide (no-op on methods without <llvm*> pragmas)"

	<script>
	self plugins do: [ :plugin | plugin install ]
]

{ #category : 'testing' }
LLVMCompiler class >> isInstalled [

	^ self plugins allSatisfy: [ :plugin | plugin isInstalled ]
]

{ #category : 'analysis' }
LLVMCompiler class >> jitAnnotatedMethods [
	"Answer all installed local methods on registered classes and traits carrying a valid <llvmJit:> or <llvmJitNoOSR> pragma"

	| result |
	result := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				((LLVMJitPragmaPlugin jitModeForMethod: method) notNil or: [
					 LLVMJitPragmaPlugin isNoOSRMethod: method ]) ifTrue: [
					result add: method ] ] ] ].
	^ result sorted: [ :a :b |
		  (LLVMAOTProfileExporter methodDisplayNameFor: a)
		  <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ]
]

{ #category : 'analysis' }
LLVMCompiler class >> jitHintsFor: aCompiledMethod [
	"Answer a Dictionary describing the Pass 2 JIT pragma hints on aCompiledMethod (#mode -> #eager|#never|nil, #noOSR -> Boolean)"

	^ LLVMJitPragmaPlugin jitHintsForMethod: aCompiledMethod
]

{ #category : 'accessing' }
LLVMCompiler class >> plugins [
	"Ordered list of all OpalCompiler AST plugins managed by llvm.st"

	^ { LLVMInlineSelfPlugin. LLVMCallCCPlugin. LLVMTailRecursionPlugin. LLVMGeneratorPlugin. LLVMAOTPragmaPlugin. LLVMJitPragmaPlugin }
]

{ #category : 'compiling' }
LLVMCompiler class >> recompileAnnotatedMethods [
	"Recompile all installed local methods carrying <llvmInlineSelf:>, <llvmInlineSelf:mode:>, <llvmCallCC>, <llvmTailRecursive>, <llvmTailRecursive:>, or <llvmGenerator> in dependency-safe order with all LLVMCompiler parse plugins enabled (even if LLVMCompiler is not globally installed). Note that <llvmInlineSelf:> is intentionally unsupported on traits (enforced by LLVMInlineSelfPlugin), so only the methods with the other pragmas are recompiled on traits. Answer the OrderedCollection of recompiled CompiledMethods."

	| recompiled |
	recompiled := OrderedCollection withAll: LLVMInlineSelfPlugin recompileInlineSelfMethods.
	self
		recompileRemainingMethods: self callCCAnnotatedMethods
		appendingTo: recompiled.
	self
		recompileRemainingMethods: self tailRecursiveAnnotatedMethods
		appendingTo: recompiled.
	^ self
		  recompileRemainingMethods: self generatorAnnotatedMethods
		  appendingTo: recompiled
]

{ #category : 'compiling' }
LLVMCompiler class >> recompileAnnotatedMethodsInClass: aBehavior [
	"Recompile all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:>, <llvmCallCC>, <llvmTailRecursive> / <llvmTailRecursive:>, and <llvmGenerator> methods on aBehavior (and its class side when passed an instance-side class or trait) in dependency-safe order with all LLVMCompiler parse plugins enabled (even if LLVMCompiler is not globally installed). Answer the OrderedCollection of recompiled CompiledMethods."

	| recompiled behaviors otherMethods |
	aBehavior ifNil: [ ^ OrderedCollection new ].
	recompiled := OrderedCollection withAll:
		              (LLVMInlineSelfPlugin recompileInlineSelfMethodsInClass: aBehavior).
	behaviors := aBehavior isClassSide
		             ifTrue: [ { aBehavior } ]
		             ifFalse: [ { aBehavior. aBehavior classSide } ].
	otherMethods := OrderedCollection new.
	behaviors do: [ :behavior |
		behavior localMethods do: [ :method |
			((self isRewrittenMethod: method) and: [ method hasSourceCode ]) ifTrue: [
				otherMethods add: method ] ] ].
	^ self
		  recompileRemainingMethods: (otherMethods sorted: [ :a :b |
				   (LLVMAOTProfileExporter methodDisplayNameFor: a)
				   <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ])
		  appendingTo: recompiled
]

{ #category : 'compiling' }
LLVMCompiler class >> recompileAnnotatedMethodsInPackage: aPackageName [
	"Recompile all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:>, <llvmCallCC>, <llvmTailRecursive> / <llvmTailRecursive:>, and <llvmGenerator> methods defined in the package named aPackageName (or Package/RPackage instance) in dependency-safe order with all LLVMCompiler parse plugins enabled (even if LLVMCompiler is not globally installed). Answer the OrderedCollection of recompiled CompiledMethods."

	| pkg recompiled otherMethods |
	pkg := LLVMInlineSelfPlugin findPackageNamed: aPackageName.
	recompiled := OrderedCollection withAll:
		              (LLVMInlineSelfPlugin recompileInlineSelfMethodsInPackage: pkg).
	otherMethods := OrderedCollection new.
	pkg methods do: [ :method |
		(method isCompiledMethod and: [
			 method hasSourceCode and: [
				 method methodClass notNil and: [
					 method origin == method methodClass and: [ self isRewrittenMethod: method ] ] ] ])
			ifTrue: [ otherMethods add: method ] ].
	^ self
		  recompileRemainingMethods: (otherMethods sorted: [ :a :b |
				   (LLVMAOTProfileExporter methodDisplayNameFor: a)
				   <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ])
		  appendingTo: recompiled
]

{ #category : 'compiling' }
LLVMCompiler class >> recompileInlineSelfMethods [
	"Recompile all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:> methods in Smalltalk globals in dependency-safe order (helpers before callers) with LLVMCompiler parse plugins enabled, even if LLVMCompiler is not globally installed. Answer the collection of recompiled CompiledMethods."

	^ LLVMInlineSelfPlugin recompileInlineSelfMethods
]

{ #category : 'compiling' }
LLVMCompiler class >> recompileInlineSelfMethodsInClass: aBehavior [
	"Recompile all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:> methods on aBehavior (and its class side when passed an instance-side class) in dependency-safe order with LLVMCompiler parse plugins enabled, even if LLVMCompiler is not globally installed. Answer the collection of recompiled CompiledMethods."

	^ LLVMInlineSelfPlugin recompileInlineSelfMethodsInClass: aBehavior
]

{ #category : 'compiling' }
LLVMCompiler class >> recompileInlineSelfMethodsInPackage: aPackageName [
	"Recompile all installed local <llvmInlineSelf:> / <llvmInlineSelf:mode:> methods defined in the package named aPackageName (or Package/RPackage instance) in dependency-safe order with LLVMCompiler parse plugins enabled, even if LLVMCompiler is not globally installed. Answer the collection of recompiled CompiledMethods."

	^ LLVMInlineSelfPlugin recompileInlineSelfMethodsInPackage: aPackageName
]

{ #category : 'private' }
LLVMCompiler class >> propagateSourceProperty: aSourceString forSelector: aSelector fromTrait: aTrait visited: visitedSet [
	"Copy a #source property onto trait-user copies whose sourcePointer is unset (e.g. methods compiled without a changes file)."

	(aTrait isNil or: [ visitedSet includes: aTrait ]) ifTrue: [ ^ self ].
	visitedSet add: aTrait.
	(aTrait respondsTo: #traitUsers) ifFalse: [ ^ self ].
	aTrait traitUsers do: [ :user |
		(user compiledMethodAt: aSelector ifAbsent: [ nil ]) ifNotNil: [ :userMethod |
			(userMethod origin == aTrait and: [ userMethod hasSourcePointer not ]) ifTrue: [
				userMethod propertyAt: #source put: aSourceString ] ].
		user isTrait ifTrue: [
			self
				propagateSourceProperty: aSourceString
				forSelector: aSelector
				fromTrait: user
				visited: visitedSet ] ]
]

{ #category : 'private' }
LLVMCompiler class >> recompileMethodWithPlugins: aCompiledMethod [
	"Recompile aCompiledMethod strictly with all LLVMCompiler parse plugins enabled (even if LLVMCompiler is not globally installed), preserving sourcePointer/#source and method protocol silently without writing to the changes file or emitting MethodModified. Answer the newly installed CompiledMethod or nil if obsolete/sourceless."

	| behavior selector oldMethod compiler newMethod sourceProp defaultPlugins addedPlugins |
	behavior := aCompiledMethod methodClass.
	selector := aCompiledMethod selector.
	(behavior isNil or: [ behavior isObsolete or: [ (behavior includesSelector: selector) not ] ])
		ifTrue: [ ^ nil ].
	behavior isTrait ifFalse: [
		^ LLVMInlineSelfPlugin recompileMethodWithPlugins: aCompiledMethod ].
	oldMethod := behavior compiledMethodAt: selector.
	oldMethod hasSourceCode ifFalse: [ ^ nil ].
	compiler := self configureCompiler: behavior compiler.
	compiler source: oldMethod sourceCode.
	(compiler respondsTo: #permitFaulty:) ifTrue: [ compiler permitFaulty: false ].
	(compiler respondsTo: #logged:) ifTrue: [ compiler logged: false ].
	newMethod := compiler compile.
	selector == newMethod selector ifFalse: [ ^ nil ].
	sourceProp := nil.
	oldMethod hasSourcePointer
		ifTrue: [ newMethod sourcePointer: oldMethod sourcePointer ]
		ifFalse: [
			oldMethod
				propertyAt: #source
				ifPresent: [ :code |
					sourceProp := code.
					newMethod propertyAt: #source put: code ] ].
	defaultPlugins := self compilationContextClass defaultParseTransformationPlugins.
	addedPlugins := self plugins reject: [ :p | defaultPlugins includes: p ].
	[
		addedPlugins do: [ :p |
			self compilationContextClass addDefaultParseTransformationPlugin: p ].
		SystemAnnouncer uniqueInstance suspendAllWhile: [
			behavior addSelectorSilently: selector withMethod: newMethod.
			behavior localMethodDict at: selector put: newMethod.
			TraitChange addSelector: selector on: behavior ] ]
		ensure: [
			addedPlugins do: [ :p | defaultPlugins remove: p ifAbsent: [ ] ] ].
	sourceProp ifNotNil: [
		self
			propagateSourceProperty: sourceProp
			forSelector: selector
			fromTrait: behavior
			visited: IdentitySet new ].
	^ behavior compiledMethodAt: selector ifAbsent: [ newMethod ]
]

{ #category : 'private' }
LLVMCompiler class >> recompileRemainingMethods: aMethodCollection appendingTo: aRecompiledCollection [
	"Recompile each method in aMethodCollection not already recompiled in aRecompiledCollection with all LLVMCompiler parse plugins enabled, skipping methods without source code or with compile errors. Answer aRecompiledCollection."

	| alreadyRecompiled compileErrorClass |
	alreadyRecompiled := Set new.
	aRecompiledCollection do: [ :method |
		alreadyRecompiled add: method methodClass -> method selector ].
	compileErrorClass := LLVMPragmaPlugin compileErrorClass.
	aMethodCollection do: [ :method |
		| key |
		key := method methodClass -> method selector.
		((alreadyRecompiled includes: key) not and: [ method hasSourceCode ]) ifTrue: [
			[
				(self recompileMethodWithPlugins: method) ifNotNil: [ :newMethod |
					alreadyRecompiled add: key.
					aRecompiledCollection add: newMethod ] ]
				on: compileErrorClass
				do: [ :err | "Skip invalid methods so one broken pragma never aborts recompiling the rest" ] ] ].
	^ aRecompiledCollection
]

{ #category : 'analysis' }
LLVMCompiler class >> tailRecursiveAnnotatedMethods [
	"Answer all installed local methods on registered classes and traits carrying a valid <llvmTailRecursive> or <llvmTailRecursive:> pragma"

	| result |
	result := OrderedCollection new.
	Smalltalk globals allClassesAndTraits do: [ :classOrTrait |
		{ classOrTrait. classOrTrait classSide } do: [ :behavior |
			behavior localMethods do: [ :method |
				(LLVMTailRecursionPlugin tailRecursiveModeForMethod: method) ifNotNil: [
					result add: method ] ] ] ].
	^ result sorted: [ :a :b |
		  (LLVMAOTProfileExporter methodDisplayNameFor: a)
		  <= (LLVMAOTProfileExporter methodDisplayNameFor: b) ]
]

{ #category : 'installing' }
LLVMCompiler class >> uninstall [
	"Unregister all <llvm*> OpalCompiler parse plugins in reverse order (removing validation plugins before bytecode-recompiling plugins)"

	<script>
	self plugins reverseDo: [ :plugin | plugin uninstall ]
]

{ #category : 'class initialization' }
LLVMCompiler class >> unload [

	self uninstall
]

{ #category : 'private' }
LLVMCompiler class >> isRewrittenMethod: aCompiledMethod [
	"Answer whether aCompiledMethod carries a pragma, other than <llvmInlineSelf:>, whose plugin rewrites the method"

	^ (LLVMTailRecursionPlugin tailRecursiveModeForMethod: aCompiledMethod) notNil or: [
		  (LLVMCallCCPlugin isCallCCMethod: aCompiledMethod) or: [
			  LLVMGeneratorPlugin isGeneratorMethod: aCompiledMethod ] ]
]

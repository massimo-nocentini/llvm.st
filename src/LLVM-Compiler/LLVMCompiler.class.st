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
LLVMCompiler recompileInlineSelfMethods.
LLVMCompiler recompileInlineSelfMethodsInPackage: 'MyPackage'.
LLVMCompiler recompileInlineSelfMethodsInClass: MyClass.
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

	^ { LLVMInlineSelfPlugin. LLVMTailRecursionPlugin. LLVMAOTPragmaPlugin. LLVMJitPragmaPlugin }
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

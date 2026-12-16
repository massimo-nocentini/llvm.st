"
I am the facade for the `<llvm*>` OpalCompiler plugins of `llvm.st`, targeting the unified LLVM IR JIT + AOT Pharo VM backend (Pass 1 interpreter, Pass 2 Copy-and-Patch JIT, Pass 3 Offline Whole-Method AOT, and Stage 3 SIMD).

```smalltalk
LLVMCompiler install.        ""Register all <llvm*> parse plugins (no-op on methods without <llvm*> pragmas)""
LLVMCompiler isInstalled.
LLVMCompiler uninstall.      ""Unregister all <llvm*> parse plugins""
LLVMCompiler compile: source in: MyClass.
LLVMCompiler aotEligibilityFor: Integer >> #gcd:.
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
LLVMCompiler class >> aotEligibilityFor: aCompiledMethod [
	"Inspect aCompiledMethod against pharo-vm Pass 3 Offline Whole-Method AOT eligibility rules and answer an LLVMAOTEligibility report"

	^ LLVMAOTEligibility check: aCompiledMethod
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

{ #category : 'accessing' }
LLVMCompiler class >> plugins [
	"Ordered list of all OpalCompiler AST plugins managed by llvm.st"

	^ { LLVMTailRecursionPlugin }
]

{ #category : 'installing' }
LLVMCompiler class >> uninstall [
	"Unregister all <llvm*> OpalCompiler parse plugins"

	<script>
	self plugins do: [ :plugin | plugin uninstall ]
]

{ #category : 'class initialization' }
LLVMCompiler class >> unload [

	self uninstall
]

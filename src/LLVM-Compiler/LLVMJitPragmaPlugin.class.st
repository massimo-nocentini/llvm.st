"
I am an OpalCompiler AST plugin (`LLVMPragmaPlugin`) that validates declarative Pass 2 Copy-and-Patch JIT runtime hint pragmas read by `pharo-vm` (`src/llvmir/src/jit_pass2.inc` and `runtime_bridge.inc`).

Supported pragma forms:

```smalltalk
hotStartupMethod
	<llvmJit: #eager>    ""Compile in Pass 2 JIT on call 1 (overrides LLVMIR_JIT_THRESHOLD = 16)""
	...

hugeOneShotSetup
	<llvmJit: #never>    ""Never compile in Pass 2 JIT; stay in Pass 1 to keep the RX code arena cold-free""
	...

sensitiveLoop
	<llvmJitNoOSR>       ""Disable Pass 2 JIT mid-method OSR (back-edge heartbeat & return-to-Pass-1 OSR); normal PC-0 entry-point JIT and Pass 3 AOT OSR remain allowed""
	...
```

`<llvmJit: #eager>` and `<llvmJitNoOSR>` may be combined on the same method. Hints declared on a `CompiledMethod` propagate to its inner `CompiledBlock`s both in `pharo-vm` and in my Smalltalk inspection APIs (`jitModeForMethod:`, `isNoOSRMethod:`, `jitHintsForMethod:`).

I do not rewrite method bytecodes. At compile time, I attach an Opal error notice (`OCCodeError` on Pharo 14+, `CodeError` on Pharo 12–13) if:
- `<llvmJit:>` is given a mode other than `#eager` or `#never`;
- a method has duplicate `<llvmJit:>` pragmas;
- a method has duplicate `<llvmJitNoOSR>` pragmas.
"
Class {
	#name : 'LLVMJitPragmaPlugin',
	#superclass : 'LLVMPragmaPlugin',
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'accessing' }
LLVMJitPragmaPlugin class >> defaultPriority [

	^ 85
]

{ #category : 'testing' }
LLVMJitPragmaPlugin class >> isNoOSRMethod: aCompiledCode [
	"Answer whether aCompiledCode (CompiledMethod or inner CompiledBlock) has <llvmJitNoOSR> on its home method"

	| home |
	home := aCompiledCode method.
	home ifNil: [ ^ false ].
	^ home pragmas anySatisfy: [ :p | p selector == #llvmJitNoOSR ]
]

{ #category : 'inspecting' }
LLVMJitPragmaPlugin class >> jitHintsForMethod: aCompiledCode [
	"Answer a Dictionary describing the Pass 2 JIT hints declared on aCompiledCode's home method"

	| mode noOSR |
	mode := self jitModeForMethod: aCompiledCode.
	noOSR := self isNoOSRMethod: aCompiledCode.
	^ Dictionary new
		  at: #mode put: mode;
		  at: #noOSR put: noOSR;
		  yourself
]

{ #category : 'inspecting' }
LLVMJitPragmaPlugin class >> jitModeForMethod: aCompiledCode [
	"Answer #eager, #never, or nil if aCompiledCode's home method has no valid <llvmJit:> pragma"

	^ self jitModeForMethod: aCompiledCode ifInvalid: [ :msg | nil ]
]

{ #category : 'inspecting' }
LLVMJitPragmaPlugin class >> jitModeForMethod: aCompiledCode ifInvalid: invalidBlock [
	"Answer #eager or #never for a valid <llvmJit:> pragma on aCompiledCode's home method, nil if absent, or the value of invalidBlock with a diagnostic message if duplicated or malformed"

	| home matching mode |
	home := aCompiledCode method.
	home ifNil: [ ^ nil ].
	matching := home pragmas select: [ :p | p selector == #llvmJit: ].
	matching isEmpty ifTrue: [ ^ nil ].
	matching size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmJit:> pragma' ].
	mode := matching first arguments first.
	(self validModes identityIncludes: mode) ifTrue: [ ^ mode ].
	^ invalidBlock value:
		  'Invalid <llvmJit:> mode: expected #eager or #never, got ' , mode printString
]

{ #category : 'accessing' }
LLVMJitPragmaPlugin class >> pragmaSelectors [

	^ #( #llvmJit: #llvmJitNoOSR )
]

{ #category : 'installing' }
LLVMJitPragmaPlugin class >> recompileAnnotatedMethods [
	"Declarative validation-only pragma: does not alter bytecode, so install/uninstall requires no mass recompilation"

	^ self
]

{ #category : 'constants' }
LLVMJitPragmaPlugin class >> validModes [

	^ #( #eager #never )
]

{ #category : 'transforming' }
LLVMJitPragmaPlugin >> transform [

	| jitPragmas noOsrPragmas pragma argNode mode |
	ast isMethod ifFalse: [ ^ self ].
	(#( #DoIt #DoItIn: ) includes: ast selector) ifTrue: [ ^ self ].

	jitPragmas := self pragmasNamedAnyOf: #( #llvmJit: ) in: ast.
	jitPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmJit:> pragma' on: jitPragmas second ].
	jitPragmas size = 1 ifTrue: [
		pragma := jitPragmas first.
		argNode := pragma arguments first.
		mode := argNode isLiteralNode
			        ifTrue: [ argNode value ]
			        ifFalse: [ nil ].
		(self class validModes identityIncludes: mode) ifFalse: [
			self
				signalCompileError:
					'Invalid <llvmJit:> mode: expected #eager or #never, got '
					, argNode formattedCode
				on: pragma ] ].

	noOsrPragmas := self pragmasNamedAnyOf: #( #llvmJitNoOSR ) in: ast.
	noOsrPragmas size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmJitNoOSR> pragma' on: noOsrPragmas second ]
]

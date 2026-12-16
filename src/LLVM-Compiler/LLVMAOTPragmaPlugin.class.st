"
I am an OpalCompiler AST plugin (`LLVMPragmaPlugin`) that validates declarative `<llvmAot>` pragmas targeting `pharo-vm`'s Pass 3 Offline Whole-Method AOT compiler.

Supported pragma forms:

```smalltalk
hotKernel: x
	<llvmAot>
	...

wasmOnlyKernel: x
	<llvmAot: #wasm>
	...

nativeOnlyKernel: x
	<llvmAot: #native>
	...
```

- `<llvmAot>` (equivalent to `<llvmAot: #all>`): include the method in Pass 3 AOT profiles for both native (`x86_64`, `aarch64`) and WebAssembly (`wasm64`) builds.
- `<llvmAot: #native>`: include only for native Pass 3 AOT builds.
- `<llvmAot: #wasm>`: include only for WebAssembly Pass 3 AOT builds.

I do not rewrite method bytecodes. At compile time, I attach an Opal error notice (`OCCodeError` on Pharo 14+, `CodeError` on Pharo 12–13) if:
- a method has duplicate `<llvmAot>` / `<llvmAot:>` pragmas;
- `<llvmAot:>` is given a target other than `#all`, `#native`, or `#wasm`;
- `<llvmAot>` is placed on a `<primitive: ...>` method (Pass 3 AOT compiles pure Smalltalk methods only).

Combined with `<llvmTailRecursive>`, my priority (`90`) runs after `LLVMTailRecursionPlugin` (`100`), so a method carrying both pragmas is rewritten into a loop and then validated for AOT export.
"
Class {
	#name : 'LLVMAOTPragmaPlugin',
	#superclass : 'LLVMPragmaPlugin',
	#category : 'LLVM-Compiler',
	#package : 'LLVM-Compiler'
}

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> aotTargetForMethod: aCompiledMethod [
	"Answer #all, #native, or #wasm if aCompiledMethod carries a valid <llvmAot> pragma, or nil otherwise"

	^ self aotTargetForMethod: aCompiledMethod ifInvalid: [ :msg | nil ]
]

{ #category : 'inspecting' }
LLVMAOTPragmaPlugin class >> aotTargetForMethod: aCompiledMethod ifInvalid: invalidBlock [
	"Answer #all, #native, or #wasm for a valid <llvmAot> pragma on aCompiledMethod, nil if no <llvmAot> pragma is present, or the value of invalidBlock with a diagnostic message if malformed or duplicated"

	| selectors matching pragma target |
	selectors := self pragmaSelectors.
	matching := aCompiledMethod pragmas select: [ :p | selectors includes: p selector ].
	matching isEmpty ifTrue: [ ^ nil ].
	matching size > 1 ifTrue: [
		^ invalidBlock value: 'Duplicate <llvmAot> pragma' ].
	pragma := matching first.
	pragma selector == #llvmAot ifTrue: [ ^ #all ].
	target := pragma arguments first.
	(self validTargets identityIncludes: target) ifTrue: [ ^ target ].
	^ invalidBlock value:
		  'Invalid <llvmAot:> target: expected #all, #native, or #wasm, got ' , target printString
]

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> defaultPriority [

	^ 90
]

{ #category : 'testing' }
LLVMAOTPragmaPlugin class >> method: aCompiledMethod matchesTarget: aTargetSymbol [
	"Answer whether aCompiledMethod carries a valid <llvmAot> pragma applicable to aTargetSymbol (#all, #native, or #wasm)"

	| declared |
	declared := self aotTargetForMethod: aCompiledMethod.
	declared ifNil: [ ^ false ].
	aTargetSymbol == #all ifTrue: [ ^ true ].
	^ declared == #all or: [ declared == aTargetSymbol ]
]

{ #category : 'accessing' }
LLVMAOTPragmaPlugin class >> pragmaSelectors [

	^ #( #llvmAot #llvmAot: )
]

{ #category : 'installing' }
LLVMAOTPragmaPlugin class >> recompileAnnotatedMethods [
	"Declarative validation-only pragma: does not alter bytecode, so install/uninstall requires no mass recompilation"

	^ self
]

{ #category : 'constants' }
LLVMAOTPragmaPlugin class >> validTargets [

	^ #( #all #native #wasm )
]

{ #category : 'transforming' }
LLVMAOTPragmaPlugin >> transform [

	| matching pragma argNode target |
	ast isMethod ifFalse: [ ^ self ].
	(#( #DoIt #DoItIn: ) includes: ast selector) ifTrue: [ ^ self ].
	matching := self pragmasNamedAnyOf: self class pragmaSelectors in: ast.
	matching isEmpty ifTrue: [ ^ self ].
	matching size > 1 ifTrue: [
		self signalCompileError: 'Duplicate <llvmAot> pragma' on: matching second.
		^ self ].
	pragma := matching first.
	pragma selector == #llvmAot: ifTrue: [
		argNode := pragma arguments first.
		target := argNode isLiteralNode
			          ifTrue: [ argNode value ]
			          ifFalse: [ nil ].
		(self class validTargets identityIncludes: target) ifFalse: [
			self
				signalCompileError:
					'Invalid <llvmAot:> target: expected #all, #native, or #wasm, got '
					, argNode formattedCode
				on: pragma.
			^ self ] ].
	ast isPrimitive ifTrue: [
		self
			signalCompileError:
				'Cannot mark primitive method with <llvmAot> (Pass 3 AOT compiles pure Smalltalk methods only)'
			on: pragma ]
]

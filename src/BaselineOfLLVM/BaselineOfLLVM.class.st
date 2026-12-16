"
I load `llvm.st`, the Smalltalk-side compiler plugins, `<llvm*>` pragma vocabulary, and inspection helpers targeting the unified LLVM IR JIT + AOT Pharo VM backend (Pass 1 `musttail` interpreter, Pass 2 Copy-and-Patch JIT, Pass 3 Offline Whole-Method AOT, and Stage 3 portable SIMD):

- `LLVM-Compiler` (group `Core`): `LLVMCompiler` facade (`install`, `uninstall`, `isInstalled`, `compile:in:`) and opt-in OpalCompiler AST plugins (`LLVMTailRecursionPlugin` for `<llvmTailRecursive>` / `<llvmTailRecursive: #checked>` / `<llvmTailRecursive: #unchecked>`);
- `LLVM-Compiler-Tests` (group `Tests`): SUnit verification suite across Pharo 12 to 15;
- group `default`: `Core` and `Tests`.

Loading changes nothing until `LLVMCompiler install` (or per-class `compiler` registration via `addParsePlugin: LLVMTailRecursionPlugin`) is evaluated.

```smalltalk
Metacello new
	baseline: 'LLVM';
	repository: 'github://massimo-nocentini/llvm.st:master/src';
	load.
```
"
Class {
	#name : 'BaselineOfLLVM',
	#superclass : 'BaselineOf',
	#category : 'BaselineOfLLVM',
	#package : 'BaselineOfLLVM'
}

{ #category : 'baselines' }
BaselineOfLLVM >> baseline: spec [

	<baseline>
	spec for: #common do: [
		spec
			package: 'LLVM-Compiler';
			package: 'LLVM-Compiler-Tests'
			with: [ spec requires: #( 'LLVM-Compiler' ) ].
		spec
			group: 'Core' with: #( 'LLVM-Compiler' );
			group: 'Tests' with: #( 'LLVM-Compiler-Tests' );
			group: 'default' with: #( 'Core' 'Tests' ) ]
]

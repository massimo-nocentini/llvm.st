"
I load `llvm.st`, the Smalltalk-side compiler plugins, `<llvm*>` pragma vocabulary, pure-Smalltalk LLVM IR builder, SistaV1-to-LLVM-IR AOT lowerer, and embedded LLVM 23 ORC JIT facade (`LLVMOrcPlugin`) targeting the unified LLVM IR JIT + AOT Pharo VM backend:

- `LLVM-Compiler`: `LLVMCompiler` facade (`install`, `uninstall`, `isInstalled`, `compile:in:`), opt-in OpalCompiler AST plugins (`LLVMTailRecursionPlugin`, `LLVMInlineSelfPlugin`, `LLVMJitPragmaPlugin`, `LLVMAOTPragmaPlugin`), `LLVMAOTEligibility`, `LLVMAOTProfileExporter`, and `LLVMAOTProfileAuditor`;
- `LLVM-IR`: pure-Smalltalk LLVM IR builder, printer, and `LLVMTargetLayout` (zero plugin dependency; runs on stock Pharo 12-15 and WebAssembly VMs);
- `LLVM-AOT`: SistaV1 decoder, Spur64 frame model, VM runtime ABI, and Milestone M9a vertical-slice SistaV1-to-LLVM-IR lowerer;
- `LLVM-Orc`: `LLVMOrcEngine` (14 primitives against `LLVMOrcPlugin`, graceful `isAvailable = false` fallback, `SystemAnnouncer` auto-retire, `SessionManager` snapshot safety), `LLVMOrcCodeUnit`, `LLVMOrcInstalledMethod`, and `LLVMOrcError`;
- `LLVM-Spec` (optional group `Spec`, loaded in Batteries and excluded from headless `VMMaker.image`): X-Ray developer UI — `CompiledMethod` Spec2 Inspector tabs (**SistaV1 ↔ LLVM IR** split view and **LLVM / ORC & PICs** diagnostics with one-click Promote/Retire) and `LLVMWorkbenchPresenter` (live `hotMethodsTop:minScore:` table, disk `ObjectCache` controls, and Pass 2 vs Live ORC A/B micro-benchmark pane);
- `LLVM-Compiler-Tests`, `LLVM-Orc-Tests`, `LLVM-VMBackend-Tests` (group `Tests`), and `LLVM-Spec-Tests` (optional group `SpecTests`): SUnit verification suites across Pharo 12 to 15;
- group `default`: `Core` and `Tests` (zero Spec2/UI dependencies).

Loading changes nothing until `LLVMCompiler install` or `LLVMOrcEngine default enable` is evaluated.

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
			package: 'LLVM-IR';
			package: 'LLVM-AOT' with: [ spec requires: #( 'LLVM-IR' ) ];
			package: 'LLVM-VMBackend' with: [ spec requires: #( 'LLVM-IR' 'LLVM-AOT' ) ];
			package: 'LLVM-Orc' with: [ spec requires: #( 'LLVM-AOT' ) ];
			package: 'LLVM-Spec'
			with: [ spec requires: #( 'LLVM-Compiler' 'LLVM-IR' 'LLVM-AOT' 'LLVM-Orc' ) ];
			package: 'LLVM-Compiler-Tests'
			with: [ spec requires: #( 'LLVM-Compiler' ) ];
			package: 'LLVM-Orc-Tests'
			with: [ spec requires: #( 'LLVM-Orc' 'LLVM-Compiler' ) ];
			package: 'LLVM-VMBackend-Tests'
			with: [ spec requires: #( 'LLVM-VMBackend' ) ];
			package: 'LLVM-Spec-Tests'
			with: [ spec requires: #( 'LLVM-Spec' ) ].
		spec
			group: 'IR' with: #( 'LLVM-IR' );
			group: 'AOT' with: #( 'LLVM-AOT' );
			group: 'VMBackend' with: #( 'LLVM-VMBackend' );
			group: 'Orc' with: #( 'LLVM-Orc' );
			group: 'Spec' with: #( 'LLVM-Spec' );
			group: 'SpecTests' with: #( 'LLVM-Spec-Tests' );
			group: 'Core' with: #( 'LLVM-Compiler' 'LLVM-IR' 'LLVM-AOT' 'LLVM-VMBackend' 'LLVM-Orc' );
			group: 'Tests' with: #( 'LLVM-Compiler-Tests' 'LLVM-Orc-Tests' 'LLVM-VMBackend-Tests' );
			group: 'default' with: #( 'Core' 'Tests' ) ]
]

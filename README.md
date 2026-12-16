# llvm.st

Smalltalk-side OpalCompiler plugins, `<llvm*>` pragma vocabulary, and inspection tools targeting the unified **LLVM IR JIT + AOT Pharo VM** backend (Pass 1 `musttail` interpreter, Pass 2 Copy-and-Patch JIT, Pass 3 Offline Whole-Method AOT, and Stage 3 portable SIMD) across Pharo 12 to 15.

## Loading

```smalltalk
Metacello new
	baseline: 'LLVM';
	repository: 'github://massimo-nocentini/llvm.st:master/src';
	load.
```

For a local checkout: `repository: 'tonel:///path/to/llvm.st/src'`.

Loading changes nothing until you enable the compiler plugins:

```smalltalk
"System-wide opt-in (a no-op on methods without <llvm*> pragmas):"
LLVMCompiler install.
LLVMCompiler uninstall.

"Or per-class opt-in:"
MyClass class >> compiler
	^ LLVMCompiler configureCompiler: super compiler
```

## Implemented Pragmas

### `<llvmTailRecursive>` (`LLVMTailRecursionPlugin`)
Rewrites self-tail-recursive methods into `O(1)`-stack `whileTrue` loops with zero VM changes, zero closure allocation, and full compatibility with Pass 1, Pass 2 Copy-and-Patch JIT, Pass 3 AOT, and WebAssembly:

```smalltalk
gcd: a with: b
	<llvmTailRecursive>
	b = 0 ifTrue: [ ^ a ].
	^ self gcd: b with: a \\ b
```

- **`<llvmTailRecursive>`** (or **`<llvmTailRecursive: #checked>`**): safe polymorphic mode. Emits a single closure-free, `thisContext`-free entry guard (`self class == DefiningClass or: [ (self class lookupSelector: #sel) == (DefiningClass lookupSelector: #sel) ]`). Exact-class and non-overriding subclass calls loop in `O(1)` stack; overriding subclasses (including `super` chains) fall back cleanly to dynamic `self` sends.
- **`<llvmTailRecursive: #unchecked>`**: closed-recursion mode with zero entry guard overhead.
- **Preserves Smalltalk semantics**: parallel left-to-right argument rebinding, per-iteration temporary reset to `nil`, per-iteration temp-vector allocation for arguments/temps captured by escaping closures, block parameter shadowing, `^` pushdown across inlined conditionals (`ifTrue:`, `ifFalse:`, `ifTrue:ifFalse:`, `ifFalse:ifTrue:`, `ifNil:`, `ifNotNil:`, `ifNil:ifNotNil:`, `ifNotNil:ifNil:`, `and:`, `or:`), and strict exclusion of non-tail contexts (`ensure:`, `on:do:`, `to:do:`, `thisContext`).

## Roadmap (`<llvm*>` Pragma Vocabulary)

- **OpalCompiler AST plugins**: `<llvmTailRecursive>`, `<llvmInlineSelf:>`, `<llvmHoistInvariants>`, `<llvmSimdDispatch>`
- **Pass 3 Offline Whole-Method AOT** (`pharo-vm`): `<llvmAot>`, `<llvmAot: #wasm>`, `<llvmAotType:as:>`, `<llvmAotSpecialize:>`, `<llvmAotInline>` / `<llvmAotNoInline>`, `<llvmAotUnroll:>`, `<llvmAotVectorize>`
- **Pass 2 Copy-and-Patch JIT** (`pharo-vm`): `<llvmJit: #eager>` / `<llvmJit: #never>`, `<llvmJitNoOSR>`, `<llvmJitInline>`
- **Slang / Stage 3 SIMD** (`pharo-vm`): `<llvmSimd:>`, `<llvmIntrinsic:>`, `<llvmNoAlias>`, `<llvmCold>`, `<llvmFPContract:>`

## Packages & Groups

- `LLVM-Compiler` (group `Core`): `LLVMCompiler`, `LLVMTailRecursionPlugin`
- `LLVM-Compiler-Tests` (group `Tests`): `LLVMTailRecursionPluginTest`
- `default`: `Core` and `Tests`

## License

MIT ([LICENSE](LICENSE)).

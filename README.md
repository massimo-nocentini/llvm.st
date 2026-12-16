# llvm.st

Smalltalk-side OpalCompiler plugins, `<llvm*>` pragma vocabulary, and Pass 3 AOT inspection tools targeting the unified **LLVM IR JIT + AOT Pharo VM** backend (Pass 1 `musttail` interpreter, Pass 2 Copy-and-Patch JIT, Pass 3 Offline Whole-Method AOT, and Stage 3 portable SIMD) across Pharo 12 to 15.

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
"System-wide opt-in (recompiles installed <llvm*> methods on install/uninstall; no-op on other methods):"
LLVMCompiler install.
LLVMCompiler uninstall.

"Or per-class opt-in:"
MyClass class >> compiler
	^ LLVMCompiler configureCompiler: super compiler
```

## Implemented Features

### `<llvmTailRecursive>` (`LLVMTailRecursionPlugin < LLVMPragmaPlugin`)
Rewrites self-tail-recursive methods into `O(1)`-stack `whileTrue` loops with zero VM changes and zero extra closure allocation:

```smalltalk
gcd: a with: b
	<llvmTailRecursive>
	b = 0 ifTrue: [ ^ a ].
	^ self gcd: b with: a \\ b
```

- **`<llvmTailRecursive>`** (or **`<llvmTailRecursive: #checked>`**): safe polymorphic mode. Emits a single closure-free, `thisContext`-free entry guard (`self class == DefiningClass or: [ (self class lookupSelector: #sel) == (DefiningClass lookupSelector: #sel) ]`), referencing named classes via their global binding so `allReferencesTo:` stays accurate. Exact-class and non-overriding subclass calls loop in `O(1)` stack; overriding subclasses (including `super` chains) fall back cleanly to dynamic `self` sends.
- **`<llvmTailRecursive: #unchecked>`**: closed-recursion mode with zero entry guard overhead, intended for private/final helpers or hot shallow methods inherited by non-overriding subclasses.
- **Strict compile-time validation**: unknown mode symbols (e.g. `<llvmTailRecursive: #uncheked>`) or duplicate `<llvmTailRecursive>` pragmas attach an Opal error notice (`OCCodeError` on Pharo 14+ / `CodeError` on Pharo 12–13), honoring browser inline error reporting, `failBlock:`, and `permitFaulty:`.
- **Preserves Smalltalk semantics**: parallel left-to-right argument rebinding, per-iteration temporary reset to `nil`, per-iteration temp-vector allocation for arguments/temps captured by escaping closures, collision-free temp naming across locals/ivars/classVars/sharedPools, block parameter shadowing, `^` pushdown across inlined conditionals (`ifTrue:`, `ifFalse:`, `ifTrue:ifFalse:`, `ifFalse:ifTrue:`, `ifNil:`, `ifNotNil:`, `ifNil:ifNotNil:`, `ifNotNil:ifNil:`, `and:`, `or:`), and strict exclusion of `<primitive: ...>`, `thisContext`, and non-tail contexts (`ensure:`, `on:do:`, `to:do:`).
- **Scope & limits**:
  - `install` and `uninstall` automatically recompile installed local methods (with source code) on classes and traits registered in `Smalltalk globals`; anonymous classes and classes outside `Smalltalk globals` are not recompiled automatically.
  - `<llvmTailRecursive>` (`#checked`) is a no-op on trait methods and classless methods; use `<llvmTailRecursive: #unchecked>` if closed recursion is desired on a trait.
  - Transforming a method adds `2N + 2` temporaries (plus the `#checked` guard), which can push already-large methods past Pass 3 AOT's 512-byte limit and changes the method's bytecode FNV-1a key relative to pre-extracted profiles.
  - **Debugger note**: recursive self-frames are elided into a loop, so the debugger displays a single frame; restarting it restarts with the original call arguments.

#### Measured Overhead: `#checked` vs `#unchecked` (Pharo 15, `stack-llvm-jit-aot`)

| Workload | Plain recursion | `#checked` (exact class) | `#checked` (inherited subclass) | `#unchecked` (exact & subclass) |
|---|---:|---:|---:|---:|
| Deep loop (`sum: 5000 acc: 0` × 500) | 143 ms | **9 ms** (15.9×) | **9 ms** (15.9×) | **8 ms** (17.9×) |
| Shallow loop (`gcd: 1071001 with: 462003`, 14 steps × 100,000) | 10 ms | **10 ms** (1.0×) | **62 ms** (entry `lookupSelector:` cost) | **10 ms** (1.0×) |

Use `<llvmTailRecursive>` (`#checked`) by default — on exact-class calls the guard is a single `==` check and on deep loops the subclass fallback is amortized to noise. Use `<llvmTailRecursive: #unchecked>` for very shallow hot methods inherited across a subclass hierarchy when overrides are intentionally disallowed.

### `<llvmAot>` & Pass 3 AOT Profile Exporter (`LLVMAOTPragmaPlugin`, `LLVMAOTProfileExporter`)
Declaratively pin hot Pure-Smalltalk kernels into `pharo-vm`'s Pass 3 Offline Whole-Method AOT builds (native and/or WebAssembly) instead of relying solely on curated lists or `MessageTally` profiling:

```smalltalk
hotKernel: x
	<llvmAot>            "both native (x86_64/aarch64) and WebAssembly"
	...

wasmOnlyKernel: x
	<llvmAot: #wasm>     "WebAssembly Pass 3 AOT only"
	...

nativeOnlyKernel: x
	<llvmAot: #native>   "Native Pass 3 AOT only"
	...
```

- **Compile-time validation** (`LLVMAOTPragmaPlugin < LLVMPragmaPlugin`): validates target symbols (`#all`, `#native`, `#wasm`), rejects duplicate `<llvmAot>` pragmas, and rejects `<llvmAot>` on `<primitive: ...>` methods via Opal error notices (honoring requestors, `failBlock:`, and `permitFaulty:`). Composes cleanly with `<llvmTailRecursive>` on the same method.
- **In-image discovery & JSON export** (`LLVMAOTProfileExporter`, zero external JSON dependencies):

```smalltalk
LLVMCompiler aotAnnotatedMethods.
LLVMCompiler aotAnnotatedMethodsForTarget: #wasm.
exporter := LLVMCompiler exportAOTProfileTo: 'my_aot_profile.json'.
exporter entries.   "Eligible, deduplicated entries (max 512)"
exporter skipped.   "Ineligible or malformed methods with diagnostic reasons"
```

- **`pharo-vm` integration**: `src/llvmir/tools/extract_aot_profile.py` automatically discovers `<llvmAot>` / `<llvmAot:>` methods alongside `CURATED_METHODS` (or standalone with `--pragmas-only`, mergeable via `--merge-profile my_aot_profile.json`, filterable via `--target native|wasm`), and `lower_pass3_aot.py` respects per-entry `"aot_target"` (`"all"`, `"native"`, `"wasm"`).

### `<llvmJit:>` & `<llvmJitNoOSR>` (`LLVMJitPragmaPlugin` + `pharo-vm` Pass 2 JIT)
Per-method runtime hints read directly by `pharo-vm`'s Pass 2 Copy-and-Patch JIT (`src/llvmir/src/jit_pass2.inc` & `runtime_bridge.inc`):

```smalltalk
hotStartupMethod
	<llvmJit: #eager>    "Compile in Pass 2 JIT on call 1 (overrides threshold 16)"
	...

giantOneShotSetup
	<llvmJit: #never>    "Keep in Pass 1 interpreter so cold setup never uses the RX code arena"
	...

sensitiveLoop
	<llvmJitNoOSR>       "Disable Pass 2 JIT mid-method OSR (back-edge heartbeat & return-to-Pass-1 OSR); normal PC-0 entry-point JIT remains active"
	...
```

- **Compile-time validation** (`LLVMJitPragmaPlugin < LLVMPragmaPlugin`): validates `<llvmJit: #eager|#never>` and `<llvmJitNoOSR>`, rejecting unknown/non-symbol modes and duplicate pragmas via Opal error notices (honoring requestors, `failBlock:`, and `permitFaulty:`). `<llvmJit: #eager>` and `<llvmJitNoOSR>` compose on the same method, and both compose with `<llvmTailRecursive>`.
- **Zero-allocation VM fast path**: `pharo-vm` checks the method's penultimate literal format (`AdditionalMethodState` = format `3`); >99% of methods (plain `ByteSymbol`) exit after a handful of pointer checks with zero allocation. Hints propagate from an enclosing `CompiledMethod` to its inner `CompiledBlock`s (and in `LLVMCompiler jitHintsFor:`), and `LLVMIR_JIT_STATS=1` reports event counters `hints(eager=N never=N no_osr=N)`. Note: `<llvmJitNoOSR>` specifically blocks Pass 2 mid-method OSR (back-edge heartbeat and return-to-Pass-1 OSR); normal PC-0 entry-point JIT compilation and Pass 3 AOT OSR remain active.

### Pass 3 AOT Eligibility Inspector (`LLVMAOTEligibility`)
Inspects any `CompiledMethod` directly in Pharo against `pharo-vm`'s Pass 3 Offline Whole-Method AOT validator rules (`extract_aot_profile.py` / `lower_pass3_aot.py`), including SistaV1 header/trailer checks, bytecode length (`1..512`), opcode & `extA`/`extB` whitelists, static CFG/stack-depth verification (`<= 48`), runtime bailout warnings (`thisContext`, full closures), backward-jump OSR detection, and the exact 64-bit FNV-1a content hash (`fnv1a_64`). Note that `isEligible` reports whether the method passes the SistaV1 eligibility validator — not whether it is already compiled into a particular VM binary's curated AOT profile:

```smalltalk
LLVMCompiler aotEligibilityFor: Integer >> #gcd:.
"an LLVMAOTEligibility(Integer>>#gcd: eligible, 180 bytes, maxStack=3, loop)"

LLVMCompiler aotEligibilityFor: SmallInteger >> #+.
"an LLVMAOTEligibility(SmallInteger>>#+ ineligible: Method has primitive 1 ...)"
```

## Roadmap (`<llvm*>` Pragma Vocabulary)

- **OpalCompiler AST plugins**: `<llvmTailRecursive>` (done), `<llvmInlineSelf:>`, `<llvmHoistInvariants>`, `<llvmSimdDispatch>`
- **Pass 3 Offline Whole-Method AOT** (`pharo-vm`): `<llvmAot>` / `<llvmAot: #native|#wasm|#all>` (done), `<llvmAotType:as:>`, `<llvmAotSpecialize:>`, `<llvmAotInline>` / `<llvmAotNoInline>`, `<llvmAotUnroll:>`, `<llvmAotVectorize>`
- **Pass 2 Copy-and-Patch JIT** (`pharo-vm`): `<llvmJit: #eager>` / `<llvmJit: #never>` / `<llvmJitNoOSR>` (done), `<llvmJitInline>`
- **Slang / Stage 3 SIMD** (`pharo-vm`): `<llvmSimd:>`, `<llvmIntrinsic:>`, `<llvmNoAlias>`, `<llvmCold>`, `<llvmFPContract:>`

## Packages & Groups

- `LLVM-Compiler` (group `Core`): `LLVMCompiler`, `LLVMPragmaPlugin`, `LLVMTailRecursionPlugin`, `LLVMAOTPragmaPlugin`, `LLVMJitPragmaPlugin`, `LLVMAOTEligibility`, `LLVMAOTProfileExporter`
- `LLVM-Compiler-Tests` (group `Tests`): `LLVMTailRecursionPluginTest`, `LLVMAOTEligibilityTest`, `LLVMAOTProfileExporterTest`, `LLVMJitPragmaPluginTest`
- `default`: `Core` and `Tests`

## License

MIT ([LICENSE](LICENSE)).

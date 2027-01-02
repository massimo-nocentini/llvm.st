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
  - Transforming a method adds `2N + 2` temporaries (plus the `#checked` guard), which can push already-large methods past Pass 3 AOT's 1,024-byte limit and changes the method's bytecode FNV-1a key relative to pre-extracted profiles.
  - **Debugger note**: recursive self-frames are elided into a loop, so the debugger displays a single frame; restarting it restarts with the original call arguments.

#### Measured Overhead: `#checked` vs `#unchecked` (Pharo 15, `stack-llvm-jit-aot`)

| Workload | Plain recursion | `#checked` (exact class) | `#checked` (inherited subclass) | `#unchecked` (exact & subclass) |
|---|---:|---:|---:|---:|
| Deep loop (`sum: 5000 acc: 0` × 500) | 143 ms | **9 ms** (15.9×) | **9 ms** (15.9×) | **8 ms** (17.9×) |
| Shallow loop (`gcd: 1071001 with: 462003`, 14 steps × 100,000) | 10 ms | **10 ms** (1.0×) | **62 ms** (entry `lookupSelector:` cost) | **10 ms** (1.0×) |

Use `<llvmTailRecursive>` (`#checked`) by default — on exact-class calls the guard is a single `==` check and on deep loops the subclass fallback is amortized to noise. Use `<llvmTailRecursive: #unchecked>` for very shallow hot methods inherited across a subclass hierarchy when overrides are intentionally disallowed.

### `<llvmInlineSelf:>` (`LLVMInlineSelfPlugin < LLVMPragmaPlugin`)
Compile-time self-helper inlining at priority `110` (runs before `<llvmTailRecursive>` at `100`, `<llvmAot>` at `90`, and `<llvmJit:>` at `85`) with zero closure allocation, strict compile-time validation, transitive inlining up to depth 3, and automatic `SystemAnnouncer` dependency tracking:

```smalltalk
sumTransformed: n
	<llvmInlineSelf: #(step:with:)>
	| acc |
	acc := 0.
	1 to: n do: [ :i | acc := self step: acc with: i ].
	^ acc

sumUnchecked: n
	<llvmInlineSelf: #(step:with:) mode: #unchecked>
	...
```

- **`<llvmInlineSelf: #(helperA: helperB:)>`** (or **`mode: #checked`**): evaluates arguments left-to-right exactly once into collision-free `__inl<k>_*` temporaries and guards each site with `self class == DefiningClass ifTrue: [ <inlined> ] ifFalse: [ self helper: ... ]` (referencing named classes via global binding). Exact-class calls execute inline with zero closure allocation; overriding subclasses fall back dynamically without re-evaluating side-effecting arguments.
- **`<llvmInlineSelf: #(helperA:) mode: #unchecked>`**: emits the inlined body directly with no class guard. Verified at compile time against all current subclasses (`allSubclasses`).
- **Strict compile-time validation**: rejects duplicate pragmas, empty/non-array/non-symbol/duplicate selector lists, invalid/non-symbol modes, traits and classless methods, unknown selectors, cascades on `self` containing listed selectors, primitive helpers (while allowing quick constant/ivar getters), sourceless helpers, `thisContext`, `super`, non-local `^` in non-inlined blocks, `^` inside inlined loops (`whileTrue:`, `whileFalse:`, `whileTrue`, `whileFalse`, `repeat`, `to:do:`, `to:by:do:`, `timesRepeat:`), `<llvmTailRecursive>` and `<llvmGenerator>` helpers, `<llvmCallCC>` helpers when the caller has no `<llvmCallCC>`, unstructured mid-body returns, direct/indirect cycles, non-local binding mismatches (`callerClass` vs `helperClass`), and caller local shadowing.
- **Preserves Smalltalk semantics**: left-to-right single argument evaluation, explicit `nil` reset of helper local temporaries, once per inlined call (no stale values across calls), per-iteration block-scoped temps when a helper contains an escaping closure, real-closure-scoped temps when a call site lives inside a non-inlined block (so recursive and concurrently forked blocks stay re-entrant and thread-safe), return rewriting (`^ expr`, implicit `self` in both blocks and transitive helpers, guard clauses `ifTrue:`/`ifFalse:`/`ifNil:`/`ifNotNil:`, and 2-branch conditionals), and call-site source interval stamping for debugger highlighting.
- **Automatic dependency tracking & post-load recompilation**: `LLVMInlineSelfPlugin install` (or `LLVMCompiler install`), per-class opt-in (`LLVMCompiler configureCompiler:`), and the explicit post-load helpers (`LLVMCompiler recompileInlineSelfMethods`, `LLVMCompiler recompileInlineSelfMethodsInPackage: 'MyPackage'`, `LLVMCompiler recompileInlineSelfMethodsInClass: MyClass`) automatically subscribe to `SystemAnnouncer` (`MethodAdded`, `MethodModified`, `MethodRemoved`, `ClassRemoved`, `ClassModifiedClassDefinition`) so editing a direct or transitive helper, also one that comes from a trait, or changing class definitions or trait compositions along the lookup chain automatically recompiles affected callers (with re-entrancy protection) and prunes removed classes. If a subclass later adds or inherits an override conflicting with an `#unchecked` caller, the announcement handler never raises an unhandled exception — it logs a warning to `Transcript` and gracefully recompiles the caller without inlining (restoring inlining automatically if the override is later removed). When a caller is compiled with `permitFaulty: true` (such as during alphabetical Monticello/Tonel package loading) before a listed helper exists, a pending dependency is registered so `MethodAdded` automatically recompiles the caller once the helper loads. Discover annotated methods via `LLVMCompiler inlineSelfAnnotatedMethods`.
- **Scope & limits**:
  - **`#unchecked` assumptions**: `#unchecked` verifies overrides against current subclasses (`allSubclasses`) and tracks `SystemAnnouncer` method/class-definition events, so it assumes no anonymous subclasses and no silent overrides installed via `addSelectorSilently:`.
  - **Anonymous-class callers**: anonymous-class callers are not tracked in the dependency registry (so ephemeral anonymous classes are never leaked); editing a helper on an anonymous class does not automatically recompile its callers.
  - **Definition order**: unknown listed selectors are strict compile errors by design (`permitFaulty: false`) — define helpers before their callers, install `LLVMCompiler` after loading packages, or call `LLVMCompiler recompileInlineSelfMethodsInPackage:` / `recompileInlineSelfMethodsInClass:` / `recompileInlineSelfMethods` post-load to materialize inlining in dependency-safe order (even without global `LLVMCompiler install`).
  - **Bytecode size & AOT keys**: inlining adds temporary slots and bytecode, which can push already-large methods past Pass 3 AOT's 1,024-byte limit and changes the method's bytecode FNV-1a key relative to pre-extracted profiles.

#### Measured Speedup: Plain Sends vs `<llvmInlineSelf:>` (Pharo 15, `stack-llvm-jit-aot`)

| Workload (4M loop iterations, median of 5 trials) | Plain sends | `#checked` inline | `#unchecked` inline |
|---|---:|---:|---:|
| 3-deep helper chain (`pTop:` → `pMid:` → `pLeaf:`) | 56 ms | **41 ms** (1.37×) | **30 ms** (1.87×) |

Composes with `<llvmTailRecursive>`, `<llvmAot>`, and `<llvmJit:>` on the same method, allowing multi-helper kernels to collapse into a single Pass 3 Offline Whole-Method AOT function.

### `<llvmCallCC>` (`LLVMCallCCPlugin < LLVMPragmaPlugin`)
Turns `[ :k | ... k value: x ... ] callcc` into plain jumps of the same method, without a closure or a prompt (priority `105`):

```smalltalk
indexOf: target in: bytes
	<llvmCallCC>
	^ [ :k |
		1 to: bytes size do: [ :i |
			(bytes at: i) = target ifTrue: [ k value: i ] ].
		0 ] callcc
```

- **What is lowered**: a site where `k` is only the receiver of `value:`, `cull:` or `value`, directly or inside blocks that Opal inlines (`ifTrue:`, `whileTrue:`, `to:do:`, ...). If `k` is stored, passed or used inside a real closure (`do:`, `ensure:`, `on:do:`), or the block uses `thisContext`, the site stays a send of `callcc`.
- **Limit**: a site that stays needs `BlockClosure>>#callcc` of the package `Delimcc` in the image; `llvm.st` does not bring it.
- **Temporaries**: those of the block are nil each time the site runs, those of a conditional block inside it are reset once per run of the site, and keep their value between the iterations of a loop in it, as in plain Pharo.

### `<llvmGenerator>` (`LLVMGeneratorPlugin < LLVMPragmaPlugin`)
Turns a method with `self yield: value` into a state machine in plain Smalltalk, which needs no `thisContext` and answers an `LLVMGenerator` (priority `95`):

```smalltalk
evensUpTo: n
	<llvmGenerator>
	2 to: n by: 2 do: [ :i | self yield: i ]
```

- **Where `self yield:` may be**: in a sequence of statements and in the blocks of `ifTrue:`, `ifFalse:` and their pairs, `whileTrue:`, `whileFalse:`, `to:do:` and `to:by:do:`, in any nesting. `^` ends the generator.
- **Variables**: a closure gets the variables of its own iteration, so `1 to: 3 do: [ :i | self yield: [ i ] ]` yields blocks that answer 1, 2 and 3. **Limit**: a temporary of a block that contains a `self yield:` is nil each time the block starts, also where plain Pharo would keep the value of the iteration before.
- **Errors**: an error that unwinds a step finishes the generator, as with Pharo's `Generator`: `atEnd` is true, `next` answers nil, and no statement runs again until `reset`.
- **Not a helper**: `<llvmInlineSelf:>` refuses a `<llvmGenerator>` method, and a `<llvmCallCC>` method when the caller has no `<llvmCallCC>` itself.

### `<llvmAot>`, `<llvmAotType:as:>`, `<llvmAotUnroll:>`, `<llvmAotVectorize>` & Pass 3 AOT Profile Exporter (`LLVMAOTPragmaPlugin`, `LLVMAOTProfileExporter`)
Declaratively pin hot Pure-Smalltalk kernels into `pharo-vm`'s Pass 3 Offline Whole-Method AOT builds (native and/or WebAssembly), optionally specializing codegen on receiver/argument Spur64 types and attaching LLVM loop unroll/vectorize metadata:

```smalltalk
hotKernel: x
	<llvmAot>            "both native (x86_64/aarch64) and WebAssembly"
	<llvmAotType: #self as: #ByteArray>
	<llvmAotType: #x as: #SmallInteger>
	<llvmAotUnroll: 4>   "1..32 (1 = llvm.loop.unroll.disable)"
	<llvmAotVectorize>   "llvm.loop.vectorize.enable"
	...

wasmOnlyKernel: x
	<llvmAot: #wasm>     "WebAssembly Pass 3 AOT only"
	...

nativeOnlyKernel: x
	<llvmAot: #native>   "Native Pass 3 AOT only"
	...
```

- **Supported `<llvmAotType: #param as: #TypeName>` types**: `#SmallInteger`, `#SmallFloat64`, `#Array`, `#ByteArray`, `#ByteString`, `#Float32Array`, `#Float64Array`, `#WordArray` (strict Symbol identity). `#param` must be `#self` or an exact method argument name (local temporaries are rejected); for `#self`, the type's class must be `methodClass` or a subclass of `methodClass` (e.g., `ArrayedCollection` / `SequenceableCollection` / `Object` or the exact array class).
- **Loop hints & `<llvmAotVectorize>` strip-mined vectorization scope**: `<llvmAotUnroll: n>` accepts an integer `1..32` (`1` emits `llvm.loop.unroll.disable`); `<llvmAotVectorize>` emits `llvm.loop.vectorize.enable` and enables Pass 3 AOT strip-mined vectorization on typed `#Float32Array`, `#Float64Array`, `#WordArray`, and `#ByteArray` loops. Supported vectorizable kernels include elementwise maps (`+`, `-`, `*`, `/`, axpy, in-place scale), bitwise operations (`bitXor:`, `bitAnd:`), array copy, byte count-equal, and exact integer sums (`ByteArray` / `WordArray`). Floating-point elementwise operations preserve **bit-exact IEEE-754 semantics** (no unsafe fast-math reassociation); floating-point reductions (e.g., float sums and dot products) keep the strict left-to-right order of Smalltalk and stay scalar, unless the method has `<llvmFastMath>`, which allows another order and so another rounding. Code with `<llvmFastMath>` is never used for an equal method without it: ORC also compares the literals and the class, the VM looks for the pragma before it enters a static entry (flag 64), and the exporter drops the relaxed arithmetic, with a warning, when the image has such a twin. When combined with `<llvmAotType:as:>`, loop hints attach to that specialization entry; without `<llvmAotType:as:>`, they attach at the method entry's top level (`"aot_unroll"`, `"aot_vectorize"`).
- **Compile-time validation** (`LLVMAOTPragmaPlugin < LLVMPragmaPlugin`, priority `90`): validates target symbols (`#all`, `#native`, `#wasm`), requires `<llvmAot>` or `<llvmAot:>` whenever `<llvmAotType:as:>`, `<llvmAotUnroll:>`, or `<llvmAotVectorize>` is present, rejects duplicate pragmas, rejects `<llvmAot>` on `<primitive: ...>` methods, and validates parameter names, `#self` class compatibility, type symbols, unroll bounds, and `<llvmIntrinsic:>` kinds via Opal error notices (honoring requestors, `failBlock:`, and `permitFaulty:`). Composes cleanly with `<llvmInlineSelf:>`, `<llvmTailRecursive>`, and `<llvmJit:>` on the same method. The ORC lowering takes its hints from the same class, so a pragma set that the checker rejects is ignored by ORC as well as by the Pass 3 AOT export.
- **`<llvmIntrinsic: #kind>`**: `#shufflevector`, `#maskedTail` and `#reduceOr` (Slang SIMD kernel tags) are valid on any method. `#ctpop` opts a user-defined `SmallInteger>>#bitCount` or `Integer>>#bitCount` in to ORC's `@llvm.ctpop.i64` fast path and is rejected anywhere else. No kind needs `<llvmAot>`.
- **In-image inspection, discovery & JSON export** (`LLVMAOTProfileExporter`, zero external JSON dependencies):

```smalltalk
LLVMCompiler aotAnnotatedMethods.
LLVMCompiler aotAnnotatedMethodsForTarget: #wasm.
LLVMCompiler aotHintsFor: MyClass >> #hotKernel:.
exporter := LLVMCompiler exportAOTProfileTo: 'my_aot_profile.json'.
exporter entries.   "Eligible, deduplicated entries (max 512; up to 4 sorted specializations/method)"
exporter skipped.   "Ineligible or malformed methods with diagnostic reasons"
```

- **Deterministic deduplication & `pharo-vm` integration**: bytecode-identical twins merge their `"specializations"` by exact `"types"` signature (sorted by descending `types` arity, then `'self'` first followed by ascending numeric argument indices `0, 1, 2, ...`, capped at 4) using "absent means no opinion" hint-merging (`unroll` conflicts dropped order-independently, `vectorize` opt-in union). The build of `pharo-vm` reads the JSON with `LLVMAOTProfileCompiler` (`scripts/compile-aot-profile.sh --profile my_aot_profile.json`), which emits guarded specialized clones and LLVM loop metadata; `scripts/export-batteries-aot-profile.sh` exports the profile of a Batteries image.

### In-Image AOT Profile Drift Auditor (`LLVMAOTProfileAuditor`) & `pharo-vm` CI/Batteries Integration
Detects bytecode, header, duplicate-entry, derived-field, hash, or pragma-metadata drift between a live Pharo image and a pre-extracted Pass 3 AOT profile JSON (zero external JSON dependencies):

```smalltalk
"Audit a combined (#all) profile such as aot_core_profile.json:"
auditor := LLVMCompiler auditAOTProfileFile: 'my_aot_profile.json'.
auditor := LLVMCompiler auditAOTProfileJSON: jsonString forTarget: #all.

"Target-specific profiles must be audited with the matching target (#wasm or #native):"
(LLVMCompiler exportAOTProfileForTarget: #wasm sourceTag: 'my-app')
	writeToFileNamed: 'my_wasm_aot_profile.json'.
auditor := LLVMCompiler auditAOTProfileFile: 'my_wasm_aot_profile.json' forTarget: #wasm.

auditor isClean.        "true when drifted isEmpty and ineligible isEmpty"
auditor matchRate.      "0.0..100.0 (100.0 when 0 eligible methods)"
auditor matched.        "Matching (header_oop, bytecodes, fnv1a_64, target, loop/specialization hints)"
auditor drifted.        "Missing, duplicate, bytecode/header-changed (e.g. post-<llvmInlineSelf:> helper edit), derived-field, or hint-drifted entries"
auditor ineligible.     "<llvmAot> methods failing eligibility or pragma validation (e.g. >1024 bytes, primitives)"
auditor unreferenced.   "Profile entries not among the audited <llvmAot> methods (e.g. curated VM kernels or deleted <llvmAot> methods; does not fail isClean)"
```

- **Target matching (`forTarget:`)**: `forTarget:` must match the target the profile was exported with (`#all` for a combined profile like `aot_core_profile.json`, `#wasm` for a `--target wasm` profile, `#native` for a `--target native` profile), because `#native` and `#wasm` bytecode-identical twins merge into a single `'all'` entry with combined specializations in `#all` exports. Deleted `<llvmAot>` methods appear in `unreferenced` without failing `isClean`.
- **Strict RFC 8259 JSON parser & schema checks**: built directly into `LLVMAOTProfileAuditor` (handles objects, arrays, standard escapes including `\uXXXX` and UTF-16 surrogates, integers and full RFC 8259 floats including `E`/`e+`/`-0.0` with safe exponent overflow/underflow bounds, booleans, `null`), flagging duplicate `(header_oop, bytecodes)` entries, derived field mismatches (`num_args`, `num_temps`, `num_literals`, `bc_start`, `bc_len`), and invalid non-integer `aot_unroll` / non-boolean `aot_vectorize` types as drift while normalizing integer or hex `header_oop` and `fnv1a_64` values.
- **Offline CI drift check (`pharo-vm`)**: CI runs `scripts/check-aot-profile-drift.sh --workload --check-pragmas --min-match-rate 95.0` (enforcing the curated match-rate threshold alongside a 100% default pragma match gate when `<llvmAot>` methods are present, including specialization and loop-hint metadata) against checked-in Pass 3 AOT profiles.
- **Batteries image integration (`BATTERIES_LLVM`)**: `pharo-vm`'s Batteries build supports `BATTERIES_LLVM=tonel:///path/to/llvm.st/src` (with optional `BATTERIES_LLVM_GROUPS`) to load `llvm.st` into the Batteries image (`packaging/batteries/load.st`) and run smoke checks plus `LLVM-Compiler-Tests` (`packaging/batteries/smoke.st`).
- **Real-world kernel showcase (`LLVMRealWorldKernelsTest`)**: verifies Smalltalk-level reference semantics, `<llvmInlineSelf:>` inlining and `<llvmTailRecursive>` `O(1)` stack-depth verification, Pass 3 AOT eligibility, profile JSON export, and drift auditing across four practical kernels: an `fzf.st`-style fuzzy subsequence & ASCII case-fold scanner (`<llvmInlineSelf: #(asciiLower:) mode: #unchecked>` + `<llvmAot>` + `<llvmAotType:as:>` + `<llvmAotUnroll:>`), ARGB `WordArray` alpha masking (`16r00FFFFFF` — Pharo `Form` pixel layout) & `ByteArray` XOR/sum checksums (`<llvmAotVectorize>`), 2D Affine / Roassal `Float32Array` & `Float64Array` batch coordinate transforms (bit-exact IEEE-754), and an `O(1)`-stack tail-recursive accumulator fold (`<llvmTailRecursive>` + `<llvmJit: #eager>`).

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
Inspects any `CompiledMethod` directly in Pharo against `pharo-vm`'s Pass 3 Offline Whole-Method AOT validator rules (those of `LLVMAOTProfileCompiler`), including SistaV1 header/trailer checks, bytecode length (`1..1024`), opcode & `extA`/`extB` whitelists, static CFG/stack-depth verification (`<= 48`), runtime bailout warnings (`thisContext`, full closures), backward-jump OSR detection, and the exact 64-bit FNV-1a content hash (`fnv1a_64`). Note that `isEligible` reports whether the method passes the SistaV1 eligibility validator — not whether it is already compiled into a particular VM binary's curated AOT profile:

```smalltalk
LLVMCompiler aotEligibilityFor: Integer >> #gcd:.
"an LLVMAOTEligibility(Integer>>#gcd: eligible, 180 bytes, maxStack=3, loop)"

LLVMCompiler aotEligibilityFor: SmallInteger >> #+.
"an LLVMAOTEligibility(SmallInteger>>#+ ineligible: Method has primitive 1 ...)"
```

## Roadmap (`<llvm*>` Pragma Vocabulary)

- **OpalCompiler AST plugins**: `<llvmTailRecursive>` (done), `<llvmInlineSelf:>` (done), `<llvmHoistInvariants>`, `<llvmSimdDispatch>`
- **Pass 3 Offline Whole-Method AOT** (`pharo-vm`): `<llvmAot>` / `<llvmAot: #native|#wasm|#all>` (done), `<llvmAotType:as:>` (done), `<llvmAotUnroll:>` (done), `<llvmAotVectorize>` (done), `<llvmAotSpecialize:>`, `<llvmAotInline>` / `<llvmAotNoInline>`
- **Pass 2 Copy-and-Patch JIT** (`pharo-vm`): `<llvmJit: #eager>` / `<llvmJit: #never>` / `<llvmJitNoOSR>` (done), `<llvmJitInline>`
- **Slang / Stage 3 SIMD** (`pharo-vm`): `<llvmSimd:>`, `<llvmIntrinsic:>`, `<llvmNoAlias>`, `<llvmCold>`, `<llvmFPContract:>`

## Phase 2 IR / ORC Pack & `LLVM-Spec` X-Ray Tool

- **Wave 2A IR wins (`LLVM-IR`, `LLVM-AOT`, `LLVM-Compiler`)**:
  - Hardware intrinsics for `bitCount` (`@llvm.ctpop.i64`), `highBit` (`@llvm.ctlz.i64`), `lowBit` (`@llvm.cttz.i64`), `abs` (`@llvm.smax.i64`/`@llvm.fabs.f64`), and `min:`/`max:` (`@llvm.smin.i64`/`@llvm.smax.i64`, `@llvm.minnum.f64`/`@llvm.maxnum.f64` under `<llvmFastMath>`).
  - Opt-in `<llvmFastMath>` (`reassoc contract` FMF for FMA & SIMD float reductions, strict IEEE-754 by default) and `<llvmBranchless>` (`!unpredictable` on user conditional branches while preserving `!prof` on all VM guards).
  - Sound Spur64 metadata (`!tbaa`, `!prof`, `!invariant.load`, `!range`, entry `@llvm.assume` alignment/nonnull, fine-grained `memory(...)` helper attributes).
- **Wave 2B ORC latency & calling conventions (`LLVM-Orc`, `LLVM-AOT`, `LLVM-VMBackend`)**:
  - Custom trimmed `'spur64'` `PassBuilder` pipeline (1.16×–1.29× lower cold `-O3` compile latency), `HotColdSplitting`, Disk `ObjectCache` v3, `preserve_mostcc` on the 7 AOT-only cold helpers (`@llvmir_aot_abi_preserve_most_v1` handshake), and explicit widenable speculative guards (`@llvm.experimental.widenable.condition()` feeding `GuardWidening` + `LoopPredication`).
- **Adaptive promotion is off by default (`LLVMOrcEngine`)**: the idle worker can also compile hot methods that carry no pragma, chosen from Pass 2 telemetry. It made 7 of 12 benchmarks slower, so it has to be turned on:

```smalltalk
LLVMOrcEngine default
	enable;                     "activate the plugin"
	enableAutoPromoteAdaptive;  "opt in; disableAutoPromoteAdaptive opts out again"
	enableAutoCompileOnIdle.    "start the background worker that does the promotion"
```

  - The choice of `enableAutoPromoteAdaptive` is saved with the image; the plugin and the worker have to be started in every session (see the next item).
  - `PHARO_LLVM_ORC_ADAPTIVE=1` (`true`, `on`, `yes`) or `=0` (`false`, `off`, `no`) in the environment overrides the image setting for one session. It does not start the idle worker.
  - The same setting covers the other steps of that background poll: the automatic `-O1`/`-O2` to `-O3` upgrade of installed methods, and the automatic compilation of FFI callouts.
  - Not affected: `enable`, `compileAndInstall:` and its variants, `<llvmAot>` methods queued for the idle worker or compiled on load, and the explicit `promoteAdaptiveHotMethods` and `upgradeHotInstalledMethods`.
  - An explicit `upgradeHotInstalledMethods` can leave a method without ORC code: when its `-O1`/`-O2` code was compiled without a profile, the call retires that code so that Pass 2 can record one, and with adaptive promotion off nothing compiles the method again. The answer lists such methods at `#retiredMethods` (`#retired` is their number). Once they have run for a while, compile them by hand:

```smalltalk
summary := LLVMOrcEngine default upgradeHotInstalledMethods.
"... run the program, so that the retired methods get a profile ..."
(summary at: #retiredMethods) do: [ :method |
	LLVMOrcEngine default compileAndInstall: method optLevel: 3 ].
```

- **ORC does not start by itself (`LLVMOrcEngine`)**: when an image opens, the Batteries image included, the plugin is not enabled and no method is compiled. `configureCoBootstrappedDefaults` leaves it so, and loading this version turns the auto-start of an older image off. To opt in:

```smalltalk
LLVMOrcEngine default enableAutoStartOnResume.               "enable the plugin whenever this image opens"
LLVMOrcEngine default enableAutoStartOnResumeWithIdle: true. "and, in interactive sessions, compile its <llvmAot> methods in the background"
LLVMOrcEngine default disableAutoStartOnResume.              "off again"
```

  - The choice is saved with the image and acts from the next start on. `PHARO_LLVM_ORC_IDLE=1` in the environment does both for one session, headless ones too. `PHARO_LLVM_ORC=0` keeps everything off.
  - `compileAndInstall:` and the other explicit compilations need no opt-in: they enable the plugin when it is not (except with `PHARO_LLVM_ORC=0`). From then on `<llvmAot>` methods that are accepted in an image with `configureCoBootstrappedDefaults` are compiled too.

- **Compile time**: `compileAndInstall:` compiles at once, and the image waits for it. Sends, guards and bailouts take 5 to 7 KB of IR for each bytecode byte, so a method of 500 bytes can take about 2 seconds at `-O3`. Use `compileAndInstallAsync:` or the idle worker for large methods.

- **`LLVM-Spec` X-Ray Tool (`Spec` / `SpecTests` groups)**:
  - `CompiledMethod` Inspector tabs (**`SistaV1 <-> LLVM IR`** split view + **`LLVM / ORC & PICs`** diagnostics with one-click Promote/Retire).
  - `LLVMWorkbenchPresenter` (**Hot Methods & PICs**, **Disk ObjectCache & Installed**, and **Pass 2 vs Live ORC A/B Benchmark**).
  - Runnable Phase 1 & Phase 2 showcase kernels and launchers in `LLVMXRayExamples` + live Light-Theme screenshots in [**docs/gallery.md**](docs/gallery.md):

```smalltalk
LLVMXRayExamples inspectGcdXRay.
LLVMXRayExamples inspectWave2AIntrinsicsAndFastMath.
LLVMXRayExamples inspectWave2BPreserveMostAndGuards.
LLVMXRayExamples openWorkbenchOnDotProductAB.
```

![Wave 2A Intrinsics & FastMath IR](docs/images/phase2-wave2a-intrinsics-fastmath.png)

![Wave 2B Live 'spur64' ORC 297.4x Vectorized Dot Product A/B Benchmark](docs/images/phase2-wave2b-workbench-spur64.png)

## Coroutines (`LLVM-IR`)

`LLVMIRBuilder` emits all 38 `@llvm.coro.*` intrinsics of LLVM 23.1.7, for its four ABIs: switched-resume, returned-continuation (`retcon` and `retcon.once`), async and custom. `LLVMCoroutine` writes the fixed parts of a switched-resume coroutine. Its class comment has a complete example, which a test runs, and a table of the intrinsics with their messages.

- `default<O0>` to `default<O3>` lower coroutines by themselves, so the builds need no other pass pipeline.
- `LLVMCoroutineLoweringTest` runs coroutines of each ABI as native programs, except the custom one, which needs an LLVM plugin. It needs `opt`, `llc` and a C compiler to link.
- `LLVMCoroutineWasmTest` runs the same ones as WebAssembly with `wasm-ld` and `node`. Without the feature `tail-call`, symmetric transfer and the async ABI work too, but each transfer then grows the stack.

`<llvmGenerator>` and `<llvmCallCC>` do not use them.

### Patterns

`LLVMCoroutinePatterns` shows what coroutines are good for, in eight small programs: `generator`, `earlyCancel`, `lazyPipeline`, `treeWalk`, `sameFringe`, `producerAndConsumer`, `cooperativeScheduler` and `asyncAwait`. Click on the icon of a method in the class browser, or evaluate

```smalltalk
LLVMCoroutinePatterns treeWalk inspect.
```

With the group `Spec` the inspector runs the program and draws what each coroutine does and when. That needs `opt`, `llc`, a C compiler to link, and the library cairo; without cairo the inspector shows the lines that the program prints. [**docs/gallery.md**](docs/gallery.md#coroutine-patterns) has the picture of each pattern and the code of all its coroutines.

![What the coroutines of treeWalk do, from top to bottom](docs/images/coroutine-treeWalk.png)

## Packages & Groups

- `LLVM-Compiler` (`Core`): `LLVMCompiler`, `LLVMPragmaPlugin`, `LLVMInlineSelfPlugin`, `LLVMTailRecursionPlugin`, `LLVMAOTPragmaPlugin`, `LLVMJitPragmaPlugin`, `LLVMAOTEligibility`, `LLVMAOTProfileExporter`, `LLVMAOTProfileAuditor`
- `LLVM-IR` / `LLVM-AOT` / `LLVM-VMBackend` / `LLVM-Orc` (`default`): pure-Smalltalk LLVM IR builder/printer, Pass 1/2/3 lowering, IR verifier, live ORC JIT engine, Pass 2 PIC telemetry, async background compilation, and persistent disk `ObjectCache`
- `LLVM-Spec` (`Spec`): `LLVMXRayModel`, `LLVMCompiledMethodIRPresenter`, `LLVMCompiledMethodDiagnosticsPresenter`, `LLVMMicroBenchmarkRunner`, `LLVMWorkbenchPresenter`, `LLVMXRayExamples`, `LLVMCoroutinePicture` (the tabs **Coroutines** and **LLVM IR** of an inspected `LLVMModule`)
- `LLVM-Compiler-Tests`, `LLVM-Orc-Tests`, `LLVM-VMBackend-Tests` (`Tests`) and `LLVM-Spec-Tests` (`SpecTests`)
- `default`: `Core`, `IR`, `AOT`, `VMBackend`, `Orc`, and `Tests` (load `'Spec'` and `'SpecTests'` for UI tools)

## License

MIT ([LICENSE](LICENSE)).

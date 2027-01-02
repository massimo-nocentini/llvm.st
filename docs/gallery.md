# `llvm.st` — X-Ray Tool, Phase 2, Phase 3 & Phase 4 Visual Gallery (Light Theme)

Captured live in Pharo 15 with **ModernMorphic Light Theme** (Noto Sans / Noto Sans Mono + Material Symbols) on the **Hybrid Unified LLVM-IR ThinLTO VM (`Pass 1 + Pass 2 JIT + Pass 3 AOT`) + live `libLLVMOrcPlugin.so` sidecar** (Clang 23.1.7).

Every experiment below is packaged as executable Smalltalk code in [`LLVMXRayExamples`](../src/LLVM-Spec/LLVMXRayExamples.class.st).

---

## Phase 1 — `LLVM-Spec` X-Ray Tool (CompiledMethod Inspectors & Workbench)

### 1. Live `CompiledMethod` Inspector Tabs (`SmallInteger>>#gcd:`)
- **Left (`SistaV1 <-> LLVM IR`)**: Live VM layout (`Live Layout | Stage 1B PICs | 22 B`) with decoded SistaV1 bytecodes (`OSR`, `LOOP`, and live `monoPure` Stage 1B PIC annotation on PC `20` `send0: #abs`) paired with lowered LLVM IR.
- **Right (`LLVM / ORC & PICs`)**: `Plugin Available: true`, `ORC Status: INSTALLED`, live slot handle, `SPECULATIVE` flags, live hit counter, `AOT Epoch`, and resolved Pass 2 PIC site (`Number>>#abs`) with one-click `Promote (-O3)` / `Retire` controls.

```smalltalk
LLVMXRayExamples inspectGcdXRay.
```

![CompiledMethod Inspector — SistaV1 <-> LLVM IR and LLVM / ORC & PICs](images/llvm-xray-inspector-sista-ir.png)

---

### 2. Pragma-Annotated Loop & Ineligible Primitive Fallback
- **Left**: `<llvmAot> <llvmAotVectorize> <llvmAotType: #n as: #SmallInteger>` loop (`sumTo:`) lowered under `Live Layout`.
- **Right (`SmallInteger>>#+`)**: Clean `INELIGIBLE` primitive fallback (`callPrimitive: 1`, `extSendSuper: #+`) keeping decoded SistaV1 bytecodes visible alongside the exact ineligibility explanation.

```smalltalk
(LLVMXRayExamples >> #sumTo:) inspect.
(SmallInteger >> #+) inspect.
```

![Pragma-Annotated Loop and Ineligible Primitive Fallback](images/llvm-xray-inspector-filter-and-ineligible.png)

---

### 3. `LLVMWorkbenchPresenter` (All 3 Tabs Live)
- **Left (`Pass 2 vs ORC A/B Benchmark`)**: 200,000-iteration A/B run of `SmallInteger>>#gcd:` (`1071 gcd: 462`) with `Bit-Exact Parity: PASS`.
- **Top-Right (`Hot Methods & PICs`)**: 50 live hot methods (`Symbol>>#=`, `RubCompositionScanner>>#crossedX`, `Behavior>>#methodDict`, `Float>>#rounded` with `6 / 0` Mono PICs, `Object>>#isKindOf:` with `0 / 3` Poly PICs).
- **Bottom-Right (`Disk ObjectCache & Installed`)**: Live persistent object cache metrics alongside installed ORC slots.

```smalltalk
LLVMWorkbenchPresenter openOn: SmallInteger >> #gcd:.
```

![LLVMWorkbenchPresenter — All 3 Tabs](images/llvm-xray-workbench-tabs.png)

---

## Phase 2 — Wave 2A (IR & Intrinsics) + Wave 2B (`'spur64'` ORC, `preserve_mostcc` & Widenable Guards)

### 4. Wave 2A — Hardware Intrinsics, Spur64 Metadata & `<llvmFastMath>`
- **Left (`LLVMXRayExamples>>#clampBranchless:to:`, `<llvmAot> <llvmBranchless>`)**: Shows `call preserve_mostcc i32 @llvmir_aot_verify_ksel(...)`, `!tbaa !2, !range !14`, and highlighted **`%smin.155 = call i64 @llvm.smin.i64(i64 %ld.151, i64 %ld.150)`** directly on tagged Spur64 SmallIntegers.
- **Right (`LLVMXRayExamples>>#fmaFast:b:c:`, `<llvmAot> <llvmFastMath>`)**: Shows SmallFloat64 unbox paired with highlighted **`%fmul.94 = fmul reassoc contract double %bc.85, %bc.93`** enabling hardware FMA contraction and associative float optimization under opt-in `<llvmFastMath>`.

```smalltalk
LLVMXRayExamples inspectWave2AIntrinsicsAndFastMath.
```

![Wave 2A — @llvm.smin.i64, preserve_mostcc, !tbaa/!range, and fmul reassoc contract](images/phase2-wave2a-intrinsics-fastmath.png)

---

### 5. Wave 2B — `preserve_mostcc` Cold Helpers & Widenable Speculative Guards
- **Left (`LLVMXRayExamples>>#speculativeBitLoop:`, `SistaV1 <-> LLVM IR`)**: `Live Layout | Stage 1B PICs | 24 B` with `OSR`, `LOOP`, and `monoPure` Stage 1B PIC annotation on PC `11` (`send0: #highBit`), paired with module declarations showing `declare void @llvm.assume(i1)`, all `preserve_mostcc` AOT cold helpers (`send_miss`, `prim`, `tierup_jit`, `events`), highlighted **`declare i1 @llvm.experimental.widenable.condition()`** (feeding `GuardWidening` / `LoopPredication` / `LowerWidenableCondition`), and **`declare i64 @llvm.ctlz.i64(i64, i1)`**.
- **Right (`LLVM / ORC & PICs`)**: `ELIGIBLE`, `Backward Jump (OSR): Yes`, `Plugin Available: true`, `ORC Status: INSTALLED`, `Slot Flags: 7 (SPECULATIVE)`, `Sites (Mono / Poly / Empty): 1 / 0 / 0`, and resolved Pass 2 PIC site (`PC: 11 | Args: 0 | monoPure | ClsIdx: 1 | SmallInteger>>#highBit`).

```smalltalk
LLVMXRayExamples inspectWave2BPreserveMostAndGuards.
```

![Wave 2B — preserve_mostcc Cold Helpers and Widenable Speculative Guards](images/phase2-wave2b-preserve-most-guards.png)

---

### 6. Wave 2B — Live `'spur64'` ORC A/B Benchmark (297.4× Vectorized `<llvmFastMath>` Dot Product) & Cache v3
- **Left (`Pass 2 vs ORC A/B Benchmark`)**: Live 3,000-iteration A/B run of `f64DotFast:with:` (`<llvmAot> <llvmAotVectorize> <llvmFastMath>` on 2,048-element `Float64Array`s):
  - **Pass 2 Copy-and-Patch JIT**: `405.894 ms` (`135,298.0 ns/iter`)
  - **Live ORC (`-O3`, `'spur64'` pipeline)**: **`1.365 ms` (`455.0 ns/iter`)** — **`297.358x (-99.7% time, faster)`** (`5,000` live ORC hits, `Status: OK`)
  - `Pass 2 Result: 716.8768000000006` vs `Live ORC Result: 716.8767999999998` — the 1-ULP difference directly demonstrates live `<llvmFastMath>` (`reassoc contract`) SIMD reduction + FMA contraction.
- **Top-Right (`Hot Methods & PICs`)**: 50 live hot methods + focused `speculativeBitLoop:` diagnostics.
- **Bottom-Right (`Disk ObjectCache & Installed`)**: Cache v3 active (`Hits: 2`, `Misses: 5`, `Hit Rate: 28.6%`, `Stores: 5`, `Cached Entries: 5`, `Disk Footprint: 100.9 KiB`) alongside 5 live installed ORC methods.

```smalltalk
LLVMXRayExamples openWorkbenchOnDotProductAB.
```

![Wave 2B — LLVMWorkbenchPresenter 297.4x Live 'spur64' ORC A/B Benchmark and Cache v3](images/phase2-wave2b-workbench-spur64.png)

---

## Phase 3 — Portable Slang SIMD & Live-Editable VM Primitives

### 7. Phase 3A — Portable Smalltalk Slang SIMD (`LLVMIRSimdPrimitives` -> `simd_prims.c`)
- **Left (Method-Mode Smalltalk Slang)**: `LLVMIRSimdPrimitives>>#f32Dot:with:length:` authored once in Smalltalk with `<simd: #v4f32>`, `<llvmIntrinsic: #shufflevector>`, and `<llvmIntrinsic: #maskedTail>`.
- **Top-Right (Generated C99, Tree-sitter Highlighted)**: `src/llvmir/src/simd_prims.c` generated deterministically by `LLVMIRSimdCCodeGenerator` (`scripts/generate-llvmir-simd.sh --check --test`), targeting x86-64 SSE2, scalar, AArch64 NEON, and Wasm SIMD128.
- **Bottom-Right (CI Parity Summary)**: All 22 portable SIMD kernels verified byte-for-byte (`LLVMIRSimdPrimitivesTest: 8 passed, 0 failed`).

![Phase 3A — Portable Smalltalk Slang SIMD and Generated C99](images/p34-01-slang-simd.png)

---

### 8. Phase 3B — Live-Editable VM Primitives via ORC ABI v3 & Upgraded Workbench
- **Left (Runnable Playground)**: Hot-swapping numbered primitive `#580` (`42 -> 142 -> 42`) and named SIMD primitive `primitiveDemoLiveReverse` (`#fallback -> #[8 7 6 5 4 3 2 1] -> #fallback`) via `LLVMOrcEngine>>#installNumberedPrimitive:ir:symbol:optLevel:` and `#installNamedPrimitive:module:ir:symbol:optLevel:` with one-click `#revert`.
- **Top-Right (`LLVMWorkbenchPresenter`)**: Untruncated 2-row header showing live `Prim Overrides:` alongside `Revert Prims` and the persistent Disk `ObjectCache` tab (`Cached Entries: 1`, `22.0 KiB`).
- **Bottom-Right (Live Inspector)**: `ORC ABI Version: 3`, `Primitive Override Supported: true`, and exact before/live/reverted proof.

![Phase 3B — Live-Editable VM Primitives and LLVM X-Ray Workbench](images/p34-02-live-prim-override.png)

---

## Phase 4 — Native OS & Tiny C99 Plugins (Track 4A) + Language Expressiveness (Track 4B)

### 9. Track 4A — Isolated `LibUVPlugin` (`1.53.0`) + `libuv.st`
- Dedicated `uv_run` OS thread + lock-free completion ring + single external semaphore (core `aioPoll` untouched).
- Live Inspector confirms `uv_spawn` (`exitStatus = 0`), async `writeFile:` / `readFile:` / `stat:` / `scandir:`, async DNS (`127.0.0.1`), and `uv_fs_event` (`true`).

![Track 4A — Isolated LibUVPlugin 1.53.0 and libuv.st](images/p34-03-libuv-plugin.png)

---

### 10. Track 4A — Wasm-Compatible C99 Plugins (`Monocypher 4.0.3` & `Utf8Proc 2.12.0`)
- **`MonocypherPlugin 4.0.3`**: BLAKE2b, XChaCha20-Poly1305 AEAD + constant-time tamper rejection, Ed25519 RFC 8032, and Argon2id.
- **`Utf8ProcPlugin 2.12.0` (`Unicode 18.0.0`)**: NFC/NFKC/casefold, UAX #29 ZWJ family & flag grapheme counts (`1`), and East Asian display width (`4`).

![Track 4A — MonocypherPlugin 4.0.3 and Utf8ProcPlugin 2.12.0](images/p34-04-monocypher-utf8proc.png)

---

### 11. Track 4B — Escape-Analyzed `<llvmStackAlloc:>` SROA (Styled LLVM IR) & `<llvmGenerator>`
- **Left (`SistaV1 <-> LLVM IR` with `LLVMIRTextStyler`)**: O(N) theme-aware LLVM IR syntax highlighting showing scalarized `%sroa.pt.11.{x,y}`, `%sroa.pt.14.{x,y}`, and `%sroa.rc.15.{ox,oy}` entry-block allocas (`alloca i64, align 8`) with zero `Point`/`Rectangle` heap allocations.
- **Top-Right (Method-Mode Smalltalk Sources)**: `Phase4BDemo>>#rectPerimeter:` (`<llvmAot> <llvmStackAlloc: #(Point Rectangle)>`) and `Phase4BDemo>>#fibonacci` (`<llvmGenerator>` pure-Opal state machine).
- **Bottom-Right (Live Inspector)**: `rectPerimeter: 1000 = 50000`, `SROA IR scalarized Point/Rect = true`, `fibonacci take: 10`, `reset + take: 5`, `filterEvenUntil: 12`, and mid-generator GC survival.

![Track 4B — Styled LLVM IR SROA and Pure-Opal Generator](images/p34-05-stackalloc-generator.png)

---

### 12. Track 4B — O(1) `delimcc.st` `StackPage` Slicing & `LLVMGenericFunction` (Matching `LLVM IR` Tab)
- **Left Column (`delimcc.st`)**: O(1) married `StackPage` capture (`true`), lazy divorce on `k context` (`false`, resumes to `42`), multi-shot trace `#(true 101 false 102)`, and `control0:` + GC + `valueOnce: 32 -> 42`.
- **Right Column (`LLVMGenericFunction`)**: Epoch-guarded multi-arg `switch i64` compiled via ORC ABI v3, displayed in `LLVMGenericFunction`'s `LLVM IR` Inspector tab with the exact same `LLVMIRTextStyler` palette and line-numbered monospace `SpCodePresenter` (`(10, 32) -> 42`, `(7, 'hi') -> 'hi:7'`, `(2.5, 4) -> 10.0`, `#default`, and epoch-6 redefinition `(2, 3) -> 50`).

![Track 4B — O(1) delimcc.st StackPage Slicing and LLVMGenericFunction](images/p34-06-delimcc-genericfn.png)

---

## Coroutine patterns

Each pattern is a complete program with coroutines: a method on the class side of [`LLVMCoroutinePatterns`](../src/LLVM-IR/LLVMCoroutinePatterns.class.st), whose comment explains the words *suspend*, *resume*, *frame*, *handle*, *promise* and *destroy*. In the class browser every pattern has an icon. A click on it opens an inspector with the picture (tab **Coroutines**) and the code (tab **LLVM IR**).

The program runs, and its output is the picture. Every line `who: what` is a box in the lane of `who`, and time goes down. An arrow leads to the next box when that is in another lane. Who prints nothing is not seen: in `earlyCancel` main resumes the parser, and the parser resumes the reader, but the arrow goes straight from main to the reader.

This line makes all pictures of this section again, with the path of `docs/images` in your clone. It needs `opt`, `llc` and a C compiler, and the group `Spec`:

```smalltalk
LLVMCoroutinePicture exportAllTo: 'docs/images' asFileReference.
```

The pictures here come from the Batteries image PharoBatteries-v12.0.8-beta-f736996b8 (Pharo 15, build 117) and LLVM 23.1.7. Another image has other fonts, so its files differ.

### `generator`

A function that hands out many values, one at a time.

```smalltalk
LLVMCoroutinePatterns generator inspect.
```

![What the coroutines of generator do, from top to bottom](images/coroutine-generator.png)

```smalltalk
generator
	"A generator hands out many values, one at a time, and keeps its place in between. It gives a sequence without a list
	that holds all of it, and its loop is written as if it just printed the values.

	main calls the coroutine, which runs up to its first yield:. That stores a value into the promise and suspends, and main
	goes on. Each resume continues the loop up to the next value. After the last one the coroutine stays at its final
	suspend, coroDone: answers true, and main destroys it.

	I print 'generator: yield 4', 'main: got 4' and so on for the squares of 0 to 4: a value is made only when main asks."

	<script: 'self generator inspect'>
	| module |
	module := LLVMModule named: 'generator'.
	module defineFunction: 'generator' returnType: LLVMType ptr paramTypes: { LLVMType i32 } do: [ :b :function |
		| coroutine counter |
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		self count: counter on: b below: (function argumentAt: 1) do: [ :value |
			| square |
			square := b mul: value and: value.
			b printLine: 'generator: yield %d' with: { square }.
			coroutine yield: square ].
		b printLine: 'generator: done'.
		coroutine
			finalSuspend;
			endFreeingWith: 'free' ].
	self mainIn: module do: [ :b |
		| handle |
		b printLine: 'main: call'.
		handle := b call: 'generator' returnType: LLVMType ptr args: { LLVMValue i32: 5 }.
		self valuesOf: handle on: b do: [ :value | b printLine: 'main: got %d' with: { value } ].
		b
			printLine: 'main: destroy';
			coroDestroy: handle ].
	^ module
```

### `earlyCancel`

Stop a coroutine in the middle, and give back what it holds.

```smalltalk
LLVMCoroutinePatterns earlyCancel inspect.
```

![What the coroutines of earlyCancel do, from top to bottom](images/coroutine-earlyCancel.png)

```smalltalk
earlyCancel
	"A coroutine can be stopped for good in the middle of its work, and still gives back what it holds. Use it when the
	consumer may lose interest: a search that found its match, a download that the user cancels.

	The parser is a coroutine that uses another one, the reader, which holds a file. main takes two values and destroys the
	parser. That does not go on behind the yield: of the parser. It jumps to the cleanup, the block of
	endFreeingWith:after:, which destroys the reader, and so the cleanup of the reader runs too.

	I print two values that go from the reader through the parser to main, then 'main: cancel', 'parser: clean up' and
	'reader: close'. 'reader: done' and 'parser: done' never appear."

	<script: 'self earlyCancel inspect'>
	| module |
	module := LLVMModule named: 'earlyCancel'.
	self
		defineReaderIn: module;
		defineParserIn: module.
	self mainIn: module do: [ :b |
		| parser |
		parser := b call: 'parser' returnType: LLVMType ptr args: {  }.
		self printValueOf: parser on: b.
		b coroResume: parser.
		self printValueOf: parser on: b.
		b
			printLine: 'main: cancel';
			coroDestroy: parser ].
	^ module
```

### `lazyPipeline`

A source, a filter and a map, each with its own loop.

```smalltalk
LLVMCoroutinePatterns lazyPipeline inspect.
```

![What the coroutines of lazyPipeline do, from top to bottom](images/coroutine-lazyPipeline.png)

```smalltalk
lazyPipeline
	"A pipeline of stages, each a coroutine that takes values from the one before it: here a source, a filter and a map. Use
	it to put together small steps that know nothing of each other. It is lazy: a call makes the first value, and after that
	a stage runs only when someone asks for the next one. So the source may be endless, and no list is made in between.

	main resumes only the last stage. squares needs a value and resumes odd, and odd resumes numbers. The value comes back
	the same way. When odd gets an even number it does not yield, but asks numbers again.

	I print how the values 1, 9, 25 and 49 get to main. An even number ends at odd, as in 'odd: got 2', and no number is made
	after 7. At the end main destroys squares, and every stage destroys the one before it."

	<script: 'self lazyPipeline inspect'>
	| module |
	module := LLVMModule named: 'lazyPipeline'.
	module defineFunction: 'numbers' returnType: LLVMType ptr paramTypes: {  } do: [ :b |
		| coroutine counter |
		coroutine := LLVMCoroutine on: b.
		coroutine promise: LLVMType i32 align: 4.
		counter := b alloca: LLVMType i32 name: 'counter' align: 4.
		coroutine beginAllocatingWith: 'malloc' sizeType: LLVMType i64.
		b store: (LLVMValue i32: 1) to: counter align: 4.
		b while: [ LLVMValue i1: true ] do: [
			| value |
			value := b load: LLVMType i32 from: counter align: 4.
			b printLine: 'numbers: yield %d' with: { value }.
			coroutine yield: value.
			b store: (b add: value and: (LLVMValue i32: 1)) to: counter align: 4 ].
		b unreachable.
		coroutine endFreeingWith: 'free' after: [ b printLine: 'numbers: close' ] ].
	self defineStage: 'odd' in: module do: [ :b :coroutine :value |
		b if: (b trunc: value to: LLVMType i1) then: [ coroutine yield: value ] ].
	self defineStage: 'squares' in: module do: [ :b :coroutine :value | coroutine yield: (b mul: value and: value) ].
	self mainIn: module do: [ :b |
		| numbers odd squares |
		numbers := b call: 'numbers' returnType: LLVMType ptr args: {  }.
		odd := b call: 'odd' returnType: LLVMType ptr args: { numbers }.
		squares := b call: 'squares' returnType: LLVMType ptr args: { odd }.
		self printValueOf: squares on: b.
		3 timesRepeat: [
			b coroResume: squares.
			self printValueOf: squares on: b ].
		b
			printLine: 'main: enough';
			coroDestroy: squares ].
	^ module
```

### `treeWalk`

Go through a tree with plain recursion, and take the values as a sequence.

```smalltalk
LLVMCoroutinePatterns treeWalk inspect.
```

![What the coroutines of treeWalk do, from top to bottom](images/coroutine-treeWalk.png)

```smalltalk
treeWalk
	"A recursive coroutine. Use it to go through a tree, or anything that is nested, with a plain recursive function, while
	the one who takes the values sees just a sequence. Without coroutines one of both has to keep a stack by hand.

	Each node has a coroutine of its own. It yields the values of its left subtree, its own value, and those of its right
	subtree. For a subtree it calls itself and passes on what that coroutine yields. So a value climbs from its node to
	main, one level at a time, and a resume goes down again to the place where the walk stopped.

	The tree is     3
	              2   4
	            1
	and I print how 1, 2, 3 and 4 get to main: 'level 2: visit 1', 'level 1: pass 1', 'level 0: pass 1', 'main: got 1'.
	Level 0 is the root. A level closes when its subtree has no more values."

	<script: 'self treeWalk inspect'>
	| module |
	module := LLVMModule named: 'treeWalk'.
	self defineWalk: 'level' in: module.
	self mainIn: module do: [ :b |
		| root |
		root := self walk: 'level' tree: #( #( 1 2 nil ) 3 4 ) on: b.
		self valuesOf: root on: b do: [ :value | b printLine: 'main: got %d' with: { value } ].
		b coroDestroy: root ].
	^ module
```

### `sameFringe`

Compare two such walks, one value of each at a time.

```smalltalk
LLVMCoroutinePatterns sameFringe inspect.
```

![What the coroutines of sameFringe do, from top to bottom](images/coroutine-sameFringe.png)

```smalltalk
sameFringe
	"Do two trees of different shape have the same values in the same order? This is the classic question that coroutines
	answer well: both walks run side by side, one value of each at a time, and stop at the first difference. Without them one
	makes two complete lists first. Use it to compare or merge any two sequences.

	Left and right are walks as in treeWalk, each with its own levels. main takes a value from both, compares them, and
	resumes both as long as they are equal.

	The trees are   2           9
	              1   3       2   4
	                    4   1
	and I print how both walks find 1, then 2, and then 'main: 3 is not 9'. main destroys them in the middle, so nobody
	visits the 4. These trees do differ; for any two trees main would have to ask coroDone: as well."

	<script: 'self sameFringe inspect'>
	| module |
	module := LLVMModule named: 'sameFringe'.
	self
		defineWalk: 'left' in: module;
		defineWalk: 'right' in: module.
	self mainIn: module do: [ :b |
		| left right values |
		left := self walk: 'left' tree: #( 1 2 #( nil 3 4 ) ) on: b.
		right := self walk: 'right' tree: #( #( 1 2 nil ) 9 4 ) on: b.
		b
			while: [
				values := { left. right } collect: [ :each | b load: LLVMType i32 fromPromiseOf: each align: 4 ].
				b icmp: #eq lhs: values first rhs: values second ]
			do: [
				b
					printLine: 'main: both have %d' with: { values first };
					coroResume: left;
					coroResume: right ].
		b
			printLine: 'main: %d is not %d' with: values;
			coroDestroy: left;
			coroDestroy: right ].
	^ module
```

### `producerAndConsumer`

Two coroutines that go on with each other, with nobody in between.

```smalltalk
LLVMCoroutinePatterns producerAndConsumer inspect.
```

![What the coroutines of producerAndConsumer do, from top to bottom](images/coroutine-producerAndConsumer.png)

```smalltalk
producerAndConsumer
	"Two coroutines that work in turns. Each is written as if it were the main program, and none calls the other. Use it
	between two parts that both want to have the loop, such as a reader of packets and a writer of files.

	They share a channel, which holds a number and the one who waits. The producer puts a number there, suspends, and at the
	same moment the consumer goes on. This is a symmetric transfer: the function swap leaves the coroutine that suspends in
	the channel and answers the one that waited, and LLVM jumps there. That is a jump and not a call, so the stack does not
	grow, however many numbers there are. WebAssembly needs the feature tail-call for it.

	I print 'producer: put 0', 'consumer: got 0' and so on. main only starts the producer, and is back when the consumer
	ends. The producer ends with a transfer too, after it put -1, which tells the consumer that there is no more."

	<script: 'self producerAndConsumer inspect'>
	| module |
	module := LLVMModule named: 'producerAndConsumer'.
	self
		defineSwapIn: module;
		defineProducerIn: module;
		defineConsumerIn: module.
	self mainIn: module do: [ :b |
		| channel producer consumer |
		channel := b alloca: self pairType name: 'channel' align: 8.
		producer := b call: 'producer' returnType: LLVMType ptr args: { channel }.
		consumer := b call: 'consumer' returnType: LLVMType ptr args: { channel }.
		b
			store: consumer to: (self waiterIn: channel on: b) align: 8;
			printLine: 'main: start the producer';
			coroResume: producer;
			printLine: 'main: destroy both';
			coroDestroy: producer;
			coroDestroy: consumer ].
	^ module
```

### `cooperativeScheduler`

Many tasks that take turns on one thread.

```smalltalk
LLVMCoroutinePatterns cooperativeScheduler inspect.
```

![What the coroutines of cooperativeScheduler do, from top to bottom](images/coroutine-cooperativeScheduler.png)

```smalltalk
cooperativeScheduler
	"Many tasks on one thread, which take turns by themselves. Use it for work that consists of many small steps, such as a
	server with thousands of connections: a suspended task costs only its frame, and as a task is never interrupted between
	two suspends, the tasks need no locks.

	A task works for a step, puts its own handle at the end of a queue and suspends. main is the scheduler: it takes the
	first handle from the queue and resumes it, until the queue is empty. A task that is done does not come back to the
	queue, and main destroys it.

	I print the steps of three tasks of 1, 3 and 2 steps: 'task 1: step 0', 'task 2: step 0', 'task 3: step 0', and then
	'task 1: done' and 'task 1: close', while the other two go on in turns."

	<script: 'self cooperativeScheduler inspect'>
	| module |
	module := LLVMModule named: 'cooperativeScheduler'.
	self
		defineQueueIn: module;
		defineTaskIn: module.
	self mainIn: module do: [ :b |
		| queue |
		queue := b alloca: self queueType name: 'queue' align: 8.
		b store: (LLVMValue zeroInitializer: self queueType) to: queue align: 8.
		#( 1 3 2 ) doWithIndex: [ :steps :number |
			b call: 'task' returnType: LLVMType ptr args: { queue. LLVMValue i32: number. LLVMValue i32: steps } ].
		b printLine: 'main: run the queue'.
		b
			while: [ self isFilled: queue on: b ]
			do: [
				| task |
				task := b call: 'dequeue' returnType: LLVMType ptr args: { queue }.
				b
					coroResume: task;
					if: (b coroDone: task) then: [ b coroDestroy: task ] ].
		b printLine: 'main: the queue is empty' ].
	^ module
```

### `asyncAwait`

Wait for an answer as if it were the result of a call.

```smalltalk
LLVMCoroutinePatterns asyncAwait inspect.
```

![What the coroutines of asyncAwait do, from top to bottom](images/coroutine-asyncAwait.png)

```smalltalk
asyncAwait
	"Code that waits for answers from outside, written as if each call just returned its result. Use it for requests over the
	network, timers or user input: while a task waits, the thread is free, and no callback cuts the code into pieces.

	The task page needs two numbers. For each it calls the task fetch and awaits it. fetch leaves its handle and its
	question in the event loop, and suspends; then page leaves its own handle in the promise of fetch and suspends too. So
	control is back in main, which plays the event loop: it answers the question and resumes fetch. When fetch ends, it
	stores its result into its promise and goes on with the one who waits there, which is page.

	I print 'page: await 1', 'fetch: ask for 1', 'main: answer 10', 'fetch: return 10' and 'fetch: close', the same for 2,
	and at the end 'page: return 30' and 'main: got 30'. Nobody awaits page, so it goes on with coroNoop, a coroutine that
	does nothing.
	These are switched-resume coroutines, as in C++. The async ABI of Swift does the same in another way."

	<script: 'self asyncAwait inspect'>
	| module |
	module := LLVMModule named: 'asyncAwait'.
	self
		defineAwaitIn: module;
		defineFetchIn: module;
		definePageIn: module.
	self mainIn: module do: [ :b |
		| loop page promise |
		loop := b alloca: self pairType name: 'loop' align: 8.
		b printLine: 'main: open the page'.
		page := b call: 'page' returnType: LLVMType ptr args: { loop }.
		promise := b coroPromise: page align: 8.
		b store: b coroNoop to: (self waiterIn: promise on: b) align: 8.
		b
			while: [ self isNotDone: page on: b ]
			do: [
				| number answer |
				number := self numberIn: loop on: b.
				answer := b mul: (b load: LLVMType i32 from: number align: 4) and: (LLVMValue i32: 10).
				b
					printLine: 'main: answer %d' with: { answer };
					store: answer to: number align: 4;
					coroResume: (b load: LLVMType ptr from: (self waiterIn: loop on: b) align: 8) ].
		b
			printLine: 'main: got %d' with: { b load: LLVMType i32 from: (self numberIn: promise on: b) align: 4 };
			coroDestroy: page ].
	^ module
```

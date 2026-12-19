# `llvm.st` — X-Ray Tool & Phase 2 Visual Gallery (Light Theme)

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

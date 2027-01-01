# Five-part local redesign of `FinalPProduct` at 2,752 bytes

Base revision: `origin/main` at `9a38d48909dbdc541d6ea124a7cae6cdebba8eae`, cross-checked against the 8,963-module base closure `finalassembly_closure_01f2b8d812.txt` (54 MB) and the 126 MB 22-input union.

## 1. Closure side, disjoint `capsplit3` baseline, and verifier conversion

### 1.1 Closure side in the 126 MB 22-input union

Every in-closure module touched by this note sits **100% inside the 54 MB base closure (`01f2b8d812`)**, which is a strict subset of the 126 MB 22-input union:

* **`Part 0` (the 7 unchosen Product cells `6_16, 7_16, 8_16, 9_32, 10_32, 11_32, 26_32`):** all `90` `Uniform2752FinalPProductCell*` modules of those 7 cells, `6` `GBankQ7..8*` modules, and `2` `RootCostV4*` modules (**`98` in-closure files = `1,560,719 B` measured** on `origin/main`, plus 7 split `ProductScalar*Cuts2752` modules in `01f2b8d812`) are live in `01f2b8d812`.
* **`C1a`–`C1e` (the 33 `Columns.chosen` Product cells — `u = 16` at loads `q ∈ {9..27}` and `u = 32` at loads `q ∈ {12..25}`):** all `528` `Cell*` modules (`33 × 16`), `57` `GBankQ9..27*` modules, `18` `EBank*` modules, and the scalar continuation witnesses (`ScalarCellsA..E.lean` on `origin/main`, **`1,380,559 B` measured**; split into `ProductScalar*Cuts2752*` in `01f2b8d812`) are live in both `01f2b8d812` and the 126 MB union.

Accordingly, **every wall-second and every in-closure byte saved by `Part 0` + `C1a`–`C1e` comes directly off both the 54 MB base closure and the 126 MB 22-input union**, with zero overlap against supplier-side cuts (`C4` Late/`D1`, `C5` Heavy/`RetainedFrontBound`, or `C2` legacy `Uniform2754Load15..21`) or against `Alias29CheckFast2752` (`C3`) and `PairedHighFast2752` (`C6`/`C12`).

### 1.2 Disjoint reconciliation of the `capsplit3` Product baseline (`P-20261230T032701-primary-capsplit3`)

In `capsplit3_costs.tsv` ([`GateVerdict2752.md`](GateVerdict2752.md), [`ProductWork2752.md`](ProductWork2752.md)), **651** `Uniform2752FinalPProduct*` processes ran. Their sum of per-process queue elapsed seconds (under concurrent multi-worker contention) is **`125,184 s`**, and their sum of measured `user + sys` CPU time across all 651 logs is **`94,303.93 CPU s`**. Partitioning those 651 modules into **strictly disjoint buckets** (every module assigned to exactly one row, eliminating any `StepG` overlap between `C1a` and `C1c`) reconciles `125,184` and `82,506.79` exactly:

| Disjoint `capsplit3` bucket | Modules in `capsplit3` | Measured queue elapsed sum (s) | Measured `user + sys` CPU (s) | Notes & modules cached/absent in `capsplit3` |
|---|---:|---:|---:|---|
| **`Part 0` unchosen cells + `GBankQ7..8`** | 67 | 11,226 | **8,669.36** | `61` cell files (`8,601.02 CPU s`) + `6` `GBankQ7..8` files (`68.34 CPU s`). `GateVerdict2752` excluded only the `61` cell files (`651 - 61 - 2 = 588`, leaving `68.34 CPU s` in `82,506.79`). Cached/unbuilt in `capsplit3`: `Cell10_32Defs`+14 `Step*`, `Cell6_16` (14 files), `RootCostV4*` (2 files), plus 7 cells inside `ScalarCellsA..E`. |
| **`C1a` `u = 32` `StepC..F` (excl. `StepC1` & `StepG`)** | 98 | 18,129 | **13,350.64** | `Cell{12..25}_32Step{C,D1,D,E1,E,F1,F}` (`14 × 7 = 98` files, **`870,954 B` measured**). Disjoint from `StepG`! |
| **`C1a` `u = 32` `StepC1` (`j = 4`)** | 14 | 3,203 | **2,190.33** | `Cell{12..25}_32StepC1`; `C1a` removes only the `cBank_4`/`cMeta_ok_4` half, keeping `step_fast_4`. |
| **`C1b` 33-cell `StepB1..B2` (`j = 3`)** | 128 | 20,626 | **14,217.30** | 32 measured cells × 4 files (`Cell10_16StepB*` cached in `capsplit3`); `C1b` deletes `99` `StepB1b/B2a/B2` files (**`782,573 B` measured**). |
| **`C1c` 33-cell `StepG` (all `u = 16` and `u = 32`)** | 32 | 19,211 | **17,238.08** | All 32 measured `StepG` files (`Cell10_16StepG` cached); **all 33 `StepG` files (`1,089,965 B` measured) are credited solely to `C1c`, never `C1a`**. |
| **Remaining 33-cell `StepA` + `u = 16` `StepC1..F`** | 176 | 34,840 | **25,990.89** | 32 measured cells (`Cell10_16` cached); attacked by `C1c` (48-lane loop removal), `C1d` (`W_rev` + `OfferBank`), and `C1b` (`fastRank`). |
| **33-cell `Defs` + `Data`** | 65 | 4,276 | **1,914.59** | 32 `Defs` + 33 `Data` (`Cell10_16Defs` cached). |
| **`ScalarCellsA,B,D` + `FullLow*` + `ScalarV2` (passed)** | 13 | 7,600 | **6,906.50** | `ScalarCellsA,B,D` = `4,596.26 CPU s`; `FullLow*` + `ScalarV2` = `2,310.24 CPU s`. |
| **Failed `ScalarCellsC` + `ScalarCellsE`** | 2 | 3,406 | **3,196.12** | Censored at `16.78 GB` RSS limit (`1,870.90` + `1,325.22 CPU s`; [`ScalarScreen2752.md`](ScalarScreen2752.md)). |
| **Shared `EBank*`, `GBankQ9..27*`, `Rank*`, `RootCost*`, etc.** | 56 | 2,667 | **630.12** | Shared banks and dispatch modules. |
| **Total (`capsplit3` 651 rows)** | **651** | **125,184** | **94,303.93** | `588` passed retained rows (`excl. 61 Part 0 Cell* and 2 failed C/E`) = **`82,506.79 CPU s`** (`GateVerdict2752.py:68`). |

### 1.3 Conversion from macOS `user + sys` CPU seconds to 2-CPU Linux VM wall seconds

The venue budget (`RuntimeMaxSec = 36,000 s`) sums three phases under `set_option debug.skipKernelTC true` packaging ([`FullScope2752.md` §KTC](FullScope2752.md)):

1. **2-CPU `lake build` ($B$):** skips kernel type-checking of theorem bodies. On pure `by decide +kernel` modules (`Step*`, `StepG`, `ScalarCells*`), elaboration only constructs small `of_decide_eq_true rfl` wrappers plus `.olean` import mmap (`sys` time is `5,498.30 / 82,506.79 = 6.7%` on `capsplit3`, and `eval%` runs only in `Defs`, `1,914.59 CPU s`). Thus ~`85–92%` of each `Step*`/`StepG`/`ScalarCells*` module's macOS `user + sys` CPU time is kernel `whnf`/reduction work that moves out of `lake build` into `comparator` replay, while the remaining ~`8–15%` (import mmap + elaboration + `eval%`) runs across **2 CPUs** during `lake build` (~`0.04–0.08` build wall s per total macOS CPU s).
2. **1-CPU `lean4export` ($X$, run twice):** scales with exported declaration/AST size (~`0.01–0.03` wall s per macOS CPU s on small `decide +kernel` wrappers, higher on multi-megabyte literal tables `rawRad`/`valT`).
3. **1-CPU serial `comparator` kernel replay ($R$):** replays every theorem body on **1 pinned Linux VM core** with no parallelism. Letting $\alpha_{\mathrm{VM}} \in [0.90, 1.15]$ denote the 1-core Linux VM vs. macOS M-series kernel-WHNF speed ratio (pending direct VM calibration from the prototype probes in §3.3), `1.00` macOS `user + sys` CPU s of `decide +kernel` work corresponds to `(0.85..0.92) × (0.90..1.15) ≈ 0.77–1.06 s` of 1-CPU serial replay $\Delta R$ plus `0.05–0.10 s` of build+export $\Delta(B+X)$, i.e. **`0.82–1.15` total Linux VM wall seconds per removed macOS CPU second** (**estimated** until measured by the §3.3 VM prototype).

Unlike `ProductBatch2752` (`PB`) and `ReaderCombined2752` (`PC`), which pack six cells into **62,208-bit** integers and add **2,705 transposition slices** (`1.55–1.60 MB`), all five parts below keep single-cell 6,912-bit (`48 × 144`) panels, require **zero multi-cell transpositions**, and preserve `0 μG`.

---

## 2. Mathematical design and exact Lean interfaces

### Part 0 · Restricting Product dispatch from 40 cells (`isProductCell`) to 33 cells (`Columns.chosen`)

`Uniform2752ColumnsCellData.lean:24-25` already defines `Columns.chosen` for the 33 retained Product cells and dispatches all 51 non-`chosen` cells—including `(6,16), (7,16), (8,16), (9,32), (10,32), (11,32), (26,32)`—to `(Reentry.ScalarCell.scalarCell k i).toV`. Likewise, `security_images2752_rankStep` (`Uniform2752FinalPProductRootCostV5N.lean:119`) calls `rootCostV_chosen`.

**Complete list of in-closure (`01f2b8d812`) edits (16 modules):**

1. [`Uniform2752FinalPProductModelCongr.lean`](../../src/Uniform2752FinalPProductModelCongr.lean): remove line 3 (`import Uniform2752FinalPProductCell6_16Guard`) and lines 41–48 (`model_bank_6_16` and `#print axioms model_bank_6_16`, which have zero callers anywhere in `src/`).
2. [`Uniform2752FinalPProductCellsAll.lean`](../../src/Uniform2752FinalPProductCellsAll.lean): drop imports and match arms for `Cell6_16V2`, `Cell7_16V2`, `Cell8_16V2`, `Cell9_32Data`, `Cell10_32Data`, `Cell11_32Data`, `Cell26_32Data`; tighten `isProductCell` to `(k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨ (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)` (`9 ≤ i.val + 1 ≤ 27` in `isProductCell_bounds`) so `alignedCells` becomes the 51-cell complement of `Columns.chosen`.
3. [`Uniform2752FinalPProductScalarCellsA.lean`](../../src/Uniform2752FinalPProductScalarCellsA.lean) (`Cell6_16`), [`ScalarCellsB.lean`](../../src/Uniform2752FinalPProductScalarCellsB.lean) (`Cell7_16`, `Cell10_32`), [`ScalarCellsC.lean`](../../src/Uniform2752FinalPProductScalarCellsC.lean) (`Cell8_16`), [`ScalarCellsD.lean`](../../src/Uniform2752FinalPProductScalarCellsD.lean) (`Cell11_32`, `Cell26_32`), and [`ScalarCellsE.lean`](../../src/Uniform2752FinalPProductScalarCellsE.lean) (`Cell9_32`): remove the 7 `import Uniform2752FinalPProductCell*Defs` lines and their `valT_*` / `cellScalar_ok_*` / `fullRadius_*` / `scalarRootBound_*` sections (and on `01f2b8d812` where `ScalarSplit2752` is installed, drop the 7 `ProductScalar*Cuts2752*` modules).
4. [`Uniform2752FinalPProductScalarAllV2.lean`](../../src/Uniform2752FinalPProductScalarAllV2.lean): remove the 7 unchosen arms from `productValT`, `productRad`, and `productCellScalar_ok`.
5. [`Uniform2752ColumnsCellData.lean`](../../src/Uniform2752ColumnsCellData.lean): `chosen_not_aligned` holds immediately by `rfl`/`omega` against the 33-cell `isProductCell`.
6. [`Uniform2752FinalPProductRootCostV1.lean`](../../src/Uniform2752FinalPProductRootCostV1.lean) and [`RootCostV1N.lean`](../../src/Uniform2752FinalPProductRootCostV1N.lean): update `isProductCell_bounds` range ($9 \le q \le 27$).
7. [`Uniform2752FinalPProductRootCostV2.lean`](../../src/Uniform2752FinalPProductRootCostV2.lean) and [`RootCostV2N.lean`](../../src/Uniform2752FinalPProductRootCostV2N.lean): drop `Cell7_16` and `Cell8_16` imports and `quota*` / `G*_bankG` / `rootCostV_*` declarations.
8. [`Uniform2752FinalPProductRootCostV3.lean`](../../src/Uniform2752FinalPProductRootCostV3.lean) and [`RootCostV3N.lean`](../../src/Uniform2752FinalPProductRootCostV3N.lean): drop `Cell9_32`, `Cell10_32`, `Cell11_32`, and `Cell26_32` imports and declarations.
9. [`Uniform2752FinalPProductRootCostV5N.lean`](../../src/Uniform2752FinalPProductRootCostV5N.lean): remove line 3 (`import Uniform2752FinalPProductRootCostV4N`) and the 7 unchosen `interval_cases` branches in `rootCostV_product`.

**In-closure files deleted:** `90` `Cell{6_16,7_16,8_16,9_32,10_32,11_32,26_32}*.lean` + `6` `GBankQ{7,8}*.lean` + `2` `RootCostV4*.lean` = **`98` in-closure files (`1,560,719 B` measured)**, plus the 7 unchosen cells' `valT` spans inside `ScalarCellsA..E` (~`160 KB`, counted here only if `Part 0` lands without `C1e`; to avoid overlap with `C1e`, Table 3.1 books only `1,560,719 B` in `Part 0`).

**Out-of-closure files affected (`∉ 01f2b8d812`, unreachable from the 22-input union):** `9` non-closure modules import those deleted files and break unless also removed or excluded from `lakefile.toml` globs (`Uniform2752FinalPProductRootCostV5.lean`, its legacy caller `Uniform2752SecurityInputs.lean`, `Uniform2752QuietCell{7_16,8_16,9_32,10_32,11_32,26_32}Bank.lean`, and `Uniform2752QuietCellBankAll.lean`). Because they are outside `01f2b8d812`, **zero bytes or seconds are claimed for them**.

---

### Part `C1a` · Width-invariance on `j ∈ {5..11}` and `cBank_4` across all 14 shared loads `q ∈ {12..25}`

**Distinguishing theorem vs. witness property on `rad`:**

1. In `ScalarV2.lean:288-296`, `checkCellRadii` certifies the **inequality** `rounded(...) ≤ cellRad b k' m`, not equality. Thus on `origin/main` today, $\mathrm{rad}_{q,16}(j, k, m) = \mathrm{rad}_{q,32}(j, k, m)$ for $j \in \{4..10\}$ is a **verified literal property** of the emitted tables in `Cell{q}_16Defs.lean` and `Cell{q}_32Defs.lean` (checked across all 14 shared loads by `ProductRedesign2752.py`).
2. **Making `rad` equality definitional (`rfl`) even before `C1e`:** In `Cell{q}_32Defs.lean` ($q \in \{12..25\}$), import `Cell{q}_16Defs` and define (matching the `((j * 9 + k) * 32 + m)` indexing and `k ≤ 8 ∧ m < 32` guard of `Cell12_32Defs.lean:1229`):
   ```lean
   def rad12_32 (j k m : ℕ) : ℕ :=
     if 4 ≤ j then Cell12_16.rad12_16 j k m
     else if k ≤ 8 ∧ m < 32 then radBank12_32_low.get ((j * 9 + k) * 32 + m)
     else 0
   ```
   where `radBank12_32_low` (depth 11, `2,048` leaves, vs. depth 12) stores only $j \in \{0, 1, 2, 3\}$ (`(j * 9 + k) * 32 + m ≤ 1,151 < 2,048`). Because the literal values for $j \ge 4$ were already identical, `checkCellRadii` in `ScalarCells*` passes unchanged while `∀ j ≥ 4, ∀ k m, rad{q}_32 j k m = Cell{q}_16.rad{q}_16 j k m` holds by `if_pos` with **zero per-entry equality kernel checks**! (Under `C1e`, where `rad` is defined as `radii fullLow (stack fullLow q u 11) u`, width equality on $j \in \{4..10\}$ is also an unconditional theorem of `stack` because `Small.Packed.shape u b`, `num u b = 1`, and `den u b = 1` are independent of $u \in \{16, 32\}$ for $b \in \{5..10\}$, and `shape 16 4 = 4 = shape 32 4`.)
3. **DP width-invariance (`j ∈ {5..11}`) and `cBank_4` sharing (`j = 4`):**
   * At $j = 11$, `buildGuardBank q capN sBank gBankQ{q} padLoOnes padHiOnes` does not take $u$, so `abbrev bank11_{q}_32 := Cell{q}_16.bank11_{q}_16` holds by `rfl`.
   * For $j \in \{5..10\}$, `shapeOf 32 j = shapeOf 16 j`, `alphaOf 32 j = (1, 1) = alphaOf 16 j`, `j ≠ 3` (so `quota` and `shiftMask3` are unused in `rawOffers` and `activeShiftB`), and `rad{q}_32 j = rad{q}_16 j`. Thus `abbrev bank10_{q}_32 := Cell{q}_16.bank10_{q}_16` through `abbrev bank5_{q}_32 := Cell{q}_16.bank5_{q}_16`, and a 6-line congruence lemma `checkStepAt_congr_rad_quota` discharges `step_block_5..10` directly from `Cell{q}_16.step_block_5..10`.
   * At $j = 4$, `contractLeaf q u capN shiftMask3 4` depends on $u$ only through `shapeOf u 4 = 4` and `bank5` (`= bank5_{q}_16`), and `checkContractMeta` depends on $u$ only through `shapeOf u 4 = 4`. Exporting `cBank_4`, `cBank_4_eq`, and `cMeta_ok_4` from `Cell{q}_16StepC1.lean` lets `Cell{q}_32StepC1.lean` drop all 64 `cSub_eq_4_*` slices and `cMeta_ok_4`, checking only `step_fast_4`.

**Exact file impact and staging interaction with `StepG` (`C1c`):**

* `Cell{q}_32StepG.lean` (`Cell12_32StepG.lean:53,369`) also proves `radBank{q}_32_eq` and `wf_ok_0..4` (for $j \in \{0..4\}$, where `bank0..bank4` differ between $u = 16$ and $u = 32$). Therefore **`C1a` alone does NOT delete `Cell{q}_32StepG.lean`**:
  * If `C1a` lands before `C1c`, `C1a` deletes the **`98` files** `Cell{12..25}_32Step{C,D1,D,E1,E,F1,F}.lean` (**`870,954 B` measured**), trims `Cell{12..25}_32StepC1.lean`, and trims `Cell{12..25}_32StepG.lean` to check only `wf_ok_0..4` (and `radBank_low_eq` before `C1e`), aliasing `gBankQ{q}_eq := Cell{q}_16.gBankQ{q}_eq`, `wf_ok_5..11 := Cell{q}_16.wf_ok_5..11`, and `guard_ok := Cell{q}_16.guard_ok`.
  * Once `C1c` (and `C1e` or removal of unused `radBank_eq`) lands, **all `33` `StepG.lean` files (`1,089,965 B` measured)** are deleted in `C1c`.

---

### Part `C1b` · 4× shift-factored 51-lane `cBank_3` and $O(1)$ `fastRank`

#### 1. Factoring `shift ∈ {0, 1, 2, 3}` out of `cBank_3` with an explicit Lean `ctop < R144` check

At $j = 3$, `cBank_3` currently builds a depth-15 `PairBank` (`32,768` leaves across **4 files/cell**: `StepB1`, `StepB1b`, `StepB2a`, `StepB2`) evaluating `edgesAcc` four times per active core. Because `p.1 < 20`, `shift < 4`, and `i < 48` access only slots `p.1 + shift + i ≤ 69 < 72` of `np.2`, define a **51-lane** ($51 \times 144 = 7,344$-bit) core accumulator at `shift = 0` indexed by `qr = r5 * 3 + role < 3 * numStates capN` (depth 13, `8,192` leaves, **1 file `StepB` per cell**):

```lean
def panelOnes51 : ℕ := rep144 51
def panelMask51 : ℕ := 2 ^ (144 * 51) - 1

def shiftsAcc51 (nTop nPad : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | p :: rest =>
      let r := shiftsAcc51 nTop nPad rest
      (p.2 * nTop + r.1, p.2 * ((nPad >>> (144 * p.1)) &&& panelMask51) + r.2)

def edgesAcc51 (capN : ℕ) (nextBank : PairBank) (k x y m older : ℕ) :
    List CompactEdge → ℕ × ℕ
  | [] => (0, 0)
  | e :: rest =>
      let ns := nextStateKXY k x y m older e
      let r := edgesAcc51 capN nextBank k x y m older rest
      canonNat (fastRank capN ns) fun rnk =>
        let np := nextBank.get rnk
        let sh := shiftsAcc51 np.1 np.2 e.shifts
        ((e.flatW * np.1 + sh.1) + r.1, (e.flatW * np.1 * panelOnes51 + sh.2) + r.2)

def checkCore3Top (capN : ℕ) (cBank3 : PairBank) : Bool :=
  checkRange 0 (3 * numStates capN) fun qr => decide ((cBank3.get qr).1 < R144)
```

In each cell's single `StepB.lean` module, place the explicit Lean kernel check:
```lean
private theorem cTop_ok_3 : checkCore3Top capNVal cBank3_core = true := by decide +kernel
```
(Across all 33 cells, `ProductRedesign2752.py` verifies $\max \mathrm{ctop} < 2^{116} < 2^{144} = R_{144}$.)

**Theorem (`edgesAcc51_shift_eq`, with complete hypotheses).**
```lean
theorem edgesAcc51_shift_eq
    {q capN : ℕ} {sBank : NatBank} {nextBank : PairBank}
    (hcap : capN = min q 9)
    (hinv : checkRankInv capN sBank = true)
    (hnwf : checkRange 0 (numStates capN) (checkWellFormedAt q sBank 4 nextBank) = true)
    (k x y m older : ℕ) (es : List CompactEdge)
    (hes : ∀ e ∈ es,
      Supported q 4 (nextStateKXY k x y m older e) ∧
      ∀ p ∈ e.shifts, p.1 < 20)
    (hctop : (edgesAcc51 capN nextBank k x y m older es).1 < R144)
    {shift : ℕ} (hsh : shift < 4) :
    let c51 := edgesAcc51 capN nextBank k x y m older es
    (c51.1, (c51.2 >>> (144 * shift)) &&& panelMask) =
      edgesAcc capN nextBank panelOnes panelMask k x y m older shift es
```

*Proof sketch:* For each $e \in \mathrm{es}$, `hes` supplies `Supported q 4 ns` and `∀ p ∈ e.shifts, p.1 < 20` (discharged at the call site from `cMeta_ok_3` via `checkContractMeta_at`). `bank_wellFormed hcap hinv hnwf` gives `np.1 < R144`, lane bounds `≤ np.1`, and the 72-slot `np.2` unpack identity (`p.1 + ℓ ≤ 19 + 50 = 69 < 72` for all $0 \le \ell < 51$). Since `hctop` bounds the sum of slot upper bounds below `R144`, `Alias29.Radix.addAt` and `scaleAt` on length 51 give zero inter-slot carry across all 51 slots of `c51.2`. For `shift < 4` and $i < 48$, `shift + i < 51`, so `Alias29.Radix.clipEntry` and `shiftEntry` show that `(c51.2 >>> (144 * shift)) &&& panelMask` has the exact same 48 base-$R_{144}$ digits (and `< R144 ^ 48` bound) as `(edgesAcc ... shift es).2`, while `.1` is `shift`-independent by induction on `es` (using `fastRank_eq`). $\square$

This deletes **`99` `StepB1b`/`StepB2a`/`StepB2` files (`782,573 B` measured)** across the 33 chosen cells and reduces `j = 3` contract evaluations $4\times$.

#### 2. `O(1)` `fastRank` and realistic kernel-cached `Nat.choose` accounting

`Mix.rank capN s` calls Mathlib's recursive `Nat.choose` 8 times. Define the 40-entry pattern-matched lookup `chooseSmall` ($d \in \{2, 3, 4, 5\}, m \le 9$, falling back to `(m + d).choose d`), `skipFast`, and `fastRank` with unconditional equivalence `fastRank_eq : ∀ n s, fastRank n s = Mix.rank n s` (proved once in 7 lines by `rcases` + `decide`), and use `fastChoose` (`ScalarV2.lean:231`) in `rawOffers`.

* **Kernel caching note:** Unrolled without memoization, the 33-cell `Mix.rank` calls span `235,480,852,738` Pascal-triangle nodes (**estimated** by Python tree model; relevant only to unmemoized bytecode/interpreter paths if `@[csimp]` is absent). In Lean 4's C++ kernel (`type_checker::whnf_core`), closed sub-expressions `(Nat.choose M d)` are cached **within each top-level `decide +kernel` declaration**, resetting across declarations: `ProductRedesign2752.py` counts **`938,615,034` declaration-cached `Nat.choose` WHNF steps** across all contract and step slice theorems, plus the 8 arithmetic argument reductions per `Mix.rank` call (`~104M` calls). We therefore price `fastRank` conservatively at **`300–1,200 wall s` estimated** inside `C1b` (rather than pricing the uncached `235.48B` count).

---

### Part `C1c` · Sentinel-guarded rounded-bank equality (`noSentinel10`) and 19-load `< 2^76` `(k, x+y, h, w)` guard bank

#### 1. Shared 19-load `(k, x+y, h, w)` guard bank with `< 2^76` top bound (`bank11`)

`guardNumWith q gBank s r` and `guardDen q s` depend on `(s.x, s.y)` only through $d = s.x + s.y$ (`ProductRedesign2752.py` compares every one of the `66,033` supported `j = 11` states across the 33 cells against its `(k, d, 0, h, w)` representative). Across all 19 distinct loads $q \in \{9..27\}$, there are only **`13,566` `(k, d, h, w)` profiles** (vs. `3,235,617` per-lane `arrivals` calls today).

To also supply `np.1 < 2^76` on `bank11` for `C1d` (`W_rev` at $j = 10$), strengthen well-formedness to `checkWellFormed76At` (`decide (tp.1 < (1 <<< 76))`, which implies `tp.1 < R144`):

1. `checkGuardFeeAntitone (q : ℕ) (gBank : NatBank) : Bool` checks `gBank.get (guardIdx k t (r + 1)) ≤ gBank.get (guardIdx k t r)` for $k \le \min q 8, t < 5, r < 48$ (`2,160` comparisons/load).
2. `kdGuardBank_q : PairBank := eval% buildKDGuardBank q capN gBankQ{q}` (depth 10, $\le 715$ leaves) and `checkKDGuardTop76 (capN : ℕ) (kdBank : PairBank) : Bool` checking **`(kdBank.get idx).1 < (1 <<< 76)`** (`ProductRedesign2752.py` verifies $\max \mathrm{top} < 2^{74} < 2^{76}$ across all 19 loads).
3. Move `gBankQ{q}_eq`, `kdGuardBank_{q}_eq`, `guard_antitone_ok`, `kdGuard_top76_ok`, and `bank11_{q}` (`eval% buildGuardBankFromKD ...`) into `GBankQ{q}B.lean` (once per load $q \in \{9..27\}$), and re-export `abbrev gBankQ{q}_eq := GBankQ{q}.gBankQ{q}_eq` from `Cell{q}_{u}Data.lean` so `RootCostV2` and `RootCostV3` require no caller edits.

**Theorem (`guardBank_wf76_and_ok`).** From `checkGuardFeeAntitone q gBank = true`, `kdBank = buildKDGuardBank q capN gBank`, `checkKDGuardTop76 capN kdBank = true`, and `b11 = buildGuardBankFromKD q capN sBank kdBank`, both `checkRange 0 (numStates capN) (checkWellFormed76At q sBank 11 b11) = true` (hence `checkWellFormedAt`) and `checkRange 0 (numStates capN) (checkGuardAt q sBank gBank b11) = true` hold.

#### 2. Sentinel-guarded single-pass rounded-step theorem (fixing the `(0, 0)` fusion flaw)

In the earlier draft, returning `(0, 0)` on check failure and comparing `cur = buildCheckedStepBank ...` was defective for two reasons: (a) `(0, 0)` is not disjoint from `PairBank.empty` / valid zero pairs, and (b) if `cur` in `Defs.lean` is produced by `eval%` of the same function, `cur = buildCheckedStepBank ...` holds even when a check fails!

**Fix (`(1, 0)` rejecting sentinel + `PairBank.noSentinel10`):**
Observe that for **every** `ap : ℕ × ℕ`, `roundStepPair ap` **never** equals `(1, 0)`:
```lean
def roundStepPair (ap : ℕ × ℕ) : ℕ × ℕ :=
  let outTop := (ap.1 + (1 <<< 68) - 1) >>> 68
  let outPanel := ((ap.2 + round68) >>> 68) &&& outPanelMask
  (outTop, padPanel padLoOnes padHiOnes outTop outPanel)

theorem roundStepPair_ne_sentinel10 (ap : ℕ × ℕ) : roundStepPair ap ≠ (1, 0) := by
  unfold roundStepPair padPanel
  intro h
  have h1 : (ap.1 + (1 <<< 68) - 1) >>> 68 = 1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h2
  rw [h1] at h2
  have hpos : 0 < padLoOnes := by unfold padLoOnes rep144 R144; decide
  omega
```
Clearly `(0, 0) ≠ (1, 0)` as well. Now define the checked leaf builder and structural sentinel scanner:
```lean
def checkedStepLeaf (q u capN shiftMask3 : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (j : ℕ) (cBank : PairBank) (idx : ℕ) : ℕ × ℕ :=
  if idx ≥ numStates capN then (0, 0) else
  let s := getState sBank idx
  if !supportedB q j s then (0, 0) else
  let ro := rawOffers q u rad quota j s
  let t := termsAccFast capN j cBank s ro.2
  let ap := (ro.1 + t.1, ro.1 * panelOnes + t.2)
  if ro.2.all (checkTermFastOk q capN shiftMask3 j s) &&
     decide (ap.1 + ((1 <<< 68) - 1) < R144) then
    roundStepPair ap
  else (1, 0)

def PairBank.noSentinel10 : PairBank → Bool
  | .empty => true
  | .zero t p => !(t == 1 && p == 0)
  | .bit l r => l.noSentinel10 && r.noSentinel10

theorem PairBank.get_ne_sentinel10 {b : PairBank} (h : b.noSentinel10 = true) (n : ℕ) :
    b.get n ≠ (1, 0)
```
*(Proof of `get_ne_sentinel10`: 5-line structural induction on `b`; `.empty.get n = (0, 0) ≠ (1, 0)`, `.zero t p` uses `h`, `.bit l r` recurses.)*

**Theorem (`checkedStepBank_wf76_and_step`).** Let $j < 11$. Suppose:
1. `hcap : capN = min q 9` and `hinv : checkRankInv capN sBank = true`,
2. `hnwf : checkRange 0 (numStates capN) (checkWellFormed76At q sBank (j + 1) next) = true`,
3. `hcBank : cBank = buildContractBank ... j ... next`,
4. `hcMeta : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sBank eBank) = true`,
5. `hns : cur.noSentinel10 = true` (a `< 1 ms` `decide +kernel` structural tree walk on `cur` with zero arithmetic — **which evaluates to `false` if `eval%` hit any failing check!**), and
6. `hcur : cur = PairBank.build (checkedStepLeaf q u capN shiftMask3 rad quota sBank j cBank) (stateBankDepth capN) 0 1` (checked in **one single pass** over the $\le 2,002$ leaves via `PairBank.eq_build_of_navOK`).

Then **both** conclusions hold simultaneously:
* `checkRange 0 (numStates capN) (checkWellFormed76At q sBank j cur) = true` (hence `checkWellFormedAt`, with `outTop < 2^76`), and
* `checkRange 0 (numStates capN) (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask j cur next) = true`.

*Proof sketch:* For any supported `idx < numStates capN`, `hcur` and `PairBank.build_get` give `cur.get idx = checkedStepLeaf ... idx`, while `PairBank.get_ne_sentinel10 hns idx` gives `cur.get idx ≠ (1, 0)`. Thus the `if` condition inside `checkedStepLeaf` **cannot** take the `else (1, 0)` branch: both `ro.2.all (checkTermFastOk ...) = true` and `ap.1 + (2^68 - 1) < R144` hold, and `cur.get idx = roundStepPair ap`! From `ap.1 + (2^68 - 1) < 2^144`, `outTop = (ap.1 + 2^68 - 1) >>> 68 < 2^76 < R144`, `ap.2 + round68` has zero carry across all 48 base-$R_{144}$ slots (`Alias29.Radix.addAt`), and monotonicity of $\lfloor (x + 2^{68} - 1) / 2^{68} \rfloor$ proves lane antitonicity, 72-slot `padPanel` layout, and all 49 inequalities of `checkStepAt`. $\square$

**Impact:** Deletes **all `33` `Cell*StepG.lean` files (`1,089,965 B` measured)**, cuts `wf_ok` field reads from `53,087,760` to `0` and 48-lane `checkStepFast` extractions from `18,441,885` to `0` (**estimated** by Python loop model), and cuts `arrivals` folds from `3,235,617` to `13,566`.

---

### Part `C1d` · Carry-free edge polynomial `W_rev(e)` (with Lean `< 2^68` check), `(k, x+y, h, w)` `OfferBank`, and demanded-only cores

1. **Static carry-free 1-convolution shift polynomial `W_rev(e)` on `SharedEBank`:**
   Extend `CompactEdge` with $W_{\mathrm{rev}}(e) := \sum_{(s, w) \in e.\mathrm{shifts}} w \cdot 2^{144(19 - s)}$, and add one 675-slot kernel check across the full `sharedRankGroupLeaf` domain (`EBankDefs.lean:5401-5409`, where `234` of the `675` `(sh, role, k, m)` slots are non-empty) in `Uniform2752FinalPProductEBank.lean`:
   ```lean
   def checkEBankTotW68 (eb : EdgeBank) : Bool :=
     checkRange 0 675 fun gIdx =>
       let m := gIdx % 5
       let k := (gIdx / 5) % 9
       (eb.get gIdx).all fun e =>
         decide (e.totW < (1 <<< 68)) &&
         decide (e.totW = e.flatW + (e.shifts.map Prod.snd).sum) &&
         e.shifts.all (fun p => decide (p.1 < 20)) &&
         decide (e.wRev = (e.shifts.map fun p => p.2 * 2 ^ (144 * (19 - p.1))).sum) &&
         decide (e.a + e.b ≤ k + m)

   theorem sharedEBank_totW68_ok : checkEBankTotW68 sharedEBank = true := by decide +kernel
   ```
   Because `C1c`'s `checkWellFormed76At` guarantees `np.1 < 2^76` on **every** bank `bank11..bank0` (including `bank11` via `checkKDGuardTop76`), and `sharedEBank_totW68_ok` guarantees `(e.shifts.map Prod.snd).sum ≤ e.totW < 2^68` and `e.wRev = ∑ p ∈ e.shifts, p.2 * 2^(144*(19 - p.1))` across all `675` `eBankIdx` indices, every base-$R_{144}$ convolution coefficient of $W_{\mathrm{rev}}(e) \cdot (\mathrm{np}.2 \mathbin{\&\&\&} \mathrm{mask67})$ (or `mask70` for 51-lane $j = 3$) is strictly below $2^{68} \cdot 2^{76} = 2^{144} = R_{144}$. Hence integer multiplication has **zero inter-slot carry**, replacing `90,790,584` 6,912-bit shifts across the 33 cells with `3,636,851` `Nat.mul` calls + `69,188` scalar shifts (**estimated** by Python model).
2. **`(k, x+y, h, w)` `OfferBank` + duplicate-key merging:**
   `ProductRedesign2752.py` evaluates `rawOffers` independently on **all `376,365` supported `(q, u, j, s)` states** and verifies exact equality with the `(k, x+y, 0, h, w)` representative (`376,365 → 89,283` evaluations; `4,572,309 → 3,349,737` deduplicated term lookups).
3. **Demanded-only contract bitmap + 675-slot meta check:**
   Evaluating only cores demanded by `OfferBank` reduces contract evaluations from `1,089,909` (baseline) and `573,027` (post-`C1a`/`C1b`) to `496,926`, and `sharedEBank_totW68_ok` (which already checks `e.a + e.b ≤ k + m` and `p.1 < 20` on all `675` `SharedEBank` slots) replaces the per-block `6,006`-state `checkContractMeta` scans.

---

### Part `C1e` · `eval%` `valTBank`/`radBank` synthesis (`-3.95 MB`), shared `cMatBank` via `selDiag`, and 2-module `CellCommonPure` split

#### 1. Proof of `0 μG` (both inequality sufficiency and exact witness equality)

* **Why any valid `checkCellScalar` + `Readout` witness suffices for `0 μG`:** Downstream of `Uniform2752ColumnsTBoundsCells.lean`, `security_2752_targets` (`Uniform2752ColumnsTargets.lean`) depends **only** on the fixed rational literal table `tgt33`. `Columns.tbounds_of_rootCostV` proves all 99 `ScalarCell.TBounds` inequalities against **unchanged `tgt33`** from (i) `checkCellScalar fullLow q u valT scalar0 rad = true` (`ScalarV2.lean:298-306`), (ii) `Receipt q V (roundOffers Oe) G`, and (iii) `Readout k i (tgt33 k i)` (`≤ tgt33`).
* **Exact bit-for-bit equality with today's literals:** Today's hex tables in `ScalarCellsA..E.lean` and `Cell*Defs.lean` were emitted by the exact ceiling recurrence `stack` and `radii` of [`ProductScalarFold2752.md`](ProductScalarFold2752.md). `ProductRedesign2752.py` executes `stack` and `radii` from scratch on `src/Alias29Alphabet.lean` (`fullLow`) and `src/Alias29GuardNumbers.lean` (`ChainGuard.raw`) across all 33 chosen cells and verifies **exact equality on all `7,608` `valT` entries, all `337` `scalar0` entries, and all `49,698` `rawRad` entries** (independently cross-checked across all 40 cells — `75,648/75,648` `rawRad` entries + `scalar0` and `0` external callers of `radBank*_eq` — by `BaseTableCompaction2752.py`, B6-1). Thus even the `readoutEq_k_i` (`= tgt33`) non-vacuity theorems in `Uniform2752ColumnsTBoundsCells.lean` continue to hold unchanged by `decide +kernel`.

#### 2. Existing vs. new Lean definitions for `C1e`

* **Already on `origin/main`:** `fullLow` (`Uniform2752FinalPProductFullLowDefs.lean:20549`), `KeyTree`/`IntTree`/`collapsePlane`/`scaleTreeCenter`/`polyEntrant768` (`ScalarV2.lean:77-225`), `buildShapeLowBank` (`FullLowBuild.lean:45`), and `Uniform2754.Small.Packed.Dense.S0..S5.data` + `Uniform2754.ChainGuard.seed`.
* **New modules and definitions introduced by `C1e`:**
  1. `Uniform2752FinalPProductCellCommonPure.lean`: imports **only** `Alias29Radix` (`src/Alias29Radix.lean:1`, which imports `Mathlib.Tactic`) and `Mathlib.Tactic.Eval` — **`2` local repository modules** (plus external Mathlib imports) vs. **`3,672` local repository modules** in `CellCommon`'s closure today! Defines `PState`, `fastRank`, `fieldAt`, `NatBank`, `PairBank`, `EdgeBank`, `rawOffers`, `Alias29.Radix` unpack lemmas, `guardBank_wf76_and_ok`, and `checkedStepBank_wf76_and_step`. (`CellCommonBridge.lean` imports `CellCommonPure`, `CellTableCV2`, and `ChainCompactFields`, and is imported only by `Cell{q}_{u}Data.lean`.)
  2. `Uniform2752FinalPProductFullLowPure.lean`: extracts the pure computable `KeyTree`/`IntTree`/`buildShapeLowBank`/`kt0..5`/`lowBank0..5`/`fullLow` out of `ScalarV2`/`FullLowBuild`/`FullLowDefs`, splitting the pure literal definitions `seed0..3`/`seed` out of `Uniform2754ChainGuardSeeds` into a 0-import `Uniform2754ChainGuardSeedsPure.lean` (and the pure `S0..S5.data` plane literals into 0-import `Uniform2754SmallPlane0..5Pure.lean`) so `FullLowPure` does **not** pull `Uniform2754ChainGuardScalar`'s ~3,664-module local closure (`< 12` local modules total; `FullLowDefs`, `ChainGuardSeeds`, and `SmallPlane0..5` re-export them).
  3. `Uniform2752FinalPProductScalarCMat.lean`: defines `selDiag` and `selDiag_eq` ([`ScalarSplit2752.md`](ScalarSplit2752.md)), precomputes `cMatBank` via `eval%` across the **`244` distinct `(num u b, den u b, N)` triples** (`u ∈ {16, 32}`, $b < 11$, $N \le 27$; `690,179` `selDiag` pairs vs. `69,291,189` `selPairInt` calls today — **`100.4×` reduction**), plus `buildValTBank` and `buildRadBankFromValT` (using stride `9 * 32 = 288` matching `Cell*Defs.lean`'s `((b * 9 + k') * 32 + m)` layout, so `11 * 288 = 3,168 < 4,096 = 2^12` fits all 11 blocks $b \in \{0..10\}$ in depth 12 without truncation):
     ```lean
     def buildValTBank (fl : Small.Packed.Low) (q u : ℕ) : NatBank :=
       let V := stackFast fl cMatBank q u 11
       NatBank.build (fun idx => V (idx / 32) (idx % 32)) 9 0 1

     def buildRadBankFromValT (fl : Small.Packed.Low) (vt : NatBank) (q u : ℕ) : NatBank :=
       let V (b k' : ℕ) := vt.get (b * 32 + k')
       NatBank.build (fun idx =>
         let m := idx % 32
         let k' := (idx / 32) % 9
         let b := idx / (9 * 32)
         if b < 11 ∧ k' ≤ min 8 q ∧ m ≤ q - k' then
           Small.Packed.rounded (fl (Small.Packed.shape u b) k' m) (V (b + 1)) (k' + m) (fullDenom u b k' m)
         else 0) 12 0 1
     ```
     Using `ProductScalarFold2752.md`'s symbolic `generated_ok` (with `NatBank.eq_build_of_navOK` on the depth-9 `valTBank` and depth-12 `radBank`, or `checkCellScalarFast` reading `cMatBank`) eliminates **`2,568,924 B` of `rawRad` hex literals** (`33` `Cell*Defs.lean`), **`1,380,559 B` of `ScalarCellsA..E.lean` `valT` files** (**`3,949,483 B` measured** total), all `528` `radSub_eq` slices, and the `ScalarCellsC/E` `16.78 GB` OOM.

---

## 3. Non-overlapping savings ledger, corrected staging, and VM prototype plan

### 3.1 Non-overlapping savings on the 126 MB 22-input union (all on the 54 MB `01f2b8d812` base-closure side)

Every file and every `capsplit3` module is assigned to **at most one row** (`StepG`'s `33` files / `1,089,965 B` / `17,238.08 CPU s` appear **only** in `C1c`; `rawRad`'s `2,568,924 B` and `ScalarCellsA..E`'s `1,380,559 B` appear **only** in `C1e`). All time savings and Python operation counts are **estimated** (pending the §3.3 Linux VM prototype timings); only source byte counts of existing files on `origin/main` and `capsplit3` log timings are **measured**.

| Sub-cut | Closure side | Measured `capsplit3` CPU in bucket (s) | Est. replay $\Delta R$ saved (s) | Est. build+exp $\Delta(B+X)$ saved (s) | Est. total VM wall s saved | Raw `.lean` $\Delta$ bytes (range) | Evidence basis (measured vs. estimated) |
|---|---|---:|---:|---:|---:|---:|---|
| **`Part 0`** · Retire 7 unchosen cells (`6_16..8_16, 9_32..11_32, 26_32` + `GBankQ7..8` + `RootCostV4*`, edit 16 in-closure consumers) | Base `01f2b8d812` | `8,669.36` (67 files; +31 cached + 7 scalar) | 7,200–10,600 | 400–900 | **7,600–11,500** *(est.)* | **$-1,555,000\text{ to }-1,560,719$** | **Measured** `1,560,719 B` (98 in-closure files on `main`) and `8,669.36 CPU s`; **estimated** cached `Cell10_32` + VM wall conversion |
| **`C1a`** · Width-share `j=5..11` & `cBank_4` across loads `12..25` (`-98` `u=32` `StepC..F` files, trim `StepC1`; **excl. `StepG`**) | Base `01f2b8d812` | `13,350.64` (`98` `StepC..F`) + half of `2,190.33` (`StepC1`) | 10,800–14,800 | 400–700 | **11,200–15,500** *(est.)* | **$-870,954\text{ to }-930,000$** | **Measured** `870,954 B` (`98` deleted `StepC..F` files) and `13,350.64 CPU s`; **estimated** VM wall saving (zero `StepG` overlap!) |
| **`C1b`** · 51-lane `cBank_3` with Lean `checkCore3Top` (`-99` `StepB*` files, $4\times$ at `j=3`) + $O(1)$ `fastRank` | Base `01f2b8d812` | `14,217.30` (`128` `StepB*` files) | 6,600–9,800 | 400–700 | **7,000–10,500** *(est.)* | **$-740,000\text{ to }-782,573$** | **Measured** `782,573 B` (`99` deleted `StepB*` files) and `14,217.30 CPU s`; **estimated** 65–75% `j=3` cut + decl-cached `fastRank` (`300–1,200 s`) |
| **`C1c`** · Sentinel-guarded `noSentinel10` rounded-bank equality + 19-load `< 2^76` `(k,x+y,h,w)` guard (**all `-33` `StepG` files**) | Base `01f2b8d812` | `17,238.08` (`32` `StepG` files) + 48-lane share of `Step*` | 15,800–20,500 | 500–800 | **16,300–21,300** *(est.)* | **$-1,010,000\text{ to }-1,075,000$** | **Measured** `1,089,965 B` (`33` `StepG` files) and `17,238.08 CPU s`; **estimated** loop counts & VM wall saving |
| **`C1d`** · Carry-free `W_rev(e)` (with Lean `checkEBankTotW68`), `(k,x+y,h,w)` `OfferBank`, demanded cores | Base `01f2b8d812` | Residual `25,990.89` (`StepA` + `u=16` `StepC1..F`) | 7,800–12,100 | 200–400 | **8,000–12,500** *(est.)* | **$-40,000\text{ to }+30,000$** *(est.)* | **Estimated** from Python loop model on post-`C1a..c` residual steps |
| **`C1e`** · `eval%` `valTBank`/`radBank` from `stack fullLow`, shared `cMatBank` via `selDiag`, 2-module `CellCommonPure` split | Base `01f2b8d812` | `7,792.38` (`ScalarCellsA..E`, C/E censored) + import mmap | 5,800–8,400 | 1,200–2,100 | **7,000–10,500** *(est.)* | **$-3,550,000\text{ to }-3,900,000$** | **Measured** `3,949,483 B` (`rawRad` + `ScalarCellsA..E`) and `7,792.38 CPU s`; **estimated** replacement size & VM time |
| **33-cell subtotal (`C1a`–`C1e`)** | Base `01f2b8d812` | `80,779.62` (+ `Cell10_16` + C/E tail) | **46,800–65,600** | **2,700–4,700** | **49,500–70,300** *(est.)* | **$-6,210,000\text{ to }-6,655,000$** | Residual 33-cell Product: **`6,000–12,000 s` estimated** VM wall time |
| **Full `FinalPProduct` total (`Part 0` + `C1a`–`C1e`)** | **Base `01f2b8d812` (& 126 MB union)** | **`89,448.98`** (+ cached `10_32`, `10_16`, C/E tail) | **54,000–76,200** | **3,100–5,600** | **57,100–81,800** *(est.)* | **$-7,765,000\text{ to }-8,215,000$** | **`0 μG`**, zero `sorry` / `native_decide` / extra axioms |

### 3.2 Corrected 3-stage rollout (respecting `StepG` and `radBank_eq` dependencies)

1. **Stage 1 (`C1c` + `C1a` + `Part 0` + `fastRank`):** Land `C1c` (`guardBank_wf76_and_ok` + `gBankQ{q}_eq` in `GBankQ9..27B` and `checkedStepBank_wf76_and_step` with `noSentinel10`, moving or dropping unused `radBank_eq`) **together with** `C1a` (`rad{q}_32` `if 4 ≤ j` alias + `bank11..5` + `cBank_4` sharing across loads `12..25`), `Part 0` (16 consumer edits, `-98` in-closure files), and `fastRank` (`C1b.2`). Because `C1c` removes `wf_ok_0..4` from `StepG`, **all `33` `StepG` files and all `98` `u = 32` `StepC..F` files (`131` files + `98` `Part 0` files = `229` files, `~3.15 MB`, `~35,000–48,000 wall s` estimated)** delete cleanly in Stage 1 with zero broken dependencies!
2. **Stage 2 (`C1e` + `C1b.1`):** Land `CellCommonPure` (`import Alias29Radix`, `Mathlib.Tactic.Eval`), `FullLowPure`, `ScalarCMat` + `eval%` `valTBank`/`radBank` (`-3.95 MB` literals, fixing `ScalarCellsC/E` OOM), and 51-lane `cBank_3` with `checkCore3Top` (`-99` `StepB*` files).
3. **Stage 3 (`C1d`):** Land `W_rev(e)` (`sharedEBank_totW68_ok`), `(k, x+y, h, w)` `OfferBank`, and demanded-only cores on the remaining step modules.

### 3.3 Prototype target for immediate Linux VM measurement

The **single largest sub-cut** in Table 3.1 is **`C1c`** (`16,300–21,300 wall s` estimated across all 33 cells: complete elimination of `StepG` via `guardBank_wf76_and_ok` + sentinel-guarded `checkedStepBank_wf76_and_step` eliminating `wf_ok_0..10` and 48-lane `checkStepFast`), paired on one shared load `q = 12` (`Cell12_16` + `Cell12_32`) with `C1a` + `fastRank` so we directly measure in the Linux VM:
* baseline `Cell12_16StepG` + `Cell12_32StepG` + `Cell12_16StepC` + `Cell12_32StepC` vs.
* prototype `GBankQ12` `(k, x+y, h, w)` guard check + `Cell12_16` sentinel-guarded `StepC` (serving both `12_16` and `12_32`!).

---

## 4. Reproducible source-driven Python verification (`ProductRedesign2752.py`)

Run `python3 -I -B docs/reduction/scripts/ProductRedesign2752.py` from the repository root. Every audit gap in the script is closed:

1. **Zero generator-cached tables:** parses `sharedRawRankGroup` from `src/Uniform2752FinalPProductEBankDefs.lean`, `guardMean`/`guardHist`/`guardBase1Num`/`guardBase1Den` from `src/Uniform2752FinalPProductCellCommon.lean` (verifying `GBankQ9..27Defs.lean`), `rawRad`/`quota`/`scalar0` from `src/Uniform2752FinalPProductCell*Defs.lean`, `valT` from `src/Uniform2752FinalPProductScalarCellsA..E.lean`, `cellNum`/`denom` from `src/Alias29GuardNumbers.lean`, `fullLow` + `kt0..5` coverage from `src/Alias29Alphabet.lean` and `src/Uniform2752FinalPProductFullLowDefs.lean`, and `tgt33` from `src/Uniform2752ColumnsTargets.lean`.
2. **Independent `u = 32` recomputation:** recomputes **all** layers `j = 11..0` on every `u = 32` cell ($q \in \{12..25\}$) independently from scratch and asserts bit-for-bit equality with `u = 16` across all `14 × 7 = 98` shared layers `j ∈ {5..11}` plus all `14` `cBank_4` core tables (`recomputed_equal_layers=112`).
3. **Exhaustive non-cached `(k, x+y, h, w)` comparisons:** evaluates `guardNumWith`/`guardDen` on every one of the `66,033` supported `j = 11` states (`guard_kd_comparisons=66033`, verifying `top < 2^76`) and `rawOffers` on every one of the `376,365` supported `j < 11` states (`offer_kd_comparisons=376365`), asserting exact equality with the `(k, x+y, 0, h, w)` representative at every state, plus `(outTop, pad) ≠ (1, 0)` everywhere.
4. **Exhaustive `fastRank` and `C1e` verification:** checks `fastRank == Mix.rank` across all `4,225` `genStates` and every evaluated edge transition (`7,753,866` checks); verifies `selDiag == selWeightInt` across all `63,374` `(rate, N, w, m)` entries; runs `C1e`'s `stack` and `radii` synthesis across all 33 chosen cells and asserts exact entry-by-entry equality against all `7,608` `valT`, `337` `scalar0`, and `49,698` `rawRad` literals, and all `99` `tgt33` rational readouts.

Registered deterministic output (`docs/reduction/replay.toml`, 7 lines, LF SHA-256 `84e40347e043220547112adce60a0d668f96c970607c4c1e92d0c5acf0fd9323`):

```text
part0_unchosen_retirement: in_closure_files=98 in_closure_bytes=1560719 out_of_closure_broken=9
chosen_33_inventory: cell_files=528 raw_rad_bytes=2568924 scalar_files=5 scalar_bytes=1380559
c1a_width_share_14_loads: u32_step_c_to_f_excl_g_files=98 u32_step_c_to_f_excl_g_bytes=870954 recomputed_equal_layers=112
c1b_j3_51lane_and_fastrank: extra_b_files=99 extra_b_bytes=782573 max_j3_ctop_bits=116 fastrank_checks=7753866 choose_uncached_whnf=235480852738 choose_decl_cached_whnf=938615034
c1c_rounded_eq_and_guard: step_g_files=33 step_g_bytes=1089965 max_step_top_bits=142 max_bank_top_bits=74 max_edge_tot_w_bits=57 wf_reads=53087760->0 step_lane_checks=18441885->0 guard_arrivals=3235617->13566 guard_kd_comparisons=66033
c1d_contracts_and_offers: contracts=1089909->496926 edges=12446550->5285464 shift_ops=90790584->(poly_muls=3636851+small_shifts=69188) offers=376365->89283 offer_kd_comparisons=376365 terms=4572309->3349737 demanded_ratio=496926/573027
c1e_scalar_synthesis: selpair_calls=69291189->seldiag=9987659->shared_cmat=690179 distinct_rate_n=244 seldiag_checked=63374 valt_checked=7608 rad_checked=49698 scalar0_checked=337 literal_rad_plus_valT_bytes=3949483
```

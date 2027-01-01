# Standalone Compact `Low.late` (`lateSum <= 1144`) — `LateStandalone2752`

## 0. Purpose and Reproducibility

`Low.late` (`Physical.lateSum <= 1144`, Census rows `6.3` and `6.3.2`) is the sole remaining step below Stage 4 in `docs/reduction/StepCensus2752.md` and the sole blocker for Milestone C. Previously, `lateSum <= 1144` was discharged only through `Uniform2752LatePort.lateSum2752`, whose transitive import cone pulled `290` private generated table modules (`~520 MB` raw, Measured), violating the `32 MiB` (`33,554,432 B`) venue source gate by more than `15x`. After `neon-2`'s `LateFast` swap (`origin/bramcohen/neon-2-late-swap` @ `c86d81a51b`, via `neon-3-latefast-{c41,c42,c43}`) removed the `59` `Uniform2754LateProduct*` rate-word and row modules (`~497.3 MB` raw), **`231` private modules remained**.

This note gives the complete standalone route reducing those **`231` remaining private modules to `0` private modules** while widening the checked numerical margin under `1144` from `+1.490 uG` (`1,562,223` ticks) to **`+17.509 uG` (`18,359,068` ticks)**:

1. **Exact `231 -> 0` module accounting**:
   - **`130` End modules** (`125` `Alias29End*` + `5` `Uniform2754ChainOrderedProofNativeExtraOut{0,6,12,18,24}`): already replaced by the 3-file verified DP on `origin/bramcohen/neon-3-LateFastEndDP` (`03efc2b27c`, implementing `LateFast2752` `C4+.2`).
   - **`34` dead-import modules** (`32` from the Stage 2 audit plus `2` dead `ChainScalarProof{Rank,Groups}` caches; `14.54 MB` Measured): 100% unused in `Low.late` (`n <= 28`), removed by `11` pure import/header splits with **zero new math** (Section 2.2), simultaneously severing the `> 12 GiB`/child `ChainRepairRow*` high-load closure.
   - **`67` live private modules** (`69` before the `2`-module `ChainScalarProof` dead-import cut; Section 3 gives worked DP/closed-form designs for **all `69`**, so either cutting or replacing `ChainScalarProof{Rank,Groups}` works): replaced by **`8`–`9` compact files** with **zero embedded table literals** (`+22 to +338 KB` raw new Lean minus `-480 to -520 KB` retired public `ChainPrefixProof*` files = **`-145 to -495 KB` net shaken source delta**, Estimated).
2. **Deterministic falsification & replay verifier**: every claim, DP recurrence, bit-exact table reproduction, low-load backward recurrence numerator (`q = 3..6`), tick inequality, and transitive import-cone check (using only files present on `origin/main`) is verified by:
   ```sh
   python3 -I -B docs/reduction/scripts/LateStandalone2752.py
   python3 -I -B tools/replay_notes.py LateStandalone2752
   ```

---

## 1. Exact Formal Statement, 3-Part Tick Identity, and Checked Margins

### 1.1 Exact Formal Target in `FinalAssembly`

In `src/Uniform2752FinalAssembly2752.lean` (`LowInputs.late`), the required theorem is:

```lean
theorem lateSum2752 :
    Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144
```

Its definitional chain already lies inside `FinalAssembly` with `0` private imports:
- `src/Uniform2752LocalFourM1.lean:26`: `def lateSum : ℚ := Edge.late * 10^6`
- `src/Uniform2754OutsideTripleEdgePrice.lean:78`:
  ```lean
  def late : ℚ := ∑ j : Fin 44, if 32 ≤ j.val then smallBill (occurrenceCost (deepAt j.val)) else 0
  ```

### 1.2 Exact 3-Part Tick Decomposition (`1 uG = 2^20 = 1,048,576` ticks)

Scaling by `2^20` ticks per `uG` sets the `1144 uG` target at:
$$\text{batchedLateTicks} = 1144 \cdot 2^{20} = 1{,}199{,}570{,}944\text{ ticks}.$$

By `Uniform2754ChainLateProofDpPooled.pooled_split` (`PooledRows.combined` + `Late.splitCell` + `Late.small` vanishing for `q = i.val + 1 < 3`), across the `12` late dates `j in 32..43`, `3` widths `k in {0, 1, 2}` (`u in {16, 32, 64}`), and `26` active loads `q = i.val + 1 in 3..28`:
$$\text{Physical.lateSum} \cdot 2^{20} = \text{pooled direct} + \text{pooled projected} + \text{pooled incomplete}.$$

| Component | Active Grid | Legacy Checked Ticks (`uG`) | Standalone Checked Ticks (`uG`) | Unrounded Exact Certificate Ticks (`uG`) |
| :--- | :--- | ---: | ---: | ---: |
| `pooled direct` (`q = 3..6`) | `12` `(k, q)` pairs (`j in 32..43` pooled) | `16,334,585` (`15.577874`) | **`6,934`** (`0.006613`) | `6,926.97` (`0.006606`) |
| `pooled direct` (`q = 7..28`) | `66` `(k, q)` pairs (`j in 32..43` pooled) | `706,805,974` (`674.062704`) | **`706,805,974`** (`674.062704`) | `706,805,937.21` (`674.062669`) |
| `pooled direct` subtotal | `78` `(k, q)` pairs | `723,140,559` (capped at `723,609,753` = `690.088037`) | **`706,812,908`** (`674.069317`) | `706,812,864.18` (`674.069275`) |
| `pooled projected` | `447` `(j, k, q)` cells (`32 <= j <= 39`, `q >= 9..11`) | `89,609,654` (`85.458426`) | **`89,609,654`** (`85.458426`) | `89,163,143.98` (`85.032600`) |
| `pooled incomplete` | `66` `(k, q)` pairs (`j in {32, 33}`, `q in 7..28`) | `384,789,314` (`366.963686`) | **`384,789,314`** (`366.963686`) | `384,789,313.57` (`366.963686`) |
| **Total `lateSum * 2^20`** | **`32 <= j <= 43`, `3 <= q <= 28`** | **`1,198,008,721`** (`1,142.510148`) | **`1,181,211,876`** (`1,126.491428`) | **`1,180,765,321.73`** (`1,126.065561`) |
| **Margin below `1144`** | `1,199,570,944` ticks (`1,144.000000 uG`) | **`+1,562,223`** (`+1.489852 uG`, `0.130%`) | **`+18,359,068`** (`+17.508572 uG`, `1.530%`) | **`+18,805,622.27`** (`+17.934439 uG`, `1.568%`) |

*(Note: `LowBalance2752.images2752_low_bill_of_bands` also has `+18.150 uG` additional ledger slack above `L = 1144`, untouched because `lateSum <= 1144` holds directly with `+17.509 uG` internal headroom, and `706,812,908 <= 723,609,753` also satisfies `weightedDirect` drop-in.)*

---

## 2. Exact `231 -> 0` Private Module Audit

### 2.1 Breakdown of the `231` Private Modules on `neon-2-late-swap` (`c86d81a51b`)

Traversing the import graph of `Uniform2752LatePort` on `origin/bramcohen/neon-2-late-swap` (`c86d81a51b`) yields `231` missing private root-namespace modules (`235` total missing imports minus the `4` subfolder modules `ShrincsGolf.Statements`, `ShrincsGolfCandidate.Bgs4.Ext2899.{DetFMBridge2899, R97ProbBase}`, and `VCVio.OracleComp.QueryTracking.QueryBound` already present under `src/ShrincsGolf*` and `src/VCVio*`):

| Category | Private Modules | Raw Size (`tables/EXCLUDED.csv` / Measured) | Disposition |
| :--- | ---: | ---: | :--- |
| **(A) End tables (`Alias29End*` + `NativeExtraOut*`)** | **`130`** (`125` + `5`) | `~11.8 MB` Estimated | **Already eliminated** by 3-file DP on `origin/bramcohen/neon-3-LateFastEndDP` (`03efc2b27c`) |
| **(B1) `ChainCompact*` + `ChainDetailed*` + `Uniform2753Tail`** | **`20`** (`17` + `2` + `1`) | `14,213,949 B` (`14.21 MB`) Measured | **Dead imports** (Group 1 header splits, `0` new math; `19` already cut on `carbon-3-invoice-split` `31bff59a81`) |
| **(B2) Legacy wrappers (`Ticks`, `Switch`, `DpDirectFees`)** | **`3`** | `~21,500 B` Measured/Est. | **Dead imports** (Group 2 header splits, `0` new math) |
| **(B3) High-load `29 <= n <= 73` repair/orbit tables** | **`9`** (`4` + `5`) | `250,021 B` (`0.25 MB`) Measured | **Dead imports** (Group 3 header splits, `0` new math; also severs `> 12 GiB` `ChainRepairRow*`) |
| **(B4 / C6) `ChainScalarProof{Rank, Groups}`** | **`2`** | `69,389 B` (`0.07 MB`) Measured | **Dead imports** (Group 4 2-line import edit, `0` new math; fallback compact formulas also given in §3.6) |
| **(C1) `Uniform2753SidesG01..G28`** | **`28`** | `66,846 B` (`0.07 MB`) Measured | **Compact DP**: `Uniform2752SidesFastDP.lean` (§3.1) |
| **(C2) `ChainPrefixProof` `q = 3..6` deck/trace tables** | **`21`** | `1,100,906 B` (`1.10 MB`) Measured | **Compact DP**: `Uniform2752LateDirectLow.lean` (§3.2); also retires `~180` public `ChainPrefixProof*` files (`~500 KB`) |
| **(C3) `Uniform2754ChainPrefixProofOpenWeighted`** | **`1`** | `5,650 B` Measured | **Compact DP**: `Uniform2752OpenWeightedFastDP.lean` (§3.3) |
| **(C4) `LateExactPrefix*` (`10`) + `ExactWeightedTerminal` (`1`) + `LateWeightedTable{0,1,2,8}` (`4`)** | **`15`** (`119` transitive pure-code exact-fold clones + `4` rank tables) | `~331 KB` pure code + `~40 KB` rank tables (`generators/Uniform2754LateExactPrefix.py`) | **Compact 1-file bundle + DP**: `Uniform2752LateExactPrefixAll.lean` (or `r.lanes <= 28` parameterization) + `Uniform2752LateWeightedRankTables.lean` (§3.4) |
| **(C5) `NativeChart41` (`1`) + `ChainLateProofProfiles` (`1`)** | **`2`** | `29,590 B` (`0.03 MB`) Measured | **Closed-form / DAG DP**: `Uniform2752NativeChart41Fast.lean` + `Uniform2752LateProfilesFastDP.lean` (§3.5) |
| **Total** | **`231`** | — | **`0` private modules remaining** |

### 2.2 The `34` Dead-Import Header Cuts (`0` New Math)

1. **Group 1 (`20` modules: `17` `Uniform2754ChainCompact*`, `2` `Uniform2754ChainDetailed*`, `1` `Uniform2753Tail`)**:
   - Apply `origin/bramcohen/carbon-3-invoice-split` (`31bff59a81`, preserving `neon-2-late-swap`'s `Uniform2752LatePort`), which isolates `batchedTargets` / `batchedLateTicks = 1199570944` from `Uniform2754ChainPhysicalInvoiceFit -> Uniform2754SmallPanelComplete`.
   - In `src/Uniform2753OpenJoin.lean`, drop `import Uniform2753ScalarJoint` (and dead `jointResidual`).
   - In `src/Uniform2753Residual.lean`, drop `import Uniform2753LatePool` (and dead `residualLimit`).
2. **Group 2 (`3` modules: `Uniform2754ChainLateProofTicks`, `Uniform2754ChainLateProofSwitch`, `Uniform2754ChainLateProofDpDirectFees`)**:
   - Split `cell` and `small` (`src/Uniform2754ChainLateProof.lean:9-18`, needing only `Uniform2754OutsideTripleEdgePrice`) away from legacy `bill` (`import Uniform2754ChainLateProofTicks`).
   - Split `Receipt` and `Receipt.valid` (`src/Uniform2754ChainPrefixProofSettlement.lean`) away from dead `settle` (`import Uniform2754ChainLateProofSwitch`).
   - In `src/LateDirectSixBound.lean`, prove `weightedDirect` directly from `src/LateDirectSixFees.lean` + `src/Uniform2754ChainLateProofDpPooled.lean` (inlining `direct_le_charge` without `import Uniform2754ChainLateProofDpDirectFees`).
3. **Group 3 (`9` modules: `Uniform2754ChainRepair{Catalogue, LayoutBins, GapClipPlan, GapTrimPlan}`, `Uniform2754HighSourceOrbitFirstLoad{29,30,41,52,63}`)**:
   - Split `closed`, `partition`, `noTriple` (`src/Uniform2754ChainRepairPhysicalClasses.lean:19-40`, needing only `Uniform2754ChainRepairPhysicalPiece`) away from legacy `settle` (`import Uniform2754ChainRepairGapTrimQuote`). This also severs `ChainRepairRow*` (`> 12 GiB`/child RSS).
   - Split `Coins.Forty.{cut, cut_mem, cut_keys}` (`src/Uniform2754ChainRepairFourJoin.lean:20-55`, needing only `FourCash` + `Transfer`) into a light header imported by `src/Uniform2754ChainOrderedProofFourth.lean`.
   - In `src/Uniform2754ChainRepairOuterLinear.lean`, replace `import Uniform2754ChainRepairFourScope` with `import Uniform2754ChainRepairOuter` + `import Uniform2754ChainRepairGapPhysical`.
   - In `src/Uniform2754HighSourceOrbitFirstMoment.lean`, replace `import Uniform2754HighSourceOrbitFirstAll` with `import Uniform2754HighSourceOrbitFirstWindow`; in `src/Uniform2754HighSourceOrbitFirstPhysical.lean`, split lines `1-94` (`Spot`, `slotsHere`, `slotArea`, `assignSlots`, needing only `OrbitFirstWindow`) away from high-load `constrained (lo : 29 <= n)`.
4. **Group 4 (`2` modules: `Uniform2754ChainScalarProof{Rank, Groups}`)**:
   - External callers (`Coefficient.lean`, `Pruned.lean`, `Reindex.lean`) use only `direct`, `directGood`, `directRealizes`, `physicalFactor`, `wordStep`, `wordNN`, `terminal`, `terminalNN`, `terminalDiff`, `secondStep`, and `table8_nonnegative`—never `physicalEnd` or `exactKernel`.
   - In `src/Uniform2754ChainScalarProofLayout.lean`, replace `import Uniform2754ChainScalarProofEnd` with `import Uniform2754ChainScalarProof` (inlining `xp`, `eg`, `egNN`); in `src/Uniform2754ChainScalarProofExchange.lean`, replace `import Uniform2754ChainScalarProofPhysicalEnd` with `import Uniform2754ChainScalarProofPhysical`.

---

## 3. Worked Mathematical & Lean Designs for All Live Private Modules (`67` + `2` Fallback = `69`)

### 3.1 `Uniform2752SidesFastDP.lean` — Replaces `28` Modules `Uniform2753SidesG01..G28`

- **Contract required by `Uniform2753Sides.lean` and `Uniform2753SideBudget.lean`**:
  For each `g in 1..28`, `Uniform2753Sides.lean` requires two tries `left g, right g : Sides.Trie` such that:
  1. `goodL g : (spec g (g - 1)).Good (left g)` and `goodR g : (spec g g).Good (right g)`, which feed `Spec.step` (`src/Uniform2753SidesCore.lean:155`) to establish `Sides.sides : ∀ g ∈ Icc 1 28, SidePair g (1/134) (Sides.cost g)`;
  2. `SideBudget.collapse` (`src/Uniform2753SideBudget.lean:56`) requires `∑ g ∈ Icc 1 28, simplePrice A g * Sides.cost g ≤ A * (181303504 / 10^22)`.
- **Key observation**: `src/Uniform2753SidesCore.lean:197-212` *already* defines the exact computable DP builder `Spec.rows (s : Spec) : Trie`! The `28` excluded files `Uniform2753SidesG01..G28` merely ran `eval% (spec g gap).rows` at elaboration time and re-checked `sliceOK` per `15,000`-cell slice.
- **Worked Structural + Flat-Array Certificate (`0` `eval%`, `0` table literals)**:
  1. **Direct structural `Good` proof (eliminating `56` kernel `sliceOK` trie traversals!)**:
     Define the pure functional array DP `buildRows (s : Spec) : Array (Array ℕ)` over `r = 1..2047`:
     at step `r`, with `a := s.a r = s.lft r - s.gap`, fold `i` from `a` to `r - 1` accumulating
     $$v(i, a) = \begin{cases} 2^{160} & i = 0, \\ 0 & i > 0 \land a \le s.a(i), \\ \lfloor (s.n(i) \cdot \text{rows}[i][a - s.a(i) - 1] + (2^{64} - 1)) / 2^{64} \rfloor & \text{otherwise}, \end{cases}$$
     and pushing `acc' := acc + v(i, a)`. Store `rows[r]` into a flat depth-11 binary trie `toTrie (rows : Array (Array ℕ)) : Trie` by balanced recursive halving `buildNode (d base : ℕ)` (so `(toTrie rows).find 11 r = (rows[r]!).toList` holds in `11` lines by structural induction on `d = 11`, with **zero** `Trie.insert` overwrite lemmas needed!).
     Then `rowOK_of_loop` proves `(s.rowOK (toTrie rows) r (rows[r]!).toList (s.a r) 0) = true` for every `1 <= r <= 2047` by induction on `i in [a, r)`, giving:
     ```lean
     theorem buildTrie_good (s : Spec) : s.Good (buildTrie s)
     ```
     in `~45` lines of Lean with **zero kernel `sliceOK` evaluation**!
  2. **Single flat-array rational budget check (`2,736,230` DP cells across `56` tries)**:
     By `(toTrie rows).find 11 r = (rows[r]!).toList`, `(spec g gap).val (buildTrie (spec g gap)) y y` equals the `O(1)` `Array` read `valArr rows_g y y`. Define the computable integer numerator function:
     ```lean
     def fastCostNat (g : ℕ) : ℕ :=
       let L := buildRows (spec g (g - 1))
       let R := buildRows (spec g g)
       (List.range (2049 - g)).foldl (fun acc y =>
         acc + valArr (spec g (g - 1)) L y y * valArr (spec g g) R (2048 - g - y) (2048 - g - y)) 0
     ```
     Prove `Sides.cost g = (fastCostNat g : ℚ) / 2^320` structurally from `valArr_eq`, and discharge the single scalar inequality:
     ```lean
     theorem fastSideBudget :
         (List.range' 1 28).foldl (fun acc g => acc + simplePrice 1 g * ((fastCostNat g : ℚ) / 2^320)) 0
           ≤ 181303504 / 10^22 := by decide +kernel
     ```
     Across all `g = 1..28`, the `56` left/right arrays contain **exactly `2,736,230` cells** (`~48,861` cells/trie average) and `56,574` convolution products, running in **`12 to 28 kernel s`** (`~3.4–4.8 KB` source, `0` table literals; optionally split `g = 1..14` and `g = 15..28` across `2` files so each runs in `6–14 kernel s`).

### 3.2 `Uniform2752LateDirectLow.lean` — Replaces `21` Excluded `ChainPrefixProof` `q = 3..6` Tables (and Retires `~180` Public `ChainPrefixProof*` Modules)

- **Why `ChainPrefixProof` was overkill at `q = 3..6`**:
  In `LateDirectSixBound.weightedDirect`, loads `q = i.val + 1 in {3, 4, 5, 6}` were bounded via `(direct_le_charge k i).trans (lo k i h u)`, bounding the *entire* cell `cell p k i` by `12` legacy `ChainPrefixProof` witness decks (`21` excluded modules, `1,100,906 B`, plus `~180` public `ChainPrefixProof*` modules, giving `16,334,585` ticks).
  However, for `q <= 6`:
  - `projected p k i = 0` (`needsProjection` requires `q >= 9`), and
  - `incomplete p k i = 0` (`impossibleSix` for `3 <= q <= 6`),
  so `pooled direct` ONLY needs **`acrossDates direct k i <= (lowTicks k i : ℚ)`** for `i.val + 1 in {3, 4, 5, 6}`!
- **Key mathematical discovery — the entire `LateDirect` tower holds for all `n <= 28`**:
  Inspecting every theorem in the `LateDirect` soundness chain:
  1. `Ordered.Census.satDirect` (`src/Uniform2754ChainLateProofSatDirect.lean:22`): proves `acrossDates direct k i <= directFee k i amount` for **all `i : Fin 28`** (`i.val + 1 <= 28`, **no `7 <= n` hypothesis**);
  2. `Numeric.Prices.invoices_ok` & `canonical_eq` (`src/LateDirectInputs.lean:58`, `src/LateDirectHigh.lean:18`): hold for **all `u, n : ℕ`**;
  3. `Numeric.Diagonal.price_bound`, `pooled_bound`, `kept_bound`, `four_le` (`src/LateDirectSpanBook.lean:17`, `src/LateDirectSumCheck.lean:16-39`) with `Ending.Invoice.Scale.checked` (`src/LateDirectLevelProof.lean:60`) and `Diagonal.terminal_valid` (`src/LateDirectTermTables.lean:14`): prove for **all `n <= 28` and `8 <= b <= 10`** that `directPrices.invoices n b` is bounded componentwise (`PageBelow n`) by the **100% computable `Nat`-only invoice page**:
     ```lean
     def spanInvPage (n b : ℕ) : Page :=
       if 8 ≤ b then
         let T := Bank.Run.Span.prices Bank.Run.Span.terminalLevels.read n b
         let pool4 := fun i k r => Bank.Run.Ends.sum4 (T.other Bank.poolTable b n i k r)
         ⟨fun i age w =>
           let base := pool4 i w.k (w.x + w.y + w.z)
           if Numeric.eligible age w then
             min base (Bank.Run.Ends.sum4 (T.kept Bank.Run.Shared.rates b n i (Lookup.Twin.pack w)))
           else base,
          fun i k => pool4 i k (n - k)⟩
       else zero
     ```
  4. `Numeric.Lookup.step_ok Numeric.Lookup.tables_ok` (`src/LateDirectBankCheck.lean:45`, `src/LateDirectBankVerified.lean:24`) and `result_le_shared` (`src/LateDirectSharedRun.lean:64`): hold for **all `n <= 28`** (`unit 3 = 2^0 = 1`, `unit 4 = 2`, `unit 5 = 2^39`, `unit 6 = 2^77`), **with every query at `n <= 6` satisfying `k + e + l <= 6 <= 10`** so `Lookup.eligible` is identically `true` (never falling back to `Box.family`!).
- **Worked `Array`-Memoized Backward Recurrence for `n in {3, 4, 5, 6}`**:
  For `n <= 6`, a state `(i : Bool, age : ℕ, w : Window)` with `age in 1..3`, `w.k + w.x + w.y + w.z <= n`, and binary tags `tx, ty, tz in {0, 2}` fits in a dense flat index `idx(i, age, w) < 2 * 3 * 7^4 * 8 = 115,248` (or packed simplex rank `< 2 * 3 * 210 * 8 = 10,080`!). Even simpler: memoize each block `b = 10, 9, ..., 1` into a flat `Array ℕ` of size `10,080` (`2 * 3 * 210 * 8` slots) plus `pool : Array ℕ` of size `14` (`2 * 7` slots):
  - `memoPage (n : ℕ) (arr : Array ℕ) (parr : Array ℕ) : Page` reads `arr[encode n i age w]!` when `1 <= age <= 3` and `w` has normalized `{0, 2}` tags (`0` or fallback `step` otherwise), with `PageBelow n P (memoPage n ...)` proved in `20` lines by `Array.getElem!_ofFn`!
  - Notably, blocks `b = 10..2` use `sharedWidth u b = 16`, so the `9`-block suffix `b = 10 -> 2` is computed **once per `n in {3, 4, 5, 6}`** (`4` suffix sweeps total!), and only block `b = 1` + opening `b = 0` (`n + 1 <= 7` terms) branches across `u in {16, 32, 64}`!
- **Exact Verified Numerators & Ticks (`LateStandalone2752.py`)**:
  - `n = 3`: `N = 0xc32f` (`u=16`), `0x60c5f` (`u=32`), `0x3030bf` (`u=64`) -> **`1, 1, 1` ticks** (`966` reachable fine queries);
  - `n = 4`: `N = 0x2e4b839748ebf8f8645885eb5bd92e` (`u=16`), `0xb945de808b6210f6a32846dcab8976` (`u=32`), `0x33cb163448279d857a0b99761a9e11e` (`u=64`) -> **`25, 2, 1` ticks** (`2,574` reachable fine queries);
  - `n = 5`: `N = 0x841a2a240c55756b07e5e53fc5cf9988000000000` (`u=16`), `0x4078c84dd5d91efeef5b81da04ab207f0000000000` (`u=32`), `0x237dcb2271f1dc7ba77aedebd90d361a48000000000` (`u=64`) -> **`567, 32, 1` ticks** (`5,636` reachable fine queries);
  - `n = 6`: `N = 0xcd6ccb8ec536afd8c0907abcffeca95240000000000000000000` (`u=16`), `0xc499b54ff4ed5fc747b9371a07a6a7bb280000000000000000000` (`u=32`), `0xd5bc07aceacbe3f9166fdaec38346b14794000000000000000000` (`u=64`) -> **`5,940, 360, 3` ticks** (`12,312` reachable fine queries).
  - **Total `q = 3..6` ticks = `6,934` ticks** (vs `16,334,585`), giving `pooled direct <= 706,812,908 <= 723,609,753` in **`4 to 12 kernel s`** (`~3.8–5.2 KB` across `1` or `2` modules: `Uniform2752LateDirectLow.lean` + optional split `Uniform2752LateDirectLow6.lean` so each `decide +kernel` runs in `<= 6 kernel s`).

### 3.3 `Uniform2752OpenWeightedFastDP.lean` — Replaces `Uniform2754ChainPrefixProofOpenWeighted`

- **Contract required by `src/Uniform2754ChainPrefixProofOpenWeightedTrail.lean`**:
  In namespace `...OrbitLimits.Suffix.AnyCut.GapEdges.Weighted`:
  1. `steps : ℤ → ℕ` satisfying `steps 0 = 0`;
  2. `hop (i : ℕ) (l r : ℤ) : Prop := let a := max 0 (l - 6); ∀ d < (r - a).toNat, steps r ≤ steps (a + d) + (if i = 10 then 1 else 2)` (with `Decidable` instance);
  3. `bothHops : ∀ i < 11, ∀ x ≤ (2^i : ℕ), hop i (Cover.L 11 i x) (Cover.R 11 i x) ∧ hop i (2048 - Cover.R 11 i x) (2048 - Cover.L 11 i x)`;
  4. `endCost : ∀ g : ℕ, g ≤ 6 → 0 < g → ∀ y ≤ 2048 - g, 16 ≤ steps y + steps (2048 - (y : ℤ) - g)`.
- **Worked 25-line Runtime Shortest-Path DP (`0` table bytes)**:
  Precompute the list of directed tile edges `(l, r, w)` for `i < 11, x <= 2^i` (both `(Cover.L 11 i x, Cover.R 11 i x, if i = 10 then 1 else 2)` and reflected `(2048 - Cover.R 11 i x, 2048 - Cover.L 11 i x, if i = 10 then 1 else 2)` with `l < r`, bucketed by right endpoint `r in 1..2048`: at most `22` incident tiles per `r`!).
  Compute `stepsArr : Array ℕ` of length `2049` with `stepsArr[0] = 0` and for `r = 1..2048`:
  $$S[r] = \min_{(l, r, w),\; u \in [\max(0, l-6),\, r)} (S[u] + w).$$
  Define `steps (z : ℤ) : ℕ := stepsArr.getD z.toNat 0`. At `r = 2048`, `S[2048] = 4` while on interior cuts `min_{1 <= g <= 6, y <= 2048-g} (S[y] + S[2048 - y - g]) = 16`! Both `bothHops` (`4,116` tile checks) and `endCost` (`12,273` pair checks) pass by `decide +kernel` in **`< 1.5 kernel s`** (`~1.6 KB` source).

### 3.4 `Uniform2752LateExactPrefixAll.lean` + `Uniform2752LateWeightedRankTables.lean` — Replaces `15` Generated Projected-Branch Modules

- **Why these `15` top-level imports were excluded**:
  `generators/Uniform2754LateExactPrefix.py` (`131` lines on `origin/main`) mechanically produces:
  1. **`119` missing pure-code exact-fold modules** (`120` total minus `src/Uniform2754LateExactPrefixFold.lean` already in `src/`, totaling **`330,632 B` raw, `0` tables**, behind the `11` directly-imported `Uniform2754LateExact*` names) by cloning the fold-dependent `src/Uniform2754LatePrefix*.lean` modules into namespace `Prefix.Exact` while changing **only two expressions**:
     - `State.stale`: `if s.group = 7 then r.lanes else 2 * s.group` -> `s.group`,
     - `reset.group`: `if r.grouped then min 7 ((s.count - s.busy + 1) / 2) else 7` -> `s.count - s.busy`.
     Emitting `119` separate files would needlessly consume `+119 / 1,000` venue file entries. Instead, there are **two clean `+1`-file ways**:
     - **Option 3.4a (Recommended zero-risk 1-file bundle `src/Uniform2752LateExactPrefixAll.lean`, `+1` file entry, `~315 KB` raw / `~190 KB` minsyntax, `0` tables, `8–15 kernel s`)**: run `generators/Uniform2754LateExactPrefix.py` in topological order across the `119` missing modules, hoist external `import`s (plus `import Uniform2754LateExactPrefixFold`) to the file header, drop internal `import Uniform2754LateExact*` lines, concatenate the `119` pure-code bodies into `src/Uniform2752LateExactPrefixAll.lean`, and point the `11` non-`Fold` `import Uniform2754LateExact*` lines in `src/Uniform2754LateWeighted*.lean` at `import Uniform2752LateExactPrefixAll`. This touches **zero** lines of `src/Uniform2754LatePrefix*` or `IncompleteD1*`.
     - **Option 3.4b (Optional 310 KB golf via `r.lanes <= 28` branch, `+1` thin alias file `~4–6 KB` raw, `2–4 kernel s`)**: every non-`Low.late` caller of `LatePrefix*` (`Uniform2752PrefixFoldMoments` and `Uniform2754IncompleteD1*`) runs exclusively on heavy loads `r.lanes >= 29`. Branching `State.reset`, `State.total`, and `State.stale` on `if r.lanes <= 28 then ... else ...` in `LatePrefix{Fold,Slots,Reset}` (plus updating the 1-line `generalize` in `src/Uniform2754IncompleteD1YoungSlots.lean:24`) unifies both folds with `+1` thin `Prefix.Exact` alias header.
  2. **`4` rank-histogram modules `Uniform2754LateWeightedTable{0,1,2,8}`**:
     In `src/Uniform2754LateWeightedMoments{0,1,2,8}.lean`, each module imports ONLY `table{b} : List Target` and `checked{b} : checkTable {b} table{b} = true` (`b in {0, 1, 2, 8}` corresponding to `(Alias29Alphabet.top, 255)`, `(second, 255)`, `(middle, 1445)`, `(last, 2025)`).
- **Worked Runtime Rank-Histogram Builder `Uniform2752LateWeightedRankTables.lean` (`~2.5 KB`, `0` table literals)**:
  In Lean, extract the contiguous 16-bit word runs `(z, copies)` of `(word, len)` in one `O(len)` pass (`134`, `180`, `375`, and `315` runs respectively for `b = 0, 1, 2, 8`!), accumulate the `16`-entry 4-nibble comparison histogram `hist[bits] += count` across the run pairs (`bits = ∑_{t=0}^3 [nibble_t(w) < nibble_t(z)] · 2^t`), apply the 4-bit upward SOS/zeta transform (`for bit in [1,2,4,8], for mask in 0..15: if mask &&& bit = 0 then hist[mask] += hist[mask ||| bit]`), pack `∑_{m=0}^{15} hist[m] <<< (16*m)`, and emit `List Target`.
  Then:
  ```lean
  def table0 : List Target := buildRankTable Alias29.alphabet_top 255 -- Alias29Alphabet.top
  theorem checked0 : checkTable 0 table0 = true := by decide +kernel
  ```
  (and similarly `checked1`, `checked2`, `checked8` in the single file `Uniform2752LateWeightedRankTables.lean`, imported by `Moments{0,1,2,8}.lean`) verifies all 4 alphabets in **`3 to 8 kernel s`** (`~2.5 KB` source, replacing `4` table files).

### 3.5 `Uniform2752NativeChart41Fast.lean` & `Uniform2752LateProfilesFastDP.lean` — Replaces `NativeChart41` and `ChainLateProofProfiles`

1. **`Uniform2752NativeChart41Fast.lean` (`~1.8 KB`, `< 2 kernel s`)**:
   - **Callers**: `src/Uniform2754ChainOrderedProofNativeCompiled.lean` (`chart41 : ℕ → ℕ → ℕ → ℕ` and `audit41 : Audited 40 chart41`) and `src/LateDirectLevelProof.lean:41` (`check40 : Rows.Bound 40 (terminalLevels.read 40)` via `final_audit (p := 40) chart41 rfl`).
   - **Closed-form integer ceiling**: At date `p = 40` (`t = 41`), `degrees 40 = Icc 3 17` (`15` degrees) and `a + r <= 4` (`15` pairs), so `chart41` has only **`15 * 15 = 225` nonzero entries**! Moreover, `src/Uniform2754ChainOrderedProofNativeEager.lean` (already public in `src/`) computes the exact moments `gather 40 d` (`lowEq 40 d`, `highEq 40 d`) and `Close.countPay a r` (`due 40 a r`) is a fixed rational with known integer denominator. Precomputing those `225` integer ceiling entries into a flat `Array ℕ` `chart41Arr` at runtime via exact integer ceiling division `(num + den - 1) / den`:
     - Makes `LateDirectLevelProof.check40` evaluate `225` `Array` lookups in **`< 0.5 kernel s`**;
     - Proves `audit41 : Audited 40 chart41` via `lateEq 40` + `lowEq 40` + `highEq 40` + `gatherEq` + `decide +kernel` over the `15` degrees `d in 3..17` in **`< 1.5 kernel s`** (`0` hex literals).
2. **`Uniform2752LateProfilesFastDP.lean` (`~2.0 KB`, `< 2 kernel s`)**:
   - **Callers**: `src/Uniform2754ChainLateProofMoment.lean`, `DpTable.lean`, `DpCheck.lean`, `DpPackedCheck.lean`, `Uniform2753WideMoments.lean`, `Uniform2754HighEndpointSpanTen.lean` (`degree h m`, `sizes n h c`, `shapeCount h m`, and `shapeBound h m (lo : 2 ≤ h) (hh : h ≤ 11) (hm : m ≤ 30) : (templates h m).card ≤ shapeCount h m`, plus concrete kernel evaluations of `shapeCount h m` inside `packedTest` and `shapeTen`).
   - **Worked DAG DP (`0` table bytes)**: Generalize `src/Uniform2754WorkerClassEightWideSound.lean` + `Bridge.lean` (which already proves `shapeCount_eq` and `shapeBound` for `h = 11, m <= 79`!) to arbitrary `h in 2..11, m <= 30`:
     - Define `degree (h m : ℕ) : ℕ := if h = 11 ∧ 12 ≤ m then m - 2 else m` and `sizes (n h : ℕ) (c : Fin 9) := (Icc 3 (n + 2)).filter (fun m => classOf m = c ∧ degree h m ≤ n)` (`tableDegree_eq` and `tableSizes_eq` hold by `rfl`!).
     - Compute `shapeArr : Array (Array ℕ)` (`12 x 31` = `372` integers!) by running the bottom-up interval DP over reachable tile intervals `(l, r)` for each `h in 2..11` (across all `h in 2..11`, there are only `∑_{h=2}^{11} (3 · 2^h - 2) = 12,260` `(h, l, r)` states total, or via `ChainLateProofGraph.sound` on the runtime-built topological DAG of `<= 2,049` reachable `(l, r)` pairs per `h`!).
     - `shapeCount h m := (shapeArr.getD h #[]).getD m 0` evaluates in `O(1)` inside `packedTest` and `shapeTen`, while `Graph.sound` + `monotone` + `includeRoutes` (exactly as in `WorkerClassEightWideBridge.lean:18-26`) proves `shapeBound h m lo hh hm` in **`< 2 kernel s`** with **`0` table bytes**.

### 3.6 Fallback Closed-Form / Runtime-Grouping Modules for `ChainScalarProof{Rank, Groups}` (If Not Cut via Group 4)

Group 4 (§2.2) eliminates `Uniform2754ChainScalarProofRank` and `Uniform2754ChainScalarProofGroups` in `2` lines with `0` new proofs. For completeness (so all `69` Stage 2 modules have explicit constructive replacements even without Group 4):
- **`Rank` (`~1.0 KB`, `< 1.5 kernel s`)**: `src/Uniform2754ChainScalarProofMasks.lean` requires only `fr t m := (moments t >>> (12 * m)) % 4096`, `zeta`, and `moments_eq (t < 315)`. Defining `momentsArr : Array ℕ` of size `315` from `Alias29Alphabet.last` (`315` runs) via the 4-bit SOS transform proves `moments_eq` by `decide +kernel` in `< 1.5 kernel s`.
- **`Groups` (`~2.4 KB`, `< 4 kernel s`)**: `src/Uniform2754ChainScalarProofJoin.lean` requires `raw_eq (k j : ℕ) (h : k + j ≤ 10) : ∑ r ∈ range 5040, sample r k j = (packed k j : ℤ)` and `coeff k j i := (packed k j >>> (224 * i)) % 2^224`. Grouping the `5,040` pairs `(t < 315, m < 16)` by `(C t m, A t m)` at runtime into an `Array` of `1,943` buckets and evaluating `packed k j` on that `1,943`-bucket array proves `raw_eq` and `complete` (`66` `(k, j)` pairs) in `< 4 kernel s` with `0` hex literals.

---

## 4. Lean Module Wiring Plan & Resource Estimates (Bytes, Kernel Seconds, `20 MB/s` Peak RAM)

### 4.1 Modules to Write (on top of `neon-2-late-swap` + `neon-3-LateFastEndDP` + §2.2 Dead-Import Cuts)

| New / Updated Module | Replaces (`231 -> 0`) | Estimated Raw Bytes | Estimated Kernel Seconds | Peak Single-Child RAM (`~0.65 GiB` base + `20 MB/s`) |
| :--- | :--- | ---: | ---: | ---: |
| `src/Uniform2752SidesFastDP.lean` (+ optional `G15_28` split) | `28` `Uniform2753SidesG01..G28` (`66,846 B` Measured) | `3,200 – 4,800 B` (`1–2` files) | `12 – 28 s` (`6–14 s` / file) | `0.78 – 0.95 GiB` |
| `src/Uniform2752LateDirectLow.lean` (+ optional `Low6` split) | `21` `ChainPrefixProof` `q=3..6` tables (`1,100,906 B` Measured) + retires `~180` public `ChainPrefixProof*` (`~500 KB`) | `3,400 – 5,200 B` (`1–2` files) | `4 – 12 s` (`<= 6 s` / file) | `0.75 – 0.85 GiB` |
| `src/Uniform2752OpenWeightedFastDP.lean` | `1` `ChainPrefixProofOpenWeighted` (`5,650 B` Measured) | `1,400 – 2,000 B` | `1 – 2 s` | `0.68 – 0.72 GiB` |
| `src/Uniform2752LateWeightedRankTables.lean` | `4` `LateWeightedTable{0,1,2,8}` | `2,200 – 3,000 B` | `3 – 8 s` | `0.72 – 0.82 GiB` |
| `src/Uniform2752LateExactPrefixAll.lean` (`+1` file bundle, or `~5 KB` Option 3.4b alias) | `11` top-level / `119` transitive `LateExact*` (`330,632 B` across `119` files, `0` tables) | `305,000 – 325,000 B` raw (`~185 – 200 KB` packed; or `4,000 – 6,000 B` via 3.4b) | `8 – 15 s` (`2 – 4 s` via 3.4b) | `0.80 – 0.95 GiB` |
| `src/Uniform2752NativeChart41Fast.lean` | `1` `ChainOrderedProofNativeChart41` (`21,941 B` Measured) | `1,500 – 2,200 B` | `1 – 2 s` | `0.68 – 0.72 GiB` |
| `src/Uniform2752LateProfilesFastDP.lean` | `1` `ChainLateProofProfiles` (`7,649 B` Measured) | `1,800 – 2,600 B` | `1 – 3 s` | `0.68 – 0.74 GiB` |
| `src/Uniform2752LateStandalone.lean` (replaces `Uniform2752LatePort`) | Top-level `lateSum2752 : Physical.lateSum <= 1144` (`1,181,211,876 <= 1,199,570,944` ticks) | `1,200 – 1,800 B` | `1 – 2 s` | `0.68 – 0.72 GiB` |
| **Subtotal (`8`–`10` New Standalone Files)** | **All `231` remaining private modules -> `0`** | **`+21,000 to +343,000 B` raw Estimated** (`+15 to +218 KB` packed) | **`+31 to +72 kernel s` Estimated** (`+18 to +40 wall s` on 2 cores) | **`0.75 – 0.95 GiB`/child (`1.5 – 1.9 GiB` 2-worker) Estimated** |
| **Full `Low.late` (`6.3`) Closure Delta** (incl. public `LateDirectReady7..28`, `DpSharedRows`, `ShareR*`, minus shaken `ChainPrefixProof*`) | Discharges `LowInputs.late` in `Uniform2752FinalAssembly2752` with `0` private modules | **`-145,000 to -495,000 B` net shaken raw delta Estimated** (`-15.77 MB` private tables Measured) | **`+105 to +235 kernel s` Estimated** (`+55 to +130 wall s` on 2 cores vs `+6,000 s` placeholder) | **`1.0 – 1.6 GiB`/child (`2.0 – 3.2 GiB` 2-worker, `< 24 GiB`) Estimated** |

---

## 5. Step Census Impact (`docs/reduction/StepCensus2752.md`)

- **`6.3` (`Physical.lateSum <= 1144`, `Low.late`)**: advances `Stage 2 -> 3` (paper argument + deterministic replay falsifier complete; ready for neon Lean wiring -> Stage 4/5); checked time estimate drops from `+6,000 s` placeholder to **`+55 to +130 wall s` (`+105 to +235 kernel s`) Estimated**.
- **`6.3.2` (Compact `Low.late` route — sole Milestone C blocker)**: advances **`Stage 2 -> 3`**, decomposing into ready-to-wire Stage 3 leaf items:
  - `6.3.2.1`: `LateProductFastDP` + `FastEndDP2752` (`59` `LateProduct*` + `130` `End*` private modules cut — already in Lean on `neon-2-late-swap` + `neon-3-LateFastEndDP`);
  - `6.3.2.2`: `34` dead-import surgical cuts (`20` `ChainCompact*`/`Detailed*`/`Tail` + `3` `Ticks`/`Switch`/`DpDirectFees` + `9` high-load `ChainRepair`/`OrbitFirstLoad` + `2` `ChainScalarProof{Rank,Groups}`, `0` new math — handed to `neon-2`);
  - `6.3.2.3`: `Uniform2752SidesFastDP` (`28` `Uniform2753SidesG01..G28` -> `1`–`2` DP files, `2,736,230` cells across `56` tries);
  - `6.3.2.4`: `Uniform2752LateDirectLow` + `Uniform2752OpenWeightedFastDP` (`22` `ChainPrefixProof` modules -> `2`–`3` DP files; `q = 3..6` ticks `16,334,585 -> 6,934`, margin `1.490 -> 17.509 uG`);
  - `6.3.2.5`: `Uniform2752LateExactPrefixAll` + `Uniform2752LateWeightedRankTables` (`15` top-level / `123` transitive projected-branch modules -> `2` files, `0` tables);
  - `6.3.2.6`: `Uniform2752NativeChart41Fast` + `Uniform2752LateProfilesFastDP` + `Uniform2752LateStandalone` (`2` micro-caches + top-level `lateSum <= 1144` assembly).
- **`6.3.1` / `6.3.1.*` (private-table `Uniform2752LatePort` route)**: struck off-route (`0` private tables needed).

# Compacting dense literal tables inside the `8,963`-module 2,752 base closure (`B6`)

Base revision: `origin/main` at `6f317597abad5539799c1c307fd4865c3c146766`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B6`**.
Integration baseline: `Uniform2752FinalAssembly2752` at `a57edc065863c92784bacaa77ebf463b27a0b992` (`8,963` modules, `53,961,727` B raw) and minification pilot `bramcohen/minify-test-1231` at `f9d2b4ebb5` (`27,453,925` B excl. `import` lines).
Verification script: `docs/reduction/scripts/BaseTableCompaction2752.py` (registered in `docs/reduction/replay.toml`).

---

## 1. Motivation: why tables inside the `53.96` MB base dominate post-minification bytes

While `B1` (`HeavyRetainedCompression2752.md`) and `B2` (`LateDirectDecouple2752.md`) cut the large open supplier subgraphs outside the `8,963`-module `Uniform2752FinalAssembly2752` base (`a57edc0658`), comparing `a57edc0658` against `bramcohen/minify-test-1231` (`f9d2b4ebb5`) reveals where the surviving bytes inside the base itself actually live:

* Across `6,946` non-table proof and shared modules in `a57edc0658` (`29.19` MB raw), `dead3` + layout minification (`B3a`) already shrinks source bytes to `0.308×` (`8.98` MB).
* By contrast, **`14,862,659` B (`54.1%` of the entire `27.45` MB `f9d2b4ebb5` tree)** sits in `Uniform2752FinalPProduct*` (`13,833,595` B across `888` modules, `0.93×–1.19×` of raw) and `Alias29CachedRows` + `Alias29*Eval*` (`1,029,064` B in `Alias29CachedRows` alone, `1.000×` untouched by `B3a`, plus `983,892` B raw in its `142` `Alias29*Eval*` leaf modules) — before counting `4.96` MB of new dense `Uniform2754RimArithmetic*` hex/certificate modules added on `a57edc0658`.

Every compaction below has **`0.000` $\mu\text{G}$ mathematical shift** and preserves all public theorem statements, numeric constants, and kernel verification obligations.

> **Ownership boundary (`ProductRedesign2752` / `Alias29CheckFast2752`):**
> * **`FinalPProduct` (`B6-1`, `B6-3`, `B6-4`) has single owner `carbon-1`** under `ProductRedesign2752.md` (`C1e` / `C1d`). Those measurements and `BaseTableCompaction2752.py` checks (`40/40` cells = `75,648/75,648` bit-identical radii, `0` external callers for `radBank*_eq` across `37` `StepG` + `2` `StepC` files, and `6/6` bit-identical `kt0..kt5` `KeyTree` reconstruction from `6,831` keys) are handed off to `carbon-1` and **booked at `0` B in `carbon-3`'s separate ledger** (§4) so zero bytes are double-counted.
> * **`carbon-3` owns `B6-2` (`Alias29CachedRows` + `142` `Alias29*Eval*` modules, `2,012,966` B) and `B6-5` (`16` `Uniform2754RimArithmetic*` table/dead modules on `a57edc0658`, `4,973,724` B):** both are **100% file- and byte-disjoint** from `carbon-1`'s `ProductRedesign2752` (`C1`) and `Alias29CheckFast2752` (`C3`, `19b3a91137`, which touches only `Alias29CheckFast.lean` and the `220` downstream `Alias29Check01..28*` modules consuming `FastRows.known.read` / `FastRows.readRows`).

---

## 2. Four verified compactions on `origin/main` (`7,421,380` B raw $\to$ `-6.25` to `-6.50` MB saved)

### 2.1 `B6-1` — Constructive `eval%` backward scalar/radius DP across `40` `FinalPProductCell*Defs` modules + pruning `39` dead `radBank*_eq` blocks (**`-2.98` to `-3.08` MB raw on `origin/main`; `-4.38` to `-4.58` MB on `a57edc0658`**)

Across the `40` `src/Uniform2752FinalPProductCell{q}_{u}Defs.lean` files on `origin/main` (**`3,552,323` B raw measured**; **`3,405,033` B** in `f9d2b4ebb5` post-`B3a`), **`2,989,886` B (`84.2%`)** consists of nested 3-level `match j / k / m` `0x...` hex trees `rawRad{q}_{u}` (`radLeaf`, `buildRadBank`, `radSub_0..15`, `radBank`) and `scalar0_{q}_{u}`.

`BaseTableCompaction2752.py` runs `Uniform2754WorkerThreeProductScalar.scalar(q, u, survivors)` against all `40` `Cell*Defs.lean` files on `origin/main` and verifies two exact invariants:

1. **100% deterministic match (`40 / 40` files, `75,648 / 75,648` radii, `0` missing radii, `0` overrides):**
   * Every `valT_{q}_{u}`, `scalar0_{q}_{u}`, and `rawRad{q}_{u}` value across all `40` cells equals the exact 11-step backward ceiling DP from `fullLow` (`Uniform2752FinalPProductFullLowDefs`) and `Uniform2754.ChainGuard.seed`:
     * $T_{11}(k') = \mathrm{ChainGuard.seed}\;k'\;(q - k')$,
     * $T_j(k') = \lceil (\sum_i (\max_{0 \le w \le q - k'} C_{w,i}) \cdot T_{j+1}(i)) / \mathrm{bden} \rceil$ for $j = 10, \dots, 0$, with $\mathrm{scalar0}_{q,u}(k') = T_0(k')$ for $k' \ge 9$,
     * $\mathrm{rawRad}_{q,u}(j, k', m) = \lceil (\sum_i Y_{j,k',m,i} \cdot T_{j+1}(i)) / \mathrm{den} \rceil$.
2. **`radBank{q}_{u}_eq` and `buildRadBank{q}_{u}` have `0` external callers anywhere in `src/`:**
   * `BaseTableCompaction2752.py` scans every `.lean` file in `src/` and verifies that `radBank{q}_{u}_eq` and `buildRadBank{q}_{u}` appear **only** in their own declarations (`#print axioms`) inside the `37` `Cell*StepG.lean` files (`q ≥ 9`) and `2` `StepC.lean` files (`Cell7_16StepC.lean:224`, `Cell8_16StepC.lean:296`), totaling **`85,638` B measured** of dead lines (`624` dead `decide +kernel` sub-bank checks). *(Note: `gBankQ{q}_eq` in `StepG.lean` IS used by `Data.lean` and remains untouched.)*
   * **Why no obligation weakens:** In `Cell{q}_{u}Defs.lean`, `rad{q}_{u}` is defined directly from `radBank{q}_{u}.get`. Kernel soundness is enforced from both sides on `radBank{q}_{u}` and `scalar0_{q}_{u}`: `StepA..StepF` verify `bank10..bank0` against `rad{q}_{u}` by `decide +kernel`, and `ProductScalar{q}_{u}Cuts2752.lean` (on `a57edc0658` for `q ≥ 9`; `SmallCertified` for `q ≤ 8`) verifies `checkCellScalar fullLow q u valT_{q}_{u} scalar0_{q}_{u} rad{q}_{u} = true` by `decide +kernel`.
* **Replacement & savings:**
  * Add `~70` lines (`~2.4` KB) to `src/Uniform2752FinalPProductScalarV2.lean` implementing computable `computeCellValT fullLow q u` and `computeCellRadBank fullLow q u`, materialize `radBank{q}_{u}` and `scalar0_{q}_{u}` via `eval%` in each `Cell{q}_{u}Defs.lean` (keeping all `562,437` B of imports, `quota{q}_{u}`, `bank11..0`, `V`, `Oe`, `O`, `G`, `L` intact $\to$ **`580,037` B** = `560–630` KB **estimated**), and delete the **`85,638` B measured** dead `radSub_eq`/`radBank_eq` lines in the `39` `StepG`/`StepC` files.
  * **On `origin/main`:** saves **`2.92 – 2.99` MB estimated net** on `Cell*Defs` + **`85,638` B (`0.09` MB) measured** on `StepG`/`StepC` = **`3.01 – 3.08` MB raw** (`~2.90 – 3.00` MB post-`B3a`), `0` s added kernel replay (faster `StepG`/`StepC` replay).
  * **Additional saving on `a57edc0658` (`ProductScalar*Cuts2752Table`):** `a57edc0658` adds `91` `ProductScalar*Cuts2752*` files (`1,638,598` B raw excl. `ScalarV2.lean`) storing `valT_{q}_{u}` as unrolled `if natLeBool` `0x...` hex trees; materializing `valT_{q}_{u}` from the same `eval% computeCellValT` saves an additional **`1.40 – 1.50` MB raw (estimated net)** while keeping all `checkBlockStep`, `root_ok`, and `rad_ok` `decide +kernel` proofs unchanged.

---

### 2.2 `B6-2` — Inverting `Alias29CachedRows` + `142` `Alias29*Eval*` modules via `eval% Cache.build` (**`-1.98` to `-1.99` MB raw, estimated net from `2,012,966` B measured**)

On `origin/main`, `src/Alias29CachedRows.lean` (`1,029,074` B; `1,029,064` B in `f9d2b4ebb5` — `1.000×` untouched by `B3a`) plus its `142` imported `src/Alias29Eval*.lean` and `src/Alias29MEval*.lean` modules (`983,892` B) total **`2,012,966` B (`143` files)**. `BaseTableCompaction2752.py` verifies three exact structural facts on `origin/main`:

1. `src/Alias29CachedRows.lean` is the **sole importer** of all `142` `Alias29Eval*` and `Alias29MEval*` modules across the entire `src/` tree; external consumers call `FastRows.known.read` directly (`src/Alias29IntegerBase.lean:26, 28` and `src/Alias29ReadBlock.lean:28, 30`) and rewrite by `FastRows.readRows (q : Query) : known.read q = q.compute` (`src/Alias29ReadBlock.lean:36, 49`). Both `known : Cache` and `readRows` are preserved unchanged in type and contract.
2. `Alias29CachedRows.lean` contains **`978`** `.entry ⟨mark, b, s, m, k, a, c⟩ v` leaves in strictly ascending order of `Query.index`.
3. Those `978` sparse ~900-digit hex values (`913,244` B in `Alias29CachedRows.lean`) are **pasted a second time** across the `142` `Alias29*Eval*` files (`978 / 978` exact integer match verified by `BaseTableCompaction2752.py`), solely because `Alias29CachedRows` imported `Alias29*Eval*` rather than the check modules importing the `Cache` definitions.

* **Replacement (`22 – 38` KB estimated across `43` files, `0` hex literals):**
  1. Add boolean subtree validation `Cache.validB : Cache → Bool` (`theorem valid_of_validB : c.validB = true → c.valid`) to `src/Alias29Cache.lean`.
  2. Create `src/Alias29CachedDefs.lean` (`14 – 22` KB **estimated**) defining `tab0..tab960 : Cache` and `known : Cache` via `eval%` from just the `978` sorted 7-tuples `(mark, b, s, m, k, a, c)` (**zero** hex literals, precomputing the `4` `b ∈ {0, 1, 2, 8}` count/difference grids once in `Id.run` so elaboration finishes quickly, and setting `.fork cut l r` at `cut = minIndex(r)` so every `known.read q` routes to its cached `.entry q v` leaf in `O(\log N)` comparisons).
  3. Replace the `142` `Alias29*Eval*` modules with `41` small worker modules (`Alias29CachedCheck00..40.lean`, `6 – 12` KB **estimated** total, `set_option Elab.async false`, preserving `maxHeartbeats 90000000`, `maxRecDepth 32000`, `exponentiation.threshold 1300000` from `src/Alias29Eval0200.lean:3–5` and checking `≤ 6`-leaf subtrees per `decide +kernel` declaration so per-declaration kernel work is no larger than `Alias29Eval0200`), and assemble `validRows : known.valid` and `readRows` in `src/Alias29CachedRows.lean` (`~1.5` KB).
* **Disjointness from `carbon-1`'s `Alias29CheckFast2752` (`C3`, `19b3a91137`) & soundness contract:**
  * `C3` modifies only downstream `Alias29Check01..28*` stage verifiers (`220` files, `880,082` B) and adds `Alias29CheckFast.lean`, calling `FastRows.known.read` / `FastRows.readRows` via `Alias29IntegerBase` and `Alias29ReadBlock` (`0` files in common with `Alias29Cache`, `Alias29CachedRows`, or the `142` `Alias29*Eval*` files).
  * Soundness of `readRows` (`Cache.correct`, `src/Alias29Cache.lean:26`) depends **only** on `known.valid` (`k.compute = v` at every `.entry k v` leaf), independent of `.fork` cutpoints, while sorted `Query.index` + `cut = minIndex(r)` preserves `O(\log N)` cache-hit lookup for every `known.read q` evaluation in downstream `Alias29Check*`. Like the existing `Alias29CachedRows`, `eval%` materializes `tab0..tab960` and `known` as literal `Cache` trees in `.olean` while eliminating the `142` duplicate `Alias29*Eval*` hex modules.
* **Net saving (`carbon-3` owned — implemented on `bramcohen/carbon-3-b6-cached-rows` @ `9d8f6ac8ec210e90016c39a41a32719819a1dd24`):** **`-1,968,492` B (`-1.968` MB raw, measured: `2,012,966` B across `143` files $\to$ `44,474` B across `43` files, leaving `src/Alias29Cache.lean` untouched)** (`-1.93` to `-1.95` MB post-`B3a` estimated), **`-100` file entries (measured)**, replay time delta **being measured in the VM** (`978` `k.compute = v` kernel checks preserved at `≤ 6` leaves per `decide +kernel` declaration; existing `Eval` modules set `maxHeartbeats 90000000`).

---

### 2.3 `B6-3` — Constructive `eval%` `KeyTree` builder in `Uniform2752FinalPProductFullLowDefs.lean` (**`-1.08` to `-1.10` MB raw, estimated net from `1,107,684` B measured**)

On `origin/main` (and `f9d2b4ebb5`), `src/Uniform2752FinalPProductFullLowDefs.lean` occupies **`1,107,684` B (`20,559` lines)**, of which `~1,105,000` B is six balanced binary lookup trees `kt0..kt5 : KeyTree` (`10,240` `.leaf a b c d` tuples and `10,234` `.node split l r` nodes = `20,474` AST nodes).

`BaseTableCompaction2752.py` parses all six `KeyTree`s on `origin/main` and verifies **`6 / 6` bit-for-bit exact AST reconstruction**:

* Each `kt{s}` (`depths = [9, 9, 10, 11, 12, 11]`, `total_leaves = 10,240`) is uniquely determined by the **`6,831`** distinct 72-bit keys `code % 2^72` (`325 + 508 + 694 + 1,079 + 2,282 + 1,943`) appearing in the non-zero 96-bit slots of `Uniform2754.Small.Packed.Dense.S0..S5.data`, sorted ascending, padded to `2^depth` with dummy leaves `(.leaf (2^72 + idx) 0 0 0)`, and recursively bisected with `split = minKey(r)`.
* **Why no obligation weakens:** `src/Uniform2752FinalPProductFullLowShape0..5.lean` already kernel-verifies `KeyTree.wf depth kt{s} = true`, `col{s}.1 = true`, and `checkCenterRow768 depth kt{s} col{s}.2 fullLow s k = true` (`by decide +kernel`) for every `s < 6` and `k < 29`.
* **Replacement & saving:**
  * On `a57edc0658` (where `src/ShrinkSmallPlane2752.lean` already provides computable `Dense.S0..S5.data` over $L^4 \le 10{,}000$ grid points), `def kt{s} : KeyTree := eval% buildKeyTreeFromPlane depth L Dense.S{s}.data` reconstructs `kt0..kt5` in `< 0.05` s at elaboration time with **zero** stored keys, shrinking `FullLowDefs.lean` to **`3 – 6` KB estimated** (**`-1.10` MB raw / `-1.05` MB post-`B3a` estimated net**).
  * Even standalone on `origin/main` (without `ShrinkSmallPlane2752.lean`), delta-encoding the `6,831` sorted 72-bit keys in Base-85 + `eval% buildKeyTreeFromKeys` requires **`~28` KB estimated** (**`-1.08` MB raw**).

---

### 2.4 `B6-4` — Lossless zero-byte RLE + Base-85 packing of `Uniform2752FinalPProductEBankDefs.lean` (**`-245,872` B = `-0.25` MB measured in-place; `-0.41` to `-0.44` MB estimated whole-table**)

On `origin/main` (and `f9d2b4ebb5`), `src/Uniform2752FinalPProductEBankDefs.lean` (`662,769` B, `5,926` lines) stores `5,138` sparse multi-lane hex literals (`4,972` unique, `595,403` B of `0x...` text) inside `sharedRankGroup` (`match s, role, k, m`), which feeds `eSub_0..127 : EdgeBank := eval% EdgeBank.build sharedRankGroupLeaf 3 s 128`.

* **Measured in-place `NatBank` substitution (`BaseTableCompaction2752.py`):**
  * Encodes all `4,972` unique integers with zero-byte RLE + ASCII Base-85 into `ebankPool : CellCommon.NatBank := eval% decodeNatBank ebankBlob`, verifies **`5,138 / 5,138` bit-identical round-trip integer recovery**, and replaces each `0x...` literal with `(ep idx)` (`ebankPool.get idx`, depth-13 bit-trie lookup).
  * Shrinks `Uniform2752FinalPProductEBankDefs.lean` (+ `1,400` B shared decoder helper) from **`662,769` B to `416,897` B (`-245,872` B = `-0.25` MB measured)**.
  * *(Whole-table variant: encoding the `234` `(s, role, k, m)` `List Nat` groups directly into `eval% decodeRankGroupArray ebankBlob` also eliminates the `~185` KB of `match` + `(ep idx)` wrapper tokens across `5,926` lines, reaching **`225 – 250` KB = `-0.41` to `-0.44` MB estimated**.)*
* **Proved decode-equality & kernel contract:**
  * Because `sharedRankGroupLeaf` appears in `Uniform2752FinalPProductEBank01..16.lean` (`theorem eSub_eq_i : eSub_i = EdgeBank.build sharedRankGroupLeaf 3 i 128 := by decide +kernel`) and `StepA..StepF` (`checkStepFast_to_checkStep` / `checkRankI`), integration MUST run a dev-time `decide +kernel` equivalence check `∀ idx < 1024, sharedRankGroupLeaf idx = Orig.sharedRankGroupLeaf idx := by decide +kernel` before retiring `Orig`, and all `16` `EBank01..16` modules + `StepA..StepF` continue to verify `sharedRankGroupLeaf` directly in the kernel.

---

## 3. Additional dense `RimArithmetic` table compactions on `a57edc0658` (`B6-5`, `-4.56` to `-4.60` MB: `-2.68` MB measured dead pruning + `-1.88` to `-1.92` MB estimated `eval%`)

On the integration branch `bramcohen/int3-final-assembly` (`a57edc0658`, not yet merged to `origin/main`), `Uniform2754RimArithmetic*` (`7,494,006` B across `756` modules) is the single largest remaining literal/table family in the `8,966`-module `Uniform2752FinalAssembly2752` closure outside `FinalPProduct` (`C1`) and `Alias29CachedRows` (`B6-2`), with **`4,973,724` B (`4.97` MB raw)** concentrated in `16` table/wrapper modules (`13` dense literal modules = `4,958,266` B plus `3` dead wrapper/check modules = `1,828` B + `13,630` B dead clauses). Exhaustive import-closure and caller analysis across all `8,966` modules of `Uniform2752FinalAssembly2752` decomposes `B6-5` into **three zero-code dead-table/dead-entry prunings (`-2.68` MB measured, `-5` files)** and **three cycle-free `eval%` / tabular compactions (`-1.88` to `-1.92` MB estimated)**:

| Sub-cut | `a57edc0658` Module(s) & Baseline Raw Bytes | Compacted Bytes | Net Raw Saving (Measured vs Estimated) | Mechanism, Import Acyclicity & Kernel Soundness Contract |
|---|---:|---:|---:|---|
| **`B6-5a` (Stage 1: dead-entry zeroing)** | `Uniform2754RimArithmeticEndExact78Closed2752.lean` (`1,917,126` B, `3,160` entries) + dead `MarginCheck.lean` (`667` B) | `~162,000` B (`1` file, `-1` file) | **`-1,755,000` B (`-1.76` MB) measured** (`1,754,708` B unread hex text + `667` B dead file) | Across the entire `8,966`-module closure of `Uniform2752FinalAssembly2752`, theorems only ever read **`411`** of `candidate78`'s `3,160` `(c, h)` entries: `h ≤ 2` (`234` entries: `CenterCheck`, `OneCheck`, `DoubleCheck`) and `c < 6 ∧ 3 ≤ h ∧ c + h ≤ 34` (`177` entries: `EndIntervalResult` `out34`, `Three`, `EarlyTotal`, `Reduced*`, `ChainRimBridge` `c + i ≤ 28`). `MarginCheck` (`marginChecked`) and `transfer_le_of_accuracy`/`replay` have **`0` callers**. Setting all `2,749` unread `(c, h)` cells to `0` satisfies `crossTest 78 candidate78 = true` (`0 * b ≤ a * d` on `ℕ`, `EndCross.lean:8`) in `O(1)`, cutting `candidate78Checked` kernel work by `~85%`. |
| **`B6-5a` (Stage 2: `eval%` on `411` live entries)** | Remaining `411` live entries of `EndExact78Closed2752.lean` (`~162,000` B) | `1,800 – 3,500` B (`0` hex, `0` Base-85) | **`-0.158` to `-0.160` MB estimated** (**`-1.91` to `-1.92` MB** total with Stage 1) | Materialize the `411` live entries via `open FastLit in def candidate78 : Ledger := eval% buildCandidate78` from existing computable producers (`columnStep` for `h = 0`; `Linear.fast` for `h = 1`; `Linear.second` for `h = 2`; `1070755200000^44 * ClosedEarly34.TrimTree900At0N184.answer c h` for `c < 6, 3 ≤ h, c + h ≤ 34`; `0` elsewhere). Verified **acyclic** (`Column`, `ScaleCenter`, `One`, `Double`, `Side`, and `TrimTree900At0N184Closed2752` all have `0` transitive dependency on `EndExact78Closed2752`) and kernel-checked by `candidate78Checked`, `CenterCheck`, `OneCheck`, `DoubleCheck`, and `EndIntervalResult.checked34`. |
| **`B6-5b` (dead `Fresh28` branch)** | `EndIntervalFresh28.lean` (`690,814` B) + `EndIntervalOnly28.lean` (`290` B) + dead `*28` defs (`~1,400` B) | `0` B (`-2` files) | **`-692,500` B (`-0.69` MB) measured** (`-2` files) | `aggregate34` / `completed34_by_rows` already proves **both** `MixedUpper` and `∀ c h, c < 6 → c + h ≤ 28 → numerator c h = candidate78[c][h]`. `aggregate28`, `aggregateRadius28`, `checked28`, `final28`, `agreesAt28`, `out28`, and `Early28.grid` have **`0` callers** anywhere in `src/`. Dropping `import Uniform2754RimArithmeticEndIntervalOnly28` removes `-2` files and `-1` `decide +kernel` check. |
| **`B6-5c` (dead `Late34Data` + `Early34` tail)** | `FusionLate34DataClosed2752.lean` (`147,041` B) + `EndIntervalGrid34Closed2752.lean` (`871` B) + lines `293–663` of `FusionEarly34DataClosed2752.lean` (`79,386` B) | `~40` B (`def n := 34; def w := 1024`, `-2` files) | **`-227,258` B (`-0.23` MB) measured** (`-2` files) | After `ShrinkTrim2752`, `DepotLate34Closed2752` (sole importer of `FusionLate34DataClosed2752`) uses **only** `n = 34` and `w = 1024`; `p`, `pageSource`, `page0..4`, `pages`, `L`, `rows`, `rows_eq`, `Q`, and `expected` in both `Late34Data` and `Early34Data`, plus `EndIntervalGrid34Closed2752.grid_shelf`, have **`0` callers** anywhere in `src/` (`-3` `decide +kernel` checks). |
| **`B6-5d` (`eval%` `Early34.grid`)** | Remaining `def grid : Cap.Grid` in `FusionEarly34DataClosed2752.lean` (`1,202,253` B, `280` active rows) | `1,800 – 3,500` B (`0` hex, `0` Base-85) | **`-1.199` to `-1.200` MB estimated** | Import the `8` existing `FusionLate34TrimTree500..523*Closed2752` modules (verified **acyclic**: `0` dependency on `Early34Data`, and `DepotLate34` sets `demand := True` so `TrimTree{5ab}.answer c h` covers all `c + h ≤ 34`) and materialize `open FastLit in def grid : Cap.Grid := eval% buildGrid34`; verified in the kernel by all `72` `ShrinkTrimB500..523*Slice2752` modules and `31` `Early34TrimBlock900*` modules. |
| **`B6-5e` (`ScaleAdaptiveCompact` indexing)** | `9` `ScaleAdaptiveCompact500..900.lean` files (`934,104` B, `2,714` `(left, right, entry)` triples) | `370,000 – 405,000` B | **`-0.53` to `-0.56` MB estimated** | Replace `2,714` repeated 3-line `leftNNNN` / `rightNNNN := eval% ...` / `entryNNNN` declarations with a compact `(id, [(di, ei)])` index list into `[d0..]` / `[e0..]`, one batch `eval%` `rights` array, and one batch `decide +kernel` certificate per file. |
| **Subtotal `B6-5` (`a57edc0658` `RimArithmetic`)** | **`4,973,724` B** | **`374,000 – 415,000` B** | **`-4.56` to `-4.60` MB** (`-2.68` MB meas. + `-1.88` to `-1.92` MB est.) | **`-5` files**, **`-5` dead `decide +kernel` checks + `85%` lighter `crossTest`**, `0.000` $\mu\text{G}$ shift. |

---

## 4. Summary ledger for `B6` (raw, post-`B3a`, file entries, time, risk)

| Sub-cut | Baseline Raw Bytes | Net Raw Saving | Net Post-`B3a` Saving | File Entry Delta | Kernel Replay Delta | Risk & Verification Status |
|---|---:|---:|---:|---:|---:|---|
| **`B6-1a` (`40` `Cell*Defs` + `39` `StepG`/`StepC` on `origin/main`)** | `3,637,961` B (`3.55` MB + `86` KB) | **`-3.01` to `-3.08` MB** (`86` KB meas. + `2.92–2.99` MB est.) | **`-2.90` to `-3.00` MB** (est.) | `0` | **`-10` to `0` s** (`-624` dead `radSub_eq` checks) | **Low** (`40/40` cells, `75,648` radii verified by `BaseTableCompaction2752.py`) |
| **`B6-1b` (`ProductScalar*Cuts2752Table` on `a57edc0658`)** | `1,638,598` B (`91` files) | **`-1.40` to `-1.50` MB** (est.) | **`-0.85` to `-1.10` MB** (est.) | `-37` (`Table` merged) | `0` s | **Low** (same `eval% computeCellValT` DP; `checkBlockStep`/`rad_ok` unchanged) |
| **`B6-2` (`Alias29CachedRows` + `142` `Alias29*Eval*` on `origin/main`)** | `2,012,966` B (`143` files) | **`-1.968` MB (`-1,968,492` B measured)** | **`-1.93` to `-1.95` MB** (est.) | **`-100` (meas.)** | **In VM (`9d8f6ac8ec`; `≤ 6` leaves/`decide`)** | **Low** (`neon-3` audit **SOUND**; `978/978` exact match verified) |
| **`B6-3` (`FullLowDefs` `kt0..kt5` on `origin/main` / `a57edc0658`)** | `1,107,684` B (`1` file) | **`-1.08` to `-1.10` MB** (est. net) | **`-1.03` to `-1.05` MB** (est.) | `0` | `0` s | **Low** (`6/6` `KeyTree` ASTs = `20,474` nodes verified bit-identical by `BaseTableCompaction2752.py`) |
| **`B6-4` (`EBankDefs` RLE+Base-85 on `origin/main`)** | `662,769` B (`1` file) | **`-0.25` MB** meas. (`-0.41` to `-0.44` MB whole-table est.) | **`-0.23` to `-0.40` MB** (est.) | `0` | `~0` to `+5` s (`O(\log N)` `NatBank`) | **Low** (`5,138/5,138` round-trip verified by `BaseTableCompaction2752.py`) |
| **`B6-5` (`16` `RimArithmetic` table/dead files on `a57edc0658`)** | `4,973,724` B (`16` files) | **`-4.56` to `-4.60` MB** (`-2.68` MB meas. + `-1.88` to `-1.92` MB est.) | **`-4.20` to `-4.40` MB** (est.) | **`-5` (meas.)** | **`< 0` s** (`-5` dead `decide`s + `85%` lighter `crossTest`) | **Low** (`0` new math code: cycle-free `eval%` from existing `TrimTree*.answer` / `Linear.*`) |
| **Disjoint `carbon-3` `B6` total (`B6-2` on `origin/main` only; excl. `carbon-1` `FinalPProduct`)** | **`2,012,966` B** | **`-1.968` MB (measured)** | **`-1.93` to `-1.95` MB** | **`-100` (meas.)** | **In VM (`9d8f6ac8ec`)** | **Owned by `carbon-3`** (`0` overlap with `C1` & `C3`) |
| **Disjoint `carbon-3` `B6` total (`B6-2` + `B6-5` on `a57edc0658`; excl. `carbon-1` `FinalPProduct`)** | **`6,986,690` B** | **`-6.53` to `-6.57` MB** (`-4.65` MB meas. + `-1.88` to `-1.92` MB est.) | **`-6.13` to `-6.35` MB** | **`-105` (meas.)** | **`≤ 0` s** | **Owned by `carbon-3`** (`B6-1`, `B6-3`, `B6-4` handed off to `carbon-1`) |
| *(Reference total incl. `FinalPProduct` findings handed off to `carbon-1`)* | *(`14,033,702` B)* | *(`-12.27` to `-12.69` MB)* | *(`-11.14` to `-11.90` MB)* | *(`-142`)* | *(`≤ 0` s)* | *Do not sum with `ProductRedesign2752` `C1e`* |

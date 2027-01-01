# Decoupling and compressing the Late Bill (`6.3`, `lateSum ≤ 1144`) at 2,752 bytes

Base revision: `origin/main` at `6f317597abad5539799c1c307fd4865c3c146766`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B2` (Rank 3)**.
Formula-core anchor: `Uniform2752LateFormulaCore` at `91899752aa59aa935e05f2831d963f7077d2c7ba` (`docs/reduction/LatePrivate2752.md` at `146eeba78e`).

---

## 1. Problem statement and measured baseline over `Uniform2752FinalAssembly2752`

In `src/Uniform2752FinalAssembly2752.lean` (`01f2b8d812` / `a57edc0658`, `8,963` modules, `53,961,727` B raw), `LowInputs.late` (`census 6.3`) remains an open parameter:

```lean
late : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144
```

Its math is unchanged throughout (`0.000` $\mu\text{G}$ shift): `src/Uniform2752LatePort.lean` combines

$$\mathrm{pooled}\;\mathrm{direct} \le 723{,}609{,}753, \quad \mathrm{pooled}\;\mathrm{projected} \le 89{,}609{,}654, \quad \mathrm{pooled}\;\mathrm{incomplete} \le 384{,}789{,}314,$$

giving $723{,}609{,}753 + 89{,}609{,}654 + 384{,}789{,}314 = 1{,}198{,}008{,}721 \le 1{,}199{,}570{,}944 = 1144 \cdot 2^{20}$ (`batched_late_le_cap`).

However, tracing `Uniform2752LatePort` (`main`) and `Uniform2752LateFormulaCore` (`91899752aa`) over the `8,963`-module `a57edc0658` base exposes why `late` cannot be imported as-is:

| Root overlaid on `a57edc0658` | New Public Modules (`src/`) | Incremental Public Raw Bytes | Missing Private Frontier Targets | Private Raw Bytes (`LatePrivate2752.md`) | Combined Incremental Raw Bytes |
|---|---:|---:|---:|---:|---:|
| `Uniform2752LatePort` (legacy `RateCertified`) | `+3,208` | **`+19,597,894` B** (`19.60` MB) | `290` frontier (`> 480` transitive) | `> 25` MB (incl. `59` `RateFixed*`) | **`> 44.6` MB** |
| `Uniform2752LateFormulaCore` (`91899752aa`, `FormulaRows` open) | `+3,037` | **`+19,077,698` B** (`19.08` MB) | `231` frontier (`419` transitive) | **`+22,947,422` B** (`22.95` MB) | **`+42,025,120` B (`42.03` MB / `40.08` MiB)** |

Measured breakdown of those `+19,077,698` B of public `src/` additions and `+22,947,422` B of private additions on `91899752aa`:

* **Public `src/` (`+19.08` MB across `3,037` modules):**
  1. Unrelated `2,754` `SmallPanel` / `PairedLowComplete` / `Other` support dragged in through `Uniform2754ChainPhysicalInvoiceFit`: **`~8.09` MB** (`1,761` mods);
  2. `LateDirectFrames7..28` (`22` mods): **`2,589,681` B** (`2.59` MB);
  3. `Uniform2754LateProductCosts` (`1` mod): **`2,594,936` B** (`2.59` MB);
  4. `LateDirectTables` (`1` mod): **`994,193` B** (`0.99` MB);
  5. `LateDirect*` proofs, bank, and `Ready7..28` (`231` mods): **`1,072,681` B** (`1.07` MB);
  6. `Uniform2754ChainLateProof*` (`1.21` MB), `ChainOrderedProof*` (`0.98` MB), `ChainPrefixProof*` (`0.87` MB), `LateProduct*` (`0.68` MB after `91899752aa`): **`3.74` MB** (`1,021` mods).
* **Private missing (`+22.95` MB across `419` files in `LatePrivate2752.md`):**
  1. `ChainCompactStore` (`11.59` MB) + `ChainCompactRows` (`2.42` MB) + `ChainDetailed` (`0.11` MB): **`14,126,877` B (`14.13` MB)** — duplicate legacy `2,754` store already replaced in `a57edc0658` by `ProductScalarStore2752`;
  2. `Alias29End*` (`173` files, `Alias29EndBundle` `3.20` MB + `EndWide`/`EndTails`/`EndResult*`): **`3,871,097` B (`3.87` MB)**;
  3. `ChainLateProofH*` (`7` files, `H9` `1.27` MB + `H8` `0.58` MB + `H7` `0.24` MB): **`2,205,165` B (`2.21` MB)**;
  4. `ChainPrefixProof*` (`28` files for the `12` low-load `3..6` totals) + small `Late`/`Rolling`/`Orbit`/`Repair`/`Sides` support (`192` files, of which `0.59` MB is shared with `LowBalance`): **`2,744,283` B (`2.74` MB; `2.16` MB net new)**.

---

## 2. Four surgical cuts & lossless table packings (`42.03` MB $\to 15.11$ MB raw pre-`dead3`, `3.04–6.97` MB post-`B3a`, `2.20–5.84` MB post-`B3b`)

### 2.1 Cut 1 — Split 6-line `Inputs` out of `Uniform2754ChainPhysicalInvoiceFit.lean` (**`-17,927,255` B measured!**)

`src/Uniform2754ChainPhysicalInvoiceFit.lean` (`1,650` B) begins:

```lean
import Uniform2754ChainPhysicalInvoiceSplit
import Uniform2754SmallPanelComplete
import Uniform2754PairedLowComplete
...
structure Inputs (p : Prices exactRows) : Prop where
  three : totalCost tripleRows ≤ p.three
  complete : totalCost otherRows ≤ p.complete
  incomplete : totalCost gapRows ≤ p.gap
  late : Edge.late * 10^6 ≤ p.late
  retained : (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000
```

Downstream `Late` modules (`Batched`, `Factored`, `Mixed` under `ChainPhysicalInvoice`, and `LateDirectInvoice`) use **only** `structure Inputs` (which depends strictly on `Uniform2754ChainPhysicalInvoiceSplit`); **no module in the `2,752` closure calls `InvoiceFit.fit`** (`Ledger2754.Fits` is the obsolete `2,754` assembly).

* **Edit:** Move the 6-line `structure Inputs` into `src/Uniform2754ChainPhysicalInvoiceSplit.lean` (or remove `theorem fit` and lines 2–3 `import Uniform2754SmallPanelComplete` / `import Uniform2754PairedLowComplete` from `Uniform2754ChainPhysicalInvoiceFit.lean`).
* **Exact measured saving on `91899752aa` over `a57edc0658`:**
  * Public `src/` closure drops from `+3,037` modules (`+19,077,698` B) to **`+2,109` modules (`+15,277,320` B)** — **`-928` public modules = `-3,800,378` B (`-3.80` MB) measured**, confirming `SmallPanelComplete` and `ChainDetailedMeanMatch` become completely unreachable.
  * Private closure drops by **`-14,126,877` B (`-14.13` MB) measured** (`ChainCompactStore` `11,594,716` B + `ChainCompactRows` `2,423,672` B + `ChainDetailed` `108,489` B, per `LatePrivate2752.md`).
  * **Combined Cut 1 saving:** **`-17,927,255` B (`-17.93` MB raw, measured)**, `0` s added kernel time, low risk.

### 2.2 Cut 2 — Replace `173` private `Alias29End*` memo files (`3,871,097` B) with a `< 45` KB `Array` DP for `FastEnd`

In the post-Cut-1 closure, `Alias29EndFull` (`173` private modules = `3,871,097` B) has **only two callers**: `src/Uniform2754ChainOrderedProofNativeMoments.lean:1` and `src/Uniform2754ChainOrderedProofNativeExtraHub.lean:1`.

Inspection of `NativeMoments.lean:189–205`, `NativeTerminal.lean:22–36`, and `src/Alias29EndFull.lean:100–112` shows why `3.87` MB of `Alias29End*` files exist and why none of those literal trees are mathematically required:

1. `Uniform2754ChainOrderedProofNativeTerminal.lean` (already in public `src/`, importing only `Alias29PinAllWays` and `NativeMemo` — **zero** private `Alias29End*` files!) proves:
   ```lean
   theorem end8Eq (L : Book) (ok : L.valid) (a b : ℕ) : end8 L a b = table8 a b
   theorem end4Eq (L : Book) (ok : L.valid) (a b : ℕ) : end4 L a b = Coins.Forty.due a b
   ```
   for **any** `L : FastEnd.Book` satisfying `L.valid`.
2. `Alias29EndFull` imports `98` `Alias29EndResult{k}x{h}` files (`k ≤ 28`, `h ≤ 28 - k` — only **`29 × 30 / 2 = 435` `(k, h)` pairs!**) plus `Alias29EndBundle` (`3,195,231` B) solely to build explicit binary `Memo.fork` trees (`memoSigns`, `tails`, `memoB`, `results`) proving `result8 k h = full book8 k h` and `previous 0 a b = second book8 0 a b`.
3. **Replacement (`< 45` KB source, `-3.83` MB raw):**
   * Construct `book8 : FastEnd.Book` by its finite recurrence (or `eval%` + a single `decide +kernel` validity check `bookOk : book8.valid`, storing only the compact Base-85 payload of `book8` instead of `3.20` MB of unrolled `Alias29EndBundle` ASTs), and replace the `98`-file `Memo.fork` tree `results` / `memoB` / `tails` / `memoSigns` with a 1-file bottom-up `Array` dynamic program over the `435` `(k, h)` pairs (`k + h ≤ 28`), proving `dpResult8_eq : dpResult8 k h = FastEnd.full book8 k h` and `dpPrev0_eq : dpPrev0 a b = FastEnd.second book8 0 a b` by bounded induction on the stage index (`< 45` KB raw, `~30–90` s kernel check in `1` isolated Tier-1 worker, saving **`3.82 – 3.84` MB raw**).

### 2.3 Cut 3 — Replace `7` private `ChainLateProofH*` files (`2,205,165` B) with a `< 15` KB DP bound for `shapeCount`

In the post-Cut-1 closure, `Uniform2754ChainLateProofProfiles` (`7` private `ChainLateProofH*` files = `2,205,165` B: `H9` `1.27` MB, `H8` `0.58` MB, `H7` `0.24` MB) is imported **solely** by `src/Uniform2754ChainLateProofMoment.lean:2`, which consumes **only two declarations** (lines 17 and 35):

```lean
shapeCount (h m : ℕ) : ℕ
shapeBound (h m : ℕ) : 2 ≤ h → h ≤ 11 → m ≤ 28 → (templates h m).card ≤ shapeCount h m
```

Across `2 ≤ h ≤ 11` and `0 ≤ m ≤ 28`, the entire table `shapeCount` consists of **at most `10 × 29 = 290` small natural numbers** (`< 2` KB!). The `2.21` MB `H7..H9` files exist only because `(templates h m).card` was bounded by explicitly enumerating millions of tree templates at heights `7, 8, 9` as literal lists instead of bounding `(templates (h + 1) m).card` recursively via the tree-branching convolution over child sizes `m_1 + m_2 = m` (or subtrees of height `≤ h`).

* **Replacement (`< 15` KB source, `-2.19` MB raw):** Prove the structural injection from `templates (h + 1) m` into pairs/lists of height-`h` templates (`~120` lines of Lean), define `shapeCountDP h m` by the matching `29`-entry convolution recurrence (or keep the exact `290`-entry `shapeCount` table and check `shapeCountDP h m ≤ shapeCount h m` by `decide +kernel` in `< 1` s!), eliminating all `7` `ChainLateProofH*` files (**`-2.19` MB raw estimated**, `< 5` s kernel).

### 2.4 Cut 4 — Lossless Base-85 + zero-run compression of the three big public `Late` tables (**`-2,421,605` B measured!**)

After Cuts 1–3, **`6,178,810` B (`48%`)** of the entire `Late` public subgraph sits in **just three table sets**: `Uniform2754LateProductCosts.lean` (`2,594,936` B, `1` file), `LateDirectFrames7..28.lean` (`2,589,681` B, `22` files), and `LateDirectTables.lean` (`994,193` B, `1` file). Direct byte-level measurement on `5e2c5d8452` / `91899752aa` reveals heavy internal redundancy in all three:

1. **`src/Uniform2754LateProductCosts.lean` (`2,594,936` B $\to 1,553,156$ B, saves **`-1,041,780` B measured**):**
   * Contains `2,244` 512-bit hex literals packing two 256-bit lanes (`widen`), where half the entries are exact power-of-two sentinels (`0x1000...0001000...` or `2^192 + tail`) and the remaining lanes carry long zero runs. Encoding each 256-bit lane with a 2-bit tag (`zero`, `sentinel`, `trailing-zero-shifted payload`, `sentinel + low delta`) into a Base-85 string (`S11` decoder, `6.4` bits/char vs `4.0` bits/char hex) shrinks the file to `1,553,156` B (`-1.04` MB) with bit-identical decoded `List Nat` outputs.
2. **`src/LateDirectFrames7..28.lean` (`22` files, `2,589,681` B $\to 1,597,893$ B, saves **`-991,788` B measured**):**
   * Contains `2,146` hex literals (`1,979` unique — e.g. in `LateDirectFrames28`, `f3 = f5` and `f4 = f6` byte-for-byte!). Deduplicating identical literals into a shared table + Base-85 trailing-zero-shifted encoding shrinks the `22` files by `-991,788` B (`-0.99` MB).
3. **`src/LateDirectTables.lean` (`994,193` B $\to 606,156$ B, saves **`-388,037` B measured**):**
   * Contains `813` hex literals (`968,463` B) with long trailing zero shifts; Base-85 + shift tag shrinks it to `606,156` B (`-0.39` MB).

*(Important `carbon-1` time rule: decode all three Base-85 tables into top-level `Array Nat` definitions evaluated once via `eval%` + equality proof or outside the inner `decide +kernel` loop of `LateDirectReady7..28` and `FormulaRows`, so kernel replay checks the already-decoded `Nat` words rather than running string decoding `22` times.)*

---

## 3. Completing `FormulaRows` (`132` checks) and the `12` small-load prefix files (`loads 3..6`)

To turn `Uniform2752LateFormulaCore.lateFormula : FormulaRows → lateSum ≤ 1144` into an unconditional `lateSum2752 : lateSum ≤ 1144` with **`0` missing private imports**, two bounded items remain:

1. **Discharging `FormulaRows` (`7 ≤ n ≤ 28`, `u ∈ {16, 32, 64}`, `c ∈ {0, 1}` = `22 × 3 × 2 = 132` `Fast.RowChecks Fast.formulaBank n u c` instances):**
   * Group by load `n ∈ {7..28}` into **`22` small driver files** `Uniform2752LateFormulaRows07..28.lean` (`6` `(u, c)` checks per file, `~1.5` KB each = **`~35` KB raw total**).
   * Keep those `22` files as isolated Tier-1 workers (or pair `2` loads per file = `11` Tier-1 slots, `< 3.5` GiB Linux RSS each; estimated **`~600 – 1,400` wall/replay s** across `22` loads, replacing the `59` private `RateFixed*` matrix checks).
2. **Porting the remaining `28` private `ChainPrefixProof*` + small `Late`/`Sides` support files (`2.16` MB net private raw in `LatePrivate2752.md`):**
   * As noted in `LatePrivate2752.md` §"Where to cut", the `12` direct low-load totals (`loads 3..6` in `Uniform2752LateDirectPort.lean`: `Trace3U*`, `Roll4U16`, `Simple4U32/64`, `Middle5U16`, `LeanOnly5U32/64`, `RollSix`, `LeanOnly6U32/64`) require the `1.26` MB `ChainPrefixProof` family (`378` KB `DeckB`, `309` KB `Trace`, `265` KB `LeanOnly`), while `Uniform2753Sides` (`67` KB) is reproducible from `LateIncompleteCensus` and the remaining small `Late`/`ChainOrdered`/`ChainScalar`/`ChainRepair` glue totals `~0.83` MB raw before `dead3`.
   * Porting only the live declarations of those non-Store, non-`Alias29End`, non-`H7..H9` leaf modules adds **`~1.55 – 2.15` MB raw pre-minify** (**`~0.65 – 0.95` MB post-`B3a+B3b`**).

---

## 4. Reconciled byte, time, memory, and risk ledger for `B2` (`6.3`)

| Stage of `B2` (`LowInputs.late : lateSum ≤ 1144` over `a57edc0658`) | Incremental Public + Ported Raw (MB) | Remaining Private Raw (MB) | Combined Incremental Raw (MB) | Evidence (`measured` vs `estimated`) |
|---|---:|---:|---:|---|
| **0. `Uniform2752LateFormulaCore` baseline (`91899752aa` over `a57edc0658`)** | `19.08` MB (`3,037` mods) | `22.95` MB (`419` mods) | **`42.03` MB** (`40.08` MiB) | **Measured** (`19,077,698` B + `22,947,422` B) |
| **1. After Cut 1** (`InvoiceFit.Inputs` 6-line split, severing `SmallPanelComplete` & `PairedLowComplete`) | `15.28` MB (`2,109` mods, `-3.80` MB) | `8.82` MB (`-14.13` MB) | **`24.10` MB** (`-17.93` MB) | **Measured** (`-3,800,378` B pub, `-14,126,877` B priv) |
| **2. After Cut 2** (`FastEnd` 435-pair `Array` DP replacing `173` `Alias29End*` files) | `15.32` MB (`+0.04` MB DP) | `4.95` MB (`-3.87` MB) | **`20.27` MB** (`-3.83` MB) | **Measured** `3,871,097` B removed + `45` KB **est.** DP |
| **3. After Cut 3** (height-`2..11` `shapeCount` DP replacing `7` `ChainLateProofH*` files) | `15.33` MB (`+0.01` MB DP) | `2.74` MB (`-2.21` MB; **`2.16` MB net** excl. `0.59` MB `Rolling/Orbit`) | **`17.49` MB** (`-2.78` MB incl. shared dedup) | **Measured** `2,205,165` B removed + `15` KB **est.** DP |
| **4. After Cut 4 + `FormulaRows` + leaf port** (Base-85/zero-run pack on `LateProductCosts` `-1.04` MB, `LateDirectFrames` `-0.99` MB, `LateDirectTables` `-0.39` MB; `+0.04` MB `FormulaRows07..28`; port `2.16` MB remaining leaf files) | **`15.11` MB** (`0` missing!) | **`0.00` MB** (`0` missing!) | **`15.11` MB raw pre-`dead3`** | **Measured** `-2,421,605` B packing; `0` missing imports |
| **5. After `B3a` (`dead3` + layout minify)** (`2.45–3.40` MB surviving proof/support after `dead3` + `0.357×` layout minify, plus `0.95×` on `3.76` MB Base-85 tables = `3.57` MB) | **`6.02 – 6.97` MB** *(**`4.55 – 5.50` MB** w/ computed `costs`; **`3.04 – 3.99` MB** w/ computed `costs` + `Frames`)* | `0.00` MB | **`3.04 – 6.97` MB** | **Estimated** from **measured** `f9d2b4ebb5` ratios *(see §4.1)* |
| **6. Final Packaged `6.3` Target (`+B3b` alpha-rename + delimiter whitespace)** (`1.62–2.38` MB proof/support at `~0.66–0.70×` + `3.46` MB Base-85 tables at `0.97×`) | **`5.08 – 5.84` MB** *(**`3.66 – 4.42` MB** w/ computed `costs`; **`2.20 – 2.96` MB** w/ computed `costs` + `Frames`)* | `0.00` MB | **`2.20 – 5.84` MB** (`2.10 – 5.57` MiB) | Fits inside `ByteBudget2752.md`'s `+4.15` to `+9.05` MB overall gate margin! |

### 4.1 High-leverage bonus inside `6.3`: computing `costs` (`-1.42` MB packaged) and `LateDirectFrames` (`-1.46` MB packaged) constructively

Notice why row 6 spans `2.20` MB to `5.84` MB:

* Even with **zero** constructive recurrence work on `LateProductCosts` or `LateDirectFrames` (using pure lossless Base-85 packing from Cut 4), `6.3` lands at **`5.08 – 5.84` MB packaged** (`+3.23` to `+3.99` MB above `ByteBudget2752.md`'s `1.85` MB central target), which still fits inside `ByteBudget2752.md`'s **`+6.45` MB central margin (`+4.15` to `+9.05` MB range)** — keeping the total submission at **`27.7 – 33.4` MB (`26.4 – 31.8` MiB) < `32.00` MiB**.
* Moreover, `Uniform2754LateProductCosts.lean` (`2.59` MB raw / `1.55` MB Base-85 / `1.43` MB post-`B3b`) is generated directly by backward dynamic programming from `proposed n u c` (`8` blocks: `lastOK` at block `8` computes `costAt C 8 i k := pack (n - k + 1) cell` constructively, and `fullOK` / `firstOK` step backward `b = 7 .. 0` via `dot` / `dotZero`). Defining `costsComputed n u c` by that exact 8-step backward DP in Lean (~`80` lines, `+0.01` MB) eliminates **`Uniform2754LateProductCosts.lean` (`-2.59` MB raw / `-1.42` MB net packaged)** outright and makes `fullOK`/`firstOK`/`lastOK` hold by construction, bringing packaged `6.3` down to **`3.66 – 4.42` MB** (leaving `+2.3` to `+7.2` MB overall submission margin), and **`2.20 – 2.96` MB** if `LateDirectFrames7..28`'s `Span.rounded` vectors (`1.47` MB post-`B3b`) are likewise computed via `eval%`.

### 4.2 Time (`carbon-1`), memory (`carbon-2`), and risk profile

* **Time (`carbon-1`):** `LateDirectChecked` (`22` `LateDirectReady7..28` modules) is **measured** at `1,162 – 2,489` CPU s; `FormulaRows` (`22` load modules) + `FastEnd` DP + `12` small-load prefix files add **`~800 – 1,700` wall/replay s** (well inside `TimeBudget2752.md` `C4`'s budget). Constructive backward DP for `costsComputed` *reduces* `FormulaRows` replay time by eliminating `2,244` 512-bit literal comparisons.
* **Memory & entry slots (`carbon-2`, `build-quirks.md`):** Isolate the `22` `LateDirectReady7..28` modules and `11–22` `FormulaRows` modules in Tier 1 (`33–44` flat file slots, `< 3.5` GiB Linux RSS each — already accounted for in `PackShrink2752.md`'s `260–350` Tier-1 budget).
* **Risk:** **Low** on Cut 1 (`-17.93` MB in `6` lines) and Cut 4 (`-2.42` MB lossless packing); **Low–Medium** on Cut 3 (`shapeCount` DP, `290` integers) and Cut 2 (`FastEnd` 435-pair `Array` DP).

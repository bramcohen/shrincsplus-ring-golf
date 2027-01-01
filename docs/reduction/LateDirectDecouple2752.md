# Decoupling and compressing the Late Bill (`6.3`, `lateSum ≤ 1144`) at 2,752 bytes

Base revision: `origin/main` at `6f317597abad5539799c1c307fd4865c3c146766`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B2` (Rank 3)**.
Formula-core anchor: `Uniform2752LateFormulaCore` at `91899752aa59aa935e05f2831d963f7077d2c7ba` (`docs/reduction/LatePrivate2752.md` at `146eeba78e`).
Verification script: `docs/reduction/scripts/LateDirectDecouple2752.py` (registered in `docs/reduction/replay.toml`).

---

## 1. Problem statement and baseline over `Uniform2752FinalAssembly2752`

In `src/Uniform2752FinalAssembly2752.lean` (`01f2b8d812` / `a57edc0658`, `8,963` modules, `53,961,727` B raw) and `src/Uniform2752LocalFourM1.lean:26`, `LowInputs.late` (`census 6.3`) is an open parameter:

```lean
late : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144
```

Its mathematical content and budget slack are unchanged throughout (`0.000` $\mu\text{G}$ shift; slack $1{,}199{,}570{,}944 - 1{,}198{,}008{,}721 = 1{,}562{,}223$ ticks of $2^{-20}\,\mu\text{G}$):

$$\mathrm{pooled}\;\mathrm{direct} \le 723{,}609{,}753, \quad \mathrm{pooled}\;\mathrm{projected} \le 89{,}609{,}654, \quad \mathrm{pooled}\;\mathrm{incomplete} \le 384{,}789{,}314,$$

giving $723{,}609{,}753 + 89{,}609{,}654 + 384{,}789{,}314 = 1{,}198{,}008{,}721 \le 1{,}199{,}570{,}944 = 1144 \cdot 2^{20}$.

Tracing `Uniform2752LatePort` (`main`) and `Uniform2752LateFormulaCore` (`91899752aa`) over the `8,963`-module `a57edc0658` base shows why `late` cannot be imported without structural cuts:

| Root overlaid on `a57edc0658` | Incremental Public Modules (`src/`) | Incremental Public Raw Bytes | Missing Non-Std Frontier Imports | Private + Generated Raw Bytes (`LatePrivate2752.md`) | Combined Incremental Raw Bytes |
|---|---:|---:|---:|---:|---:|
| `Uniform2752LatePort` (legacy `RateCertified`) | `+3,208` | **`+19,597,894` B** (`19.60` MB) | `290` frontier (`> 480` transitive) | `> 25` MB (incl. `59` `RateFixed*`) | **`> 44.6` MB** |
| `Uniform2752LateFormulaCore` (`91899752aa`, `FormulaRows` open) | `+3,037` | **`+19,077,698` B** (`19.08` MB) | `244` (`228` private + `16` generated out-of-tree) | **`+22,947,422` B** (`419` files, `22.95` MB) | **`+42,025,120` B (`42.03` MB / `40.08` MiB)** |

Measured breakdown of those `+19,077,698` B of incremental public `src/` modules and `+22,947,422` B of private/generated modules on `91899752aa`:

* **Incremental public `src/` (`+19,077,698` B across `3,037` modules):**
  1. Legacy `2,754` `SmallPanelComplete` support dragged in solely through `Uniform2754ChainPhysicalInvoiceFit`: **`3,802,028` B** (`929` incremental public modules, measured);
  2. `Uniform2754LateProductCosts.lean` (`1` module): **`2,594,940` B** (`2.59` MB, measured UTF-8 bytes on `origin/main`);
  3. `LateDirectFrames7..28.lean` (`22` modules): **`2,591,177` B** (`2.59` MB, measured UTF-8 bytes on `origin/main`; `2,589,681` codepoints);
  4. `LateDirectTables.lean` (`1` module): **`994,193` B** (`0.99` MB, measured);
  5. `LateDirect*` proofs, bank, and `Ready7..28` (`231` modules): **`1,071,181` B** (`1.07` MB);
  6. Remaining `Late`, `ChainLateProof*`, `ChainOrderedProof*`, `ChainPrefixProof*`, `LateProduct*`, and `2,754` invoice/other support (`1,853` modules): **`8,024,179` B** (`8.02` MB).
* **Private and out-of-tree generated (`+22,947,422` B across `419` files in `LatePrivate2752.md`):**
  1. `ChainCompactStore` (`11` files, `11,594,716` B) + `ChainCompactRows` (`6` files, `2,423,672` B) + `ChainDetailed` (`2` files, `108,489` B): **`14,126,877` B (`14.13` MB, measured)** — reached solely via `Uniform2754SmallPanelComplete`;
  2. `Alias29End*` (`173` files: `Alias29EndBundle` `3,195,231` B + `EndWide` `337,315` B + `EndTails` `214,644` B + `EndResult*` `110,175` B + `EndTools` `13,732` B): **`3,871,097` B (`3.87` MB, measured)**;
  3. `ChainLateProofH*` (`7` files: `H9` `1,270,224` B + `H8` `581,712` B + `H7` `242,900` B + `H2..H6`/`Profiles`): **`2,205,165` B (`2.21` MB, measured)**;
  4. `Late` exact-prefix & weighted-rank modules (`123` net new files generated out-of-tree from public `src/Uniform2754LatePrefix*.lean` and `src/Alias29Alphabet.lean` by `generators/Uniform2754LateExactPrefix.py` — explaining the `16` frontier imports that resolve in neither git tree, e.g. `Uniform2754LateExactPrefixBound`, `Split`, `Round`, `Count`, `Backward`, `Quote`, `Slots`, `Signals`, plus `LateWeightedTable0,1,2,8`): **`416,494` B (`0.42` MB, measured)**;
  5. `ChainPrefixProof*` (`28` files = `1,258,538` B for the `12` direct low loads `3..6`), shared `HighSourceRolling`/`OrbitPrices`/`ChainLateProofTicks` (`456,684` B already in frozen `S` / `LowBalance`), `Uniform2753Sides` (`28` files = `66,846` B), and small `ChainScalar`/`HighSourceOrbit`/`ChainRepair`/`ChainOrdered`/other glue (`545,721` B): **`2,327,789` B (`2.33` MB; `1,871,105` B = `1.87` MB net outside frozen `S`)**.

---

## 2. Three high-confidence cuts & table packings (ordered by leverage and certainty)

### 2.1 Cut 1 — Split `Inputs` into `InvoiceSplit` and prune dead `fit` / `pay2753` wrappers (**`-17,929,997` B = `-17.93` MB raw, measured**)

`src/Uniform2754ChainPhysicalInvoiceFit.lean` (`1,650` B) imports `Uniform2754ChainPhysicalInvoiceSplit`, `Uniform2754SmallPanelComplete`, and `Uniform2754PairedLowComplete`, and defines `structure Inputs (p : Prices exactRows) : Prop` alongside `theorem fit` and `theorem liveFit`.

Tracing every module on the `ChainPhysicalInvoice*` chain inside `Uniform2752LateFormulaCore` (`91899752aa`) reveals two exact structural facts (`LateDirectDecouple2752.py` checks these files on `HEAD`):

1. **Callers of `fit` that remain inside the `91899752aa` closure:**
   * `src/Uniform2754ChainPhysicalInvoiceBatched.lean` (`1,685` B, imported by `src/Uniform2754ChainPrefixProofAggregate.lean:2` for `batchedTargets` / `batchedLateTicks` / `batchedLegacy`) calls `fit` at line 38 inside `theorem batchedFit` (lines 35–40). No module in the `2,752` closure calls `batchedFit` (its callers `FinalCandidateSecureBatched`, `LedgerBatched`, `LightBankFinal`, `LightPackedFinal` are unused `2,754` roots).
   * `src/Uniform2754ChainPhysicalInvoiceFactored.lean` (`1,063` B, imported by `src/Uniform2753Budget.lean:1` for `factoredTargets`) calls `fit` at line 20 inside `theorem factoredFit` (lines 17–22; `0` callers anywhere in `src/`).
   * `src/Uniform2753Budget.lean` (`1,673` B, imported by `src/Uniform2753LatePool.lean:3` **solely** for `quote2753.late` at `LatePool.lean:62`) references `Inputs` and `Reentry.Uniform2754.PairedLow.verified` at lines 19–32 (`pay2753` and `target2753`; `0` callers anywhere in `src/`). Notably, `Uniform2753Budget.lean` only had `PairedLow.verified` in scope transitively through `Factored → Batched → InvoiceFit → PairedLowComplete`.
   * *(Note on `Uniform2754ChainPhysicalInvoiceMixed.lean`: it calls `fit` at line 20 inside `mixedFit`, `0` callers in `src/`, and is imported only by legacy `ChainLateProofDpAggregate`, which is already outside `91899752aa`'s closure; moving `mixedFit` out as well keeps legacy `LatePort` compiling.)*
2. **`Uniform2754PairedLowComplete` is NOT severed (and is already in the `a57edc0658` base):**
   * `Uniform2754PairedLowComplete` is already one of the `8,963` modules in `a57edc0658` (`0` incremental bytes over `a57edc0658`) and also remains reachable through other `Late` imports in `91899752aa`. What Cut 1 severs is **`Uniform2754ChainPhysicalInvoiceFit`** and **`Uniform2754SmallPanelComplete`** (which is *not* in `a57edc0658`).

* **Exact 4-file surgical edit (zero moved or changed proof obligations for `LowInputs.late`):**
  1. Move the 6-line `structure Inputs` (`+286` B) from `src/Uniform2754ChainPhysicalInvoiceFit.lean` into `src/Uniform2754ChainPhysicalInvoiceSplit.lean`;
  2. In `src/Uniform2754ChainPhysicalInvoiceBatched.lean`, replace `import Uniform2754ChainPhysicalInvoiceFit` with `import Uniform2754ChainPhysicalInvoiceSplit` and move `batchedFit` (`-315` B) into `Uniform2754ChainPhysicalInvoiceFit.lean`;
  3. In `src/Uniform2754ChainPhysicalInvoiceFactored.lean`, delete (or move to a legacy `Fit` wrapper) `factoredFit` (`-269` B);
  4. In `src/Uniform2753Budget.lean`, delete (or move to a legacy `Fit` wrapper) `pay2753` and `target2753` (`-794` B), keeping `quote2753`, `room2753`, and `reserve2753` intact for `Uniform2753LatePool.lean`.
* **Recounted measured saving on `91899752aa` over `a57edc0658`:**
  * Incremental public `src/` modules drop from `+3,037` (`+19,077,698` B) to **`+2,108`** (`+15,275,670` B before the 4-file edit delta, **`+15,274,578` B** after the `-1,092` B net edit delta): **`-929` incremental public modules = `-3,803,120` B (`-3.80` MB) measured** (`InvoiceFit` `1,650` B + `SmallPanelComplete` and its `927` exclusive incremental public dependencies; `178` base modules also lose this incoming path, `0` B incremental delta since they stay in `a57edc0658`).
  * Missing frontier imports drop from `244` to `225` (`-19` targets: `ChainCompactRows0..5`, `ChainCompactStore1..10`, `ChainCompactStoreRoot`, `ChainDetailedData`, `ChainDetailedMean`), severing **`-14,126,877` B (`-14.13` MB) measured** of private files (`11,594,716 + 2,423,672 + 108,489` B per `LatePrivate2752.md`).
  * **Combined recounted Cut 1 saving:** **`-17,929,997` B (`-17.93` MB raw, measured)**, `0` s added kernel time, **low risk**.

---

### 2.2 Cut 2 — Reconstruct `book8` / `bookOk` via `eval%` and replace `173` private `Alias29End*` files (`3,871,097` B) with an `a + r ≤ 29` `FastEnd` DP (**`-3.78` to `-3.84` MB raw, estimated net**)

In the post-Cut-1 `91899752aa` closure, the `173`-file private `Alias29End*` family (`3,871,097` B measured in `LatePrivate2752.md`) and the `10` private `NativeExtraBack0..27` memo files have **two** consumers:

1. Public `src/Uniform2754ChainOrderedProofNativeMoments.lean` (`import Alias29EndFull`), which uses `book8`, `bookOk`, `result8 a b` (`resultEq8 : result8 a b = FastEnd.full book8 a b`), and `previous 0 a b` (via `memoB`/`tails`/`memoSigns` reducing to `FastEnd.second book8 0 a b`) for `a + b ≤ 28`;
2. Private `Uniform2754ChainOrderedProofNativeExtended` (imported by public `src/LateDirectScale.lean:1` and `src/Uniform2754ChainOrderedProofNativeReady.lean:2`), which extends the same lookup via `NativeExtraHub` (`Extra.result a r` and `previous 0 a r`) to **`a + r ≤ 29`** (`30 × 31 / 2 = 465` `(a, r)` pairs).

Crucially, **deleting the `173` `Alias29End*` files also deletes private `Alias29EndRoot.lean:34–35` (`book8 : FastEnd.Book` and `bookOk : book8.valid`)**, which are literal binary trees backed by `Alias29EndBundle` (`3,195,231` B). Both `book8` and `bookOk` must therefore be reconstructed and re-proved in public Lean against the already-public types in `src/Alias29PinAllBank.lean:3–17` and `src/Alias29PinAllScalar.lean:45–53`:

1. **Re-proving `book8 : FastEnd.Book` and `bookOk : book8.valid` without literal trees in source:**
   * In public `src/Alias29PinAllBank.lean:3–9`, `FastEnd.Book` is an inductive binary tree of `Book.line (k j d z v : Nat)` leaves with:
     ```lean
     def valid : Book → Prop
       | line k j d z v => evaluate k j 9 d 1+1 = (z:Int) ∧ evaluate k j 9 d z = (v:Int)
       | fork _ l r => valid l ∧ valid r
     ```
     where `evaluate` is already public in `src/Alias29PinAllCore.lean`, and `Book.readEq` (`Alias29PinAllBank.lean:17`) proves that *any* `t : Book` satisfying `t.valid` returns `((evaluate k j 9 d 1+1).toNat, (evaluate k j 9 d (evaluate k j 9 d 1+1).toNat).toNat)`.
   * Across the full `a + r ≤ 29` domain (`LateDirectScale.lean:15`), `FastEnd.full` and `FastEnd.second` (`Alias29PinAllScalar.lean:48–53`) query `take L k j d i` only for **`k + j ≤ 29` and `d < 5`** (`465 × 5 = 2,325` `(k, j, d)` triples; `Book.read` safely falls back to `evaluate` outside stored keys).
   * Define a computable builder `buildBook29 : FastEnd.Book` that evaluates `(z, v)` via `evaluate k j 9 d` for `k + j ≤ 29, d < 5`, materialize `def book8 : FastEnd.Book := eval% buildBook29` (storing **zero** literal tree source bytes), define a boolean checker `Book.validB : Book → Bool` with `theorem valid_of_validB : b.validB = true → b.valid`, and prove `bookOk : book8.valid` across `15–30` small per-`k` slice modules (`by decide +kernel`).
2. **Replacing the `98` `Alias29EndResult*` + `EndWide`/`EndTails`/`NativeExtraBack*` `Memo` certificates with a verified bottom-up `List` DP (`a + r ≤ 29`):**
   * Patterned directly on public `src/Uniform2754ChainOrderedProofNativeMemo.lean:17–34` (`array3` / `entry3` / `getArray3`), tabulate in bottom-up order:
     1. `ways` / `signed n d` (`n ≤ 29, d ≤ 34`),
     2. `tailVal d a l` (`d ≤ 9, a + l ≤ 29`),
     3. `second book8 d a m` (`d < 5, a + m ≤ 29`, `5 × 465 = 2,325` entries),
     4. `full book8 k h` (`k + h ≤ 29`, `465` entries).
   * Prove `dpSecond_eq : dpSecond d a m = FastEnd.second book8 d a m` (`a + m ≤ 29`) and `dpFull_eq : dpFull k h = FastEnd.full book8 k h` (`k + h ≤ 29`) structurally by `getArray` lookup (`rfl`/`simp`, **zero** `decide +kernel` memo certificates), feeding both `NativeMoments` (`a + b ≤ 28`) and `NativeExtended` / `LateDirectScale` (`a + r ≤ 29`).
* **Net saving, time, and risk (explicitly tagged):**
  * Eliminates **`3,871,097` B measured** (`173` private `Alias29End*` files) plus `10` private `NativeExtraBack0..27` files (`~75` KB inside `ChainOrdered`'s `114,325` B).
  * Replacement code size: **`30 – 90` KB estimated** (`1` builder/DP module + `15–30` small `bookOk` slice modules).
  * **Net Cut 2 saving:** **`3.78 – 3.84` MB raw (estimated net)**; **`60 – 240` s estimated** kernel replay across the `2,325` `evaluate k j 9 d` leaf checks (`< 3.5` GiB RSS per slice); **low–medium risk**.

---

### 2.3 Cut 3 — Lossless Base-85 + lane/sparse-RLE packing of the three large public `Late` tables (**`-2,797,758` B = `-2.80` MB raw, measured & round-trip verified**)

After Cut 1, **`6,180,310` B (`40.5%`)** of the remaining `15.27` MB incremental public `Late` subgraph sits in three pure literal table sets on `origin/main`. The committed script `docs/reduction/scripts/LateDirectDecouple2752.py` (`[LateDirectDecouple2752]` in `docs/reduction/replay.toml`) encodes all **`5,203`** literals across these files, runs a standalone decoder to verify **bit-identical round-trip recovery (`5,203 / 5,203` integers equal)**, and measures the exact UTF-8 byte lengths of the complete replacement Lean modules (including a shared `1,850` B `LatePackDecode.lean` decoder module):

| Table Family (`origin/main`) | Original UTF-8 Bytes | Replacement UTF-8 Bytes | Exact Measured Saving | Encoding & Structural Redundancy (`LateDirectDecouple2752.py`) |
|---|---:|---:|---:|---|
| `src/Uniform2754LateProductCosts.lean` (`1` file, `132` lists, `2,244` multi-lane words) | `2,594,940` B | `1,229,388` B | **`-1,365,552` B (`-1.37` MB)** | Each word in `costs{n}` packs `n + 1` 256-bit lanes (`41,514` lanes total) in units of $2^{-212}$; half are exact $2^{212}$ sentinels or `0`, and remaining lanes carry trailing zero bytes. Tagged lane packing + ASCII Base-85 + `LatePackDecode.lean` (`1,850` B). |
| `src/LateDirectFrames7..28.lean` (`22` files, `2,146` hex literals) | `2,591,177` B | `1,556,008` B | **`-1,035,169` B (`-1.04` MB)** | `2,146` hex literals have only `1,979` unique values (e.g. `f3 = f5 = f7 = f9` and `f4 = f6 = f8` in `LateDirectFrames28`). Deduplicated into `LateDirectFramesPool.lean` (`eval%` `NatBank`, $O(\log N)$ lookup) with zero-byte RLE + Base-85, plus `eval%` on each `Frame` / `Charges` definition. |
| `src/LateDirectTables.lean` (`1` file, `813` hex literals) | `994,193` B | `597,156` B | **`-397,037` B (`-0.40` MB)** | `813` sparse hex words packed with zero-byte RLE + Base-85 into an `eval%`-materialized `NatBank` (`O(\log N)` bit-trie lookup `(tp idx)`). |
| **Total Cut 3 (lossless packing)** | **`6,180,310` B** | **`3,382,552` B** | **`-2,797,758` B (`-2.80` MB)** | **Measured** (`roundtrip_verified=5203`). |

#### Proved decode-equality and kernel-time contract

Packing is lossless in Lean only when the decoded definitions are proved equal to the unpacked tables and do not slow down `decide +kernel`:

1. **Elaboration-time `eval%` materialization (`0` kernel string-decoding time):**
   * `costsArray`, `framePool : NatBank`, each `Frame`/`Charges` record in `LateDirectFrames7..28`, and `tablePool : NatBank` in `LateDirectTables` are materialized at elaboration time via `Mathlib.Tactic.Eval` (`eval%`). In the compiled `.olean` / exported kernel environment, `eval%` emits closed constructor terms (`List Nat`, binary `NatBank` bit-trie of depth $\le 11$, `Frame`, `Charges`) — `LatePack.decode*` is outside the kernel axiom cone and never runs during `comparator` kernel replay. Using binary `NatBank` (`O(\log N)` 11-step bit-trie) rather than flat `List`/`Array.getD` ensures `LateDirectTables` lookup adds negligible kernel reduction steps.
2. **Proved pointwise decode equality (`LatePackVerify.lean`, checked by `decide +kernel` before retiring the raw literal files):**
   * During integration, keep the current literal modules under `.Orig` namespaces in a dev-only verification target `LatePackVerify.lean` (excluded from the 32 MiB submission closure) and prove exact functional equality in the Lean kernel:
     * `theorem packedCosts_decode_eq : ∀ n ∈ List.Icc 7 28, ∀ u ∈ [16, 32, 64], ∀ c ∈ [0, 1], packedCosts n u c = Orig.packedCosts n u c := by decide +kernel`
     * `theorem detail_pool_decode_eq : (∀ j < 560, detailTable.heads j = Orig.detailTable.heads j ∧ ...) := by decide +kernel` (covering all `813` branches of `detailTable` and `poolTable`)
     * `theorem frames_decode_eq_{7..28} : x16 = Orig.x16 ∧ f2 = Orig.f2 ∧ ... ∧ a10 = Orig.a10 := by decide +kernel` (covering all `2,146` `Frame`/`Charges` fields across `N7..N28`).
   * In the shipped package itself, every downstream consumer (`LateDirectAtomHigh0..2`, `LateDirectAtomLow0..2`, `LateDirectFourthHigh/Low`, `LateDirectPool1..5`, `LateDirectPrefix0..5`, `LateDirectState7..28`, `LateDirectDates7..28`, `LateDirectCharges7..28`, `LateDirectReady7..28`, and `FormulaRows`) runs `by decide +kernel` directly against the materialized `detailTable`, `poolTable`, `Frame`, `Charges`, and `costs`, discharging the exact unmodified `lateDirect2752` and `incompleteFormula` theorems.

---

### 2.4 Status of `ChainLateProofH*` (`2,205,165` B retained in baseline budget; previous convolution cut withdrawn)

In `70f0e3282f`, an earlier Cut 3 proposed replacing the `7` private `ChainLateProofH*` files (`2,205,165` B) with a fresh convolution bound on `(templates h m).card`. **That argument is withdrawn:**

* `ChainLateProofH*` (`H9` `1,270,224` B, `H8` `581,712` B, `H7` `242,900` B, plus `H2..H6`/`Profiles`) are **not** literal template lists; they are memo-graph certificates proving that `packed h (-1) 0 31` evaluates to `lookup` (`ChainLateProofProfiles.lean:26–39`, `H7.lean:6`), while `theorem general (h m : ℕ) (hh : h ≤ 11) (hm : m ≤ 30) : (templates h m).card ≤ digit (packed h (-1) 0 31) m` is already public in `src/Uniform2754ChainLateProofDecode.lean:36` (`m ≤ 30`, consumed via `shapeCount` / `shapeBound` at `src/Uniform2754ChainLateProofMoment.lean:19` and `39`).
* Because profile counts reach $\sim 10^{13}$ and total late slack is only `1,562,223` ticks, a looser convolution upper bound need not satisfy `≤ shapeCount h m` or preserve `lateSum ≤ 1144`.
* Accordingly, **the main `B2` budget in §4 retains the full `2,205,165` B raw for `ChainLateProofH*` (`0` B assumed saved here)**. Any future Stage-2 compression of `H7..H9` must preserve exact values of `digit (packed h (-1) 0 31) m` (`m ≤ 30`) by evaluating the exact base-`radix` recurrence `ChainLateProofDecode.join` (`src/Uniform2754ChainLateProofDecode.lean:27`) over a memoized `(l, r)` state array rather than relaxing the bound.

---

## 3. Open obligations (`FormulaRows` and the `225` post-Cut-1 frontier imports)

To turn `Uniform2752LateFormulaCore.lateFormulaCore : FormulaRows → Edge.late * 10^6 ≤ 1144` (`src/Uniform2752LateFormulaCore.lean:11, 21`) into an unconditional `lateSum ≤ 1144` with `0` missing imports:

1. **Discharging `FormulaRows` (`src/Uniform2752LateFormulaCore.lean:11`, currently OPEN):**
   * Requires **`22 × 3 × 2 = 132`** `Fast.RowChecks Fast.formulaBank n u c` kernel checks (`7 ≤ n ≤ 28`, `u ∈ {16, 32, 64}`, `c ∈ {0, 1}`).
   * Emit `22` small per-load driver modules `Uniform2752LateFormulaRows07..28.lean` (`6` `(u, c)` `decide +kernel` checks per module, **`35 – 55` KB raw total estimated**), kept in Tier-1 isolated slots (`11–22` file slots, `< 3.5` GiB RSS each, **`600 – 1,400` s estimated** replay time).
2. **Resolving the `225` post-Cut-1 missing frontier imports (`4,949,448` B in `LatePrivate2752.md` after `Alias29End*` removal, `~4,874,448` B after Cut 2's `~75` KB `NativeExtraBack*` removal; `456,684` B already in frozen `S` / `LowBalance`):**
   * **`16` frontier imports that resolve in neither git tree** (`Uniform2754LateExactPrefixBound`, `Split`, `Round`, `Count`, `Backward`, `Quote`, `Slots`, `Signals`, ..., plus `Uniform2754LateWeightedTable0,1,2,8`): confirmed generated out-of-tree from public `src/Uniform2754LatePrefix*.lean` and `src/Alias29Alphabet.lean` by **`generators/Uniform2754LateExactPrefix.py`**, producing **`123` net new modules = `416,494` B measured** (matching `LatePrivate2752.md`'s `Late | 123 | 416494` row byte-for-byte; `Uniform2754LateExactPrefixFold.lean` `7,695` B is already in `src/`).
   * **`7` `ChainLateProofH*` modules (`2,205,165` B measured):** ported intact (retained in budget per §2.4).
   * **Remaining non-`S` private modules (`1,871,105` B measured raw in `LatePrivate2752.md` before Cut 2's `~75` KB `NativeExtraBack*` removal $\to$ `~1.80` MB raw):** `28` `ChainPrefixProof*` files (`1,258,538` B, required by the `12` direct low loads `3..6`), `Uniform2753Sides` (`28` files = `66,846` B, reproducible from `LateIncompleteCensus`), and small `ChainScalar` (`149,078` B), `HighSourceOrbit` non-`Prices` (`128,640` B), `ChainRepair` (`121,169` B), `ChainOrdered` non-`ExtraBack` (`~39` KB), and `Other` (`32,509` B) glue.
   * **Shared frozen-`S` intersection (`456,684` B measured in `LatePrivate2752.md`):** `3` `HighSourceRolling` files (`444,946` B), `HighSourceOrbitPrices` (`4,171` B), and `ChainLateProofTicks` (`7,567` B) are shared with `LowBalance` (counted once across `6.2` / `6.3`).

---

## 4. Reconciled byte, time, memory, and risk ledger for `B2` (`6.3`)

| Stage of `B2` (`LowInputs.late : lateSum ≤ 1144` over `a57edc0658`) | Incremental Public + Ported Raw (MB) | Unported Private / Generated Raw (MB) | Combined Incremental Raw (MB) | Evidence (`measured` vs `estimated`) |
|---|---:|---:|---:|---|
| **0. `Uniform2752LateFormulaCore` baseline (`91899752aa` over `a57edc0658`)** | `19.08` MB (`3,037` mods) | `22.95` MB (`419` mods) | **`42.03` MB** (`40.08` MiB) | **Measured** (`19,077,698` B + `22,947,422` B) |
| **1. After Cut 1** (`Inputs` moved to `InvoiceSplit`; `batchedFit`, `factoredFit`, `pay2753`, `target2753` pruned; `SmallPanelComplete` severed; `PairedLowComplete` already in base) | `15.27` MB (`2,108` mods, `-3.80` MB) | `8.82` MB (`-14.13` MB) | **`24.10` MB** (`-17.93` MB) | **Measured** (`-3,803,120` B pub, `-14,126,877` B priv) |
| **2. After Cut 2** (`eval%` `book8` + `bookOk` slices + `a + r ≤ 29` `FastEnd` DP replacing `173` `Alias29End*` + `10` `NativeExtraBack*` files) | `15.30 – 15.36` MB (`+30–90` KB est.) | `4.87` MB (`-3.95` MB) | **`20.17 – 20.23` MB** (`-3.86` to `-3.92` MB incl. `ExtraBack*`) | **Measured** `3,871,097` B `Alias29End*` removed; replacement **estimated** (`30–90` KB) |
| **3. After Cut 3** (lossless Base-85 + lane/`NatBank` packing on `LateProductCosts` `-1.37` MB, `LateDirectFrames7..28` `-1.04` MB, `LateDirectTables` `-0.40` MB) | `12.51 – 12.57` MB (`-2.80` MB) | `4.87` MB | **`17.38 – 17.44` MB** (`-2.80` MB) | **Measured** `-2,797,758` B (`LateDirectDecouple2752.py`, `5,203` literals verified) |
| **4. After `FormulaRows` (`132` checks) + porting remaining non-`S` frontier** (incl. `0.42` MB generated `LateExactPrefix*`, **`2.21` MB `ChainLateProofH*` retained**, `1.80` MB `ChainPrefixProof*`/glue; `0.46` MB shared `Rolling`/`OrbitPrices`/`Ticks` deduplicated with `LowBalance`) | **`16.96 – 17.04` MB** (`0` missing) | **`0.00` MB** (`0` missing) | **`16.96 – 17.04` MB raw pre-`dead3`** | **Estimated** combined pre-`dead3` total (sum of measured files + `35–55` KB est. `FormulaRows` + `30–90` KB est. Cut 2 DP) |
| **5. After `B3a` (`dead3` + layout minify)** (`11.37–11.45` MB non-table proof/support + `2.21` MB `H*` + `3.38` MB Base-85 tables = `16.96–17.04` MB $\to$ `3.45–4.55` MB surviving proof/`H*` + `3.21` MB tables) | **`6.66 – 7.76` MB** *(or **`5.49 – 6.59` MB** w/ 8-step backward-DP `costsComputed`)* | `0.00` MB | **`5.49 – 7.76` MB** | **Estimated** from `f9d2b4ebb5` minification ratios |
| **6. Final Packaged `6.3` (`+B3b` internal alpha-rename + delimiter whitespace)** | **`5.45 – 6.45` MB** *(or **`4.30 – 5.30` MB** w/ 8-step backward-DP `costsComputed`)* | `0.00` MB | **`4.30 – 6.45` MB** (`4.10 – 6.15` MiB) | **Estimated** packaged range; fits within `ByteBudget2752.md`'s `+4.15` to `+9.05` MB overall `32.00` MiB gate margin |

### 4.1 Optional constructive elimination of `Uniform2754LateProductCosts.lean` (`-1.23` MB packed / `-2.59` MB raw)

* Even with **`ChainLateProofH*` (`2.21` MB raw) retained intact** and **pure lossless packing** (Cut 3), packaged `6.3` lands at **`5.45 – 6.45` MB** (`+3.60` to `+4.60` MB above `ByteBudget2752.md`'s `1.85` MB aggressive `6.3` target), keeping the full submission inside `33.554` MB (`28.1 – 34.0` MB; central `30.5` MB = `29.1` MiB `< 32.00` MiB).
* To recover another **`-1.15` to `-1.20` MB packaged** cleanly if margin is tight: `Uniform2754LateProductCosts.lean` (`1.23` MB after Cut 3) is deterministically defined by an 8-step backward DP from `proposed n u c` (`lastOK` at block `8` sets `costAt C 8 i k := pack (n - k + 1) cell`, and `fullOK` / `firstOK` step `b = 7 .. 0` via `dot` / `dotZero`). Materializing `costsArray` via `eval% computeAllCosts132` (~`80` lines) instead of `costsBlob` eliminates `costsBlob` (`-1.22` MB) with identical `.olean` output, bringing packaged `6.3` down to **`4.30 – 5.30` MB** (`27.0 – 32.8` MB total submission).

### 4.2 Time (`carbon-1`), memory (`carbon-2`), and risk summary

* **Time (`carbon-1`):** `LateDirectChecked` (`22` `LateDirectReady7..28` modules) is **measured** at `1,162 – 2,489` CPU s; `FormulaRows` (`132` checks across `22` load files, **`600 – 1,400` s estimated**) + Cut 2 `bookOk` slices (**`60 – 240` s estimated**) + `12` small-load prefix files + `ChainLateProofH*` add **`~900 – 2,100` s estimated** replay time. All Cut 3 Base-85 tables decode via `eval%` at elaboration time into binary `NatBank` / closed terms (`0` s kernel string-decode overhead).
* **Memory & entry slots (`carbon-2`, `build-quirks.md`):** Keep `22` `LateDirectReady7..28` + `11–22` `FormulaRows` + `ChainLateProofH8/H9` in isolated Tier-1 worker files (`35–46` slots, `< 3.5` GiB RSS each, within `PackShrink2752.md`'s `260–350` Tier-1 budget).
* **Risk:** **Low** on Cut 1 (`-17.93` MB measured, 4 small file edits) and Cut 3 (`-2.80` MB measured, `eval%` + `decide +kernel` verified equality); **Low–Medium** on Cut 2 (`-3.78` to `-3.84` MB estimated net, `book8`/`bookOk` rebuild + `465`-pair `List` DP).

# Fast Kernel Replay for the Late Bill and Incomplete Line (`LateFast2752`, `C4 + C4+`)

Base revision: `origin/main` at `9a38d48909dbdc541d6ea124a7cae6cdebba8eae`.
Forecast anchor: `docs/reduction/TimeBudget2752.md` (`v3`, `971b4507e978da417736e19164edcd0e6f25cb4f`), Row 4 (`Late + IncompleteD1`), Row 8 (`Unwritten Lean`, item `6.3`), and Cut `C4` (`5,000–7,800 wall s`).
Byte-budget companion: `docs/reduction/LateDirectDecouple2752.md` on `bramcohen/carbon-3-late-direct` (`31a5ed0e80`, item `B2`) and `bramcohen/neon-3-LateFastEndDP` (`03efc2b27c`).
Verification script: [`docs/reduction/scripts/LateFast2752.py`](scripts/LateFast2752.py) (registered in [`docs/reduction/replay.toml`](replay.toml)).

---

## 1. Executive summary and scope separation (`+72 MB` 22-input supplier side)

Every module touched by `LateFast2752` belongs **exclusively to the `+72 MB` 22-input supplier side** (`Uniform2752LocalFourM1.lean:26` `LowInputs.late : lateSum ≤ 1144` under checklist `6.3`, plus checklist `2.1.5` `IncompleteD1` `Uniform2754IncompleteAreaForwardSweep.lean`). None of these modules lies in the `53,961,727 B` `01f2b8d812` (`Uniform2752FinalAssembly2752`) base closure, so there is **zero overlap** with Cuts `C1`, `C2`, `C3`, `C6a` (`PairedHighFast2752`), `C7`/`C7+`, or `C8` (`RankCertFast2752`).

In `TimeBudget2752.md` (`v3`, `22,590–37,690 wall s` vs the **`34,500 wall s` slow-runner design gate**), Cut **`C4`** (`5,000–7,800 wall s`: `-4,800 to -7,400 s` replay, `-150 to -290 s` build, `-50 to -110 s` export) credited:

1. `AreaBlocks2752.md`'s 56-lane `D = 8` forward block-start transposition on `2.1.5` (`+9.25 μG`, already booked against the `114 μG` low-bill spare), and
2. Retiring `Uniform2754LateProduct*`'s `59` `RateFixed*` / `520 MB` private cone via formula rates (`91899752aa` `Uniform2752LateFormulaCore`) plus `carbon-3`'s Cut 1 (`SmallPanelComplete` severing) and Cut 2 (`FastEnd` `book8` + `465`-pair `List` DP retiring `173` `Alias29End*` files).

However, `v3` left **`2,140–3,940 wall s` of post-`C4` residual** split across Row 4 (`1,390–2,190 wall s`) and Row 8's `6.3` `FormulaRows` allowance (`750–1,750 wall s`), and exposed four severe kernel-replay bottlenecks:

* **Critical trap in naive `FormulaRows` (`91899752aa` `src/Uniform2752LateWords.lean`):** `Fast.formulaBank` is an **uncached function** that calls `Box.eval u b e (d - e) i o t` (`457,504`-bit packed bivariate polynomials with `473,280`-bit `geom` GMP divisions) per `(k, d, p)` digit across `132` `(n, u, c)` triples (`~118,800×` redundant `Box.eval` re-evaluations), packs `formulaBank` into `2,583,552`-bit integers, and runs `Uniform2754LateProductRunRaw.withSlots` with **unmemoized quadratic recursion** (`checkFields` + `maxPrice` invoke `Digits.next` `~600` times per row on `645,888`-bit integers instead of `≤ 28` steps). Unmodified, `132` `RowChecks Fast.formulaBank` declarations would exceed `36,000 s` alone.
* **Measured `2,996.03 CPU s` in `LateDirectPool1..5.lean` (`2,489.11 s`) + `LateDirectPrefix0..5.lean` (`506.92 s`):** `Pool1..5` (`5` files, `66,925 B`, `203` `decide +kernel`) runs `116` unfactored `2,338`-point 4D loops per family over `470,960`-bit packed integers (`271,208` `470,960`-bit `geom` divisions in `Pool4` alone, `1,043.39 s` measured; `Pool5` `810.54 s` measured), while `281` separate `decide +kernel` declarations wipe Lean's per-declaration `m_whnf_cache` and rebuild `FastRows.packed b` (`2,004,504` bits) and `FastEnd.projectAll b` (`160,000` bits) `281` times.
* **`3,540` `decide +kernel` declarations across `88` `LateDirect{Charges,Dates,State,Ready}7..28.lean` files (`377,140 B` measured):** Heartbeat-sliced `Pass` chains (`kept8_0..20`, `b4range_0`, `d32..43`) wipe `m_whnf_cache` `3,540` times, repeatedly rebuilding `Span.terminalLevels.read`, `optPeak`, and `Tape.full` directory maps.
* **`99,760`-bit packed `Row.P : Nat` in `Uniform2754IncompleteAreaForwardSweep.lean` (`2.1.5`):** Packing `43` entries of `20 × 116 = 2,320` bits into one `99,760`-bit `Nat` per row causes `Sweep.gather` (`43` `99,760`-bit shift-masks + `43` big-shift additions per row) to consume **`6.2 s / 11.1 s` (`56%`)** of measured sweep time and **`8.3 GB` peak RSS** (capping `S = 20`, `1,456` sweeps across `56` lanes = `~2.8 thread-h` in `AreaBlocks2752.md` §5).

`LateFast2752` locks in `v3`'s **`5,000–7,800 wall s` `C4` credit** and adds four algebraic kernel rewrites (**`C4+`**) that cut an **additional `-1,200 to -2,100 wall s` (`-1,120 to -1,910 s` serial replay, `-60 to -140 s` 2-CPU build, `-20 to -50 s` export)** strictly below `v3`'s `37,690 s` pessimistic upper bound, while eliminating **`-2,946,000 to -2,997,000 B` of raw public source** (**`-1.45 to -1.55 MB` extra packaged bytes beyond `carbon-3`'s `LateDirectDecouple2752.md` Cut 3**, including `100%` constructive deletion of the `2,594,940 B` `Uniform2754LateProductCosts.lean` witness table) and **`-100` net public files** at **`0.000 μG` additional budget shift**.

---

## 2. Four orthogonal kernel transformations (`C4+.1`–`C4+.4`)

### 2.1 `C4+.1` — Unified incremental-`mulLinear` `BoxPoly29` rate engine (unifying `Prefix0..5`, `Pool1..5`, and `FormulaRows`)

**Key mathematical observation.** Three separate subsystems in `6.3` compute rate polynomials over the exact same four 4D `Alias29Alphabet` blocks (`top` $r=255,\text{cap}=7$; `second` $r=255,\text{cap}=6$; `middle` $r=1445,\text{cap}=8$; `last` $r=2025,\text{cap}=7$):

1. `LateDirectPrefix0..5.lean` (`6` files, `22,638 B` measured, `78` `decide +kernel`, **`506.92 CPU s` measured**) checks `detailTable` for $e + l \le 10$ across `f = 0..5` via `27,104`-bit `Ten.eval` and `457,504`-bit `Box.eval`.
2. `LateDirectPool1..5.lean` (`5` files, `66,925 B` measured, `203` `decide +kernel`, **`2,489.11 CPU s` measured**) checks `poolTable` for $d \le 28$ across `f = 1..5`. Its sole downstream consumer is `LateDirectBankPool.merged_le` (`src/LateDirectBankPool.lean:32–47`), which requires only:
   $$\mathrm{Blend.combine}\;\bigl(\mathrm{Direct.deck}\;(\mathrm{Bank.width}\;f)\;(\mathrm{Bank.block}\;f)\bigr)\;28\;k\;d\;i\;o\;s \le \mathrm{Bank.read}\;\mathrm{poolTable}\;(\mathrm{Bank.pool}\;f\;k\;d\;i\;o)\;s.$$
   By `Uniform2754ChainLateProofSatPooled.pooledDotEq` (`src/Uniform2754ChainLateProofSatPooled.lean:24`) and `Direct.rate_fetch` (`src/LateDirectRate.lean:33`, which holds for **all** $b$ including $b = 8$),
   $$\mathrm{Blend.combine}\;(\mathrm{Direct.deck}\;u\;b)\;28\;k\;d\;i\;o\;s = \sum_{e=0}^{d} \binom{d}{e} \sum_{t=0}^{2} K(u, b, k, e, d-e, i, o, t, s).$$
   Thus `LateDirectPool1..5` does **not** need `LateDirectBankSums.lean`'s unfactored `2,338`-point 4D loop or `Uniform2754ChainFootprintGatherSource.combined` at all: `f = 1..4` (`1,678.57 s` measured) is a trivial binomial sum of the **exact same** 2D+2D factored $K$ matrices already required by `FormulaRows`, and `f = 5` (`b = 8`, `810.54 s` measured, `cap 8 = 7` $\implies 9 \times 9 = 81$ outer/inner coordinates) is computed by the exact same 2D+2D factored `Box` pass at $b = 8$.
3. `FormulaRows` (`6.3.1.2`) needs `count u b k d e i r` ($b < 8$, $k + d \le 28$) across `f = 0..4` (`6` active `(u, b, i)` channels by `Uniform2754LateProductRateShare` and `Box.absent`: `(64,0,F)`, `(16,1,F)`, `(32,1,F)`, `(64,1,F)`, `(16,2,F)`, `(16,2,T)`).

**Replacing `457,504`-bit packed `Box.eval` with incremental degree-1 `Poly29` (`Array Int`, $\le 526$-bit words $< R = 2^{544}$, zero divisions):**

1. **4-block `Array Nat` grid cache (`buildBlockGrid`):** Unpack `Alias29Alphabet` (`255 + 255 + 1445 + 2025 = 3,980` 16-bit words) **once** into `cnt : Array Nat` ($11^4 = 14,641$ entries) and `mass : Array Nat` ($10^4 = 10,000$ entries). Because `max_digit == cap` on all four blocks (`7, 6, 8, 7`, verified by `LateFast2752.py`), `FastRows.packed b` (`2,004,504` bits) and `FastEnd.projectAll b` (`160,000` bits) are never evaluated during kernel checks (`bridge lemma`: `grid_cnt_eq` / `grid_mass_eq` proved once by a tiny 4-block check or induction on `acc`).
2. **Degree-1 `mulLinear` recurrence (`Poly29 := Array Int`, length $\le 29$):** In `Alias29.PairLite`, every coordinate factor `offer0..3`, `low`, `high`, and `center` is **linear in $R$** ($c_0 + c_1 R$ with $c_0, c_1 < 2^{18}$), and `reserve` is linear ($d_0 + d_1 R$ with $d_0, d_1 < 2^{33}$). Instead of packing $R = 2^{544}$ and $B = 2^{15776}$ into `457,504`-bit integers and dividing `473,280`-bit powers in `Fold.geom`:
   * Define `mulLin (P : Array Int) (c0 c1 : Int) : Array Int` (`2` `< 18`-bit scalar multiplications per active degree $s < 29$).
   * In `inner(e, z, w)`: for each active `(x, y)` with `mass > 0` ($\le 81$ or $\le 100$ points), start `cur := basePoly` at $k = 0$ and step $k = 0 \to 28 - e$ via `cur := mulLin cur ctr0 ctr1`, accumulating directly into the four `(x ≤ cap, y ≤ cap)` quadrants. Zero `geom` divisions; zero degree-$k$ convolutions.
   * In `gather(e, l)`: hold `cur_zw(v, a, c, z, w) : Array (Array Int)` at `uh = 0` (`cur_zw := inner`) and step `uh = 0 \to 28 - e` incrementally via `mulLin row hi0 hi1` (`2` `< 18`-bit multiplications per coefficient instead of convolving with `high^uh`).
   * **Measured bit-width (`LateFast2752.py` across the full `e + l ≤ 28` domain):** Every intermediate and final `Poly29` coefficient across all 8 channels (`f0..f5`) satisfies **`|coeff| < 2^526 < 2^544 = R`** ($\le 9$ 64-bit limbs vs `7,360` limbs in `Box.eval` — **`817×` narrower integers**, and strictly below `Box.eval`'s `2^544` radix `R`).
   * **Full Python verification (`LateFast2752.py`, zero sampling):** All 8 channels (`f0..f5`, all `e + l ≤ 28`) pass **100%** of `detailTable` (`69,808 / 69,808` active-channel checks, `0` fails) and **100%** of `poolTable` (`119,770 / 119,770` active-channel checks, `0` fails) directly inside `replay_notes.py LateFast2752`.
   * **Files retired (`-14` public files, `-97,753 B` measured, `281 → 2` `decide +kernel` declarations):** Deletes `LateDirectPool1..5.lean` (`5` files, `66,925 B`), `LateDirectPrefix0..5.lean` (`6` files, `22,638 B`), `LateDirectBankSums.lean` (`4,826 B`), `LateDirectBankSumsEq.lean` (`1,042 B`), and `LateDirectTen.lean` (`2,322 B`), replaced by `LateDirectPoly29.lean` + `LateDirectTablesFast.lean` (`2` files, `~14–20 KB` raw).

---

### 2.2 `C4+.2` — Direct `b = 8 → 0` backward-DP `FormulaRows` + 2D `Array Nat` `withSlotsArr` (retiring `100%` of `Uniform2754LateProductCosts.lean` + `23` `Last*` files)

**Eliminating three `FormulaRows` bottlenecks and the `2.59 MB` `Costs` table simultaneously:**

1. **Single-pass 2D `Array Nat` `withSlotsArr` (replacing `~600×` `645,888`-bit `Digits.next` calls/row):**
   * In `src/Uniform2754LateProductRunRaw.lean:16–36`, `checkFields` calls `iter p m x t` from `0` for each $t < d$ ($d(d+1)/2 \le 406$ calls) and `maxPrice` re-evaluates `iter` at $d, d-1, d-2$ (`~200` more calls) on `29 × 29 × 768 = 645,888`-bit integers.
   * Replace with `stepGridArr (p : Digits.Options) (m rem : Nat) (G : Array (Array Nat)) : Option (Array (Array Nat))` over the active lower triangle $e + l \le \mathrm{rem} + 2$ (`< 420`-bit cells, checking `< 2^420` inline at each step) in **one forward loop $t = 1..d$**, retaining snapshots at $t \in \{d-2, d-1, d\}$ for `maxPriceArr`. Prove `withSlotsArr_sound : withSlotsArr p d G = some v → ∃ w, packGrid (d+1) G = some w ∧ withSlots p d w = some v` (~70 lines of structural induction using existing `Digits.next` cell lemmas in `src/Uniform2754LateProductArray.lean`).
2. **Unpacked `< 393`-bit rate array `vTable` + hoisted `lanesByJ`:**
   * From the `f0..f4` `BoxPoly29` output already computed in `C4+.1`, form `vTable[fi][k][d][e] : Array Nat` via `((c <<< 304) + D_unit - 1) / D_unit` once (`963,789` nonzero words, all $\le 393$ bits, `< 95 MB` Lean heap).
   * For each `(n, u, c)` and block $b \in \{7..1\}$, precompute `lanesByJ[j]` ($0 \le j \le n$, `4(j+1)` `< 336`-bit integers) **once** per `(b, n, u, c)` instead of per `(k, d, e)`, then accumulate scalar `< 730`-bit dot products `∑ rv * ln[r]` without ever constructing `2,583,552`-bit `formulaBank` or `89,088`-bit `vector` integers.
3. **Direct `b = 8 → 0` kernel backward DP and explicit `(C : Witness)` glue parameterization (`0 B` `Uniform2754LateProductCosts.lean`):**
   * Currently, `costs n u c : Witness` (`Uniform2754LateProductCosts.lean`) is hard-coded in `src/Uniform2754LateProductSetup.lean:2,16,21,29,36` (`setupOK`, `fullOK`, `firstOK`, `lastOK`, plus dead test `setupTest`) and threaded without an explicit `Witness` parameter through `RowChecks.lean`, `Axis.lean`, `Last.lean`, `EndRows.lean`, `EndBound.lean`, `EndRoot.lean`, `Series.lean`, and `LateIncompleteSeries.lean` (`9` small glue files = `22,327 B` measured total).
   * **Exact witness-decoupling interface (`9` small in-place edits, `0` extra files):**
     1. `Uniform2754LateProductSetup.lean`: delete `import Uniform2754LateProductCosts` and dead `theorem setupTest`; parameterize `setupOK (C : Witness) n u c`, `fullOK (C : Witness) ...`, `firstOK (C : Witness) ...`, and `lastOK (C : Witness) ...`.
     2. `Uniform2754LateProductRowChecks.lean`, `Axis.lean`, `Last.lean`, `EndRows.lean`, `EndBound.lean`, `EndRoot.lean`, `Series.lean`: pass `(C : Witness)` explicitly to `Fast.RowChecks A C n u c`, `Axis.check C ...`, `terminalCheck C n u c`, `final_certified`, `Axis.certified`, `end_dominated`, `LastRows C n u c`, `stepCost C n u c b`, `SeriesChecks C n u c`, and `series_start`.
     3. `Uniform2754LateIncompleteSeries.lean`: delete `import Uniform2754LateProductLastAll`; change `weightedIncomplete_of_series` to take `(series : ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 → ∃ C : Witness, terminalCheck C n u c = true ∧ SeriesChecks C n u c)` and extract `Classical.choose` to feed `root_of_last` and `series_start` (with the sole caller `Uniform2754ChainLateProofDpIncompleteClosed.lean` / `Uniform2752LateFormulaCore.lean` supplying the DP existential witness).
   * Define `synthBlock8 n u c : Array Nat × Array Nat` directly from `fastH` and `fastPeak` (`dp8 = max(last, one, two) + 1`), step $b = 7 \downarrow 1$ via `stepBlockArr rates04 n u c b (cF, cT)` setting `c_prev[k] := dp_val + 1` (satisfying `v + 1 ≤ cap` by reflexivity!), step $b = 0$ to `c0`, and check `setupOKArr` + `priceOKArr n u c c0 = true`.
   * **Verified in full by `LateFast2752.py` across all `132 / 132` `(n, u, c)` triples (`41,514` synthesized DP cells across `b = 8..0`):**
     * All `4,884 / 4,884` synthesized block-8 cells satisfy `dp8 ≤ costAt (costs n u c) 8 i k` (`0` cells above stored `Costs.lean`),
     * All `132 / 132` triples pass the full `b = 8 → 0` backward DP (`withSlotsArr` `< 2^420` field checks, `safe` `≤ 2^242` checks, `fits` `< 2^248` checks, `bankOK`, `P == Q`, and `priceOK n u c c0`) with **`0` failures and `0.000 μG` shift** (identical `price n u c`).
   * **Crucial `m_whnf_cache` sharing rule:** Bind `let rates04 := buildRates04` inside **one** top-level `decide +kernel` certificate `lateShared04_ok : checkTablesAndRows04 = true` (`checkTables04 rates04 && checkAllTriples132 rates04`), while `tables_b8_ok : checkTables5 = true` certifies `f5` (`b = 8`). That guarantees `comparator` (`env.replay`, whose `m_whnf_cache` is per top-level declaration) evaluates `BoxPoly29` **at most once** across the entire replay, at **`< 0.45 GiB` estimated peak RSS** *(unmeasured in Lean; estimated from `< 95 MB` `vTable` heap + `≤ 526`-bit `Array Int` temporaries)*. During 2-CPU `lake build Solution` (with `set_option debug.skipKernelTC true` at packaging), elaborating `by decide +kernel` skips kernel `is_def_eq` reduction and finishes in `< 1 s` (estimated).
   * **Files & bytes retired:** Completely deletes **`src/Uniform2754LateProductCosts.lean` (`2,594,940 B` measured raw = `-2.59 MB` raw, saving an extra `-1.23 MB` packaged beyond `carbon-3`'s Base-85 `costsBlob` in `LateDirectDecouple2752.md` §4.1, plus `0 B` `.olean` witness AST)** and **`23` `Uniform2754LateProductLast*` files (`Last7..28.lean` + `LastAll.lean` = `25,486 B` measured raw, `132` `decide +kernel` declarations)**. *(Optional companion packing: applying `carbon-3`'s Base-85 `NatBank` to `src/Uniform2754LateProductEndData.lean` shrinks its `271,906 B` sparse hex table to `~45 KB`, saving another `-220 to -230 KB` raw.)*

---

### 2.3 `C4+.3` — Per-load single-declaration hoisting on `LateDirect{Charges,Dates,State,Ready}7..28.lean` (`88 → 22` files, `3,540 → 22` `decide +kernel`)

Currently, each load $n \in \{7..28\}$ is split across four files (`LateDirectCharges{n}.lean`, `Dates{n}.lean`, `State{n}.lean`, `Ready{n}.lean` = **`88` files, `377,140 B` measured, `3,540` `decide +kernel` declarations**). Every `kept{8,9,10}_{0..20}` slice in `Charges{n}` (`1,713` declarations) and `b{4,6,8}range_0` slice in `State{n}` (`825` declarations) was split solely for interactive `maxHeartbeats`, forcing `comparator` to wipe `m_whnf_cache` `3,540` times and re-evaluate `Span.terminalLevels.read (4*b + c)`, `optPeak`, `Directory` hash lookups, and `Tape.full n (b+1)` thousands of times.

**Design:**

1. In `LateDirectLoadFast.lean` (~110 lines), define a single boolean checker `checkLoadAll (n : Nat) (x16 x32 x64 : Frame) (fs : Nat → Frame) (a8 a9 a10 : Charges) (u8 u9 u10 : Nat → Nat) (N16 N32 N64 : Nat) : Bool` that:
   * Materializes the `12` `Span.terminalLevels.read (4*b + c)` matrices ($b \in \{8,9,10\}, c \in \{0..3\}$) and `(n+1) × (n+1)` `optBase` / `optPeak` `Array Nat` tables **once** in `let` bindings, checking `Dates` (`d32..43`), `pool8..10`, and `kept8..10` (`0 .. A.size` in one loop),
   * Materializes `Tape.full n b` ($b = 2..11$) and `(prices b).book key indexMap b n` ($b = 8..10$) **once** in `Array`-backed structures, checking `PagePass` for `f2..f10` (shared across widths!) and `x16, x32, x64` plus `start` for `u ∈ {16, 32, 64}`.
2. Prove `load_of_checkLoadAll` once (~65 lines) lifting `checkLoadAll n ... = true` to `Load n 16 N16 ∧ Load n 32 N32 ∧ Load n 64 N64`.
3. Collapse each `LateDirectReady{7..28}.lean` to **1 `decide +kernel` theorem `all_ok : checkLoadAll n ... = true`** (`3,540 → 22` `decide +kernel` declarations) and **delete all `66` `LateDirect{Charges,Dates,State}7..28.lean` files (`-331,960 B` measured raw)**.

---

### 2.4 `C4+.4` — Unpacked `Row.P : Array Nat` in `Uniform2754IncompleteAreaForwardSweep.lean` (`2.1.5` `IncompleteD1`)

In `AreaBlocks2752.md` §5 (`src/Uniform2754IncompleteAreaForwardSweep.lean:51–90`), one `1,280`-row forward sweep at `S = 20, D = 16` measured **`11.1 s` user CPU** and **`8.3 GB` peak RSS** (`~180 s/lane` $\times 56$ lanes = `~10,080 CPU s` = `2.8 thread-h`), of which:

* **`6.2 s / 11.1 s` (`56%`)** is spent purely in `Sweep.gather`, which performs `43` `s.entry` shift-masks `(row.P >>> (k * 2320)) &&& MV` on a **`99,760`-bit packed integer `row.P : Nat`** (`110 µs/read`) and `43` left-shift additions `<<< ((row.pos - lo) * 2320)` into a `99,760`-bit accumulator `X`, and
* **`8.3 GB` RSS** (`~1.7 MB/row` of `99,760`-bit GMP allocation history across `2,048` rows) prevents increasing `S` beyond `20` blocks/sweep (`26` sweeps/lane $\times 56$ lanes = `1,456` sweeps).

**Design:**

1. Change `Row.P` in `Uniform2754IncompleteAreaForwardSweep.lean` from a packed `99,760`-bit `Nat` to **`P : Array Nat`** of length $\le 43$, where `P[k]` stores the `S`-lane SIMD word (`S * w` bits) directly, and `gatherArr` produces an `Array Nat` of length $\le 43$ by `O(1)` array indexing `row.P[cut - row.lo - 1]!` (**zero `99,760`-bit shifts, zero `99,760`-bit masks**).
2. Keep the intra-block `S`-lane SIMD arithmetic in `residD` / `bankV` / `costRow` (`S` blocks packed in one `S * w`-bit word), applying `costRow` over the $\le 43$ entries of `Array Nat` and computing prefix sums `P[k+1] = P[k] + v[k+1]` in `O(43)` `S * w`-bit additions.
3. Update `Uniform2754IncompleteAreaForwardSweepOK.lean` (~90 lines: replacing `Digits` extraction across entry index `k` with `Array.getElem` — **simpler** than the bit-slice proof!).
4. Eliminating the `6.2 s` `gather` bottleneck and `99,760`-bit row allocations is **estimated** to drop per-sweep peak RSS from `8.3 GB` (measured in `AreaBlocks2752.md` §5) to **`< 1.2 GiB` (estimated, unmeasured in Lean)** and allow **`S = 64` blocks/sweep** (`256 / 64 = 4` sweeps/side = `8` sweeps/lane vs `26`, `448` sweeps total vs `1,456`), reducing 56-lane `D = 8` kernel replay from `1,800–2,800 s` post-`C4` to **`400–800 s` (estimated)** (`0.000 μG` additional shift beyond `AreaBlocks2752.md`'s `+9.25 μG`).

---

## 3. Exact reconciliation with `TimeBudget2752.md` (`v3`) and `LateDirectDecouple2752.md` (`B2`)

### 3.1 Wall-time ledger (zero double-counting against `v3`, priced against `34,500 s` slow-runner gate)

All figures below lie on the **+72 MB 22-input supplier side** and are priced on the **2-CPU Linux arm64 VM scale** (`set_option debug.skipKernelTC true` at packaging):

| Component (`+72 MB` supplier side) | `v3` Pre-Cut (`Row 4 + Row 8(6.3)`) | After `v3` `C4` Alone (`5,000–7,800 s` locked in) | After `LateFast2752` (`C4 + C4+`) | **NEW `C4+` Extra Cut Below `37,690 s`** | Evidence (`Measured` vs `Estimated`) |
|---|---:|---:|---:|---:|---|
| **1. `6.3.1.1.2.1` + `6.3.1.2` Rate Engine & `FormulaRows`** (`Prefix0..5` + `Pool1..5` + `132` backward-DP triples + `Last7..28,All`) | `3,750–4,750 s` *(`2,996 s` measured `Pool+Prefix` + `750–1,750 s` Row 8 `6.3`)* | `1,300–2,350 s` *(`600–1,400 s` Row 8 `FormulaRows` + residual `Pool/Prefix`)* | **`210–440 s`** *(`30–60` $B$ + `10–20` $X$ + `170–360` $R$)* | **`-900 to -1,650 s`** *(replay `-840..-1,510`, build/exp `-60..-140`)* | **Measured** `2,489.11 s` `Pool1..5` + `506.92 s` `Prefix0..5` Lean baselines; full 8-channel `BoxPoly29` (`69,808 + 119,770` checks) + 132-triple `b=8→0` DP verified by `LateFast2752.py`; Lean post-cut replay **estimated** |
| **2. `6.3.1.1.2.2` `LateDirectReady7..28` Hoisting** (`88 → 22` files, `3,540 → 22` `decide +kernel`) | *(in Row 4 `LateDirect`)* | `340–590 s` *(`90–160` $B+X$ + `250–430` $R$)* | **`160–310 s`** *(`50–100` $B+X$ + `110–210` $R$)* | **`-150 to -250 s`** *(replay `-130..-200`, build/exp `-20..-50`)* | **Measured** `88` files (`377,140 B`) & `3,540` `decide +kernel`; hoisted replay **estimated** |
| **3. `2.1.5` `IncompleteD1` `Array` Forward Sweep** (`Row.P : Array Nat`, `S = 20 → 64`, `56` lanes at `D = 8`) | `5,390–7,000 s` *(scaled from `180 s/lane`)* | `500–1,000 s` *(Row 4 post-`C4` `D=8` share)* | **`350–700 s`** *(`60–120` $B+X$ + `290–580` $R$)* | **`-150 to -200 s`** *(conservative net below `v3`'s tight Row 4 cap; prevents `+1,000 s` overrun from `2.8 thread-h`)* | **Measured** `11.1 s/sweep` (`6.2 s` `gather` + `4.2 s` `fee`, `8.3 GB` RSS in `AreaBlocks2752.md` §5); `Array` sweep **estimated** |
| **4. Remaining `6.3` (`FastEnd` Cut 2 `book8` + `12` low loads `3..6` + `H7..H9` + tactic glue)** | *(in Row 4 + Row 8)* | `220–390 s` | **`220–390 s`** *(`80–130` $B+X$ + `140–260` $R$)* | **`0 s`** *(unchanged)* | **Estimated** (matches `LateDirectDecouple2752.md` §4.2) |
| **Total (`Row 4 + Row 8(6.3)`)** | **`9,140–11,740 s`** *(Row 4 `6,390–9,990` + Row 8(`6.3`) `750–1,750`)* | **`2,140–3,940 s`** *(after `v3` `C4` = `5,000–7,800 s`)* | **`940–1,840 s`** *(`190–340` $B$ + `30–70` $X$ + `720–1,430` $R$)* | **`-1,200 to -2,100 wall s`** *(Build `-60..-140`, Export `-20..-50`, Replay `-1,120..-1,910`)* | **Locks in `5,000–7,800 s` `v3` `C4` + cuts `-1,200 to -2,100 s` off `37,690 s` → `21,390–35,590 s` before `C7+`/`C8`** |

### 3.2 Byte, file-slot, and $\mu\text{G}$ ledger (reconciled with `carbon-3` `LateDirectDecouple2752.md`)

`LateFast2752` composes cleanly with `carbon-3`'s Cuts 1–3 (`LateDirectDecouple2752.md` @ `31a5ed0e80`) with **zero overlap**:

* `carbon-3` Cut 1 (`SmallPanelComplete` severing from `ChainPhysicalInvoiceFit`), Cut 2 (`FastEnd` `book8` + `List` DP retiring `173` `Alias29End*` files), and Cut 3's Base-85 packing of `LateDirectFrames7..28` (`-1.04 MB`) and `LateDirectTables` (`-0.40 MB`) remain intact.
* On `Uniform2754LateProductCosts.lean` (`2,594,940 B` raw), `C4+.2` **supersedes** Cut 3's Base-85 `costsBlob` (`1,226 KB` retained in Cut 3) by deleting `Uniform2754LateProductCosts.lean` **completely (`0 B` raw, `0 B` `.olean`)**, realizing the full §4.1 constructive elimination (**an extra `-1,226 KB` raw / `-1.15 to -1.23 MB` packaged** beyond Cut 3's main table) plus **two brand-new file/byte cuts** (`C4+.1` + `C4+.3`):

| Public `src/` target | Baseline (`origin/main`) | After `LateFast2752` | Net Raw Byte Delta | Net Entry-Slot Delta | Evidence |
|---|---:|---:|---:|---:|---|
| `Uniform2754LateProductCosts.lean` (`C4+.2`) | `1` file, `2,594,940 B` | **`0` files, `0 B`** *(backward DP)* | **`-2,594,940 B`** *(`-1.23 MB` vs `carbon-3` Cut 3)* | **`-1` file** | **Measured** `2,594,940 B`; `4,884/4,884` `b=8` cells & `132/132` full `b=8→0` DP + `priceOK` verified (`0.000 μG`) |
| `Uniform2754LateProductLast7..28,LastAll` (`C4+.2`) | `23` files, `25,486 B` | **`1` file, `8,000–14,000 B`** (`Uniform2752LateProductFastDP.lean`) | **`-11,486 to -17,486 B`** | **`-22` files** | **Measured** `25,486 B` (`23` files) deleted; replacement **estimated** |
| `Uniform2754LateProduct{Setup,RowChecks,Axis,Last,EndRows,EndBound,EndRoot,Series}` + `LateIncompleteSeries` (`C4+.2` witness interface) | `9` files, `22,327 B` | **`9` files, `22,500–23,600 B`** *(explicit `(C : Witness)` param, drop `Costs`/`LastAll` imports & `setupTest`)* | **`+173 to +1,273 B`** | **`0` files** | **Measured** `22,327 B` baseline; ~45-line witness signature edit **estimated** |
| `LateDirectPool1..5`, `Prefix0..5`, `BankSums`, `SumsEq`, `Ten` (`C4+.1`) | `14` files, `97,753 B` | **`2` files, `14,000–20,000 B`** (`LateDirectPoly29`, `TablesFast`) | **`-77,753 to -83,753 B`** | **`-12` files** | **Measured** `97,753 B` deleted; replacement **estimated** |
| `LateDirect{Charges,Dates,State,Ready}7..28` (`C4+.3`) | `88` files, `377,140 B` | **`23` files, `75,000–110,000 B`** (`LoadFast` + `22` hoisted `Ready7..28`) | **`-267,140 to -302,140 B`** | **`-65` files** | **Measured** `331,960 B` (`66` files) deleted; `LoadFast` + `Ready` edits **estimated** |
| `Uniform2754IncompleteAreaForwardSweep*` (`C4+.4`) | `2` files | `2` files *(in-place `Row.P : Array Nat` edit)* | **`-1,000 to +3,000 B`** | **`0` files** *(`-1,000` generated sweep decls)* | **Estimated** (~90-line bridge edit) |
| **Total `LateFast2752` Public `src/` Delta** | **`137` files, `3,117,646 B`** | **`37` files, `119,500–170,600 B`** | **`-2,946,000 to -2,997,000 B` raw** *(`-1.45 to -1.55 MB` extra packaged beyond `carbon-3` Cut 3)* | **`-100` public files** *(`4,234 → 25` `decide +kernel` decls)* | **Measured** deletions (`3,050,139 B`), **estimated** replacements/edits, **`0.000 μG` additional shift** |

*(With `LateFast2752` applied on top of `LateDirectDecouple2752.md`, final packaged `6.3` drops from `5.45–6.45 MB` to **`3.95–4.95 MB`** (estimated), and Tier-1 isolated helper slots for `6.3` drop from `35–46` slots to **`24` slots**: `22` hoisted `LateDirectReady7..28` + `2` `LateDirectTablesFast` / `LateShared04` modules, each at **`< 2.5 GiB` estimated peak RSS**, unmeasured in Lean.)*

---

## 4. Soundness invariants and Lean implementation checklist (post-audit)

1. **Grid equivalence (`LateDirectPoly29.lean`):**
   * `theorem grid_cnt_eq (b : Nat) (hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 8) (x y z w : Nat) (hx : x ≤ 10) (hy : y ≤ 10) (hz : z ≤ 10) (hw : w ≤ 10) : (buildBlockGrid b).cnt x y z w = FastRows.cnt b x y z w` (proved once for the 4 concrete blocks by `decide +kernel` over the $11^4$ coordinates or algebraic sum splitting).
   * `theorem grid_mass_eq (b : Nat) (hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 8) (x y z w : Nat) (hx : x < 10) (hy : y < 10) (hz : z < 10) (hw : w < 10) : (buildBlockGrid b).mass x y z w = FastEnd.fastMass b x y z w`.
2. **Polynomial homomorphism (`LateDirectPoly29.lean`):**
   * `Poly.eval (P : Array Int) (R : Nat) : Int := ...` with `eval_add`, `eval_scale`, `eval_mulLin : (mulLin29 P c0 c1).eval R ≡ P.eval R * (c0 + c1 * R) [ZMOD R^29]`, and `boxPoly29_eq_K : ∀ {u b k e l t s i o}, k + e + l ≤ 28 → t < 3 → s ≤ k + e + l → boxPolyRate u b e l i o t k s = K u b k e l i o t s` (via `Direct.rate_eq` / `Direct.box_matrix` + coefficient extraction `< R = 2^544`, since `|coeff| < 2^526 < 2^544`).
3. **Backward-DP witness soundness (`Uniform2752LateProductFastDP.lean`):**
   * Construct `witnessOfDP rates04 n u c : Witness` mathematically as the `Dot.pack`-encoded projections of the `Array Nat` backward-DP rows `c8 → c7 → ... → c0`; prove `seriesChecks_of_fastDP : checkTripleDP rates04 n u c = true → SeriesChecks (witnessOfDP rates04 n u c) n u c` and `terminalCheck_of_fastDP : checkTripleDP rates04 n u c = true → terminalCheck (witnessOfDP rates04 n u c) n u c = true` without ever materializing `Dot.pack` at kernel reduction time, supplying `⟨witnessOfDP rates04 n u c, terminalCheck_of_fastDP ..., seriesChecks_of_fastDP ...⟩` directly to `weightedIncomplete_of_series`.
   * Include `#print axioms` on `tables_ok`, `loads`, `incompleteFormula`, and `lateSum2752` (must print `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`, zero new axioms).

---

## 5. Reproduction

```sh
python3 -I -B docs/reduction/scripts/LateFast2752.py
python3 -I -B tools/replay_notes.py LateFast2752
```

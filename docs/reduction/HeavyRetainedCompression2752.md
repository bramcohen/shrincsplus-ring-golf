# Retiring and compressing the 29.28 MB Heavy Retained table cone at 2,752 bytes

Base revision: `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B1` (Rank 1)**.

---

## 1. Problem statement and measured byte footprint

In the full `Certificate Alias29.U2752.images2752 502029` dependency graph, the single largest source-byte concentration outside `Uniform2752FinalAssembly2752` (`01f2b8d812` / `a57edc0658`) is the four-branch Section-3 (`3.2.3`) supplier cone built for the single cell **`(width u = 32, load q = 29)`** (`k = 1 : Fin 3`, `q = 29`):

1. `bramcohen/opus-d1-front-sieve` (`3ebc958831`): **`+163` exclusive modules, `17,271,817` B raw** (`17,075,736` B layout-stripped) — `100` `Uniform2752InteriorBandSieve*` literal arc/short-set/column-group modules (`14.71` MB, including `ShortData.lean` at `974,884` B of `42,806` literal `List Nat`s with `maxRecDepth 100000` and `Elab.async false`) plus `55` `Uniform2752RetainedFront*` modules (`2.56` MB) proving `rowB_eq` on `20 × 21 = 420` sieve integers.
2. `bramcohen/w11-physical-supplier` (`2c1b0c3c05`), `bramcohen/opus-e1-transport` (`1b6c242561`), and `bramcohen/opus-e1-selection` (`e9265d769a`): **`+593` additional exclusive modules, `12,011,688` B raw** (`11,852,628` B layout-stripped) — led by `Uniform2752RetainedArithmetic.lean` (**`5,458,282` B** in one file, `7,200` CPU s measured, `maxRecDepth 50000`, `maxHeartbeats 24000000`), `Uniform2752RetainedDonor.lean` (**`1,446,019` B**), `Uniform2752RetainedSelectionTab*` (**`~2.14` MB**), `Uniform2752RetainedRankPacking.lean` (**`634,807` B**), and `Uniform2752InteriorBandTransportCheck*` (**`~1.50` MB**).

Deduplicated against the entire rest of the 22-input + 7-field `Certificate` union (including `astra-w23-m1-joint` at `40a0e93077`, which imports **only** `Uniform2752InteriorBandSieveUpperRef` = `4` modules, `20,701` B raw, and `astra-w20-heavy` at `aa5d12e5ad`), this `(u = 32, q = 29)` cone contributes **`756` strictly exclusive modules and `29,283,505` B raw (`27.93` MiB = `87.3%` of the entire `32.00` MiB submission gate)**.

Moreover, replicating this per-cell literal architecture across the `51` live deep cells (`k ∈ {0, 1, 2}`, `29 ≤ q ≤ 45`) of `HeavyInputs.firstRetained` (`3.2`) and `HeavyInputs.middleRetained` (`3.3`) is physically impossible under `32` MiB.

This paper specifies a **two-part replacement (`B1-A` + `B1-B`)**:

* **`B1-A` (Top-level unsplit `H1` pricing, `~45` lines changed across `3` existing files):** Eliminates the `(k = 1, q = 29)` 9-endpoint `(3, 5] → (3, 4] + (4, 5]` exit split (`3.2.3` / `3.2.4`) with **`0.000` global $\Delta\mu\text{G}$** on `images2752_security_of_inputs`, unifying all `51` `(k, q)` cells on the 8-endpoint schedule `endpoints false false = [1, 2, 3, 5, 8, 13, 20, 33]` and disconnecting the bespoke 9-endpoint `Recorded.Tables` branch immediately.
* **`B1-B` (Constructive & deduplicated compression of the four `FirstCover` / `WordTariff` book engines):** Ensures that when `3.2` (`firstRetained`) and `3.3` (`middleRetained`, `FirstSource.middle` in `HeavyFirstMiddle2752.lean`) discharge their uniform 8-endpoint physical books and numerical `Bounds` across all `51` cells (or if `Recorded` is retained at `q = 29` and generalized to `q = 29..45`), none of the four literal-table families re-enters at megabyte scale — shrinking `29.28` MB (1 cell) / `300+` MB (51 cells) into **`0.35 – 1.45` MB raw (`< 1.0` MB packaged)** while cutting **`4,500 – 7,500` Linux wall s** and removing **`12 – 19` GiB Linux RSS** monoliths.

---

## 2. Part `B1-A`: Exact mathematical proof and Lean edits for unsplit `H1` pricing

### 2.1 Zero-cost global budget identity (`ΔμG_global = 0`)

In `src/Uniform2752FinalAssembly2752.lean`, `images2752_security_of_inputs` invokes `images2752_security` through the fixed closed interface:

```lean
theorem HeavyInputs.hH1 (g : HeavyInputs) : 10^6 * largeBill coreHeavy ≤ 71358/100
```

Downstream security theorems (`SecurityClose2752`, `Uniform2752FinalPProductRootCostV5.security_images2752_rankStep`) see **only** the constant `71358 / 100 = 713.58` $\mu\text{G}$. Any internal slack below `71358 / 100` inside `HeavyInputs.hH1` is discarded at `HeavyInputs.hH1` and contributes **`0.000` $\mu\text{G}$** to the global `502,029` budget.

Inside `src/Uniform2752HeavyBillParts.lean`:

1. `both_le` is proved unconditionally from `Uniform2754.PairedHigh.Caps.Duo.scheduled109`:
   $$10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{bothRate}) \le \frac{109 \cdot 4002}{4379} \approx 99.615894\;\mu\text{G}.$$
2. In `src/Uniform2752LargeOriginalCaps.lean`, the unsplit 51-cell `(3, 5]` row ceilings `firstOriginal` and `middleOriginal` already have kernel-proved sums:
   $$\mathrm{below}\;\mathrm{firstOriginal} = 390{,}492{,}639, \qquad \mathrm{below}\;\mathrm{middleOriginal} = 9{,}286{,}386.$$
3. In `src/Uniform2752LargePortSpill.lean`, `src/Uniform2752LargePortTotals.lean`, and `src/Uniform2752LargeDateCaps.lean`, the remaining unsplit totals are already proved:
   $$\mathrm{below}(W \cdot \mathrm{middleSpill}) \le 21{,}242, \quad \mathrm{sw}_{16} + \mathrm{sw}_{32} + \mathrm{sw}_{64} \le 1{,}199{,}707 + 4{,}037{,}459 + 47{,}150 = 5{,}284{,}316,$$
   $$\mathrm{below}(\mathrm{tailRow}) \le 114{,}961{,}936.$$

Why did `Uniform2752LargePort.lean` and `Uniform2752LargeDirect.lean` previously subtract `1,518,252` ticks from `firstOriginal 1 29` (`48,351,916 → 46,833,664`) and `29,459` ticks from `middleOriginal 1 29` (`1,397,158 → 1,367,699`)? For two purely historical reasons in `Uniform2752LargePort.lean`:

* `LargePort.heavy` called `HeavyBillParts.hH1_of_inputs` with empty spill sets `B₁..B₄ = ∅`, which routed through `he_of_counts` (`303,597 + 390,189,042 = 390,492,639`), artificially requiring `rest ≤ 390,189,042 < 390,492,639` even though `A := keepAll` (`True`) has `prob (¬keepAll) = 0`!
* `LargePort.hm` forced `midSum + spillSum ≤ 9,286,386` (`9,256,927 + 21,242 = 9,278,169 ≤ 9,286,386`) instead of allowing `hm ≤ 9,286,386 + 21,242 = 9,307,628`.

With the unsplit ceilings `firstOriginal` (`390,492,639`) and `middleOriginal + middleSpill` (`9,286,386 + 21,242 = 9,307,628`), the total `deepRate` numerator in ticks ($2^{-20}\;\mu\text{G}$) is:

$$N_{\mathrm{deep}} = 5{,}284{,}316 + 390{,}492{,}639 + 9{,}307{,}628 + 114{,}961{,}936 = 520{,}046{,}519.$$

Evaluating the exact rational inequality for `hH1`:

$$\frac{109 \cdot 4002}{4379} + \frac{520{,}046{,}519}{2^{20}} = \frac{436{,}218}{4379} + \frac{520{,}046{,}519}{1{,}048{,}576} = \frac{2{,}734{,}325{,}190{,}049}{4{,}591{,}714{,}304} \approx 595.4911 + 0.0798 = 595.5709\;\mu\text{G} \le \frac{71358}{100}.$$

Cross-multiplying clears denominators cleanly for `norm_num`:

$$100 \cdot \bigl(436{,}218 \cdot 2^{20} + 520{,}046{,}519 \cdot 4379\bigr) = 273{,}471{,}249{,}794{,}100 \le 327{,}655{,}549{,}304{,}832 = 71358 \cdot 4379 \cdot 2^{20},$$

leaving **`54,184,299,510,732` cross-multiplied units = `118.0045` $\mu\text{G}$ (`123,736,805` ticks) of spare `H1` headroom**!

### 2.2 Exact Lean interface specification for `B1-A`

No existing downstream theorem signature changes except widening `firstPrice` and `midPrice` (which *weakens* the obligation on `HeavyInputs.firstRetained` and `HeavyInputs.middleRetained` at `(k = 1, q = 29)` while keeping all other `50` cells definitionally identical):

1. **`src/Uniform2752LargePort.lean` (`Arithmetic`, `he_direct`, `hm_direct`, `heavy`):**
   * Relax `Arithmetic.firstSum` from `below p.firstTicks ≤ 388974387` to `below p.firstTicks ≤ 390492639` and `Arithmetic.midSum` from `below p.midTicks ≤ 9256927` to `below p.midTicks ≤ 9286386` (strictly backwards-compatible: any old `388974387` / `9256927` proof satisfies it by `le_trans`).
   * Prove `he_direct : ∑ k, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then W k (i+1) * (prob (i+1) (¬keepAll ...) + mass (range 26) k (i+1)) else 0) ≤ 390492639` directly (since `¬keepAll` is `False`, `prob (i+1) (fun _ _ => False) = 0`, avoiding the `303,597`-tick dummy loss of `he_of_counts`).
   * Prove `hm_direct : ... ≤ 9307628` (`= 9286386 + 21242`) via `below_add p.midTicks s` and `add_le_add ar.midSum ar.spillSum`.
   * Prove `heavy : 10^6 * largeBill coreHeavy ≤ 71358/100` directly from `HeavyBillParts.both_le` and `large_note`'s linear decomposition (`Uniform2752LargeCut`: `2^20 * 10^6 * largeBill (during deepRate)` equals the sum of the four disjoint date bands `sweep + early + middle + final ≤ 5284316 + 390492639 + 9307628 + 114961936 = 520046519`), closed by `norm_num` + `linarith`.
2. **`src/Uniform2752LargeDirect.lean` (`firstPrice`, `midPrice`):**
   * Replace `def firstPrice : Row := revised firstOriginal 1518252` with `def firstPrice : Row := fun k q => (firstOriginal k q : ℚ)`.
   * Replace `def midPrice : Row := revised middleOriginal 29459` with `def midPrice : Row := fun k q => (middleOriginal k q : ℚ)`.
   * `firstPrice_sum` becomes `firstOriginal_sum` directly (`below firstPrice ≤ 390492639`), `midPrice_sum` becomes `middleOriginal_sum` (`below midPrice ≤ 9286386`), and `import Uniform2752LargePortExit` can be dropped from `Uniform2752LargeOriginalCaps.lean`.
3. **Uniform 8-endpoint schedule across all 51 rows in `3.2` and `3.3` (`HeavyFirstDates2752` / `HeavyFirstMiddle2752` on `aa5d12e5ad`):**
   * Set `extra (_ : Fin 3) (_ : ℕ) : Bool := false` in `WordTariff` (or invoke `MiddleBand.date_partition k false` uniformly for every `(k, q)`), so `endpoints false (extra k q) = [1, 2, 3, 5, 8, 13, 20, 33]` for **all `51` live cells**, including `(k = 1, q = 29)`. Every `(3, 5]` bracket now cancels at equal tariff `5` without the uncancelled `e = 4` split of `RetainedCompact2752.md` §1.

---

## 3. Part `B1-B`: Constructive & deduplicated compression of the four Section-3 book engines

Eliminating the 9-endpoint `(1, 29)` split removes the bespoke `(1, 29)` detour, and **`B1-B`** guarantees that closing the uniform 8-endpoint physical books and `Bounds` across all `51` rows of `3.2` (`firstRetained`) and `3.3` (`middleRetained`) never re-introduces megabyte literal tables. We inspect each of the four heavy components inside the `29.28` MB cone and specify its constructive replacement.

### 3.1 Engine 1 — Constructive `LawBox` synthesis replacing `Uniform2752RetainedArithmetic.lean` (`5,458,282` B $\to < 95$ KB for 1 cell; `< 280` KB across all 51 cells)

Direct line-by-line inspection of `2c1b0c3c05:src/Uniform2752RetainedArithmetic.lean` (`6,259` lines, `5,458,282` B) reveals its exact internal byte distribution:

| Section of `Uniform2752RetainedArithmetic.lean` | Lines | Exact Bytes | Share | Mathematical content |
|---|---|---:|---:|---|
| `t0 .. t13` (`box0 .. box13 : LawBox`) | L57–L83 (`14` lines) | **4,512,480 B** | **82.67%** | `1,284` packed ~1,400-bit hex integers unrolled as balanced `if i < ...` trees (`t0`: 17 entries; `t1`: 142; `t2,t3`: 133 each; `t4,t9`: 97 each; `t5..t8, t10..t13`: 91 each) |
| `a{e}_{j}_{b} : Raw` (`612` tariff records) | L260–L2710 | **~674,000 B** | **12.35%** | `612` packed 6-tuple hex records (`~1,100` B each: `blocks`, `prices`, `guards`, `fronts`, `normal`, `force/free`) |
| `upper{e}_{j}_{b}` & `lower{e}_{j}_{b}` (`1,224` theorems) | L2712–L6258 | **221,479 B** | **4.06%** | `1,224` individual `300`-digit literal `= ... := by decide +kernel` theorems |
| `UnionLaw.Certified.cached` (`c ≤ 33, h ≤ 4`) + defs | L1–L56, L85–L259 | **50,323 B** | **0.92%** | `34 × 5 = 170` integer recurrence values (`~35` KB) + `15` KB helper definitions |

Three structural properties let us collapse **`5,458,282` B $\to < 85,000$ B (`-98.4%`)** and simultaneously eliminate most of its **`7,200` CPU s** kernel bill:

1. **`box0 .. box13` (`4.51` MB) are 100% independent of `(k, q)` (`width u, load q`) AND are redundantly re-verified against their own generator in `RetainedRankPacking.lean`!**
   * `box0 .. box13` depend only on the universal `MiddleBand.allowed` transition caps `(34 → 19 → 13)` and arrival cap `14` over the 64-letter `FirstAlphabet` (`Uniform2752LargeFirstAlphabet.lean`, already a tiny file!). Only `initialWeight (k, q, c) = q.choose c * (u - 1)^(q - c)` and `exitLimit` (`+2` at block `0` when `u = 16`) depend on `(k, q)`.
   * Furthermore, in `RetainedRankPacking.lean`, `Valid` currently spends thousands of kernel seconds checking by `decide +kernel` that the `4.51` MB literal trees `t0 .. t13` satisfy the `Rank.Packed.mix` / `inclusive` mask-inversion bounds on `FirstAlphabet`, and **also** notice that `{t2, t3}`, `{t5, t6, t7, t8}`, and `{t10, t11, t12, t13}` correspond to `f = some 0, 1, 2, 3`, which are related by the 4-turn rotation `FirstCover.Rank.forced_rotate`!
   * **Replacement:** Define `t_k : Array ℕ` (`k ∈ {0..13}`, `1,284` total entries) either:
     * **(Constructive `rfl` route — zero literal bytes, zero `Valid` check time):** Compute `Array.ofFn` directly from `Rank.Packed.grouped FirstAlphabet` using `evaluate` + descending mask-inversion on the 16 subsets `D : Finset (Fin 4)` (`2^4 = 16`), memoized once per `(c, m)` pair in an `Array ℕ` so `box_valid` holds **by structural proof on the constructor** rather than by comparing a `4.51` MB literal dump against the formula!
     * **(Base-85 `eval%` fallback — `< 240` KB if raw precomputed integers are kept):** Even if the `1,284` ~1,400-bit integers (`1,284 × 175 = 224,700` raw bytes!) were stored verbatim instead of computed, deduplicating the rotationally equivalent forced-arrival boxes (`14` boxes $\to 5$ distinct tables: `t0, t1, t2, t4, t5`, `1,284 → 480` entries = **`84,000` raw bytes = `105` KB in Base-85**) cuts **`4,512,480` B $\to 105,000$ B (`-4.41` MB)**! Computing them constructively in Lean cuts **`4,512,480` B $\to \sim 4,000$ B (`-4.51` MB)**!
2. **Eliminate all `1,224` individual `300`-digit `upper`/`lower` theorems (`-221,479` B) via `RetainedCompact2752.md`'s 2-sum domination lemma:**
   * `RetainedCompact2752.md` §"Domination proof" already establishes that downstream `first_bound` (`j < 26`) and `middle_bound` (`26 ≤ j < 36`) consume **only** the two band sums $M_{\mathrm{early}} = \sum_{i \in \mathrm{early}} (H_i - L_i)$ and $M_{\mathrm{middle}} = \sum_{i \in \mathrm{middle}} (H_i - L_i)$.
   * Instead of emitting `1,224` separate `theorem upper{e}_{j}_{b}` declarations with `300`-digit decimal right-hand sides (`221` KB) and assembling them by `1,224` rewrites, prove **one** monotonicity-of-sum lemma over `List.foldl` checking `L_i ≤ H_i` at each active `(e, j, b)` and accumulating `H_i - L_i`, leaving **two** `decide +kernel` checks per `(k, q)` cell (or batched by load `q = 29..45` in `17` isolated Tier-1 worker files so each file takes `< 250` s and `< 4` GiB Linux RSS).
3. **Deduplicate and Base-85 pack the `Raw` tariff records (`674` KB $\to < 65$ KB per load schedule):**
   * Across the `8` unsplit endpoints `[1, 2, 3, 5, 8, 13, 20, 33]` and `36` dates, `fronts` (`7 × 225`-bit sieve entries) depends **only** on `(firstRate, min(5 - j, 2), b)` (`≤ 20 × 3 = 60` distinct front vectors, NOT `612` copies!), and `blocks` / `prices` share common date tails. Indexing into a 60-entry `frontTable` + Base-85 string table shrinks `Raw` storage by **`> 90%`**.

### 3.2 Engine 2 — Bottom-up `69`-arc DP sieve replacing `Uniform2752RetainedFrontBound` (`17,271,817` B $\to < 45$ KB for `q = 29`, `< 110` KB for all `q ∈ {29..45}`)

Why did `opus-d1-front-sieve` (`3ebc958831`) require `163` modules and `17,271,817` B to bound `upperRef q r (5 - j) b K` (`Uniform2752InteriorBandSieveUpperRef.lean`, which itself is only `4` files = `20,701` B)?

* For `b = true` (triples), `upperRef` is **already** a closed-form 3-line formula (`tripleEntry` in `Uniform2752InteriorJointTripleRow.lean`), requiring **zero** tables.
* For `b = false`, `HRef q r caps h col = mainH ... + ∑_{i ≤ 5} ceildiv (extraRef q r caps i h col) (FAR * NEAR * 26^i)`:
  1. **`mainH` (`i ≤ 33`)** reads `bins i M eta low col`, which is defined over `minimal` (`erasures` + `minList` on the **`69` sorted intervals** `arcs` of `[0, 128]`). `Uniform2752InteriorBandSieveMinimal` **already** computes `minimal` by a fast dense `70 × 129 × 2` dynamic-programming table without any literal chain dump; its literal `bins` lookup in `BinsLookup` is small, and computing `bins` directly from the dense `minimal` DP array eliminates `RetainedFrontGaps` and the `20` `MainR<r>` literal files (`~1.2` MB and `2,500` s kernel).
  2. **`extraRef` (`i ≤ MAXM = 5`, `uncovered gap ≤ MAXG = 36`)** was the sole reason `14.71` MB of `ShortData` (`42,806` literal chains), `SetsData0..35`, `ColData0..16`, and `ColGroups` were generated: `ShortRef.chains d last1 prior1 zero` enumerated all `42,806` short chains of `≤ 5` arcs as explicit `List (List Nat)` trees, and then `completions()` deleted subsets of those `≤ 5` arcs!
  3. **Constructive replacement (`< 45` KB, zero literal chain files):**
     * There are only **`|arcs| = 69`** intervals on `[0, 128]`, and `chains` picks strictly increasing indices `0 ≤ a_1 < a_2 < … < a_m < 69` with `m ≤ 5` such that consecutive arcs satisfy the `minList` step guard (`prior ≤ left` and uncovered gap increase `≤ 36`).
     * Pruning any partial prefix `(m, last1, prior1, gap_so_far)` whose `gap_so_far > 36` visits **fewer than `95,000` tree nodes** in total (producing the exact `42,806` leaves in `< 0.05` s in compiled C/VM and `< 8` s in `Array`-memoized Lean reduction!).
     * Even better: instead of dumping `42,806` chains and `15,582` column groups as `14.71` MB of Lean source text, generate the `(col, menuKey, weight)` aggregated menu table (`2,991` unique keys, `8,032` `(col, key)` pairs total!) **either**:
       * **(a) Constructively in Lean** by running the pruned depth-5 fold over `arcs` (`Array` of size `69`) with a 40-line soundness theorem `foldChains_eq_extraRef` proved by induction on depth `d ≤ 5` (`gap_so_far > 36` implies `uncovered > 36` by monotonicity of uncovered gap as `last` advances rightward!), **0 bytes of literal tables**; **or**
       * **(b) Compact Base-85 menu-aggregation certificate** if `extra_le` is retained: even storing the `2,991` menu keys + `8,032` `(col, key, weight)` triples in Base-85 takes **only `~42` KB** (vs `2.56` MB in `RetainedFrontMenus`/`Agg0..3`/`ExtraR*`), provided we verify `extra_le` against a depth-5 pruned-branch induction on `ShortRef.chains` rather than against `14.71` MB of unrolled `ShortData` / `ColData0..16` lists!
     * Across **all `17` loads `q ∈ {29..45}`**, note from `RetainedFrontSieve2752.md` §"Extra part" that `Mg` depends on `q` **only** through `caps.getD 0 0 / 4 = K(q, 0) / 4`, and for `firstRetained` / `middleRetained` we can further share one monotone upper-envelope `caps_min` per load band or evaluate the `42` KB aggregated menu table at each `(q, r)` on the fly without per-rate `ExtraR<r>` literal files (`-2.32` MB).

### 3.3 Engine 3 — Date-shared Donor dictionary & constructive `SelCheck` monomial evaluation (`1.45` MB `RetainedDonor` + `2.14` MB `SelectionTab*` = `3.59` MB $\to < 180$ KB)

1. **`Uniform2752RetainedDonor.lean` (`1,446,019` B $\to < 95$ KB):**
   * Currently stores `9 × 36 × 2 = 648` inline `~2,300`-hex-digit literals (`donorRow1..9 j b`), each packing `35` ordinary dates $\times 10 \times 26$-bit fields (`9,100` bits).
   * Over `80%` of `(ordinary_date t, b)` 260-bit slices are identical across adjacent first-contact dates `j < t` (already noted in `StepCensus2752` `T3.2.3.2-1` for `-713` KB). Factoring unique 260-bit `(D, O, w_0..w_7)` date-rows into one shared Base-85 dictionary (`< 1,800` unique 33-byte rows = `~74` KB Base-85) plus a 12-bit index array (`~20` KB) reduces `RetainedDonor` from **`1,446,019` B to `< 95` KB (`-1.35` MB)**.
2. **`Uniform2752RetainedSelectionTab*` (`~2,140,000` B $\to < 85$ KB):**
   * Currently unrolls `11` `SelCheck` polynomial coverage tables as megabyte literal trees (`StepCensus2752` `T3.2.3.2.5-1` estimates `-2,024,184` B from a selection term dictionary). Evaluating the 11 coverage polynomials from their compact `(monomial_mask, coeff)` dictionary (or Base-85 packed coefficient array) shrinks `2.14` MB to **`< 85` KB (`-2.05` MB)**.

---

## 4. Quantified savings summary and `carbon-1` / `carbon-2` trade-offs

| Metric | Current Section-3 `(1, 29)` Table Cone (`2c1b0c3c05` + `3ebc958831` + `1b6c242561` + `e9265d769a`) | After **`B1-A`** Alone *(unsplit `H1` at `(1, 29)`, assuming 51-row `3.2/3.3` uses compact `WordTariff`)* | After **`B1-A` + `B1-B`** *(unsplit `H1` + constructive `LawBox`, DP sieve, and Donor/Selection dictionaries across all 51 rows)* | Measurement / Estimation Basis |
|---|---:|---:|---:|---|
| **Exclusive raw source bytes** | **`29,283,505` B** (`29.28` MB / `27.93` MiB, **measured**) | **`0` B** for `(1, 29)` split cone (**`-29.28` MB gross**) | **`350,000 – 1,450,000` B** across **all 51 cells** (**net saving `27.83 – 28.93` MB raw** vs 1-cell cone; avoids `300+` MB 51-cell blow-up) | `29,283,505` B **measured** on git blobs; `0.35–1.45` MB **estimated** from exact entry/bit counts in §§3.1–3.3 |
| **Exclusive module count** | **`756` modules** (**measured**) | **`0` modules** (`-756`) | **`18 – 28` modules** (`1` engine + `17` per-load Tier-1 quote checks; **`-728` to `-738` modules**) | Exact import trace |
| **Linux 2-CPU verifier wall time (`carbon-1`, `KTC` scale)** | **`~5,500 – 8,800` wall s** (`7,200` CPU s **measured** `RetainedArithmetic` + `~3,900` CPU s **measured** `20 × (125+70)` s `FrontBound` rates) | **`0` s** on retired cone (**`-5,500` to `-8,800` wall s**) | **`~800 – 1,600` wall s** across all 17 loads (**net saving `4,500 – 7,500` wall s**, matching `TimeBudget2752.md` `C5`) | **Measured** per-file kernel timings in `RetainedFrontSieve2752.md` & `ResourceLedger2752.md` |
| **Peak Linux worker RSS (`carbon-2`, `24` GiB cap)** | **`12 – 19` GiB estimated Linux RSS** (`6.6` GB macOS `Agg0` + `5.46` MB `RetainedArithmetic` w/ `maxRecDepth 50000`, `Elab.async false` + `975` KB `ShortData` `maxRecDepth 100000`) | **Eliminated** | **`< 4.5` GiB Linux RSS** per isolated Tier-1 load worker (`17` unmerged files, `< 85` KB AST each) | `build-quirks.md` `2.6–6.8×` Linux/macOS RSS multiplier |
| **Global security budget $\Delta\mu\text{G}$** | `0.000` (internal `H1 = 595.55` $\mu\text{G} \le 713.58$) | **`0.000` global** (internal `H1 = 595.57` $\mu\text{G} \le 713.58$; `118.00` $\mu\text{G}$ internal slack remains) | **`0.000` global** (`118.00` $\mu\text{G}$ internal `H1` slack remains) | Exact rational arithmetic in §2.1 |

---

## 5. Implementation and verification plan (awaiting `primary` approval)

Per project rules, **no Lean files have been modified yet**. Upon `primary` sign-off:

1. **Step 1 (`B1-A`, ~45 lines of Lean, low risk, immediate test target):**
   * Edit `src/Uniform2752LargePort.lean` and `src/Uniform2752LargeDirect.lean` so `firstPrice := firstOriginal` (`390,492,639`) and `midPrice := middleOriginal` (`9,286,386`), proving `LargePort.heavy : 10^6 * largeBill coreHeavy ≤ 71358/100` without `Uniform2752LargePortExit`.
   * Verify on `primary`'s build queue that `Uniform2752LargeRetained` and `Uniform2752FinalAssembly2752` compile cleanly with `#print axioms` unchanged (`propext`, `Classical.choice`, `Quot.sound`) and `0` imports from `Uniform2752LargePortExit` or the `756`-module `(1, 29)` cone.
2. **Step 2 (`B1-B`, coordinate with `W20` / `HeavyFirstMiddle2752`):**
   * Set `extra k q := false` uniformly across all 51 rows in `WordTariff`, and implement the constructive `LawBox` evaluator (§3.1, `< 85` KB), pruned depth-5 `69`-arc DP sieve (§3.2, `< 45` KB), and Base-85 Donor/Selection dictionaries (§3.3, `< 180` KB) as shared load-parameterized suppliers for `3.2` and `3.3`, isolating the `17` per-load `decide +kernel` checks (`q = 29..45`) as `17` Tier-1 files (`< 4.5` GiB Linux RSS each).

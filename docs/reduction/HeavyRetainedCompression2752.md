# Retiring and compressing the 29.28 MB Heavy Retained table cone at 2,752 bytes

Base revision: `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B1` (Rank 1)**.

---

## 1. Problem statement and measured byte footprint

In the full `Certificate Alias29.U2752.images2752 502029` dependency graph, the single largest source-byte concentration outside `Uniform2752FinalAssembly2752` (`01f2b8d812` / `a57edc0658`) is the four-branch Section-3 (`3.2.3`) supplier cone built for the single cell **`(width u = 32, load q = 29)`** (`k = 1 : Fin 3`, `q = 29`):

1. `bramcohen/opus-d1-front-sieve` (`3ebc958831`): **`+163` exclusive modules, `17,271,817` B raw** (`17,075,736` B layout-stripped) — `100` `Uniform2752InteriorBandSieve*` literal arc/short-set/column-group modules (`14.71` MB, including `ShortData.lean` at `974,884` B of `42,806` literal `List Nat`s with `maxRecDepth 100000` and `Elab.async false`) plus `55` `Uniform2752RetainedFront*` modules (`2.56` MB) proving `rowB_eq` on `20 × 21 = 420` sieve integers.
2. `bramcohen/w11-physical-supplier` (`2c1b0c3c05`), `bramcohen/opus-e1-transport` (`1b6c242561`), and `bramcohen/opus-e1-selection` (`e9265d769a`): **`+593` additional exclusive modules, `12,011,688` B raw** (`11,852,628` B layout-stripped) — led by `Uniform2752RetainedArithmetic.lean` (**`5,458,282` B** in one file, `7,200` CPU s measured, `maxRecDepth 50000`, `maxHeartbeats 24000000`), `Uniform2752RetainedDonor.lean` (**`1,446,019` B**), `Uniform2752RetainedSelectionTab*` (**`~2.14` MB**), `Uniform2752RetainedRankPacking.lean` (**`634,807` B**), and `Uniform2752InteriorBandTransportCheck*` (**`~1.50` MB**).

Deduplicated against the entire rest of the 22-input + 7-field `Certificate` union (including `astra-w23-m1-joint` at `40a0e93077`, which imports **only** `Uniform2752InteriorBandSieveUpperRef` = `4` modules, `20,701` B raw, and single-root `HeavyFirstMiddle2752` on `astra-w20-heavy` at `aa5d12e5ad`, which adds `+806` modules = `+2,337,424` B raw over `01f2b8d812` with `0` `IncompleteD1*` or `RetainedFront*` modules), this `(u = 32, q = 29)` cone contributes **`756` strictly exclusive modules and `29,283,505` B raw (`27.93` MiB = `87.3%` of the entire `32.00` MiB submission gate)**.

### 1.1 Exact supplier import chains (reconciliation with the `8,963`-module `01f2b8d812` base)

In the `8,963`-module `01f2b8d812` closure (`53,961,727` B raw), **`RetainedFrontBound* = 0`**, **`RetainedArithmetic = 0`**, **`RetainedDonor = 0`**, **`RetainedSelection* = 0`**, and **`IncompleteD1* = 0`** because `Uniform2752FinalAssembly2752.images2752_security_of_inputs` leaves `(high : LargePort.HeavyInputs)` (`sweepRetained`, `firstRetained`, `middleRetained`, `finalDate`) as an uninstantiated parameter structure. The `29,283,505` B cone enters **solely** when instantiating the `(k = 1, q = 29)` (`i = 28`) row of `HeavyInputs.firstRetained` and `HeavyInputs.middleRetained` via the four `3.2.3` supplier branches:

* **Front sieve (`+17,271,817` B raw, `3ebc958831`):**
  * `Uniform2752RetainedFrontBound → Uniform2752RetainedFrontExtraR30 → Uniform2752RetainedFrontAgg0 → Uniform2752RetainedFrontExtra → Uniform2752InteriorBandSieveBoundAll → Uniform2752InteriorBandSievePieces0 → Uniform2752InteriorBandSieveColAll → Uniform2752InteriorBandSieveColData0..16`
  * `... → Uniform2752InteriorBandSievePieces0 → Uniform2752InteriorBandSieveSetsIndex → Uniform2752InteriorBandSieveSetsData0..35 → Uniform2752InteriorBandSieveShortData`
* **Arithmetic & Donor (`+10,714,632` B raw standalone, `2c1b0c3c05`):**
  * `Uniform2752RetainedWireBounds → Uniform2752RetainedWirePhysical → Uniform2752RetainedWireHistories → Uniform2752RetainedPhysicalPrices → Uniform2752RetainedAllowance → Uniform2752RetainedTicketCap → Uniform2752RetainedConcrete → Uniform2752RetainedRankPacking → Uniform2752RetainedArithmetic` (`5,458,282` B)
  * `Uniform2752RetainedWireBounds → Uniform2752RetainedWirePhysical → Uniform2752LargeFirstReadWireConcrete → Uniform2752LargeFirstReadLatePhysical → Uniform2752LargeFirstReadMenuUnits → Uniform2752LargeFirstReadMiddlePhysical → Uniform2752LargeFirstReadMenuQuote → Uniform2752RetainedSelection → Uniform2752RetainedDonor` (`1,446,019` B)
* **Transport & Selection (`1b6c242561` & `e9265d769a`):**
  * `Uniform2752RetainedTransportCheck → Uniform2752InteriorBandTransportCheckG` (`250,731` B)
  * `Uniform2752RetainedSelectionTabs → Uniform2752RetainedSelectionTab*` (`~2.14` MB)

*(Note on `IncompleteD1*`: single-root `HeavyFirstMiddle2752` at `aa5d12e5ad` also has `IncompleteD1* = 0`; the `IncompleteD1Rank*` files on `astra-w20-heavy` are unimported siblings on that branch, and `01f2b8d812` already uses `Uniform2754ChainLateProofDpIncompleteClosed`.)*

Moreover, replicating this per-cell literal architecture across the `51` live deep cells (`k ∈ {0, 1, 2}`, `29 ≤ q ≤ 45`) of `HeavyInputs.firstRetained` (`3.2`) and `HeavyInputs.middleRetained` (`3.3`) is physically impossible under `32` MiB.

This paper specifies a **two-part replacement (`B1-A` + `B1-B`)**:

* **`B1-A` (Top-level unsplit `H1` pricing, `~45` lines changed across `3` existing files):** Eliminates the `(k = 1, q = 29)` 9-endpoint `(3, 5] → (3, 4] + (4, 5]` exit split (`3.2.3` / `3.2.4`) with **`0.000` global $\Delta\mu\text{G}$** on `images2752_security_of_inputs`, unifying all `51` `(k, q)` cells on the 8-endpoint schedule `endpoints false false = [1, 2, 3, 5, 8, 13, 20, 33]` and disconnecting the bespoke 9-endpoint `Recorded.Tables` branch immediately.
* **`B1-B` (Constructive & deduplicated compression of the four `FirstCover` / `WordTariff` book engines):** Ensures that when `3.2` (`firstRetained`) and `3.3` (`middleRetained`, `FirstSource.middle` in `HeavyFirstMiddle2752.lean`) discharge their uniform 8-endpoint physical books and numerical `Bounds` across all `51` cells (or if `Recorded` is retained at `q = 29` and generalized to `q = 29..45`), none of the four literal-table families re-enters at megabyte scale — shrinking `29.28` MB (1 cell) / `300+` MB (51 cells) into **`0.35 – 1.45` MB raw (`< 1.0` MB packaged)** while cutting **`4,500 – 7,500` Linux wall s** and removing **`12 – 19` GiB Linux RSS** monoliths.

---

## 2. Part `B1-A`: Complete $\mu\text{G}$ inequality chain and Lean edits for unsplit `H1` pricing

### 2.1 Top-to-bottom $\mu\text{G}$ ledger: where `713.58` $\mu\text{G}$ and every summand of `hH1` come from

Write $1\;\mu\text{G} = 10^{-6}$ in game-cost units and $1\;\text{tick} = 2^{-20}\;\mu\text{G}$ ($1\;\mu\text{G} = 1{,}048{,}576\;\text{ticks}$). At `point2752` (`K = 5713`), the top-level scaling ratio is

$$r = \mathrm{Draw2754P.ratio}\;\mathrm{point2752} = \frac{5713}{4002} \approx 1.4275362319.$$

Tracing from `Submission.Security` (`Pr[won ∧ calls ≤ Q] ≤ Q / 2^127`) down to the individual `(width, load)` row sums:

1. **Top-level receipt allocation (`witnessed_point2752_36cStoreUAV` in `src/Uniform2752FinalPTopPoint36StoreUAV.lean` and `security_2752` in `src/Uniform2752Security2752.lean`):**
   `security_2752` instantiates `witnessed_point2752_36cStoreUAV` at **`a = 20,000`** and **`dd = 1,150`** (`a + dd = 21,150 ≤ 21,150`, `dd = 1,150 ≤ 1,150`) with four scaled receipt caps:
   * **Mean receipt (`hm`, `40,000` scaled $\mu\text{G}$):**
     $$r \cdot \mathrm{tableCost}(\mathrm{qMeanSV}\;\emptyset\;D) = r \cdot \mathrm{tableCost}\;\mathrm{repairRate} + r \cdot \mathrm{tableCost}(\mathrm{meanCol}\;D) \le \frac{10375 + 29625}{10^6} = \frac{40000}{10^6}$$
     from `hM1 ≤ 10,375` scaled $\mu\text{G}$ (`LowInputs`) and `colMean ≤ 29,625` scaled $\mu\text{G}$ (`33` Product + aligned cells).
   * **Fee receipt (`hr`, `a = 20,000` scaled $\mu\text{G}$):**
     $$r \cdot \mathrm{tableCost}(\mathrm{qFeeSV}\;\emptyset\;D) + \frac{30980811}{151000000000000} \le \frac{10375 + 9625}{10^6} = \frac{20000}{10^6}$$
     from `hM1 ≤ 10,375` scaled $\mu\text{G}$ and `colFee ≤ 9,625` scaled $\mu\text{G}$ (which includes the `0.205171` $\mu\text{G}$ tail constant).
   * **Diagonal receipt (`hcol`, `c = 7,046.28` scaled $\mu\text{G}$):**
     $$r \cdot \mathrm{tableCost}(\mathrm{quoteDiagSV}\;\emptyset\;D) \le \frac{704628}{10^8} = \frac{0.36 \cdot 19573}{10^6}.$$
   * **Heavy receipt (`hh`, `dd = 1,150` scaled $\mu\text{G}$):**
     $$\frac{5713}{4002} \cdot \left(\mathrm{largeBill}\;\mathrm{coreHeavy} + \frac{92}{10^6} + \frac{2}{10^{16}}\right) \le \frac{1150}{10^6}.$$

2. **Origin of the `71358 / 100 = 713.58` unscaled $\mu\text{G}$ ceiling (`case hh` in `src/Uniform2752Security2752.lean`):**
   Dividing `hh` by $r = 5713 / 4002$, multiplying by $10^6$, and subtracting the fixed overhead $92 + 2 \cdot 10^{-10}$ unscaled $\mu\text{G}$ (`131.333333` scaled $\mu\text{G}$) gives the exact unscaled heavy allowance:
   $$10^6 \cdot \mathrm{largeBill}\;\mathrm{coreHeavy} \le \frac{1150 \cdot 4002}{5713} - 92 - 2 \cdot 10^{-10} = \frac{4{,}076{,}704}{5713} - 2 \cdot 10^{-10} \approx \mathbf{713.583756345\;\mu\text{G}}.$$
   `security_2752` rounds this down to the rational interface constant **`hH1 : 10^6 * largeBill coreHeavy ≤ 71358 / 100` (`713.58` unscaled $\mu\text{G}$ = `1,018.66117` scaled $\mu\text{G}$)**, leaving `0.003756` unscaled $\mu\text{G}$ (`0.00536` scaled $\mu\text{G}$) at `case hh`. Because `HeavyInputs.hH1` in `Uniform2752FinalAssembly2752.lean` exports `10^6 * largeBill coreHeavy ≤ 71358 / 100` unchanged, any move of the internal sum that stays $\le 713.58$ unscaled $\mu\text{G}$ leaves `hm`, `hr`, `hcol`, `hh`, `a = 20,000`, and `dd = 1,150` **completely untouched (`0.000` $\mu\text{G}$ change outside `hH1`)**.

3. **Decomposition of `10^6 * largeBill coreHeavy` (`Alias29Balance.coreSplit`, `Uniform2752HeavyBillParts.lean`, `Uniform2752LargeCut.lean`):**
   `coreSplit` partitions `largeBill coreHeavy` into two additive parts:
   $$10^6 \cdot \mathrm{largeBill}\;\mathrm{coreHeavy} = 10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{bothRate}) + 10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{deepRate}).$$
   * **`bothRate` (`HeavyBillParts.both_le`):** `Uniform2754.PairedHigh.Caps.Duo.scheduled109` (`Uniform2754PairedHighDuoSchedule.lean`, proved) bounds `largeBill (during (scaled bothRate)) * 10^6 ≤ 109` at `Uniform2754.scale = 4379 / 4002`, yielding:
     $$10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{bothRate}) \le \frac{109 \cdot 4002}{4379} = \frac{436{,}218}{4379} \approx \mathbf{99.615894\;\mu\text{G}}\;\text{unscaled}\;(\mathbf{142.205302\;\mu\text{G}}\;\text{scaled}).$$
   * **`deepRate` (`large_cut` + `union_split` in `Uniform2752LargeCut.lean`):** Over live cells `29 ≤ q < edgeCut k` (`k ∈ {0, 1, 2}` for widths `16, 32, 64` with cutoffs `69, 73, 74`), `2^20 * 10^6 * largeBill (during deepRate)` splits into four disjoint bands in ticks ($2^{-20}$ unscaled $\mu\text{G}$):

| `hH1` Component / Band | Live Cells & Dates | Split Baseline (with `(u=32, q=29)` `e=4` split) | **Unsplit `B1-A` (`firstOriginal` + `middleOriginal`)** | $\Delta$ Ticks | $\Delta$ Unscaled $\mu\text{G}$ | $\Delta$ Scaled $\mu\text{G}$ ($\times \frac{5713}{4002}$) | Provenance |
|---|---|---:|---:|---:|---:|---:|---|
| **`bothRate`** (`both_le`) | Paired high duo (`scheduled109`) | `99.615894` $\mu\text{G}$ (`436,218 / 4379`) | **`99.615894` $\mu\text{G}$** (`436,218 / 4379`) | `0` | `0.000000` | `0.000000` | `Uniform2754PairedHighDuoSchedule.lean` (proved) |
| **`deepRate` 1 · `sweep`** (`q ≥ 46`) | `78` cells (`23` at `16`, `27` at `32`, `28` at `64`), `j < 44` + `sweepCharge` | `5,284,316` ticks (`5.039516` $\mu\text{G}$) | **`5,284,316` ticks (`5.039516` $\mu\text{G}$)** | `0` | `0.000000` | `0.000000` | `1,199,707 + 4,037,459 + 47,150` (`Uniform2752LargePortTotals.lean`) |
| **`deepRate` 2 · `early`** (`29 ≤ q ≤ 45`, `j < 26`) | `51` cells, `j ∈ [0, 26)` + `spillS` | `388,974,387` ticks (`370.954883` $\mu\text{G}$) | **`390,492,639` ticks (`372.402801` $\mu\text{G}$)** | **`+1,518,252`** | **`+1.447918`** | **`+2.066956`** | `firstOriginal_sum` (`Uniform2752LargeOriginalCaps.lean`); cell `(1,29)` moves `46,833,664 → 48,351,916` |
| **`deepRate` 3a · `middle` retained** (`29 ≤ q ≤ 45`, `26 ≤ j < 36`) | `51` cells, `j ∈ [26, 36)` retained | `9,256,927` ticks (`8.828094` $\mu\text{G}$) | **`9,286,386` ticks (`8.856188` $\mu\text{G}$)** | **`+29,459`** | **`+0.028094`** | **`+0.040105`** | `middleOriginal_sum` (`Uniform2752LargeOriginalCaps.lean`); cell `(1,29)` moves `1,367,699 → 1,397,158` |
| **`deepRate` 3b · `middleSpill`** | `51` cells marked spill (`S(34,19,13,15)`) | `21,242` ticks (`0.020258` $\mu\text{G}$) *(absorbed inside `9,286,386` cap)* | **`21,242` ticks (`0.020258` $\mu\text{G}$)** *(added explicitly: `9,307,628` ticks)* | *(+21,242 vs `large_note` `520,025,277`)* | *(+0.020258 vs `large_note`)* | *(+0.028919 vs `large_note`)* | `spillTotal` (`Uniform2752LargePortSpill.lean`, proved by `decide +kernel`) |
| **`deepRate` 4 · `finalDate`** (`29 ≤ q ≤ 45`, `36 ≤ j < 44`) | `51` cells $\times 8$ dates, unrestricted | `114,961,936` ticks (`109.636246` $\mu\text{G}$) | **`114,961,936` ticks (`109.636246` $\mu\text{G}$)** | `0` | `0.000000` | `0.000000` | `finalCap` (`Uniform2752LargeDateCaps.lean`, proved) |
| **Total `deepRate`** | — | `518,498,808` ticks actual / `520,025,277` ticks in `large_note` (`495.934751` $\mu\text{G}$) | **`520,046,519` ticks (`495.955009` $\mu\text{G}$)** | `+1,547,711` actual (`+21,242` vs `large_note`) | `+1.476012` actual (`+0.020258` vs `large_note`) | `+2.107061` actual | Exact sum |
| **Total unscaled `hH1`** (`bothRate + deepRate`) | — | `594.0947` actual / `595.550645` in `hH1_of_rows` | **`595.570903` $\mu\text{G}$** $\le \mathbf{713.58\;\mu\text{G}}$ | — | **`+1.476012`** actual (`+0.020258` vs `hH1_of_rows`) | **`+2.107061`** actual | `2,734,691,432,269 / 4,591,714,304 ≤ 71358 / 100` |
| **Total scaled heavy receipt `hh`** (incl. `92` $\mu\text{G}$ overhead) | — | `979.425` actual / `981.503` via `hH1_of_rows` | **`981.532` scaled $\mu\text{G}$** $\le \mathbf{1,150.000\;\mu\text{G}}$ | — | — | — | **`168.468` scaled $\mu\text{G}$ (`118.009` unscaled $\mu\text{G}$ = `123,741,509` ticks) spare headroom left!** |

Notice why the net shift relative to `HeavyBillParts.hH1_of_rows` (`520,025,277` ticks) is only **`+21,242` ticks (`+0.020258` unscaled $\mu\text{G}$)!** `HeavyBillParts.hH1_of_rows` *already* budgeted the unsplit `390,492,639` (`firstOriginal`) and `9,286,386` (`middleOriginal`); the `(u = 32, q = 29)` split (`-1,518,252` and `-29,459`) was introduced solely inside `Uniform2752LargePort.lean` to pay for (a) the `303,597`-tick dummy spill of `he_of_counts` with empty `B₁..B₄ = ∅` and (b) fitting `middleOriginal + 21,242` inside `9,286,386` instead of `9,307,628`. Bypassing the vacuous `he_of_counts` call and using `9,307,628` directly consumes only **`1.476` unscaled $\mu\text{G}$** (`2.107` scaled $\mu\text{G}$) of internal `H1` slack out of **`119.485` unscaled $\mu\text{G}$** (`170.575` scaled $\mu\text{G}`), leaving **`118.009` unscaled $\mu\text{G}$ (`168.468` scaled $\mu\text{G}$)** of untouched margin inside `hH1 ≤ 713.58` $\mu\text{G}$.

Cross-multiplying the final rational check for `norm_num`:

$$100 \cdot \bigl(436{,}218 \cdot 2^{20} + 520{,}046{,}519 \cdot 4379\bigr) = 273{,}469{,}143{,}226{,}900 \le 327{,}655{,}549{,}304{,}832 = 71358 \cdot 4379 \cdot 2^{20}.$$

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

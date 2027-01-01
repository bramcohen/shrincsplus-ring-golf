# Retiring and compressing the 29.3 MB Heavy Retained table cone at 2,752 bytes

Base revision: `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B1` (Rank 1)**.

---

## 1. Problem statement, supplier chains, and 9-bucket decomposition of the `(1, 29)` cone

### 1.1 Exact supplier import chains (reconciliation with the `8,963`-module `01f2b8d812` base)

In the `8,963`-module `01f2b8d812` closure (`53,961,727` B raw), **`RetainedFrontBound* = 0`**, **`RetainedArithmetic = 0`**, **`RetainedDonor = 0`**, **`RetainedSelection* = 0`**, and **`IncompleteD1* = 0`** because `Uniform2752FinalAssembly2752.images2752_security_of_inputs` takes `(high : LargePort.HeavyInputs)` (`sweepRetained`, `firstRetained`, `middleRetained`, `finalDate`) as an uninstantiated parameter structure. Single-root `HeavyFirstMiddle2752` (`aa5d12e5ad`) likewise adds `+806` modules (`+2,337,424` B raw) over `01f2b8d812` with **`IncompleteD1* = 0`** and **`RetainedFront* = 0`** (`01f2b8d812` already uses `Uniform2754ChainLateProofDpIncompleteClosed`).

The heavy retained table cone enters **solely** through the four Section-3 (`3.2.3`) supplier branches built for the single cell **`(width u = 32, load q = 29)`** (`k = 1 : Fin 3`, `i = 28`, `q = i + 1 = 29`) of `HeavyInputs.firstRetained` and `HeavyInputs.middleRetained`:

* **Front sieve (`3ebc958831`, `bramcohen/opus-d1-front-sieve`, `+163` mods = `+17,271,817` B raw over `01f2b8d812`):**
  * `Uniform2752RetainedFrontBound → Uniform2752RetainedFrontExtraR30 → Uniform2752RetainedFrontAgg0 → Uniform2752RetainedFrontExtra → Uniform2752InteriorBandSieveBoundAll → Uniform2752InteriorBandSievePieces0 → Uniform2752InteriorBandSieveColAll → Uniform2752InteriorBandSieveColData0..16`
  * `... → Uniform2752InteriorBandSievePieces0 → Uniform2752InteriorBandSieveSetsIndex → Uniform2752InteriorBandSieveSetsData0..35 → Uniform2752InteriorBandSieveShortData`
  *(Meanwhile, `LowInputs.joint` `6.2` on `astra-w23-m1-joint` at `40a0e93077` imports only `Uniform2752InteriorBandSieveUpperRef` = `4` modules, `20,701` B raw — zero bytes of the `17.25` MB literal sieve data.)*
* **Physical wire, arithmetic, and donor (`2c1b0c3c05`, `bramcohen/w11-physical-supplier`, `+879` mods = `+10,714,632` B raw standalone over `01f2b8d812`):**
  * `Uniform2752RetainedWireBounds → Uniform2752RetainedWirePhysical → Uniform2752RetainedWireHistories → Uniform2752RetainedPhysicalPrices → Uniform2752RetainedAllowance → Uniform2752RetainedTicketCap → Uniform2752RetainedConcrete → Uniform2752RetainedRankPacking → Uniform2752RetainedArithmetic` (`5,462,506` B)
  * `Uniform2752RetainedWireBounds → Uniform2752RetainedWirePhysical → Uniform2752LargeFirstReadWireConcrete → Uniform2752LargeFirstReadLatePhysical → Uniform2752LargeFirstReadMenuUnits → Uniform2752LargeFirstReadMiddlePhysical → Uniform2752LargeFirstReadMenuQuote → Uniform2752RetainedSelection → Uniform2752RetainedDonor` (`1,446,020` B)
* **Transport & selection certificates (`1b6c242561` `bramcohen/opus-e1-transport` & `e9265d769a` `bramcohen/opus-e1-selection`):**
  * `Uniform2752RetainedTransportCheck → Uniform2752InteriorBandTransportCheckG` (`250,731` B)
  * `Uniform2752RetainedSelectionTabs → Uniform2752RetainedSelectionTab*` (`2,134,709` B across `13` modules)

### 1.2 Exact 9-bucket decomposition of the exclusive `(1, 29)` cone (`29,340,130` B across `771` modules)

Measured against the deduplicated core union (`Uniform2752FinalAssembly2752` at `a57edc0658` + `Signer A5` `7861ba0a8` + `Reader` `90e738c019`/`a4561e2197` + `Retain` `275c88ebb6` + `Interior` `f403bea406`/`fd8359741a`/`40a0e93077` + single-root `HeavyFirstMiddle2752` `aa5d12e5ad`), the four `(1, 29)` branches add **`771` strictly exclusive modules totaling `29,340,130` B raw (`27.98` MiB)**:

| Bucket inside the exclusive `(1, 29)` cone | Exclusive Modules | Exact Raw UTF-8 (B) | Raw (MB) | Role |
|---|---:|---:|---:|---|
| **1. `Uniform2752InteriorBandSieve*` literal data** (`ShortData`, `SetsData0..35`, `ColData0..16`, `ColGroups`, etc.) | 105 | 14,891,315 | 14.891 | Generated data table (`front_le`) |
| **2. `Uniform2752RetainedFront*` 20-rate sieve files** (`MainR*`, `ExtraR*`, `Agg0..3`, `Menus*`) | 55 | 2,362,983 | 2.363 | Generated data table (`front_le`) |
| **3. `Uniform2752RetainedArithmetic`** (`LawBox` `t0..t13` `4.51` MB + `612` `Raw` tariffs + `1,224` quote theorems) | 1 | 5,462,506 | 5.463 | Generated data table (`7,200` CPU s) |
| **4. `Uniform2752RetainedDonor`** (`9 × 68` hex selection-price rows) | 1 | 1,446,020 | 1.446 | Generated data table |
| **5. `Uniform2752RetainedSelectionTab*` + `SelectionCheck`** (`11` `SelCheck` polynomial tables) | 13 | 2,134,709 | 2.135 | Generated data table (`Tables.middle`) |
| **Subtotal — Generated Data Tables (Buckets 1–5)** | **175** | **26,297,533** | **26.298** | **`89.63%` of the `(1, 29)` cone** |
| **6. `Uniform2752RetainedTransportCheck` + Pareto `FN`/`FG`** | 13 | 319,856 | 0.320 | Compiled `Tables.transport` engine |
| **7. `Uniform2752RetainedRankPacking`** (`Rank.Packed` backward-rounding & polynomial proofs) | 1 | 634,807 | 0.635 | Compiled proof engine |
| **8–9. Physical reduction & glue (`Uniform2752Retained*`, `Uniform2752LargeFirst*`)** | 582 | 2,087,934 | 2.088 | Compiled Stage-5 physical reduction |
| **Subtotal — Compiled Physical Reduction & Proofs (Buckets 6–9)** | **596** | **3,042,597** | **3.043** | **`10.37%` of the `(1, 29)` cone** |
| **Total exclusive `(1, 29)` cone** | **771** | **29,340,130** | **29.340** | **`27.981` MiB** |

**Crucial structural consequence:** Widening the `(1, 29)` target prices (`B1-A`, §2) is a *necessary* mathematical enabler for unifying `(1, 29)` with the other `50` unsplit 8-endpoint cells, **but `B1-A` by itself proves neither `firstRetained` nor `middleRetained` at `(1, 29)` and saves `0` B until paired with an 8-endpoint (or compressed) supplier for `(1, 29)`**. Furthermore, `89.63%` (`26.30` MB) of the `(1, 29)` cone comes from the four generated table sets (Buckets 1–5), not from the `9`th endpoint `e = 4` alone. Therefore `B1` explicitly pairs **`B1-A` (unsplit `H1` pricing)** with **`B1-B` (constructive/deduplicated compression of Buckets 1–5)** and prices the exact `(1, 29)` supplier in bytes, seconds, and risk under both candidate Section-3 assembly routes (§2.3 and §4).

---

## 2. Part `B1-A`: Complete $\mu\text{G}$ inequality chain, Lean edits, and `(1, 29)` supplier wiring

### 2.1 Top-to-bottom $\mu\text{G}$ ledger: where `713.58` $\mu\text{G}$ and every summand of `hH1` come from

Write $1\;\mu\text{G} = 10^{-6}$ in game-cost units and $1\;\text{tick} = 2^{-20}\;\mu\text{G}$ ($1\;\mu\text{G} = 1{,}048{,}576\;\text{ticks}$). At `point2752` (`K = 5713`), the top-level scaling ratio is

$$r = \mathrm{Draw2754P.ratio}\;\mathrm{point2752} = \frac{5713}{4002} \approx 1.4275362319.$$

1. **Top-level receipt allocation (`witnessed_point2752_36cStoreUAV` in `src/Uniform2752FinalPTopPoint36StoreUAV.lean` and `security_2752` in `src/Uniform2752Security2752.lean`):**
   `security_2752` instantiates `witnessed_point2752_36cStoreUAV` at **`a = 20,000`** and **`dd = 1,150`** (`a + dd = 21,150 ≤ 21,150`, `dd = 1,150 ≤ 1,150`) with four scaled receipt caps:
   * **Mean receipt (`hm`, `40,000` scaled $\mu\text{G}$):** $r \cdot \mathrm{tableCost}(\mathrm{qMeanSV}\;\emptyset\;D) \le (10375 + 29625) / 10^6 = 40000 / 10^6$ (`hM1 ≤ 10,375`, `colMean ≤ 29,625`).
   * **Fee receipt (`hr`, `a = 20,000` scaled $\mu\text{G}$):** $r \cdot \mathrm{tableCost}(\mathrm{qFeeSV}\;\emptyset\;D) + 30980811 / 151000000000000 \le (10375 + 9625) / 10^6 = 20000 / 10^6$ (`hM1 ≤ 10,375`, `colFee ≤ 9,625`).
   * **Diagonal receipt (`hcol`, `c = 7,046.28` scaled $\mu\text{G}$):** $r \cdot \mathrm{tableCost}(\mathrm{quoteDiagSV}\;\emptyset\;D) \le 704628 / 10^8$.
   * **Heavy receipt (`hh`, `dd = 1,150` scaled $\mu\text{G}$):**
     $$\frac{5713}{4002} \cdot \left(\mathrm{largeBill}\;\mathrm{coreHeavy} + \frac{92}{10^6} + \frac{2}{10^{16}}\right) \le \frac{1150}{10^6}.$$

2. **Origin of the `71358 / 100 = 713.58` unscaled $\mu\text{G}$ ceiling (`case hh` in `src/Uniform2752Security2752.lean:121`):**
   Unscaling `dd = 1,150` by $4002 / 5713$ and subtracting the fixed overhead $92 + 2 \cdot 10^{-10}$ unscaled $\mu\text{G}$ (`131.333333` scaled $\mu\text{G}$) gives:
   $$10^6 \cdot \mathrm{largeBill}\;\mathrm{coreHeavy} \le \frac{1150 \cdot 4002}{5713} - 92 - 2 \cdot 10^{-10} = \frac{4{,}076{,}704}{5713} - 2 \cdot 10^{-10} \approx \mathbf{713.583756345\;\mu\text{G}}.$$
   `security_2752` rounds this down to **`hH1 : 10^6 * largeBill coreHeavy ≤ 71358 / 100`** (`35,679 / 50 = 713.58` unscaled $\mu\text{G}$), leaving `0.003756345` unscaled $\mu\text{G}$ at `case hh`. Because `HeavyInputs.hH1` exports `10^6 * largeBill coreHeavy ≤ 71358 / 100` unchanged, any move of the internal sum staying $\le 713.58$ unscaled $\mu\text{G}$ causes **`0.000` $\mu\text{G}$ change** to `hm`, `hr`, `hcol`, `hh`, `a = 20,000`, `dd = 1,150`, or `hM1`.

3. **Exact rational evaluation of unsplit `hH1` (`coreSplit` + `HeavyBillParts.both_le` + `Uniform2752LargeCut.large_rows`):**
   By `Alias29Balance.coreSplit`,
   $$10^6 \cdot \mathrm{largeBill}\;\mathrm{coreHeavy} = 10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{bothRate}) + 10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{deepRate}).$$
   * **`bothRate` (`HeavyBillParts.both_le`, `src/Uniform2752HeavyBillParts.lean:54`):** From `scheduled109` at `Uniform2754.scale = 4379 / 4002` ($\gcd(109 \cdot 4002, 4379) = 29$, since $4002 = 29 \cdot 138$ and $4379 = 29 \cdot 151$):
     $$10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{bothRate}) \le \frac{109 \cdot 4002}{4379} = \frac{436{,}218}{4379} = \frac{15{,}042}{151} \approx \mathbf{99.615894040\;\mu\text{G}}.$$
   * **`deepRate` (`Uniform2752LargeCut.large_rows`, `src/Uniform2752LargeCut.lean:154–168`):** Instantiating `large_rows` with `A := keepAll` and the four unsplit tick totals
     $$(s_1, s_2, s_3, s_4) = (5{,}284{,}316,\; 390{,}492{,}639,\; 9{,}286{,}386 + 21{,}242,\; 114{,}961{,}936) = (5{,}284{,}316,\; 390{,}492{,}639,\; 9{,}307{,}628,\; 114{,}961{,}936)$$
     yields total deep numerator **`520,046,519` ticks**:
     $$10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{deepRate}) \le \frac{520{,}046{,}519}{2^{20}} = \frac{520{,}046{,}519}{1{,}048{,}576} \approx \mathbf{495.955008507\;\mu\text{G}}.$$
   * **Exact unsplit sum, reduced cross-product, and remaining slack:**
     $$\frac{15{,}042}{151} + \frac{520{,}046{,}519}{1{,}048{,}576} = \frac{15{,}772{,}680{,}192 + 78{,}527{,}024{,}369}{151 \cdot 1{,}048{,}576} = \frac{94{,}299{,}704{,}561}{158{,}334{,}976} \approx \mathbf{595.570902547\;\mu\text{G}} \le \frac{71358}{100} = \frac{35{,}679}{50}.$$
     Cross-multiplying in lowest denominator `158,334,976 × 100`:
     $$94{,}299{,}704{,}561 \cdot 100 = 9{,}429{,}970{,}456{,}100 \le 11{,}298{,}467{,}217{,}408 = 71{,}358 \cdot 158{,}334{,}976.$$
     Exact unused slack remaining inside `hH1 ≤ 713.58` $\mu\text{G}$:
     $$\frac{35{,}679}{50} - \frac{94{,}299{,}704{,}561}{158{,}334{,}976} = \frac{467{,}124{,}190{,}327}{3{,}958{,}374{,}400} \approx \mathbf{118.009097453\;\mu\text{G}} = \frac{467{,}124{,}190{,}327}{3{,}775}\;\text{ticks} \approx \mathbf{123{,}741{,}507.37\;\text{ticks}}$$
     (which corresponds to **`168.467621` scaled $\mu\text{G}$** of unused room below `dd = 1,150` scaled $\mu\text{G}$ once the `0.00536` scaled $\mu\text{G}$ rounding gap at `713.583756 → 713.58` is included).

| `hH1` Component / Band | Live Cells & Dates | Split Baseline (with `(u=32, q=29)` `e=4` split) | **Unsplit `B1-A` (`firstOriginal` + `middleOriginal`)** | $\Delta$ Ticks | $\Delta$ Unscaled $\mu\text{G}$ | $\Delta$ Scaled $\mu\text{G}$ ($\times \frac{5713}{4002}$) | Provenance |
|---|---|---:|---:|---:|---:|---:|---|
| **`bothRate`** (`both_le`) | Paired high duo (`scheduled109`) | `15,042 / 151` = `99.615894` $\mu\text{G}$ | **`15,042 / 151` = `99.615894` $\mu\text{G}$** | `0` | `0.000000` | `0.000000` | `Uniform2754PairedHighDuoSchedule.lean` (proved) |
| **`deepRate` 1 · `sweep`** (`s₁`, `q ≥ 46`) | `78` cells (`23` at `16`, `27` at `32`, `28` at `64`) + `sweepCharge` | `5,284,316` ticks (`5.039516` $\mu\text{G}$) | **`5,284,316` ticks (`5.039516` $\mu\text{G}$)** | `0` | `0.000000` | `0.000000` | `1,199,707 + 4,037,459 + 47,150` (`Uniform2752LargePortTotals.lean`) |
| **`deepRate` 2 · `early`** (`s₂`, `29 ≤ q ≤ 45`, `j < 26`) | `51` cells, `j ∈ [0, 26)` + `spillS` | `388,974,387` ticks (`370.954883` $\mu\text{G}$) | **`390,492,639` ticks (`372.402801` $\mu\text{G}$)** | **`+1,518,252`** | **`+1.447918`** | **`+2.066956`** | `firstOriginal_sum` (`Uniform2752LargeOriginalCaps.lean`); cell `(1,29)` moves `46,833,664 → 48,351,916` |
| **`deepRate` 3a · `middle` retained** (`29 ≤ q ≤ 45`, `26 ≤ j < 36`) | `51` cells, `j ∈ [26, 36)` retained | `9,256,927` ticks (`8.828094` $\mu\text{G}$) | **`9,286,386` ticks (`8.856188` $\mu\text{G}$)** | **`+29,459`** | **`+0.028094`** | **`+0.040105`** | `middleOriginal_sum` (`Uniform2752LargeOriginalCaps.lean`); cell `(1,29)` moves `1,367,699 → 1,397,158` |
| **`deepRate` 3b · `middleSpill`** | `51` cells marked spill (`S(34,19,13,15)`) | `21,242` ticks (`0.020258` $\mu\text{G}$) | **`21,242` ticks (`0.020258` $\mu\text{G}$)** (`s₃ = 9,307,628`) | `0` *(actual)* | `0.000000` | `0.000000` | `spillTotal` (`Uniform2752LargePortSpill.lean`, proved) |
| **`deepRate` 4 · `finalDate`** (`s₄`, `29 ≤ q ≤ 45`, `36 ≤ j < 44`) | `51` cells $\times 8$ dates, unrestricted | `114,961,936` ticks (`109.636246` $\mu\text{G}$) | **`114,961,936` ticks (`109.636246` $\mu\text{G}$)** | `0` | `0.000000` | `0.000000` | `finalCap` (`Uniform2752LargeDateCaps.lean`, proved) |
| **Total `deepRate`** | — | `518,498,808` ticks actual (`494.478996` $\mu\text{G}$) | **`520,046,519` ticks (`495.955009` $\mu\text{G}$)** | **`+1,547,711`** | **`+1.476012`** | **`+2.107061`** | `large_rows` (`Uniform2752LargeCut.lean:154–168`) |
| **Total unscaled `hH1`** (`bothRate + deepRate`) | — | `594.094890` $\mu\text{G}$ actual (`595.550645` in `hH1_of_rows`) | **`94,299,704,561 / 158,334,976` = `595.570903` $\mu\text{G}$** $\le 713.58$ | — | **`+1.476012`** | **`+2.107061`** | Spare **`118.009097` $\mu\text{G}$ (`123,741,507.37` ticks)** |

### 2.2 Exact Lean edits for `B1-A` (including `W20` files on `aa5d12e5ad`)

Note explicitly that `Uniform2752LargeCut.large_note` (`lines 196–210`) and `HeavyBillParts.hH1_of_rows` (`lines 61–72`) hard-code `hm ≤ 9286386` and `520025277`, so `LargePort.heavy` bypasses both and invokes **`Uniform2752LargeCut.large_rows` (`lines 154–168`)** directly alongside `HeavyBillParts.both_le` and `Alias29Balance.coreSplit`:

1. **`src/Uniform2752LargePort.lean`:**
   * Widen `Arithmetic.firstSum` to `below p.firstTicks ≤ 390492639` and `Arithmetic.midSum` to `below p.midTicks ≤ 9286386`.
   * Add the explicit zero-probability lemma for `¬ keepAll` (`prob` in `Uniform2752LargeCut.lean:38`, `avg` in `Alias29ContactsStrip.lean:20`, `Masks.ind` in `Alias29ContactsMasks.lean:39`):
     ```lean
     theorem prob_not_keepAll (k : Fin 3) (q : ℕ) :
         prob q (fun a r => ¬ keepAll k q a r) = 0 := by
       simp [prob, keepAll, avg, Masks.ind]
     ```
   * Prove the four `large_rows` inputs at `A := keepAll`:
     * `hs_direct : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then 2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316 := HeavyBillParts.sweep_row rp (fun _ _ _ _ => le_rfl) (h16 ph ar) (h32 ph ar) (h64 ph ar)` (from `Uniform2752LargeSweep.sweep_row`).
     * `he_direct : ... ≤ 390492639`: rewrite `prob (i+1) (fun a r => ¬ keepAll k (i+1) a r)` to `0` by `prob_not_keepAll`, simplify `0 + ...` and `∧ keepAll` (`and_true`), and apply `(below_mono ...).trans ar.firstSum`.
     * `hm_direct : ... ≤ 9307628`: same proof as existing `hm` (`lines 162–175`), concluding `(add_le_add ar.midSum ar.spillSum).trans (by norm_num : (9286386 : ℚ) + 21242 ≤ 9307628)`.
     * `hf : ... ≤ 114961936` (unchanged).
   * Replace `theorem heavy` (`lines 185–196`) by:
     ```lean
     theorem heavy : 10^6 * largeBill coreHeavy ≤ 71358/100 := by
       have hb := HeavyBillParts.both_le
       have hd := large_rows keepAll 5284316 390492639 9307628 114961936
         (hs_direct ph ar) (he_direct ph ar) (hm_direct ph ar) (hf ph ar)
       rw [coreSplit, mul_add]
       have hsum : (109 * 4002 / 4379 : ℚ) +
           (5284316 + 390492639 + 9307628 + 114961936) / 2^20 ≤ 71358/100 := by norm_num
       linarith
     ```
2. **`src/Uniform2752LargeOriginalCaps.lean` (line 1):**
   * Line 1 currently reads `import Uniform2752LargePortExit`, through which this file obtains `below` and `below_eq` (defined in `Uniform2752LargePort.lean`). Replace line 1 with **`import Uniform2752LargePort`**, severing `Uniform2752LargePortExit` from the import closure.
3. **`src/Uniform2752LargeDirect.lean` (lines 19–28):**
   * Replace `def firstPrice : Row := revised firstOriginal 1518252` with `def firstPrice : Row := fun k q => (firstOriginal k q : ℚ)`, so `firstPrice_sum : below firstPrice ≤ 390492639 := firstOriginal_sum`.
   * Replace `def midPrice : Row := revised middleOriginal 29459` with `def midPrice : Row := fun k q => (middleOriginal k q : ℚ)`, so `midPrice_sum : below midPrice ≤ 9286386 := middleOriginal_sum`.
4. **Required edits in `W20` (`aa5d12e5ad` and `af03faba05`) where `revised`, `ExitChange`, `extra`, and `fourth` are unfolded:**
   * `src/HeavyMiddleExit2752.lean` (`aa5d12e5ad`, lines 10–52): `middle_revised` (lines 33–37) unfolds `[midPrice, revised]` and `ExitChange.pointwise` (lines 10–23), and `middle_of_change` (lines 39–47) consumes `MiddleChange`. Under unsplit `midPrice k q = (middleOriginal k q : ℚ)`, keep `def middlePhysical : Row` (lines 25–27) and delete `ExitChange.pointwise`, `MiddleChange`, `middle_revised`, and `middle_of_change` (or move the 3-line `middlePhysical` definition into `HeavyMiddleBook2752.lean` and delete `HeavyMiddleExit2752.lean`).
   * `src/HeavyMiddleBook2752.lean` (`aa5d12e5ad`, lines 17–56): set `def extra (_ : Fin 3) (_ : ℕ) : Bool := false`; delete `unchanged`, `old_total`, `new_total`, `change_bound` (lines 36–49), and the four split fields `other, old5, new4, new5` of `structure Bounds` (leaving only `original : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 → total P k (i+1) false ≤ middleOriginal k (i+1)`). Downstream in `middle_of_envelopes` (`HeavyRowBridge2752.lean`), replace `middle_of_change (change_bound budget) ...` by direct transitivity `(MiddleBook.retained localCap k i hi hl hq).trans (budget.original k i hi hl hq)`.
   * `src/HeavyFirstDates2752.lean` (`aa5d12e5ad`, lines 24, 29, 48): replace the literal `decide (k.val = 1 ∧ q = 29)` with `false` (`extra k q`), matching `MiddleBook.extra`.
   * `src/Uniform2752LargeFirstTotals.lean` (`af03faba05`, line 28): replace `def fourth (k : Fin 3) (q : ℕ) := decide (k.val = 1 ∧ q = 29)` with `def fourth (_ : Fin 3) (_ : ℕ) : Bool := false`.

### 2.3 Which supplier proves `firstRetained ≤ 48,351,916` and `middleRetained ≤ 1,397,158` at `(1, 29)`, and at what cost?

`B1-A` does not discharge `HeavyInputs.firstRetained` or `HeavyInputs.middleRetained` at `(k = 1, i = 28)` (`q = 29`); the `29.34` MB cone disconnects **only** when a replacement supplier proves those two inequalities at `(1, 29)`. There are two concrete supplier routes for `(1, 29)`, and we price **both** explicitly as part of `B1`:

1. **Supplier Route `S1` (Uniform 51-cell 8-endpoint `W20` supplier: `FirstSource` / `FirstCover` with `B1-B` compact engines, disconnecting all `771` `(1, 29)` modules):**
   * **Mechanism:** Notice that `W20`'s `HeavyMiddleBook2752.Bounds.original` (`line 30`) **already** requires `total P 1 29 false ≤ middleOriginal 1 29` (`= 1,397,158`) on the `8` unsplit endpoints `[1, 2, 3, 5, 8, 13, 20, 33]`! With the `aa5d12e5ad` edits in §2.2, `FirstSource.middle` (`HeavyFirstMiddle2752.lean`) proves `middleRetained` at `(1, 29)` identically to the other `50` cells (actually checking `8` endpoints = `544` supported `(e, j, b)` cases instead of `9` endpoints = `612` cases). Likewise, `W20` must already supply an 8-endpoint `firstRetained` proof (`3.2.1 + 3.2.2`, `FirstCover.first_row` or `FirstSource` on `range 26` + `spillS`) for the `50` unsplit cells `(k, q) ≠ (1, 29)`; setting `fourth k q := false` includes `(1, 29)` (`≤ 48,351,916`) as cell `18` of those `51` identical 8-endpoint cells.
   * **Cost of `(1, 29)` under Route `S1`:**
     * *Marginal raw source bytes for `(1, 29)` (`1/51` of the 51-cell tariff/donor slice, `544` supported `(e, j, b)` cases):* **`25,000 – 55,000` B raw** (estimated from packed entry counts in §3). *(Across **all `51` cells** of `3.2 + 3.3`, the shared `B1-B` engine + `W20` Stage-4 `Offer`/`Rates` tactic modules [`3.3.2.2–3.3.2.4`, `~0.75–1.10` MB] + `51` cell tariff/donor slices [`~1.10–1.85` MB] total **`1.85 – 2.95` MB raw**, of which `1.82 – 2.90` MB is already required for the other `50` cells even if `(1, 29)` stayed separate!)*
     * *Marginal Linux wall/replay time for `(1, 29)`:* **`140 – 320` s** in `1` isolated Tier-1 worker (`< 4.5` GiB Linux RSS).
     * *Net `(1, 29)` cone reduction:* **`-29.28` to `-29.31` MB raw** (`29.34` MB exclusive `(1, 29)` cone retired minus `0.03–0.06` MB marginal `(1, 29)` slice; or **`-26.39` to `-27.49` MB** if charging the entire 51-cell `3.2 + 3.3` `1.85–2.95` MB supplier against the `29.34` MB 1-cell cone!).
     * *Risk:* **Medium–High schedule dependency on `W20`**, because `W20`'s `3.2.1–3.2.2` and `3.3.2.2–3.3.2.4` (`HeavyBookAssembly2752` `Offer`/`Rates` installation) are still Stage-4 unwritten Lean.

2. **Supplier Route `S2` (Standalone Stage-5 `(1, 29)` fallback: keep `w11`'s ALREADY-COMPILED `596` physical-reduction modules at `2c1b0c3c05` [`3.04` MB raw] and apply `B1-B` directly to its `175` generated data-table modules [`26.30` MB $\to 0.28\text{--}0.47$ MB], ZERO dependency on unwritten `W20` Stage-4 proofs):**
   * **Mechanism:** As shown in §1.2, `w11` + `opus-d1` + `opus-e1` **already compile end-to-end (`miss = 0`)** for `(1, 29)`, and all `596` physical-reduction, rank-packing, and Pareto-transport proof modules combined (`Buckets 6–9`) cost only **`3,042,597` B raw** (`~1.25` MB after `B3a`, `~0.85` MB after `B3b`). Replacing only the `175` generated data-table modules (`Buckets 1–5`, `26,297,533` B) by the compact `B1-B` evaluators in §3 — either on the `8` unsplit endpoints (`≤ 48,351,916 / 1,397,158` under `B1-A`, `544` cases) or even keeping the `9` split endpoints (`≤ 46,833,664 / 1,367,699`, `612` cases, requiring zero `W20` edits!) — immediately removes `25.83 – 26.02` MB of raw source with zero wait on `W20` Stage-4 Lean.
   * **Cost of `(1, 29)` under Route `S2`:**
     * *Total `(1, 29)` raw source bytes:* **`3,320,000 – 3,510,000` B raw** (`3,042,597` B measured compiled `w11` proof modules + `280,000 – 470,000` B estimated `B1-B` compressed data modules; **`~1.45 – 1.75` MB packaged**).
     * *Net `(1, 29)` cone reduction under `S2` alone:* **`-25.83` to `-26.02` MB raw** (`29.34` MB $\to 3.32\text{--}3.51$ MB).
     * *Total `(1, 29)` Linux wall/replay time:* **`450 – 950` s** (`120–350` s DP front sieve + `220–450` s constructive `LawBox` & 2-sum quote fold + `110–150` s transport/selection; **net saving `4,500 – 7,800` wall s** vs the `7,200` CPU s `RetainedArithmetic` + `3,900` CPU s `20`-rate `RetainedFront*` baseline), `< 4.5` GiB Linux RSS.
     * *Risk:* **Low–Medium** (purely computational/algebraic replacement of Stage-5 `decide +kernel` data modules; zero physical-event redesign).

---

## 3. Part `B1-B`: Constructive & deduplicated compression of Buckets 1–5 (`26.30` MB $\to 0.28\text{--}0.47$ MB)

Whether `(1, 29)` is closed via standalone Route `S2` first or unified into 51-cell Route `S1`, compressing Buckets 1–5 eliminates `98%+` of the generated tables and furnishes the load-parameterized engine that `W20` needs across all `17` loads `q ∈ {29..45}`:

### 3.1 Bucket 3 — Constructive `LawBox` synthesis replacing `Uniform2752RetainedArithmetic.lean` (`5,462,506` B $\to 85\text{--}190$ KB)

Line-by-line audit of `2c1b0c3c05:src/Uniform2752RetainedArithmetic.lean` (`6,259` lines):

| Section of `Uniform2752RetainedArithmetic.lean` | Lines | Exact Bytes | Share | Mathematical content |
|---|---|---:|---:|---|
| `t0 .. t13` (`box0 .. box13 : LawBox`) | L57–L83 (`14` lines) | **4,512,480 B** | **82.61%** | `1,284` packed ~1,400-bit hex integers as balanced `if i < ...` trees (`t0`: 17; `t1`: 142; `t2,t3`: 133 each; `t4,t9`: 97 each; `t5..t8, t10..t13`: 91 each) |
| `a{e}_{j}_{b} : Raw` (`612` tariff records) | L260–L2710 | **~678,000 B** | **12.41%** | `612` packed 6-tuple hex records (`~1,100` B each; `544` records under 8-endpoint `B1-A`) |
| `upper{e}_{j}_{b}` & `lower{e}_{j}_{b}` (`1,224` theorems) | L2712–L6258 | **221,479 B** | **4.05%** | `1,224` individual `300`-digit `= ... := by decide +kernel` theorems |
| `UnionLaw.Certified.cached` (`c ≤ 33, h ≤ 4`) + defs | L1–L56, L85–L259 | **50,547 B** | **0.93%** | `34 × 5 = 170` recurrence integers (`~35` KB) + `15` KB helper definitions |

Three independent compressions apply:

1. **Constructive or rotation-deduplicated `box0 .. box13` (`4,512,480` B $\to 4\text{--}105$ KB, shared across all `51` cells!):**
   * `box0 .. box13` depend **only** on the universal `MiddleBand.allowed` transition caps `(34 → 19 → 13)` and arrival cap `14` over the 64-letter `FirstAlphabet` (`Uniform2752LargeFirstAlphabet.lean`), **not** on `(k, q)`.
   * Currently `RetainedRankPacking.lean` spends thousands of kernel seconds re-verifying by `decide +kernel` that the `4.51` MB literal trees `t0 .. t13` satisfy `Rank.Packed.evaluate` + 16-mask descending inversion on `FirstAlphabet`. Defining `t0 .. t13` constructively via memoized `Array.ofFn` from `Rank.Packed.grouped FirstAlphabet` proves `Valid` by construction (`~4` KB source, eliminating the redundant literal-comparison pass). Even under a conservative precomputed fallback, `{t2, t3}`, `{t5..t8}`, and `{t10..t13}` are 4-turn forced-arrival rotations (`FirstCover.Rank.forced_rotate`), reducing `14` boxes (`1,284` entries) to `5` unique tables (`480` entries $\times 175$ B = `84` KB raw = **`105` KB Base-85**).
2. **2-sum band fold replacing `1,224` `300`-digit `upper`/`lower` theorems (`221,479` B $\to 2$ KB):**
   * By `RetainedCompact2752.md` §"Domination proof", `first_bound` and `middle_bound` consume only the two band sums $M_{\mathrm{early}} = \sum_{i \in \mathrm{early}} (H_i - L_i)$ and $M_{\mathrm{middle}} = \sum_{i \in \mathrm{middle}} (H_i - L_i)$ with $L_i \le H_i$. One verified `List.foldl` per band replaces all `1,224` theorem statements (`-220` KB).
3. **Front-indexed Base-85 `Raw` tariff table (`678` KB $\to 60\text{--}80$ KB per cell):**
   * In `Raw`, the `7 × 225`-bit `fronts` word (`1,575` bits, `~400` hex chars/record) takes only `≤ 20 × 3 = 60` distinct values `(firstRate, min(5 - j, 2), b)`. Indexing `fronts` into a 60-entry table and Base-85 packing the remaining fields cuts `544` (or `612`) `Raw` records to `60–80` KB.

### 3.2 Buckets 1 & 2 — Pruned depth-5 `69`-arc DP sieve replacing `RetainedFrontBound` (`17,254,298` B $\to 35\text{--}55$ KB)

`Uniform2752InteriorBandSieveUpperRef.lean` (`4` modules, `20,701` B) already defines `upperRef q r (5 - j) b K` in closed form for `b = true` and over `69` sorted intervals `arcs` on `[0, 128]` for `b = false`. `Buckets 1–2` (`17.25` MB) exist solely because `ShortRef.chains` was unrolled into `42,806` literal `List Nat`s (`ShortData` + `SetsData0..35` + `ColData0..16` = `14.89` MB) plus `20` per-rate `MainR*`/`ExtraR*` literal files (`2.36` MB).

* For `mainH`: compute `bins` directly from the fast dense `70 × 129 × 2` DP array already proved equal to `minList` in `Uniform2752InteriorBandSieveMinimal` (eliminating `MainR*`).
* For `extraRef` (`depth ≤ 5`, `uncovered gap ≤ 36` over `69` arcs): a pruned depth-5 fold over `arcs` (`Array` of size `69`, pruning partial chains when `gap_so_far > 36` by gap monotonicity as `last` advances rightward) visits `< 95,000` tree nodes to produce all `42,806` short chains and `2,991` aggregated menu keys in memory (`~35–55` KB of Lean code + optional Base-85 menu summary, `120–350` s kernel replay across all `20` rates, **`-17.20` MB**).

### 3.3 Buckets 4 & 5 — Date-shared Donor dictionary & `SelCheck` monomial evaluator (`3,580,729` B $\to 160\text{--}225$ KB)

* **`Uniform2752RetainedDonor.lean` (`1,446,020` B $\to 80\text{--}110$ KB):** Factor repeated 260-bit `(ordinary_date t, b)` slices (`> 80%` identical across `j < t`, `StepCensus2752` `T3.2.3.2-1`) into one Base-85 row dictionary + 12-bit index array (`-1.34` MB).
* **`Uniform2752RetainedSelectionTab*` (`2,134,709` B $\to 80\text{--}115$ KB):** Factor the `11` `SelCheck` coverage polynomials into a shared `(monomial_mask, coeff)` Base-85 dictionary + evaluator (`StepCensus2752` `T3.2.3.2.5-1`, `-2.02` MB).

---

## 4. End-to-end cost & savings ledger for `B1` (with `(1, 29)` supplier priced in)

| Scenario | Exclusive `(1, 29)` Modules | Raw Source Bytes for `(1, 29)` (and 51-cell note) | Net Raw Saving vs `29.34` MB `(1, 29)` Baseline | Linux Wall / Replay $\Delta$ (`KTC` scale) | Peak Linux Worker RSS | Schedule / Proof Risk |
|---|---:|---:|---:|---:|---:|---|
| **Baseline `(1, 29)` cone** (`2c1b0c3c05` + `3ebc958831` + `1b6c242561` + `e9265d769a`, measured) | `771` mods | **`29,340,130` B** (`29.34` MB / `27.98` MiB) | `0` | Baseline (`~5,500–8,800` wall s: `7,200` CPU s `RetainedArithmetic` + `3,900` CPU s `Front*`) | `12–19` GiB est. (`maxRecDepth 50k–100k`, `Elab.async false`) | Stage 5 compiled (`1` cell only; cannot scale to `51` cells) |
| **`B1-A` alone without replacement `(1, 29)` supplier** | — | *(Open inputs `firstRetained 1 28`, `middleRetained 1 28`)* | **`0` B** *(incomplete until `S1` or `S2` supplies `(1, 29)`)* | — | — | Sound math (`595.57 ≤ 713.58` $\mu\text{G}$), needs `S1` or `S2` |
| **Route `S2`: Standalone Stage-5 `(1, 29)` `w11` proofs kept + `B1-B` table compression** *(zero wait on `W20` Stage-4)* | **`602 – 608` mods** *(pre-`dead3`)* | **`3.32 – 3.51` MB raw** (`3.04` MB measured `w11` proofs + `0.28–0.47` MB est. `B1-B` tables; `~1.45–1.75` MB packaged) | **`-25.83` to `-26.02` MB raw** (`-24.6` to `-24.8` MiB) | **`-4,500` to `-7,800` wall s** (`(1, 29)` takes `450–950` s) | **`< 4.5` GiB** (`1` isolated Tier-1 worker) | **Low–Medium** (replaces only Buckets 1–5 data tables on compiled Stage-5 cone) |
| **Route `S1`: Uniform 8-endpoint `W20` 51-cell supplier + `B1-A` + `B1-B`** *(retires all `771` `(1, 29)` modules)* | **`1` Tier-1 cell slice** *(+ shared 51-cell engine)* | **`0.025 – 0.055` MB** marginal `(1, 29)` slice *(total **`1.85 – 2.95` MB raw** across **all `51` cells** of `3.2 + 3.3`)* | **`-29.28` to `-29.31` MB** marginal vs `(1, 29)` cone *(or **`-26.39` to `-27.49` MB** charging all `51` cells of `3.2+3.3`!)* | **`-5,200` to `-8,400` wall s** on `(1, 29)` (`140–320` s marginal; `2,200–4,500` s for all `51` cells) | **`< 4.5` GiB** (`17`–`51` isolated Tier-1 workers) | **Medium–High** (depends on `W20` Stage-4 `3.2.1–3.2.2` & `3.3.2.2–3.3.2.4`) |

### Recommended staged execution (no Lean written until `primary` approves)

1. **Immediate low-risk `26` MB win (Route `S2`, independent of `W20`):** Compress Buckets 1–5 (`RetainedFrontBound` `17.25` MB $\to 35\text{--}55$ KB, `RetainedArithmetic` `5.46` MB $\to 85\text{--}190$ KB, `RetainedDonor` + `SelectionTab*` `3.58` MB $\to 160\text{--}225$ KB) directly against `w11`'s compiled `Uniform2752RetainedWireBounds` interface. This guarantees **`-25.83` to `-26.02` MB raw** and **`-4,500` to `-7,800` wall s** at `(1, 29)` even if `W20` uses a separate proof for the other `50` cells, and builds the exact `LawBox` + DP-sieve + dictionary modules that `W20` needs for all `51` cells.
2. **Unification edit (`B1-A` + `W20` edits in §2.2, unlocking Route `S1`):** Land the `~45`-line unsplit `LargePort` / `LargeOriginalCaps` / `LargeDirect` edit and the `HeavyMiddleExit2752` / `HeavyMiddleBook2752` / `HeavyFirstDates2752` / `LargeFirstTotals` `extra := false` / `fourth := false` edits so `W20` has only `8` endpoints (`[1, 2, 3, 5, 8, 13, 20, 33]`) across all `51` cells and retires the remaining `3.04` MB `w11` wrapper once `3.2` + `3.3` close.

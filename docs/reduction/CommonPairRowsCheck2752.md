# Independent exact-rational check of `CommonPairRows` at 2,752

**Independent clean-room exact-rational check, unrefereed.**
This note records an independent exact-rational falsification check of
`CommonPairRows` on `(a worker branch, 2857140cf526ab23b8ebf166a8e116cdaffe38c2)`:

```lean
def CommonPairRows : Prop :=
  ∀ t : Fin 28, 3 ≤ t.val + 1 → commonPairRow t ≤ pairCap t
```

defined in `src/Uniform2752RetainAssembly.lean` (namespace
`...Adjusted.Tight.Bulk.Joint2752`) with `commonPairRow` defined in
`src/Uniform2752RetainLateRates.lean` (namespace `...Adjusted.Retain2752`).
Both sides are evaluated over $\mathbb{Q}$ (`fractions.Fraction` and exact
arbitrary-precision integer arithmetic) for all 26 loads $t \in \{2, \dots, 27\}$
($q = t + 1 \in \{3, \dots, 28\}$) directly from the Lean source files, without
reading, importing, or running any math-worker Python scripts.

**Verdict: PASS on all 26 rows (`t = 2..27`, `0` failures).**

Reproduce from the repository root:

```sh
python3 -I -B docs/reduction/scripts/CommonPairRowsCheck2752.py
```

An optional inclusive subrange `t_min t_max` can be supplied (for example,
`python3 -I -B docs/reduction/scripts/CommonPairRowsCheck2752.py 2 8`).

---

## 1. Sources unfolded over $\mathbb{Q}$

All definitions and numeric tables are reconstructed directly from the Lean
modules:

* **Candidate retain modules** `(a worker branch, 2857140cf526ab23b8ebf166a8e116cdaffe38c2)`:
  * `src/Uniform2752RetainAssembly.lean`: `pairTicks : Vector Nat 28`,
    `pairCap t := (pairTicks[t] : ℚ) / 10^6`, and `CommonPairRows`.
  * `src/Uniform2752RetainLateRates.lean`: `unitCap = 247228540878 / 274877906944`
    ($123{,}614{,}270{,}439 / 2^{37}$) and
    `commonPairRow t := unitCap ^ t.val * commonPrice * pairBudget t`.
  * `src/Uniform2752RetainPair.lean`: `pairBudget`, `rearPeak`, `majorTerm`,
    `minorTerm`, `backRow`, `frontRow`, `backPicks`, and `frontPicks`.
  * `src/Uniform2752RetainSplit.lean`: `MenuDP`, `cellTotal`, `freshTable`,
    `ordTable`, `slotPoly`, `slotStep`, `repeated`, and `push`.
  * `src/Uniform2752RetainStructure.lean`: `lanes`, `laneStep`, `feeTable`,
    `pickCell`, `pickFresh`, and `pickOrd`.
  * `src/Uniform2752RetainPicks.lean`: `shortPicks` (35 entries) and
    `bigPicks` (14 entries).
* **Upstream modules on `main`** (`4cf6729b1c07abc40ae4bb807f48a87400322c55`):
  * [Alias29Pooled.lean](../../src/Alias29Pooled.lean),
    [Windows93.lean](../../src/Windows93.lean), and
    [Short2755.lean](../../src/Short2755.lean):
    `commonPrice = 18604952544427 / 37580963840000` and `unitCap`
    ($\text{loadUnit} \cdot \text{screenKeep} = (4913 / 5408) \cdot (1 - 713{,}057 / 2^{27})$).
  * [Uniform2754ChainRim.lean](../../src/Uniform2754ChainRim.lean) and
    [Uniform2754ChainRimDefs.lean](../../src/Uniform2754ChainRimDefs.lean):
    `PairedHistory.paired`, `PairedStep`, `PairedState`, `ceilingDepth`,
    `floorDue`, `Bands.first`, and `Repeated.fee`.
  * [WarmPolicy2752.lean](../../src/WarmPolicy2752.lean),
    [Uniform2754Ordinary.lean](../../src/Uniform2754Ordinary.lean), and
    [Uniform2754OrdinaryDefs.lean](../../src/Uniform2754OrdinaryDefs.lean):
    `policy2752`, `Ordinary.Cell`, `Ordinary.Menu`, `pad = 104` (`q ≤ 7`) / `194`
    (`q ≥ 8`), `freshPad = 12`, and `discount = 1 / 4096`.
  * [Uniform2754RimArithmetic.lean](../../src/Uniform2754RimArithmetic.lean),
    [Uniform2754RimArithmeticDefs.lean](../../src/Uniform2754RimArithmeticDefs.lean),
    and [Uniform2754Rim.lean](../../src/Uniform2754Rim.lean):
    `priceNumsScaled28` reconstructed directly from `firstStageCap = 1249033935`
    and integer fixed-point `exp(log2 * price_q / 2^28) * 2^500` rounded to
    nearest, matching the verified `RimArithmetic` certificate tables.
  * [Alias29Alphabet.lean](../../src/Alias29Alphabet.lean) and
    [Alias29Encoding.lean](../../src/Alias29Encoding.lean):
    `wBase` and 32-bit lane weights `weightOf` (`p_hit`, `p_miss`) reconstructed
    directly from `pairCodeBits` over the 118,755 valid alphabet cells.

---

## 2. Semantic details and exactness invariants checked

1. **Paired rim history (`PairedHistory.paired q`):**
   * `ceilingDepth q` is `31` for `q ≤ 7`, `15` for `8 ≤ q ≤ 16`, and `13` for `q ≥ 17`.
   * `Bands.first q` is `q - 1` for `q ≤ 12` and `11` for `q ≥ 13` (so `slotCount = 12` for all `q ≥ 13`).
   * `floorDue q i` enforces natural-number subtraction on `(slotCount - 1 - i) / 4`, activating at steps where `slotCount - 1 - i < 4 * floor_target`.
   * `Repeated.fee q D` uses lag `9` when `0 ∈ D` and `10` when `0 ∉ D`, matching the `0 ∈ D` branch in `src/Uniform2754ChainRimDefs.lean`.
   * Scaling each transition by $2^{32} \cdot 2^{500} = 2^{532}$ makes every state weight an exact nonnegative integer, normalized at step `slotCount` by $(2^{532})^{\text{slotCount}}$ into `fractions.Fraction`.
2. **Slot lane recursion (`lanes`) and `MenuDP` regime boundary at `q = 13` (`t = 12`):**
   * In `laneStep`, `t = 0` sets `short = decide (j < k + n)` and assigns weight `0` (with `short = false`) at `j = k + n`; for `t > 0`, `short' = short && decide (j < k + n)` with positive hit/miss weights on both `j = k + n` and `j < k + n`.
   * Across `q = 12 → 13` (`t = 11 → 12`), `MenuDP` switches on `big = true` (`reg ∈ {1, 2}`), replaces `frontRow` singleton/pair explicit evaluations with cardinality suprema over $D \subseteq \{8, 9, 10, 11\}$, replaces `backRow` subset evaluations with `lastKey` suprema over $D \subseteq \{0, \dots, 7\}$, switches `s ≥ 4` short `backRow` entries to the `big = true`, `s = 4` entry, and caps isolated degrees in `minorTerm` at $\min(11, \text{limit})$ with $\text{limit} = \min(8, q)$.
3. **Zero approximation in `commonPairRow t`:**
   * Factored 6-microstep `PairedStep` transitions, single-slot linear `MenuDP` operators, and per-`(p, y)` 56-bit rigorous ceiling upper bounds inside `rearPeak` argmax grids (with runtime `assert ub >= exact_val` on every evaluated point) preserve the exact integer maximum and exact reduced rational `commonPairRow t` at every load.

---

## 3. Exact rational results (`t = 2..27`, `q = 3..28`)

All values of `commonPairRow(t)`, `pairCap(t)`, and `slack(t) = pairCap(t) - commonPairRow(t)` below are scaled by $10^6$ (micro-ticks) and rounded to 6 decimal places from exact `Fraction`s; `⌈row · 10^6⌉` is the exact integer ceiling of `commonPairRow(t) · 10^6`, and `(num_bits, den_bits)` gives the bit-lengths of the reduced numerator and denominator of `commonPairRow(t)`.

| `t` | `q = t+1` | `commonPairRow(t) · 10^6` | `⌈row · 10^6⌉` | `pairCap(t) · 10^6` | `slack · 10^6` | Rel. slack | `(num_bits, den_bits)` | Status |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 3 | `2.591840` | `3` | `3` | `+0.408160` | `13.6053%` | `(4777, 4795)` | PASS |
| 3 | 4 | `108.225969` | `109` | `109` | `+0.774031` | `0.7101%` | `(4860, 4873)` | PASS |
| 4 | 5 | `1577.347395` | `1578` | `1578` | `+0.652605` | `0.0414%` | `(5176, 5185)` | PASS |
| 5 | 6 | `12902.755196` | `12903` | `12903` | `+0.244804` | `0.0019%` | `(5267, 5273)` | PASS |
| 6 | 7 | `71113.574713` | `71114` | `71114` | `+0.425287` | `0.0006%` | `(5391, 5395)` | PASS |
| 7 | 8 | `291438.427357` | `291439` | `291440` | `+1.572643` | `0.0005%` | `(5597, 5598)` | PASS |
| 8 | 9 | `946150.080824` | `946151` | `946153` | `+2.919176` | `0.0003%` | `(5725, 5725)` | PASS |
| 9 | 10 | `2498295.248717` | `2498296` | `2498303` | `+7.751283` | `0.0003%` | `(5848, 5846)` | PASS |
| 10 | 11 | `5658271.217396` | `5658272` | `5658299` | `+27.782604` | `0.0005%` | `(5987, 5985)` | PASS |
| 11 | 12 | `11349025.206714` | `11349026` | `11349173` | `+147.793286` | `0.0013%` | `(6124, 6121)` | PASS |
| 12 | 13 | `19926647.024774` | `19926648` | `19927491` | `+843.975226` | `0.0042%` | `(6270, 6266)` | PASS |
| 13 | 14 | `32501074.970963` | `32501075` | `32503332` | `+2257.029037` | `0.0069%` | `(6383, 6378)` | PASS |
| 14 | 15 | `46021206.387556` | `46021207` | `46030442` | `+9235.612444` | `0.0201%` | `(6543, 6538)` | PASS |
| 15 | 16 | `58499644.640110` | `58499645` | `58519961` | `+20316.359890` | `0.0347%` | `(6664, 6658)` | PASS |
| 16 | 17 | `68639138.741528` | `68639139` | `68676181` | `+37042.258472` | `0.0539%` | `(6793, 6787)` | PASS |
| 17 | 18 | `79367207.406371` | `79367208` | `79398964` | `+31756.593629` | `0.0400%` | `(6926, 6919)` | PASS |
| 18 | 19 | `84719579.567276` | `84719580` | `84768161` | `+48581.432724` | `0.0573%` | `(7072, 7065)` | PASS |
| 19 | 20 | `89453333.156897` | `89453334` | `89528251` | `+74917.843103` | `0.0837%` | `(7211, 7205)` | PASS |
| 20 | 21 | `89481579.515813` | `89481580` | `89596323` | `+114743.484187` | `0.1281%` | `(7331, 7325)` | PASS |
| 21 | 22 | `87098909.529571` | `87098910` | `87257178` | `+158268.470429` | `0.1814%` | `(7470, 7464)` | PASS |
| 22 | 23 | `75269312.543650` | `75269313` | `75469872` | `+200559.456350` | `0.2657%` | `(7603, 7596)` | PASS |
| 23 | 24 | `67541993.487232` | `67541994` | `67723844` | `+181850.512768` | `0.2685%` | `(7725, 7719)` | PASS |
| 24 | 25 | `61903579.500454` | `61903580` | `62141866` | `+238286.499546` | `0.3835%` | `(7858, 7852)` | PASS |
| 25 | 26 | `47060609.196351` | `47060610` | `47309931` | `+249321.803649` | `0.5270%` | `(7987, 7981)` | PASS |
| 26 | 27 | `49769132.480453` | `49769133` | `50051291` | `+282158.519547` | `0.5637%` | `(8120, 8114)` | PASS |
| 27 | 28 | `36597480.754940` | `36597481` | `36841554` | `+244073.245060` | `0.6625%` | `(8233, 8227)` | PASS |

### Summary statistics

* **Failing rows (`commonPairRow t > pairCap t`):** none (`0` of `26`).
* **Exact integer ceiling match for `t = 2..6` (`q = 3..7`):** `pairTicks[t] = ⌈commonPairRow(t) · 10^6⌉` (`3, 109, 1578, 12903, 71114`). For `t = 7..27`, `pairTicks[t]` exceeds `⌈commonPairRow(t) · 10^6⌉` by increasing positive headroom (`+1` micro-tick at `t = 7`, `+2` at `t = 8`, `+7` at `t = 9`, up to `+282,158` at `t = 26`).
* **Total across `t = 2..27`:**
  * $\sum_{t=2}^{27} \text{commonPairRow}(t) \cdot 10^6 = 1{,}014{,}679{,}313.580061$
  * $\sum_{t=2}^{27} \text{pairCap}(t) \cdot 10^6 = 1{,}016{,}573{,}717$
  * **Total slack:** $+1{,}894{,}403.419939 \times 10^{-6}$ (`0.1864%` of total cap).
* **Tightest absolute slack:** `t = 5` (`q = 6`), slack $= +0.244804 \times 10^{-6}$.
* **Tightest relative slack:** `t = 8` (`q = 9`), relative slack $= 0.000309\%$ ($+2.919176 \times 10^{-6}$ on $946{,}153 \times 10^{-6}$; `t = 9` is $0.000310\%$).

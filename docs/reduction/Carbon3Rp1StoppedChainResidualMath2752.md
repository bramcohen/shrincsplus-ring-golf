# Mathematical Audit and Pricing of the RP-1 Stopped-Chain Residual

## 1. Scope and Reconciliation with the `5.20 MB` R4 Screen

In `astra-w22`'s consolidated size table (`#629`), the `RP-1` stopped-chain
manifest route was originally screened from the post-five-provider lexical pool
matching `Warm`, `Radius`, `Late`, `Repair`, `Rim`, `Ordered`, `Ordinary`, and
`Outside` (`6,880,925` R4 B on `696ed294df50`, minus `1,679,420` R4 B in the
four staged `Late22x2/x3` literal modules = **`5,201,505` R4 B**, or `5.20 MB`).
Applying the RT-14 `0.80133` packed/R4 factor to a `50%–75%` deletion scenario
and subtracting a `0.60 MB` replacement budget produced the **`1.484–2.526 MB`**
(`1.48–2.53 MB`) net packed range (`1.17–2.06 MB` on the later RT-14b `3.785 MB`
conservative R1 body screen).

Measuring `tools/decl_shake.py` directly on `bundle-0101e` (`fa682edcd6`, roots
`Uniform2752CertificateReduced` and `Images2752`, root declarations
`certificate_reduced`, `keygen`, `sign`, `verify`; `15,061` reachable modules /
`51,803,937` R4 B total) after blocking the five provider cuts (`H`, `L`, `B`,
`K`, `C`) gives:

- **Post-five lexical RP-1 pool**: `1,887` modules, `6,617,880` raw B,
  **`4,854,293` R4 B** (measured).
- **Post-five conservative RP-1 pool** (excluding `LateWeighted`, `LateDirect`,
  `Late22`, `WarmProofTraceStream`, `RimArithmetic`, `LateProduct`,
  `JointFrontAll22`, `JointAllPrices22`): `1,635` modules, `5,559,802` raw B,
  **`4,342,070` R4 B** (measured):
  - `Ordinary`: `611` modules / **`1,405,904` R4 B** (`32.38%`)
  - `Outside`: `293` modules / **`935,211` R4 B** (`21.54%`)
  - `Rim`: `234` modules / **`824,056` R4 B** (`18.98%`)
  - `Radius`: `275` modules / **`627,725` R4 B** (`14.46%`)
  - `Warm`: `144` modules / **`339,385` R4 B** (`7.82%`)
  - `Late` (residual): `33` modules / **`97,031` R4 B** (`2.23%`)
  - `Repair`: `25` modules / **`81,192` R4 B** (`1.87%`)
  - `Ordered`: `20` modules / **`31,566` R4 B** (`0.73%`)

## 2. Exact Three-Stratum Partition: What `RP-1` Still Needs

Dominator analysis on the post-five import graph partitions the `4,342,070` R4 B
conservative pool into three mathematically distinct strata (with `2,617` R4 B
in modules outside conservative R4 intersections accounted identically):

| Stratum | RP1-cons modules | RP1-cons R4 B (measured) | Total cut R4 B (measured) | Mathematical role and `RP-1` status |
|---|---:|---:|---:|---|
| **I. Actual stopped-chain & window-cut families** (`Lag + Window + ChainWarmFour + ShiftDeck`) | `708` | `1,861,006` (`42.9%`) | `2,096,280` (`776` mods) | `Outside` (`932,274` B), `Radius` (`625,950` B), `WarmFour` (`225,247` B), `Repair` (`52,696` B), `Ordinary` (`22,050` B). **Only stratum removable by `RP-1` + `0 μG` boundary cuts.** |
| **II. Direct-band `LocalFour` & cohort-history framework** (exclusive to `LocalFourNatural` + `RetainAssembly` after fixing 2 import leaks) | `481` | `1,465,372` (`33.8%`) | `2,154,280` (`863` mods) | `Rim` (`732,135` B: `Temperature.joint`, `sharedRaw`, `ChainRimDirect/Offset`), `OrdinaryHistoryProbePick*` (`595,978` B), `ChainRimWarm*` (`108,161` B). **Not a stopped-chain walk; still needed by `LocalFour` (`1,016.57 μG` direct bands `j < 3`) and `Due`/`firstLoss` definitions.** |
| **III. Non-RP-1 security spine & 40-layer ordinary reference ledger** | `446` | `1,013,075` (`23.3%`) | `1,013,075` (`446` mods) | `Ordinary` (`787,876` B: `421 KB` in `FinalBalance21 -> FinalRows21 -> OrdinaryHistoryOther/Whole` for the `2,237.61 μG` 40-layer ordinary baseline `outsideSigned`, plus `367 KB` in `ReaderLogRecord` `Final2754` forest/fail defs), `Rim` (`91,921` B: `HighSourceOrbitDualRim`/`RollingRim`), `Late` (`75,862` B), `Repair` (`28,496` B), `Ordered` (`20,848` B). **Permanently retained outside `RP-1`.** |

### Three Zero-`μG` Dead-Import Leaks Uncovered

1. **`Uniform2752LocalFourNatural -> Uniform2752ChainWarmFour` (`-101,866` R4 B post-five, `+0 μG`)**:
   `Uniform2752LocalFourNatural.lean` proves `posted_le_adjusted_four`,
   `four_at_natural_four`, and `actualFour_total` without `Current`. It never
   calls any theorem in `Uniform2752ChainWarmFour.lean` (`posted_le_adjusted`,
   `four_at_natural`, `direct_le_grouped`), importing it solely for transitive
   access to `Radius.naturalDeck` and `Radius.naturalChecked`. Because
   `ChainWarmFour` imports `Uniform2754ChainWarmProofQ3` (`loadThree`), this dead
   wrapper pins `62` modules / **`101,866` R4 B** (`114,112` raw B) in the
   post-five graph. Importing `Uniform2754ChainRadiusProofJointShiftDeck` and
   `Uniform2754ChainRimWarmShared` directly drops all `62` modules at **`+0 μG`**.
2. **`Uniform2754ChainRimPostLagLoad -> Uniform2754ChainRimLedger` (pins `595,978` R4 B of `OrdinaryHistoryProbePick*`)**:
   `ChainRimPostLagLoad` uses only `outsideFour`, `outsideDelta`, `outsideSigned`,
   and `retainedAt` (from `Uniform2754FinalBalance21`), never `Due`, `LossDeck`,
   `lossRoll`, or `firstLoss`. Because `ChainRimLedger` imports `ChainRimLoss ->
   OrdinaryHistoryProbePickBandsBreach`, this single edge drags `529`
   `OrdinaryHistoryProbe*` modules into `ChainPhysicalInvoice` and
   `Uniform2752CertificateJoint`.
3. **`Uniform2752M1 -> Uniform2752Receipt` (pins `OrdinaryHistoryProbePickGuide` into `LowBalance2752`)**:
   `LowBalance2752` uses only `paired_candidate` (`Uniform2754PairedLowComplete`)
   and `lowBill exactValid` (`Uniform2754ChainPhysicalInvoiceSplit`), never
   `Receipt` or `numerical26`.

Without redirecting leaks (2) and (3), even replacing `LocalFourNatural` in full
drops **`0` bytes** of `Ordinary` (`Scenario 4`: `1,652,677` RP1-cons R4 B
dropped vs `Scenario 5`: `2,317,336` RP1-cons R4 B dropped — a **`701,365` R4 B**
difference across `299` modules).

## 3. Can a Coarser Mathematical Bound Drop a Whole Family?

In `LowBalance2752`, the low ledger constraint is
$$F + J + L \le \frac{47115}{10} = 4711.5\;\mu\text{G},$$
with live caps $F = 1136$ (`1,016.573717 + 117.578906 = 1,134.152623 μG`, internal
slack `1.847377 μG` inside $F$), $J = 2530580843 / 2^{20} \approx 2413.349956$,
and $L = 1144$, leaving **`18.150044 μG`** of live balance room (`19.997421 μG`
above the exact `1,134.152623 μG` `F`-sum, or **`297.847377 μG`** above it under
the conditional tight Joint target $J = 4271/2 = 2135.5$).

### Why `< 11`-Stage Coarser Bounds Fail on `Radius`, `LocalFour`, and `edgeRow 0`

Because the security game permits $Q - 2 \le 2^{127}$ queries, the exact rational
prior load weights $w(u, q)$ multiplying per-draw failure probabilities across
$q \in \{3, \dots, 28\}$ and $u \in \{16, 32, 64\}$ satisfy:
$$\min_{3 \le q \le 28,\, u} w(u, q) = w(64, 28) \approx 1.2401 \times 10^{32}\;\mu\text{G}, \qquad \max_{3 \le q \le 28,\, u} w(u, q) = w(16, 9) \approx 1.4061 \times 10^{36}\;\mu\text{G},$$
with total weight $\sum_{q=3}^{28}\sum_{u \in \{16,32,64\}} w(u, q) \approx 1.5702 \times 10^{37}\;\mu\text{G}$.

Achieving $O(10^2)\;\mu\text{G}$ therefore requires all `~120+` bits (`~35` decimal
orders of magnitude) of multi-stage collision/mark attenuation across all `11`
stages ($b = 0, \dots, 7$ in `Warm`/`lossRoll` and $b = 8, 9, 10$ in
`Radius`/`oneBook`, each contributing $\approx 2^{-11}$ to $2^{-12}$):

1. **Coarsening `Radius` (`ShiftDeck`, `984,611` R4 B) by bounding post-date-7
   continuation `oneBook` by $\le 1$**: Even at $q = 3$ alone (where exact
   `duty(3) < 0.0000005 μG`), replacing `oneBook` at date `7` by the trivial probability
   bound $1$ yields **`2.3573 × 10^{16} μG`** (and `1.0322 × 10^{19} μG` summing
   unfiltered `selected` masks), exceeding the `297.85 μG` tight-Joint headroom by
   $> 7.9 \times 10^{13}\times$. Moreover, `oneBook` is shared across all loads
   $q \in [3, 28]$ (`duty(3..10) = 0.122981 μG`, `duty(11..15) = 6.551235 μG`,
   `duty(16..28) = 97.039688 μG`, total Walk exact `103.713904 μG`), so keeping
   `oneBook` for high loads retains the shared `ShiftDeck` closure.
2. **Coarsening `OutsideTripleEdgePrice` (`edgeRow 0`, `9.199 μG`, last `2,937–39,223` R4 B of `Outside`)**:
   Replacing the 1,024-step repair attenuation `front n = value 0 * ratio^(forecastG n) * deplete n / base`
   by $1$ (`factor n → 1`) loses `ratio^(forecastG n)` and blows `edgeRow 0` past
   $10^{20}\;\mu\text{G}$.
3. **Coarsening `LocalFourNatural` (`Stratum II`, `1,465,372` R4 B)**:
   Unconditioned or fewer-stage bounds fail for the same $10^{32}\text{–}10^{36}\;\mu\text{G}$
   reason. Contiguous/affine load-block coarsenings across $q = 6..28$ (`7 / 5 / 4`
   affine blocks at `+10.335224 / +33.224075 / +46.014818 μG`) retire per-load
   `SourceLow*` witnesses (already counted in the `B` provider cut), not the
   shared `LocalFour` / `Temperature.joint` / `OrdinaryHistoryProbePick*`
   machinery needed to certify each block endpoint.

## 4. Priced Byte and `μG` Summary for the RP-1 Residual

| Action on post-five RP-1 residual | Whole family / slice dropped | R4 B delta (measured on `fa682edcd6`) | Net packed B delta (estimated at `0.80654` packed/R4 or RT-14b `0.93768` packed/R1 minus replacement) | Internal / outer `μG` cost |
|---|---|---:|---:|---:|
| **`Lag + Window` zero-lemma & `LeftAt` split** (`OutsideTripleOwnerKeepTotal` + `SmallPinWhole`) | **`99.69%` of `Outside`** (`932,274 / 935,211` R4 B) + `31,277` B `Repair` + `22,050` B `Ordinary` (`300` mods) | **`-961,603 B`** | **`-574,683` to `-765,571 B`** (`-0.575` to `-0.766 MB`, after `10 KB` local proof) | **`+0.000000 μG`** (exact) |
| **Bypass dead `ChainWarmFour` wrapper in `LocalFourNatural`** | **`ChainWarmProofQ3` + `ChainBandsPosted`** (`62` mods) | **`-101,866 B`** | **`-75,000` to `-82,159 B`** (`-0.075` to `-0.082 MB`, `0 B` new proof) | **`+0.000000 μG`** (exact) |
| **Generic `Owner22` split inside `ShiftDeck`** (`FullGrid` / `FrontAll22` / `AllPrices22` `q = 22`-only tails) | `q = 22`-only `OwnerGrid22` tails (`83` mods; overlaps full `ShiftDeck` replacement) | `-155,213 B` (RT-14b R4) | **`-87,276 B`** (`-0.087 MB`, after `10 KB` extracted defs) | **`+0.000000 μG`** (exact) |
| **Full 11-stage `Due` replacement (`RimDutyEnvelope`) retiring `ShiftDeck`** (overlaps `Owner22` split) | **`99.72%` of `Radius`** (`625,950 / 627,725` R4 B) + `123,381` B `ChainWarmProof*` (`405` mods) | **`-984,611 B`** | **`-194,128` to `-594,128 B`** (`-0.194` to `-0.594 MB`, after `200–600 KB` 11-stage `Due` checker) | **`+0.000000 μG`** at `117.578906 μG` cap |
| **Combined `RP-1` maximum (`Lag + Window + dead WarmFour + full ShiftDeck`)** | **`99.7%` of `Outside` + `99.7%` of `Radius` + `66.4%` of `Warm` + `64.9%` of `Repair`** (`776` mods) | **`-2,096,280 B`** (`-1,861,006 B` RP1-cons) | **`-1,090,734` to `-1,490,734 B`** (`-1.09` to `-1.49 MB` net after `200–600 KB` replacement) | **`+0.000000 μG`** |
| **Coarser `< 11`-stage bound on `Radius`, `LocalFour`, or `edgeRow 0`** | Would drop `ShiftDeck` (`985 KB` R4) or Stratum II (`1.47 MB` R4) | Infeasible | **`0 B`** (exceeds `297.85 μG` tight-Joint budget by `> 10^{13}×`) | **`>= +2.357 × 10^{16} μG`** (exact rational) |

**Takeaway for the size plan**: `57.1%` (`2,478,447` R4 B) of the post-five
conservative RP-1 lexical pool consists of Stratum II (`1,465,372` R4 B direct-band
`LocalFour` + `OrdinaryHistoryProbePick*`) and Stratum III (`1,013,075` R4 B
`ReaderLogRecord` + `FinalBalance21` 40-layer `2,237.61 μG` ordinary ledger),
neither of which can be retired by an `RP-1` stopped-chain manifest or by a
fewer-stage coarser bound. Conversely, **`-1,063,469` R4 B (`~-0.65 to -0.85 MB`
packed) of Stratum I (`Lag + Window + dead ChainWarmFour` + `Owner22` split:
`-1,218,682` R4 B gross) requires no new numeric checker and costs `+0 μG`**.

## 5. Reproduction

Run `docs/reduction/scripts/Carbon3Rp1StoppedChainResidualMath2752.py` via:

```sh
python3 tools/replay_notes.py Carbon3Rp1StoppedChainResidualMath2752
```

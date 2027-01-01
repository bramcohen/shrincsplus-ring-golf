# Unpacked 45-Monomial `(w, jb)` Rank-Slice Engine (`RankCertFast2752`, Cut `C8`)

Base revision: `origin/main` at `9a38d48909dbdc541d6ea124a7cae6cdebba8eae`.
Forecast anchor: `docs/reduction/TimeBudget2752.md` (`v3`, `971b4507e978da417736e19164edcd0e6f25cb4f`), Row 1 (`Product` `01f2b8d812` base-closure residual: `7,450–13,030 wall s` post-`C1`), and `docs/reduction/ResourceLedger2752.md:283` (`G1.5` rank bridges, `3,084 s` modeled build before replay).
Verification script: [`docs/reduction/scripts/RankCertFast2752.py`](scripts/RankCertFast2752.py) (registered in [`docs/reduction/replay.toml`](replay.toml)).

---

## 1. Scope separation (`54 MB` `01f2b8d812` base-closure side) and zero double-counting

Every module touched by `RankCertFast2752` (`C8`) belongs **exclusively to the `53,961,727 B` `01f2b8d812` (`Uniform2752FinalAssembly2752`) base-closure side**, specifically the computable rank-slice certificate cone `src/Uniform2752FinalPProductRankCertK*.lean` imported solely by `src/Uniform2752FinalPProductRankSlicesAll.lean:1–21`.

* **Zero overlap with `C1a`–`C1e` (`ProductRedesign2752.md`):** Cuts `C1a`–`C1e` (`11,000–17,000 wall s` in `TimeBudget2752.md` `v3`) touch only the `496` `Uniform2752FinalPProduct{Cell,Check,Step}*` dynamic-programming modules and `CellCommon.lean`; they leave all `145` `Uniform2752FinalPProductRankCertK*.lean` modules untouched inside Row 1's **`7,450–13,030 wall s` post-`C1` residual**.
* **Zero overlap with `C2`–`C7+`:** `C2` (`VerifierCopyHigh`), `C3` (`Alias29Check`), `C6a` (`PairedHighFast`), and `C7`/`C7+` (`ReaderPack41`) touch disjoint cones on the `01f2b8d812` base-closure side, while `C4`/`C4+` (`LateFast2752`) and `C5`/`C6b` lie on the `+72 MB` 22-input supplier side.
* Therefore, **100% of `RankCertFast2752` (`C8`) is a NEW pessimistic-end cut strictly below `TimeBudget2752.md` `v3`'s `37,690 wall s` upper bound**.

---

## 2. Measured baseline inventory and root causes of `RankCertK*` build/export/replay cost

### 2.1 Measured `origin/main` inventory (`RankCertFast2752.py`)

`RankCertFast2752.py` measures the exact public `RankCertK*` cone (plus one zero-importer orphan certificate `Uniform2752FinalPProductRankCert_0_0.lean`) on `origin/main`:

| Sub-family in `src/` | Files (Measured) | Raw Bytes (Measured) | `eval%` Calls (Measured) | `decide +kernel` Decls (Measured) | Role on `origin/main` |
|---|---:|---:|---:|---:|---|
| `RankCertK_<sh>_<m>_D*.lean` | `30` | `39,527 B` | `69` | `0` | `eval%` materialization of 46-step intermediate `List StoreK` checkpoints |
| `RankCertK_<sh>_<m>_F*.lean` | `68` | `204,161 B` | `0` | `480` | Chunked `305,472`-bit Kronecker `stepK` fold equalities (`maxHeartbeats 0`) |
| `RankCertK_<sh>_<m>.lean` | `21` | `123,452 B` | `0` | `316` | `accumK` `rw` assembly + `253` per-group `checkOneGroup` + `63` `storeOk` checks |
| `RankCertKCorner*.lean` | `17` | `38,442 B` | `107` | `44` | `eval%` literal corner chunks `CK_*` + `gcornersAtK_*` kernel checks |
| `RankCertKGroup*.lean` | `5` | `35,476 B` | `94` | `92` | `eval%` literal mask-group chunks `CG_*` + `cgK_*` kernel checks |
| `RankCertK{Defs,FastStep,Sound,Store}.lean` | `4` | `77,100 B` | `0` | `0` | Kronecker `stepK`/`stepKF` definitions + `61,940 B` balanced-digit soundness proof |
| **Subtotal `RankCertK*.lean`** | **`145`** | **`518,158 B`** | **`270`** | **`932`** | **Sole external consumer: `Uniform2752FinalPProductRankSlicesAll.lean`** |
| Orphan `RankCert_0_0.lean` | `1` | `28,847 B` | `58` | `67` | Dead chunked `(0, 0)` prototype (`0` importers anywhere in `src/`) |
| **Total retired cone** | **`146`** | **`547,005 B`** | **`328` (`270` live)** | **`999` (`932` live)** | **All `146` files deleted (`0.000 μG` shift)** |

### 2.2 Four compounding bottlenecks across all three contest phases (`lake build`, `lean4export`, `comparator`)

Unlike pure `by decide +kernel` theorems (whose kernel reduction is skipped during `lake build Solution` under `set_option debug.skipKernelTC true`), `RankCertK*` taxes **every** phase of the contest venue:

1. **Double radix packing into `305,472`-bit GMP integers (`4,773` 64-bit limbs):**
   * In `RankCertCore.lean` and `RankCertK_4_1_F0.lean`, send-shifted polynomials first pack `16` `224`-bit `uBase` rank bins (`Bs = 2,368` bits) into one integer per monomial, and then Kronecker-pack `129` monomial keys `κ = 16a + b ≤ 128` at radix `Xs = 2^2368` into **`129 × 2,368 = 305,472`-bit integers**, multiplied at every tower step (`shfTowerK`) by **`37,888`-bit trinomials** `triK (2^2368) (2^37888) c`.
   * Across `480` `foldK_*` `decide +kernel` declarations, `encS 144 2368` also re-encodes the stored checkpoint `StoreK` into `305,472`-bit integers via `2^(2368 * κ)` **twice per chunk (`960` full re-encodings)** while wiping `comparator`'s per-declaration `m_whnf_cache` `932` times.
2. **`270` live `eval%` meta-evaluations execute during `lake build` and bloat `lean4export` + `comparator` ASTs:**
   * `eval%` is a **term-elaboration macro**, so `set_option debug.skipKernelTC true` **cannot skip it**: `lake build Solution` must interpret `stepKF` over `305,472`-bit integers across all `21` slices (`set_option maxHeartbeats 0`), serialize `270` large literal ASTs (`SK_*`, `CK_*`, `CG_*`) into `.olean` files, export all `270` ASTs **twice** through 1-CPU `lean4export`, and typecheck those ASTs in `comparator`.
3. **`5×` redundant corner passes per shape (`103,728` corner visits vs `24,958` unique corners):**
   * Shapes `sh ∈ {1, 2, 4, 5}` run `5` separate slice modules `m = 0, 1, 2, 3, 4`, visiting `3,382` (`sh=1`), `3,382` (`sh=2`), `7,847` (`sh=4`), and `5,079` (`sh=5`) corners five times each instead of once per shape.
4. **Premature 12-bin `hat` packing inside the 8-mask inner loop:**
   * `slotPolysCorner N st pt mask uBase` substitutes `zVal = 2^224` *before* running the 8-mask grouping and center-count `k`-tower, even though **`c = (c10, c01, c00)` has degree `0` in `zVal` (`wideCount`)** and `buildBases` has degree **`w ≤ m ≤ 4`** in `zVal`, while `pt.cf` (`12` `< 25`-bit hat differences `cf_0..cf_11`) multiplies only **once per corner** after all masks are summed.

---

## 3. The `RankCertFast2752` (`C8`) design

### 3.1 `C8.1` — Dense `45`-slot triangle representation for `(a, b)` (`a + b ≤ 8`)

In `RankCert.fullSlices` (`Uniform2752FinalPProductRankStepNarrow.lean`), every required slice `(sh, m, 0, 8 - m)` satisfies `m + kHi = 8`. Starting from `(a, b) = (0, 0)` (degree `0`), each `mulTri` step increases `a + b` by at most `1`, so at step `d = m + k ≤ 8` every nonzero monomial satisfies:
$$a \ge 0,\quad b \ge 0,\quad a + b \le d \le 8 \implies \text{at most } \frac{(d+1)(d+2)}{2} \le \frac{9 \cdot 10}{2} = 45 \text{ slots}.$$

Ordering `(a, b)` by total degree `deg = a + b ∈ 0..8` (`degSize d = (d+1)(d+2)/2 ∈ {1, 3, 6, 10, 15, 21, 28, 36, 45}`) yields two valuable properties simultaneously:

1. `mulTri1D (p : Array Int) (deg : Nat) (c10 c01 c00 : Int) : Array Int` is a flat loop of length `degSize deg ≤ 36` using two static 45-entry index tables `shift01` and `shift10` (**zero sorting, zero key comparisons, zero Kronecker bit-packing**).
2. **`filterActiveAB (k + m)` (`a + b < k + m`) becomes a zero-cost prefix slice `0 ..< degSize (m + k - 1)`** because degree-`< (m + k)` monomials occupy the contiguous prefix `[0, degSize (m + k - 1))`!

### 3.2 `C8.2` — `(w ≤ 4, jb < 12)` wide-count / hat separation (`≤ 126`-bit inner words, `≤ 150`-bit accumulators)

Inspecting `slotPolysCorner N start pt mask zVal` (`src/Uniform2752FinalPProductRankCertCore.lean:97–137`):

* The center trinomial `c = (c10, c01, c00)` **does not contain `zVal` (`uBase`) at all**, and `0 ≤ c10, c01, c00 ≤ 14 * N ≤ 28,350 < 2^{15}`.
* Each entrant slot trinomial `s_r(z) = s_{r,0} + s_{r,z} \cdot z` (`r ∈ 0..3`) is **linear in `z`**, where `s_{r,z}` is a single `< 15`-bit monomial (`(0, 8*c01, 0)`, `(0, 8*c12, 0)`, `(8*c23, 0, 0)`, `(8*c34, 0, 0)`).
* On the grid `g0(x0, x1, x2, x3)`, `hatPackedNat N f = ∑_{jb=0}^{11} bin N f jb · (2^224)^jb`. By linearity of 4D forward differencing `diff1D`, every corner's `pt.cf` decomposes uniquely as:
  $$\mathrm{pt.cf} = \sum_{jb=0}^{11} \mathrm{cf}_{jb}(\mathrm{pt}) \cdot (2^{224})^{jb}, \qquad |\mathrm{cf}_{jb}(\mathrm{pt})| \le 8 \cdot 2048 \cdot N < 2^{26}.$$

Therefore, for each corner `pt`:

1. **Mask-group tower in `(w, ab_idx)` (`w ∈ 0..m`, `m ≤ 4`):** Build the `1` or `5` entrant bases at degree `m` as `PolyZ := Array (Array Int)` of outer length `m + 1 ≤ 5` and inner length `degSize m ≤ 15`, step `k = 0 → 8 - m` via `c` (acting independently on each `w ∈ 0..m` by `mulTri1D`), and sum `w_sign * P[w][i]` across the `≤ 8` grouped masks into a per-corner local buffer `loc[m][bIdx][k][w][i]`.
   * **Measured max bit-width (`RankCertFast2752.py` across all `24,958` corners):** **`max_w_bits = 126`** (`≤ 2` 64-bit limbs!).
2. **Once-per-corner 12-bin hat convolution on active monomials (`i < degSize (m + k - 1)`):** After all mask groups of `pt` are summed, convolve `w ∈ 0..m` with the nonzero entries of `cf_{0..11}(pt)` into `β = w + jb ∈ 0..15`:
   $$\mathrm{shfAcc}[m][b][k][i][\beta] \mathrel{+}= \sum_{\substack{0 \le w \le m \\ 0 \le jb < 12 \\ w + jb = \beta}} \mathrm{loc}[m][b][k][w][i] \cdot \mathrm{cf}_{jb}(\mathrm{pt}) \qquad \bigl(i < \mathrm{degSize}(m + k - 1)\bigr).$$
   * **Measured max accumulator bit-width (`RankCertFast2752.py` across all `21` slices and `253` group checks):** **`max_acc_bits = 150`** (`≤ 3` 64-bit limbs, vs **`305,472` bits = `4,773` limbs** in `RankCertK` — a **`2,036×` reduction in integer bit-width**!).

### 3.3 `C8.3` — Single `Array` corner pass per shape (`5` `decide +kernel` certificates, `0` `eval%`)

For each of the 5 shapes `sh ∈ {0, 1, 2, 4, 5}`:

1. **Flat `Array` 4D cumulative count & 13-lane difference grid (`buildCornersFast sh`):**
   * Unpack `peelWords (shapeWord sh) N` (`N ∈ {255, 1445, 2025}`) into a flat `L^4` `Array Nat` (`L = cap + 2 ≤ 10`, so `L^4 ≤ 10,000` cells) and run 4 in-place 1D prefix sums (`O(4 · L^4) ≤ 40,000` additions, replacing recursive `Option`-list `buildCum4`).
   * Tabulate `hat12[f]` (`0 ≤ f ≤ N`, `12` `Nat`s per `f`) in an `Array (Array Int)` (replacing depth-11 `NatBank` lookups), form the `L^4 × 13` grid `(2048 * f, hat12[f]_0..11)`, run 4 axis forward differences, and emit the exact `CornerFast` list (`5,268 + 3,382 + 3,382 + 7,847 + 5,079 = 24,958` corners total).
2. **Simultaneous `m ∈ mList sh` accumulation + flat `sharedEBank` slice check (`checkShapeAllFast sh : Bool`):**
   * Pre-index `sharedEBank.get (groupIdx sh outR k m)` into a small per-shape `Array (List CompactEdge)` **once** before checking groups (avoiding repeated tree walks).
   * Fold all `m ∈ mList sh` (`[0]` for `sh = 0`; `[0, 1, 2, 3, 4]` for `sh ∈ {1, 2, 4, 5}`) in **one** pass over `buildCornersFast sh`, then run `checkOneGroupFast` across all `(m, k, outR)` groups of shape `sh` (`253` group checks total across the `5` shapes, covering all `234` nonempty `sharedEBank` groups and `19` empty `k = 0 / m = 0` groups).
   * Certify each shape with **one** top-level `decide +kernel` theorem (`shapeFast_0_ok`, `shapeFast_1_ok`, `shapeFast_2_ok`, `shapeFast_4_ok`, `shapeFast_5_ok`: **`932 → 5` `decide +kernel` declarations, `270 → 0` `eval%` calls**). Placing the 5 theorems in 5 tiny 15-line leaf files `Uniform2752FinalPProductRankCertFast{0,1,2,4,5}.lean` lets 2-CPU `lake build` elaborate them in parallel (under `skipKernelTC`, `< 1 s` estimated) while keeping peak `comparator` RSS **`< 0.9 GiB` (estimated, unmeasured in Lean)**.

### 3.4 `C8.4` — Zero-touch downstream interface (`RankBridge1..10` untouched)

* **Untouched modules (`0` lines modified):** `Uniform2752FinalPProductRankCertCore.lean`, `Uniform2752FinalPProductRankCertDefs.lean`, `Uniform2752FinalPProductRankCertEq.lean`, and `Uniform2752FinalPProductRankBridge1..10.lean`.
* **New modules (`6` files, `24,000–36,000 B` estimated):**
  1. `src/Uniform2752FinalPProductRankCertFast.lean` (~450–600 lines, `19,000–28,000 B` estimated): defines `buildCornersFast`, `accumShapeFast`, `checkShapeAllFast`, and proves `checkShapeAllFast_sound : ∀ {sh}, checkShapeAllFast sh = true → ∀ m ∈ mList sh, checkShapeSlice sh m 0 (8 - m) = true` by relating:
     * `cntFast_eq_getCum4` (4D `Array` prefix sum equals `getCum4 (buildCum4 ...)`),
     * `cf12_ev_eq_cf` ($\sum_{jb=0}^{11} \mathrm{cf}_{jb} \cdot (2^{224})^{jb} = \mathrm{pt.cf}$ and $0 \le \sum_{w+jb=\beta} \text{true counts} < 2^{224}$, so the 16 unpacked bins equal `unpackBinsAux 16 packed.toNat []` without balanced-digit `decodeK`!), and
     * `abIdx_hom` (`mulTri1D` / `mulTriZ` track `PolyAB` `mulTri` on keys `16a + b` with `a + b ≤ 8`).
  2. `src/Uniform2752FinalPProductRankCertFast{0,1,2,4,5}.lean` (`5` files × `~1,000–1,600 B` = `5,000–8,000 B` estimated): one `theorem shapeFast_<s>_ok : checkShapeAllFast <s> = true := by decide +kernel` + `#print axioms` per shape.
* **Single modified consumer (`1` file, net `-400 to -900 B` estimated):**
  * `src/Uniform2752FinalPProductRankSlicesAll.lean` (`4,869 B` measured): replace lines 1–21 (`21` `import Uniform2752FinalPProductRankCertK_<sh>_<m>` lines) with `5` `import Uniform2752FinalPProductRankCertFast{0,1,2,4,5}` lines, and discharge the `21` `rcases` branches of `RankCert.fullSlicesHold` from `checkShapeAllFast_sound shapeFast_<s>_ok`.
* **Deleted modules (`146` files, `547,005 B` measured):**
  * Delete all `145` `src/Uniform2752FinalPProductRankCertK*.lean` files (`518,158 B` measured) plus dead orphan `src/Uniform2752FinalPProductRankCert_0_0.lean` (`28,847 B` measured).

---

## 4. Wall-time, byte, and entry-slot impact (`Measured` vs `Estimated`)

### 4.1 Contest wall-time ledger (`54 MB` `01f2b8d812` base-closure side, priced against `34,500 s` gate)

| Contest Phase (2-CPU Linux arm64 VM scale) | `v3` Post-`C1` Share of `RankCertK*` (`145` files) | After `RankCertFast2752` (`C8`, `6` files) | **NEW Cut `C8` Delta Below `v3` (`37,690 s`)** | Basis (`Measured` vs `Estimated`) |
|---|---:|---:|---:|---|
| **1. `lake build Solution`** *(2 CPUs, `skipKernelTC = true`, `Elab.async = false`)* | `420–820 wall s` *(`270` `eval%` meta-evals at `maxHeartbeats 0` + `145` module inits; `3,084 s` full-TC model in `ResourceLedger2752.md:283`)* | **`50–100 wall s`** *(`0` `eval%`, `6` files: `1` ~550-line proof file + `5` `skipKernelTC` `decide +kernel` leaves)* | **`-350 to -700 wall s`** | **Measured** `145` files, `270` `eval%`; Python 21-slice run `24.5 s` user; Lean build **estimated** |
| **2. `lean4export`** *(1 CPU, `Solution` + `Challenge`)* | `160–320 wall s` *(serializing `270` `eval%` `StoreK`/`Corner`/`Group` literal ASTs + `61.9 KB` `RankCertKSound`)* | **`10–25 wall s`** *(`0` `eval%` ASTs; compact `Array` code + ~550-line soundness proof)* | **`-150 to -300 wall s`** | **Measured** `270` `eval%` defs & `518,158 B` raw source; export time **estimated** |
| **3. `comparator` kernel replay** *(1 CPU, `env.replay`, `enable_nanoda = false`)* | `1,150–2,100 wall s` *(`932` `decide +kernel` decls, `305,472`-bit Kronecker folds + `960` `encS` `2^305472` re-encodings + `270` `eval%` AST checks)* | **`120–300 wall s`** *(`5` `decide +kernel` decls, `24,958` corners × `≤ 150`-bit `Array Int` ops, `< 0.9 GiB` estimated peak RSS)* | **`-1,000 to -1,800 wall s`** | **Measured** `932` `decide +kernel` decls, `24.5 s` Python 21-slice CPU, `max_acc_bits = 150`; Lean replay & RSS **estimated** |
| **Total `RankCertFast2752` (`C8`)** | **`1,730–3,240 wall s`** *(inside Row 1's `7,450–13,030 s` post-`C1` residual)* | **`180–425 wall s`** | **`-1,500 to -2,800 wall s`** | **100% new cut below `v3`'s `37,690 s` upper bound (`0.000 μG` shift)** |

### 4.2 Cumulative pessimistic-end trajectory against the `34,500 wall s` slow-runner gate

| Forecast Stage | Wall-Time Range (`wall s`) | Pessimistic Upper Bound vs `34,500 s` Gate | Status |
|---|---:|---:|---|
| `TimeBudget2752.md` (`v3` baseline after `C1`–`C7`) | `22,590–37,690 s` | `+3,190 s` **OVER** | Forecast of Record (`971b4507e9`) |
| After `LateFast2752` (`C4+`: `-1,200 to -2,100 s`, supplier side) | `21,390–35,590 s` | `+1,090 s` **OVER** | Audited `SOUND` (`v2` in review for `neon-3` Lean) |
| After `ReaderPack41` (`C7+`: `-1,300 to -2,100 s`, `01f2b8d812` Row 9) | `20,090–33,490 s` | **`-1,010 s` UNDER** | In Lean rollout (`bramcohen/neon-3-readerpack-s2`) |
| **After `RankCertFast2752` (`C8`: `-1,500 to -2,800 s`, `01f2b8d812` Row 1)** | **`18,590–30,690 s`** | **`-3,810 s` UNDER (`+3,810 s` pessimistic margin)** | **This note (`C6b+` and `C5+` still in reserve)** |

### 4.3 Public source-byte and 1,000-entry budget delta (`54 MB` `01f2b8d812` base-closure side)

| Target in `src/` | Baseline (`origin/main`) | After `RankCertFast2752` (`C8`) | Net Raw Byte Delta | Net Entry-Slot Delta | Evidence |
|---|---:|---:|---:|---:|---|
| `Uniform2752FinalPProductRankCertK*.lean` | `145` files, `518,158 B` | `0` files, `0 B` | **`-518,158 B`** | **`-145` files** | **Measured** (`RankCertFast2752.py`) |
| `Uniform2752FinalPProductRankCert_0_0.lean` *(orphan)* | `1` file, `28,847 B` | `0` files, `0 B` | **`-28,847 B`** | **`-1` file** | **Measured** (`0` importers in `src/`) |
| `Uniform2752FinalPProductRankCertFast.lean` + `Fast{0,1,2,4,5}.lean` | `0` files, `0 B` | `6` files, `24,000–36,000 B` | **`+24,000 to +36,000 B`** | **`+6` files** | **Estimated** (~550-line engine/proof + 5×15-line certs) |
| `Uniform2752FinalPProductRankSlicesAll.lean` | `1` file, `4,869 B` | `1` file, `4,000–4,500 B` | **`-369 to -869 B`** | **`0` files** | **Measured** baseline; 21→5 import edit **estimated** |
| **Total `RankCertFast2752` (`C8`) Delta** | **`147` files, `551,874 B`** | **`7` files, `28,000–40,500 B`** | **`-511,000 to -524,000 B` (`-0.51 to -0.52 MB`)** | **`-140` public files** | **`270 → 0` `eval%`, `932 → 5` `decide +kernel`, `0.000 μG`** |

---

## 5. Reproduction

```sh
python3 -I -B docs/reduction/scripts/RankCertFast2752.py
python3 -I -B tools/replay_notes.py RankCertFast2752
```

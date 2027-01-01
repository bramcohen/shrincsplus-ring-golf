# Eliminating megabit `slab * forward` convolutions in `PairedHigh` (`Step9`, `StepU64`, `Q{30,34,44}B*`) at 2,752 bytes

Base revision: `origin/main` at `9a38d48909dbdc541d6ea124a7cae6cdebba8eae`, cross-checked against `finalassembly_closure_01f2b8d812.txt` (54 MB base closure), `tables/EXCLUDED.csv`, and the 126 MB 22-input union.

## 1. Closure side, exact inventory, and root-cause diagnosis of `PairedHighStep9` (37.98 GiB Linux RSS)

### 1.1 Closure side and exact `origin/main` vs. `01f2b8d812` inventory

Every `Uniform2754PairedHigh*` module is **100% live inside the 54 MB base closure (`01f2b8d812`)**, and therefore inside the 126 MB 22-input union:

* **On public `origin/main` (`src/`):** **`319` `Uniform2754PairedHigh*.lean` modules (`366,042 B` measured)**, comprising:
  1. **`14` wide $q = 73$ stage modules:** `Uniform2754PairedHighStep2..9`, `S10K9`, `S10K24`, `S10K45`, `StepU16`, `StepU32`, `StepU64` (`260,000,000` heartbeats/file; `Uniform2754PairedHighStep9` **measured `37.98 GiB` Linux RSS** vs. `5.7 GB` macOS RSS, [`LinuxMemory2752.md`](LinuxMemory2752.md)—an immediate 24 GiB cgroup OOM blocker).
  2. **`12` wide $q = 50$ medium stage modules:** `Uniform2754PairedHighMediumStep2..10`, `MediumStepU16`, `MediumStepU32`, `MediumStepU64` (`260,000,000` heartbeats/file).
  3. **`252` public `Q{30,34,44}B*` tile check modules** (`35` `*Wide.lean`, `214` `*K0..K5.lean`, `3` `*B10Joined.lean`, at `460,000,000` heartbeats/file) plus **`7` `Uniform2754PairedHighBundle*` wrappers** and `34` shared proof/kernel modules.
* **Excluded data/run tables (`tables/EXCLUDED.csv`):** `49` generated `Uniform2754PairedHigh*` modules (including `Uniform2754PairedHighRun`, `Uniform2754PairedHighMediumRun`, `Uniform2754PairedHighMass`, and `35` `*Data`/`*Entry` modules) are staged privately at build time, accounting for the `368` (`319 + 49`) total `PairedHigh` modules (`287 = 252 + 35` tile check+data modules) listed in `finalassembly_closure_01f2b8d812.txt`.
* **Budget accounting rule (zero double-counting):** This note specifies the `PairedHigh` kernel-time and `Step9` 37.98 GiB memory fix inside cut **`C6`** of [`TimeBudget2752.md`](TimeBudget2752.md) (orthogonal to table byte compaction in `C12`, never summed separately on top of `C6`).

### 1.2 Relation to `Uniform2754ChainCompactHighFast.lean` on `origin/main`

[`src/Uniform2754ChainCompactHighFast.lean`](../../src/Uniform2754ChainCompactHighFast.lean) (`wideFast` / `costWide`, lines 15–29) already contains an **unverified sheet generator** (`buildFast : Sheet`) that hoists `let M := broadMass n R 0` outside `fun d => ...` and packs `Bare.claim` at $Y = 2^{560}$ (`basisWide`) multiplied by $P = (15 + 2^{560})^k$ (`41,440`-bit integers at $k = 73$). However:

1. `ChainCompactHighFast` carries **no soundness proof** connecting `costWide` to `sharedBroad` or `Tape.broad registered`, and is **not wired into** `Uniform2754PairedHighBatch`, `Step2..9`, `MediumStep2..10`, or `Q{30,34,44}B*Wide`, which still execute `sharedBroad` (`1,620,600`-bit `slab * forward`).
2. Replacing `(15 + 2^{560})^k * basisWide` (`41,440` bits) with the adjoint Pascal recurrence `stepH15` on `capGain` keeps **every integer below `620` bits** (`claimPoly`) and `510` bits (`H_t^{(k)}`), and its full Lean soundness proof (`scalarBroad_eq_sharedBroad` and `scalarRunHit_eq_runHit`) is implemented in the companion prototype branch `bramcohen/carbon-1-pairedhigh-slab-proto` (`ca2f395755`).

### 1.3 Three kernel bottlenecks across `Step*`, `MediumStep*`, and `Q{30,34,44}B*`

All loop-model operation counts and cumulative product sizes below are **estimated** by `PairedHighFast2752.py`:

1. **`8,241` estimated `1.62`-megabit convolutions per $q = 73$ stage (`Step9`, `StepU64`):**
   * For $7 \le k + d \le 73$, `sharedCharge` ([`Uniform2754PairedHighBatch.lean:7-18`](../../src/Uniform2754PairedHighBatch.lean)) sets stride $s = 365 + 20(k + d) \le 1,825$ bits and length $m = 6(k + d + 1) \le 444$, evaluates `slab` at $X = 2^s$ ($Y = 2^{6s} \le 2^{10,950}$, an `810,300`-bit integer built via 48 powers `(U + V)^r` and 3 powers `(15 + Y)^k`), multiplies `slab` by `810,300`-bit `forward s (flat g) m` to form a **`1,620,600`-bit (`202.6 KB`) final product `p`** (**`906,739,623 B` = `906.7 MB` estimated** cumulative final-product bytes across the `8,241` calls, plus dozens of intermediate multi-hundred-kilobit `(U + V)^r` GMP buffers per call inside one Lean kernel environment, driving the **measured `37.98 GiB` Linux peak RSS**), and then extracts **only one slot `field s p (m - 1)`**.
2. **`8,325` estimated `broadMass n R 0` evaluations per $q = 73$ stage (`37.5×` redundant vs. hoisting `M` per `(f, k)`):**
   * `sharedBroad` (`PairedHighBatch.lean:23`) writes `(broadMass n R 0 / R^d % R)` **inside** `fun d => ...`, re-evaluating the ~900-bit `broadMass n R 0` $n + 1$ times per `(f, k)` (`8,325` times per stage instead of `222` `canon`-forced evaluations, or `74` if shared across $f \in \{0, 1, 2\}$).
3. **Three bottlenecks across the `252` public `Q{30,34,44}B*` tile check modules:**
   * **`*Wide.lean` (`35` files):** call `runHit (sharedBroad u b q B) wideWord 0 (q + 1) f = true` ($q \in \{30, 34, 44\}$), executing up to `1,094,880`-bit `slab * forward` convolutions at $q = 44$.
   * **`Mass.checkFast` / `checkCheap ... 13` in `*K0..K5.lean` (`214` files):** as proved in [`Uniform2754PairedHighMassSound.lean:45`](../../src/Uniform2754PairedHighMassSound.lean), `checkFast` sets `cutoff = 13`, so `Tile.arrival` (`wide = false`) is called **only for $d \in \{10, 11, 12\}$** ($0 \le k \le 5 \implies k + d \le 17$), where `slab` packs $d + 1 \le 13$ groups into up to `989,820` bits and `slab * forward` reaches **`1,065,960` bits (`133.2 KB`)** at $k = 5, d = 12$ ($d \ge 13$ already uses `Mass.upperFast`).
   * **`checkLocal` (`b = 10`, `3` flags) and `checkPair` (`b < 10`, `2` flags) in `*K0..K5.lean` ([`Uniform2754PairedHighTileKernel.lean:19-28`](../../src/Uniform2754PairedHighTileKernel.lean), [`Uniform2754PairedHighDuoKernel.lean:3-7`](../../src/Uniform2754PairedHighDuoKernel.lean)):**
     - **Exact behavior of `clipped n d y`:** For $q \ge 30, k \le 5, \mathrm{size}\;x \le 4, d < 10$, we have $n - d = q - k - \mathrm{size}\;x - d \ge 12 \ge 4 \ge \mathrm{size}\;y$. By `tileClass` ([`Uniform2754PairedHighCapTile.lean:11`](../../src/Uniform2754PairedHighCapTile.lean)), `classCode (size y) (tag y) = y` for all $y < 9$, so **`clipped n d y = y` takes all `9` distinct values `0..8`** across $y \in \{0..8\}$ (it does **not** collapse to 5 values by `size y` alone because `tag y` is preserved).
     - Instead, the true redundancy inside `checkLocal` ($b = 10$, $9 \times 3 \times 9 \times 9 = 2,187$ cells per $k$) and `checkPair` ($3 \le b \le 9$, $1,458$ cells per $k$) comes from two orthogonal independences computed dynamically by `PairedHighFast2752.py`:
       1. `U d = narrow u b B f k d` ($0 \le d < 10$) is **independent of `(x, y, z)`** (`729×` redundant: **`21,870` $\to$ `30` estimated calls** in `checkLocal`, `14,580` $\to$ `20` in `checkPair`).
       2. `L d e = sharing registered u b (memo B) false false f k x (clipped n d y) d e` ($0 \le e \le d < 10$) is **independent of $z \in \{0..8\}$ (`9×`)** and re-evaluates `slab * forward` (up to `681,120` bits at $k = 5, d = 9$) separately for each $e \in \{0..d\}$ (`5.5×`), reducing `sharing` / `d`-level evaluations per $k$ from **`120,285` to `2,430` estimated `(f, x, r, d)` triples (`49.5×` reduction)** in `checkLocal` (`80,190` $\to$ `1,620` in `checkPair`), and to **`0` big-integer `slab` evaluations** via `claimPoly` + `stepH15`.

---

## 2. Degree-`≤ d` `Nat` polynomial + `stepH15` adjoint elimination of `slab * forward`

All tables (`z1..z11`, `zU16..zU64`, `output`, `tails`, `wideWord`) remain **100% untouched**.

### 2.1 Short exact proof chain via `slabPayEq`, `contractedEq`, `Radix.extract`, and `chargePoly_true_le_false`

Rather than proving a new big-integer `slab * forward` extraction lemma, we route through theorems **already proved on `origin/main`** (implemented in `Uniform2754PairedHighSlabSoundProto.lean`):

1. **Reduction to `PairLite.broad` (`7 ≤ k + d`):**
   Combining `P2Kernel.sharedChargeEq` (`PairedHighBatch.lean:28`), `P2.fastEq` (`PairedHighFast.lean:28`), `RapidRank.sharedGain` (`Alias29PairedShareEq.lean:12`), `P2.reducedEq`, **`RapidRank.slabPayEq registered registered_ok`** ([`Alias29ContactsPairStrideProof.lean:53`](../../src/Alias29ContactsPairStrideProof.lean)), and **`PairLite.contractedEq`** ([`Alias29ContactsPairKernelVectorEq.lean:32`](../../src/Alias29ContactsPairKernelVectorEq.lean)) rewrites `sharedCharge registered u b B true f k d` unconditionally (with **no** `cap * acc < 2^s` branch split!) to:
   $$\mathrm{roundUp}\!\left(\sum_{s=0}^{k+d} \sum_{t=0}^{2} \mathrm{PairLite.broad}\;u\;b\;k\;d\;0\;\mathrm{true}\;i\;t\;s \cdot \mathrm{capGain}\;B\;f'\;t\;s,\; \mathrm{unit}\;b\;(k+d)\right)$$
   for $7 \le k + d$, where $i = \mathrm{decide}(f = 2)$, $f' = \text{if } f = 2 \text{ then } 1 \text{ else } f$, and $\mathrm{capGain}\;B\;f'\;t\;s = g\;\mathrm{false}\;t\;s + g\;\mathrm{true}\;t\;s$ for $g = \mathrm{reducedGain}\;B\;f'$.

2. **Degree-`≤ d` `Nat` polynomial `claimPoly` and `chargePoly_true_le_false`:**
   Represent polynomials in $X$ as `List Nat` (`polyEval [] X = 0`, `polyEval (c :: cs) X = c + X * polyEval cs X`).
   * **Exact degree bound $\le d$ (length $\le d + 1$, verified `max_deg_minus_d = 0`):** In `Bare.charge` ([`Alias29ContactsPairBare.lean:10-23`](../../src/Alias29ContactsPairBare.lean)), whenever `fee ≠ 0` we have $l + h \le d$ (for `wide = true`, since `fall d (l + h) = 0` for $d < l + h$; for `wide = false`, $l \le d - e$ and $h \le e$). Each `true` flag among $(i, a, c, r)$ contributes `2` to $l + h$ and at most `1` linear factor to `seats`, while `free` has degree $d - (l + h)$. Hence $\deg(\mathrm{chargePoly}) \le (d - (l + h)) + (l + h)/2 \le d$, so **`(claimPoly start d i t).length ≤ d + 1`** (not $d + 4$).
   * **Term-by-term `Nat` subtraction (`chargePoly_true_le_false`):** Because `slotPoly true j` (`base = 0`) is coefficientwise $\le$ `slotPoly false j` (`base = 32`) for every $j \in \{0..3\}$, and both `fee = 0` and the `j < start` zero-seat guards are independent of $v \in \{\mathrm{true}, \mathrm{false}\}$, every coefficient of `chargePoly start d true i a c r` is $\le$ the corresponding coefficient of `chargePoly start d false i a c r`. Thus `polySub` in `4 * (z false - z true)` (`i = a = c = r = false`, `tag = 1`) stays purely in `List Nat` with `polyEval (polySub p q) X = polyEval p X - polyEval q X`.

3. **Base-`B` extraction (`Alias29.Radix.extract`) and `stepH15` adjoint dot product:**
   Let $r_t := \mathrm{iterMul15X}\;k\;(\mathrm{claimPoly}\;(\mathrm{starts}\;u\;b)\;d\;i\;t)$ (length $\le k + d + 1$) and $M := (\mathrm{FastRows.radix}\;b)^{k+d+1} > 0$. Since every coefficient of $M \cdot r_t$ is $\le M \cdot \mathrm{polySum}\;r_t = M \cdot \mathrm{Bare.run}\;\dots\;1 < \mathrm{basis}\;u\;b\;k\;d\;0\;\mathrm{true}\;i\;t = B_0$, [`Alias29.Radix.extract`](../../src/Alias29Radix.lean) gives $\mathrm{PairLite.broad}\;u\;b\;k\;d\;0\;\mathrm{true}\;i\;t\;s = M \cdot (r_t)_s$ for all $s < k + d + 1$. By bilinearity of `polyDot`:
   $$\mathrm{polyDot}\;(\mathrm{mul15X}\;p)\;h \;=\; \mathrm{polyDot}\;p\;(\mathrm{stepH15}\;h), \qquad \mathrm{stepH15}\;h := \mathrm{polyAdd}\;(\mathrm{polyScale}\;15\;h)\;h.\mathrm{tail}.$$
   Factoring $M = (\mathrm{radix}\;b)^{k+d+1}$ out of numerator and $\mathrm{unit}\;b\;(k+d) = (8 \cdot 16^{k+d+1}) \cdot M$ (`roundUp_mul_right`) collapses $7 \le k + d$ to:
   ```lean
   let total := polyDot c0 hk0 + polyDot c1 hk1 + polyDot c2 hk2
   roundUp total (8 * 16 ^ (k + d + 1))
   ```
   with **zero integers above 620 bits**, while `canon`-forcing `M_broad := broadMass n R 0` once per `(f, k)` reduces `broadMass` evaluations in `Step9` from `8,325` to `222` (`74` per $f$).

### 2.2 Tile acceleration across the `252` public `Q{30,34,44}B*` modules

1. **`*Wide.lean` (`35` public files):** Replace `runHit (sharedBroad u b q B) wideWord 0 (q + 1) f` directly with `scalarRunHit u b q B wideWord 0 (q + 1) f` via `runHit_of_scalarRunHit`.
2. **`Mass.checkFast` / `checkCheap ... 13` (`d ∈ {10, 11, 12}`):** Replace `Tile.arrival` (`wide = false`, up to `1,065,960`-bit products) on $7 \le k + d$ (`10 ≤ d ≤ 12` always satisfies $k + d \ge 10 \ge 7$!) with `peak (fun e => roundUp (∑ t < 3, polyDot (claimPolyLocal st d e i t) (hk t)) (8 * 16^(k+d+1))) d`.
3. **`checkLocal` / `checkPair` (`0 ≤ e ≤ d < 10`):** Precompute `uBank (f, d)` (`narrow u b B f k d` for $d < 10$, `30` entries in `checkLocal` vs. `21,870` calls) and `lBank (f, x, r, d)` ($r \in \{0..8\}$, evaluating all $e \le d$ via `claimPolyLocal` + `stepH15` on $7 \le k + d$ and `slabPay` on $k + d < 7$, `2,430` `(f, x, r, d)` entries vs. `120,285` `sharing` calls).

---

## 3. Non-overlapping savings ledger (`PairedHigh` share of `C6`, on `01f2b8d812` & the 126 MB union)

All operation counts, cumulative product byte totals, post-cut RSS figures, and wall-time savings are **estimated**; only pre-cut file counts/bytes on `origin/main` and existing VM/queue logs are **measured**.

| Metric | Pre-cut (`origin/main` / `01f2b8d812`) | Post-cut (`PairedHighFast`, in `C6`) | Delta / Saving (range) | Evidence status (measured vs. estimated) |
|---|---:|---:|---:|---|
| Public `Uniform2754PairedHigh*` source inventory | **`319` files (`366,042 B` measured)** (`252` tile files + `7` bundles + `26` `Step`/`MediumStep`) | Same certified theorem statements (`+1` shared kernel+soundness pair) | **$-15,000\text{ to }-35,000\text{ B}$** *(est. if 24-slice `Step*` files merge; orthogonal to `C12`)* | **Measured** pre-cut `src/` bytes; **estimated** post-cut delta |
| `Step9` / `StepU64` `1.62`-Mbit convolutions per stage | `8,241` *(est.; `906.7 MB` final products)* | **`0`** (`≤ 620`-bit `claimPoly` scalars) | **$-100\%$** | **Estimated** by Python loop model (`PairedHighFast2752.py`) |
| `Step9` `broadMass n R 0` evaluations | `8,325` *(est.)* | **`222`** (`74` per $f$, `canon`-hoisted) | **$37.5\times$ reduction** (`112.5×` if shared across $f$) | **Estimated** by Python loop model |
| `Tile.arrival` (`10 ≤ d ≤ 12`, `cutoff = 13`) max product | `1,065,960` bits (`133.2 KB`, *est.*) | **`0`** (`≤ 260`-bit scalars at $d \le 12$) | **$-100\%$** | **Estimated** exact bit-width formula |
| `Tile.checkLocal` ($b = 10$) `sharing` & `narrow` calls per $k$ | `120,285` `sharing` + `21,870` `narrow` *(est.)* | **`2,430` `(f,x,r,d)`** + **`30` `narrow`** *(est.)* | **$49.5\times$** (`sharing`) & **$729\times$** (`narrow`) | **Estimated** dynamically from `Tape.clipped` |
| `Uniform2754PairedHighStep9` Linux peak RSS | **`37.98 GiB` measured** (24 GiB OOM!) | **`0.8–2.5 GiB`** *(est.; queued in VM as `slabproto1`)* | **$-35.5\text{ to }-37.2\text{ GiB}$** *(clears 24 GiB hard gate)* | **Measured** pre-cut VM OOM; **estimated** post-cut RSS |
| 1-CPU serial comparator replay $R$ (`Step*` + `MediumStep*` + `252` `Q*B*`) | `3,800–6,500 wall s` *(est.)* | **`350–800 wall s`** *(est.)* | **`3,000–5,700 wall s` saved** *(inside `TimeBudget2752` `C6`, not additive to `C6`)* | **Estimated** from **measured** `3,481 s` partial `C12` logs; **`0 μG`** |

---

## 4. Reproducible source-driven Python verification (`PairedHighFast2752.py`)

Run `python3 -I -B docs/reduction/scripts/PairedHighFast2752.py` from the repository root. In ~2 seconds it:

1. Parses `FastRows.radix` (`255, 1445, 2025`) from [`src/Alias29FastRows.lean`](../../src/Alias29FastRows.lean), `Bare.slot` constants from [`src/Alias29ContactsPairBare.lean`](../../src/Alias29ContactsPairBare.lean), and the 32-entry `Tape.cellInt` / `cellDen` terminal table from [`src/Alias29ContactsPairTapeEnd.lean`](../../src/Alias29ContactsPairTapeEnd.lean).
2. Evaluates the real Lean terminal rate functions `finish 73` and `finish 44`, verifying bit-for-bit equality across **`66` real checks**:
   * `sharedCharge` (`1.62`-megabit `slab * forward`) == `Compact.costWide` (`1 <<< 560`, `ChainCompactHighFast.lean`) == degree-`≤ d` `claimPoly` + `stepH15` on `finish 73` (asserting `len(claimPoly) <= d + 1` and coefficientwise `zf >= zt` everywhere, `max_deg_minus_d=0`, `max_claim73_scalar_bits=620`);
   * `Tile.arrival` (`wide = false`, actual `cutoff = 13` range $d \in \{10, 11, 12\}$) == `claimPoly` + `stepH15` across all $0 \le e \le d$ on `finish 44`;
   * `Tile.sharing` (`wide = false, next = false`, $0 \le e \le d < 10$) == `claimPoly` + `stepH15` on real local `finish 44` gains, and dynamically counts `checkLocal` `sharing` (`120,285 -> 2,430`) and `narrow` (`21,870 -> 30`) calls using `Tape.clipped`.

Registered deterministic output (`docs/reduction/replay.toml`, 4 lines, LF SHA-256 `68105b73e3215ab8b905c1df3e88414c20731dbf84e7e4d0e3c1fcb0257caf8c`):

```text
public_inventory: pairedhigh_files=319 pairedhigh_bytes=366042 step73_files=14 med50_files=12 tile_files=252 bundle_files=7
real_src_verification: finish_and_slab_checks=66 max_deg_minus_d=0 max_claim73_scalar_bits=620
step9_q73_model: big_convs=8241->0 max_conv_bits=1620600 cum_final_product_bytes=906739623->0 broadmass_evals=8325->222
tile_cutoff13_and_local_model: max_arrival_d12_bits=1065960->0 checklocal_sharing_calls=120285->2430 checklocal_narrow_calls=21870->30
```

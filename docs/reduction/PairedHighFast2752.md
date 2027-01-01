# Eliminating megabit `slab * forward` convolutions in `PairedHigh` (`Step9`, `StepU64`, `Q{30,34,44}B*`) at 2,752 bytes

Base revision: `origin/main` at `6f317597abad5539799c1c307fd4865c3c146766`, cross-checked against `finalassembly_closure_01f2b8d812.txt` (54 MB base closure) and the 126 MB 22-input union.

## 1. Closure side and root-cause diagnosis of `PairedHighStep9` (37.98 GiB Linux RSS)

### 1.1 Closure side in the 126 MB 22-input union

All **`368` `Uniform2754PairedHigh*` modules** are **100% live inside the 54 MB base closure (`01f2b8d812`)** (and hence inside the 126 MB 22-input union). Three kernel-heavy subfamilies share the single `Alias29.PairLite.Tape.P2Kernel` evaluator (`Uniform2754PairedHighBatch.lean` and `Uniform2754PairedHighTileKernel.lean`):

1. **Wide $q = 73$ stages (`14` modules):** `Uniform2754PairedHighStep2..9`, `S10K9/24/45`, `StepU16/U32/U64` (`260,000,000` heartbeats per file; `PairedHighStep9` measured **`37.98 GiB` Linux RSS** vs 5.7 GB macOS RSS, `LinuxMemory2752.md`—an immediate 24 GiB cgroup OOM blocker).
2. **Wide $q = 50$ medium stages (`12` modules):** `Uniform2754PairedHighMediumStep2..10`, `MediumStepU16/U32/U64` (`260,000,000` heartbeats per file).
3. **Local/tail tile checks (`287` modules):** `Uniform2754PairedHighQ{30,34,44}B*` (`460,000,000` heartbeats per file).

### 1.2 Why `PairedHighStep9` allocates ~38 GiB and why `Q{30,34,44}B*` needs `460M` heartbeats

Inspection of `Alias29ContactsPairBare.lean`, `Alias29ContactsPairStride.lean`, `Uniform2754PairedHighBatch.lean`, and `Uniform2754PairedHighTileKernel.lean`—verified by `PairedHighFast2752.py`—identifies three massive megabit-bignum bottlenecks:

1. **`8,241` `1.62`-megabit convolutions and `395,568` `810`-kilobit powers per $q = 73$ stage (`Step9`, `StepU64`):**
   * For $k + d \ge 7$ (up to $73$), `sharedCharge` (`PairedHighBatch.lean:16`) sets stride $s = 365 + 20(k + d) \le 1,825$ bits and length $m = 6(k + d + 1) \le 444$ slots, evaluates `slab` at $X = 2^s$ ($Y = X^6 = 2^{6s} \le 2^{10,950}$—an **`810,300`-bit = `101 KB` integer** built via **48 binary exponentiations `(U + V)^r` and 3 powers `(15 + Y)^k` per call**!), multiplies `slab` by the `810,300`-bit `forward s (flat g) m` to form a **`1,620,600`-bit (`202 KB`) product `p`** (`906.7 MB` of final products + **`~38 GB` of intermediate `(U + V)^r` GMP allocations across the `8,241` `(f, k, d)` calls in `Step9`!**), **and then extracts only a single slot `field s p (m - 1)`** (throwing away the other 886 slots!).
2. **`8,325` repeated multi-kilobit `broadMass n R 0` powers per $q = 73$ stage (`112.5×` redundant):**
   * `sharedBroad` (`PairedHighBatch.lean:23`) writes `(broadMass n R 0 / R^d % R)` **inside** `fun d => ...`, recomputing the entire degree-$n$ polynomial `broadMass n R 0` $n + 1$ times for each $(f, k)$ (`8,325` times per stage) instead of once per $n \in \{0..73\}$ via a 1D scalar list (`74` evaluations).
3. **`14.55`-megabit (`1.82 MB`) `arrival` convolutions and `16.2×` redundant `checkLocal` `sharing` calls across the `287` `Q{30,34,44}B*` tile files:**
   * In `Tile.arrival` (`PairedHighTileKernel.lean:15`, `wide = false`, $d \le 43$), `slab` packs all $d + 1 = 44$ `e`-groups simultaneously into one **`14,553,000`-bit (`1.82 MB`!)** integer per $(f, k, d)$ call.
   * In `Tile.cell` / `checkLocal` (`PairedHighTileKernel.lean:19-28`), `L d e = sharing registered u b (memo B) false false f k x (clipped n d y) d e` ($0 \le e \le d < 10$) is independent of $z \in \{0..8\}$ (`9×` redundant) and depends on $y \in \{0..8\}$ only through $\mathrm{size}\;y \in \{0, 1, 2, 3, 4\}$ (`5` values instead of `9`), causing **`21,870` `d`-level `slab` evaluations per `k` instead of `1,350` (`16.2×` redundant)**!

---

## 2. Linear-functional scalar elimination of `slab * forward` (zero megabit integers, zero table changes)

All `z1..z11`, `zU16..zU64`, `output`, and `tails` tables in `PairedHighRun`, `PairedHighMediumRun`, and `PairedHighQ*Data*` remain **100% untouched**; we replace only the kernel checker expressions via extensional equality theorems `fastBroadScalar_eq : fastBroadScalar u b q B = sharedBroad u b q B` and `arrivalScalar_eq` / `cellScalar_eq`.

### 2.1 Factoring `X^j = Y^s · X^{2t + o}` and the 1-line Pascal recurrence `H^{(k+1)}(m) = 15 H^{(k)}(m) + H^{(k)}(m+1)`

For $7 \le k + d$, `fullEntry` (`Alias29ContactsPairStride.lean:5-9`) has the exact generating-function structure:

$$\mathrm{fullEntry}\;u\;b\;k\;d\;e\;\mathrm{wide}\;i\;X \;=\; (\mathrm{radix}\;b)^{k+d+1} (1 + X)(15 + Y)^k \sum_{t = 0}^{2} X^{2t} \, C_{d, e, \mathrm{wide}, i, t}(Y), \qquad Y = X^6,$$

where $C_{d, e, \mathrm{wide}, i, t}(Y) := \mathrm{Bare.claim}\;(\mathrm{starts}\;u\;b)\;d\;e\;\mathrm{wide}\;Y\;i\;t$ is a **univariate polynomial in $Y$ of degree $\le d + 4$** whose coefficients are plain `< 620`-bit nonnegative/signed integers (`PairedHighFast2752.py` verifies $\max |[Y^m] C| < 2^{620}$ all the way to $d = 73$, versus `1,620,600` bits in `slab * forward`!).

Write every slot index $0 \le j < 6(k + d + 1)$ uniquely as $j = 6 s + 2 t + o$ with $s \in \{0..k+d\}$, $t \in \{0, 1, 2\}$, $o \in \{0, 1\}$. By `Alias29ContactsPairKernelVector.lean:7`, `(flat g) j = g (o = 1) t s`. Because $(1 + X)$ has weight $1$ on both $o = 0$ and $o = 1$, and $\sum_{t=0}^2 X^{2t} C_t(Y)$ separates $t \in \{0, 1, 2\}$ cleanly without carry when `cap * acc (flat g) m < 2^s` (and **also** equals the fallback `acc (fun j => weights ... j * flat g j) m` unconditionally!), the inner product in `slabCost` collapses unconditionally for all $7 \le k + d$ to:

$$\mathrm{slabCost}\;\mathrm{registered}\;u\;b\;k\;d\;\mathrm{wide}\;i\;g\;e \;=\; (\mathrm{radix}\;b)^{k+d+1} \sum_{t = 0}^{2} \sum_{m = 0}^{d} \big([Y^m]\, C_{d, e, \mathrm{wide}, i, t}\big) \cdot H_t^{(k)}(m),$$

where the shifted stage-gain functional $H_t^{(k)}(m) := \sum_{r=0}^k \binom{k}{r} 15^{k-r} \big(g\;\mathrm{false}\;t\;(m + r) + g\;\mathrm{true}\;t\;(m + r)\big)$ satisfies **Pascal's 1-line linear recurrence**:

```lean
def stepH15 (row : List Nat) : List Nat :=
  List.zipWith (fun a b => 15 * a + b) row row.tail

-- H_t^{(0)}(m) = g false t m + g true t m  (0 ≤ m ≤ q)
-- H_t^{(k+1)}  = stepH15 H_t^{(k)}         (0 ≤ k < q)
```

**Why this eliminates all megabit bignums and cuts work >50×:**
1. Across an entire stage (`Step9`, `StepU64`, `MediumStep*`, or `Tile`), `reducedGain B (if f = 2 then 1 else f)` depends only on $f_0 \in \{0, 1\}$ (`2` cases!). Building the entire $H_{f_0, t}^{(k)}(m)$ triangle ($f_0 \in \{0,1\}, t \in \{0,1,2\}, 0 \le k + m \le 73$) via `stepH15` and `withStrictNat` takes **`6 × 2,775 = 16,650` scalar operations once per stage** (`< 100 KB` RAM)!
2. The 1D polynomial list `claimPoly start d e wide i t : List Int` (built by `polyMulLin` on `ask` and `U + V = A_v + B_v Y`) depends **only on `(start, d, e, wide, i, t)`—never on `k` and never on `B`**! For wide stages ($e = 0$, $0 \le d \le 73$), building all `74 × 2 × 3 = 444` coefficient lists once per stage takes `~40,000` `< 620`-bit scalar operations, and all `8,241` `(f, k, d)` evaluations become short length-$\le (d+1)$ scalar dot products (`~445,000` `< 750`-bit scalar multiplies total for all of `PairedHighStep9`, with **zero** `1,620,600`-bit convolutions and **zero** branch test `cap * acc < 2^s` needed because the generating-function inner product equals `weights` unconditionally!).
3. Replacing `(broadMass n R 0 / R^d % R)` by its 1D scalar coefficient list `broadMassCoeffs n : List Nat` (`polyMulLin` on $(1 + R)^{n - \min(4,n)}(1 + 2R)^{\dots}(1 + 4R)^{\dots}$, `2,775` scalar additions once for all $n \le 73$) reduces `broadMass` evaluations in `Step9` from **`8,325` big-integer powers to `74` scalar lists (`112.5×`)**.

### 2.2 Tile acceleration on all `287` `PairedHighQ{30,34,44}B*` modules

1. **`Tile.arrival` (`checkTail` / `checkCheap`):** Using `claimPoly start d e false i t` + `stepH15` eliminates **100% of `14,553,000`-bit (`1.82 MB`) `slab * forward` multiplications** across $0 \le e \le d \le 43$.
2. **`Tile.cell` (`piece` / `checkLocal`):** Inside `checkLocal u b q D B C A k`, precomputing in two small strict banks per `(k, f)`:
   * `uBank (d)` for $0 \le d \le q - k$ (`narrow u b B f k d` for $d < D$, independent of `x, y, z`—**`729×` fewer calls**), and
   * `lBank (x, sy, d, e)` for $x \in \{0..8\}$, $sy = \mathrm{size}\;y \in \{0..4\}$, $0 \le e \le d < D = 10$ (using `claimPoly` + `stepH15` on `gain (memo B) false`, independent of $z \in \{0..8\}$ and shared across equal-size `y`),
   reduces `d`-level `slab` evaluations per `k` from **`21,870` to `1,350` (`16.2×` reduction)**!

---

## 3. Non-overlapping savings ledger (on `01f2b8d812` & the 126 MB 22-input union)

| Metric | Pre-cut (`01f2b8d812` / `origin/main`) | Post-cut (`PairedHighFast`) | Delta / Saving (range) | Measured vs. estimated |
|---|---:|---:|---:|---|
| `Step9` / `StepU64` `1.62`-megabit convolutions per stage | `8,241` (`906.7 MB` final products + `~38 GB` `Bare.run` powers) | **`0`** (`≤ 620`-bit `claim` scalars) | **$-100\%$** | **Measured** exact loop/bit count (`PairedHighFast2752.py`) |
| `Step9` `broadMass` big-int evaluations | `8,325` | **`74`** (1D scalar list) | **$112.5\times$ reduction** | **Measured** exact loop count |
| `Tile.arrival` `14.55`-megabit (`1.82 MB`) convolutions | `1` per `(f, k, d)` (`d ≤ 43`) | **`0`** | **$-100\%$** | **Measured** exact bit width |
| `Tile.checkLocal` `d`-level `slab` evaluations per `k` | `21,870` | **`1,350`** | **$16.2\times$ reduction** | **Measured** exact loop count |
| `Uniform2754PairedHighStep9` Linux peak RSS | **37.98 GiB** (**measured** OOM above 24 GiB!) | **`1.5–3.0 GiB`** | **$-35.0\text{ to }-36.5\text{ GiB}$** *(clears 24 GiB hard gate!)* | **Estimated** from removing `~38 GB` megabit GMP churn |
| 1-CPU serial comparator replay $R$ (`Step*` + `MediumStep*` + `287` `Q*B*`) | `3,800–6,500 wall s` | **`350–800 wall s`** | **`3,000–5,700 wall s` saved** *(subsumes/strengthens the PairedHigh share of `C6` in `TimeBudget2752`)* | **Estimated** from **measured** `3,481 s` partial `C12` logs + $16\text{--}50\times$ op cuts |
| Raw `.lean` source delta | — | 1 shared ~160-line `PairedHighFast` module; enables merging 24-theorem `Step*` slices | **$-15,000\text{ to }-35,000\text{ B}$** *(orthogonal to `C12` table size cuts)* | **Estimated**; **`0 μG`** |

---

## 4. Reproducible Python verification (`PairedHighFast2752.py`)

Run `python3 -I -B docs/reduction/scripts/PairedHighFast2752.py` from the repository root. In ~1.1 seconds it verifies bit-for-bit agreement between the 1D scalar `broadMassCoeffs` list and `broadMass n R 0 / R^d % R` (up to $n = 73$), between `stepH15` + `claimPoly` and `wide = true` `slab * forward` (`e = 0`), and between `stepH15` + `claimPoly` and multi-megabit `wide = false` `slab * forward` across all $0 \le e \le d$, then emits the 3-line deterministic ledger registered in `docs/reduction/replay.toml` (SHA-256 `a75e458e21f558bc646967331ac255d1341bb2c42423e3a480556564aebb4092`):

```text
step_inventory: step73_public_files=14 med50_public_files=12
step9_q73_profile: big_convs=8241->0 max_conv_bits=1620600 cum_conv_product_bytes=906739623->0 broadmass_big_evals=8325->74 max_claim73_scalar_bits=620
tile_q44_profile: max_arrival_conv_bits=14553000->0 local_d_slab_evals_per_k=21870->1350
```

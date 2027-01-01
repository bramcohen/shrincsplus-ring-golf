# M13 `tailExact` and `Core.cell` Packing Handoff & `L.3` Consumer Audit (`2752`)

- **Target Leaf**: `L.3.2` (`Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers`, `M13`–`M16` canonical `jointLedgers` closure)
- **Incorporates**: [JointLedgerDependencyAudit2752](JointLedgerDependencyAudit2752.md) (`#586`), [M13TailExactHandoff2752](M13TailExactHandoff2752.md) (`#588`), [JointCorePackingAudit2752](JointCorePackingAudit2752.md) (`#589`), [JointSiteCap2752](JointSiteCap2752.md) (`#595`), and [JointForcedModes2752](JointForcedModes2752.md) (`#602`)
- **Verification Script**: [JointM13HandoffCheck2752.py](scripts/JointM13HandoffCheck2752.py) (`65,270` `tailExact` triples + `192` `Core.masks` tables + `27,394` worst-case capped `Core.cell` cells + `9,704`-case finite-family site-cap audit `max(site) = 3,681 ≤ 65,536`)

---

## 1. Executive Summary

The original `M13`–`M16` prose handoff (`f5232030e8:docs/handoff/carbon-2-m13-m16-for-opus-b1.md`) contained two invalid intermediate shortcuts while targeting two sound underlying guards in [Uniform2752InteriorBandCore.lean](../../src/Uniform2752InteriorBandCore.lean):

1. **`tailExact` divisibility (`#586`, `#588`)**:
   - *Failed prose shortcut*: proposed dividing `coreK.mass` by a single universal divisor `16^43 * 16^28 * (2 * 2048 * 32)^14 * 14!`, whose 2-adic valuation is `4*43 + 4*28 + 17*14 + 11 = 533`, exceeding `v_2(coreK.mass) = v_2(2^416 * 14!) = 416 + 11 = 427` because `c = 28` only occurs at `b = 0` (`T.k = 29`, where `c - T.k = 0`).
   - *Sound direct guard*: in `Core.tailExact`, let `f = if T.force ≠ 0 then 1 else 0`, `e = c + m + f + (c - T.k)` (truncated `Nat` subtraction), and `d = 4 * e + 17 * m`. Under the three block shapes `(T.before ≤ 33 ∧ T.k = 29)`, `(T.before ≤ 18 ∧ T.k = 7)`, and `(T.before ≤ 12 ∧ T.k = 4)` with `c < min (T.before + 1) 29` and `m + f ≤ 14`, `e ≤ 42, 43, 34` respectively (global maximum `e = 43` at `c = 18, T.k = 7, m = 14, f = 0`), so `d ≤ 410 ≤ 416` and `2^d * m! ∣ 2^416 * 14! = coreK.mass`.

2. **`Core.cell` packing bound & `Option.getD` audit (`#589`)**:
   - *Failed prose shortcut*: claimed `max(sites) ≤ 65536` alone implies `(cell coreK C rows c h).2.2 < 2^421`. At `sites = [65536, 65536, 0, 0]`, `force = 0`, `c = h = 0`, `hi ≥ 1`, the `m = 0` and `m = 1` terms alone contribute at least `⌈29 * D * L / 16⌉ > 2^421` (`422` bits across all four representative books `{0, 1, 2, 8}`).
   - *Sound actual 431-bit guard*: `coreK.field = 431`. With `D = coreK.den = 4096 * 360360 * 32^14` and `L = lawMass = 2^320`, whenever all four entries of `C.sites` satisfy `site ≤ 65536`, every `(c, h)` cell satisfies
     `t.2.2 ≤ 7 * D * L + 5 * 4 * 16 * D * 2048^4 < 8 * D * L < 2^424 < 2^431`
     (a `> 7`-bit / `> 128×` safety margin below `2^431`), preventing carry across all 16 packed 431-bit mask lanes and keeping `Core.core coreK C = some out` (so `(Core.core ...).getD []` never discards data).

3. **Full `L.3` codebase consumer audit**:
   - Across `origin/main` and all active `L.3` branches (`opus-b1-joint-staged`, `b85406219b`, `7b82f55c1e`, `neon-1-joint-prefix`, `astra-w23-m1-joint`, and `carbon-2-joint-glue` @ `6d36b31dc2`), **zero Lean files in `src/`** ever used the `533`-valuation universal divisor or the `2^421` intermediate bound.

---

## 2. Worked Proofs for `L.3.2` (`M13` Divisibility, Packing, Defaults, and Finite-Family Site Cap)

### 2.1 `tailExact` Lemma and Instantiation (`Uniform2752InteriorJointTailExact`)

Already compiled zero-`sorry` in `Uniform2752InteriorJointTailExact.lean` across the active `L.3` branches:

```lean
def tailDiv (K : Consts) (T : TailIn) (c m f : Nat) :=
  16 ^ (c + m + f) * K.ratio ^ (c - T.k) * (2 * K.b * K.u) ^ m * fact m

theorem tailDivides (K : Consts) (T : TailIn)
    (mass : K.mass = 2 ^ 416 * fact 14) (ratio : K.ratio = 16)
    (b : K.b = 2048) (u : K.u = 32)
    (shape : 28 ≤ T.k ∨ (T.before ≤ 18 ∧ 7 ≤ T.k) ∨ (T.before ≤ 12 ∧ 4 ≤ T.k))
    (c m f : Nat) (hc : c ≤ 28) (ht : c ≤ T.before) (hm : m + f ≤ 14) :
    tailDiv K T c m f ∣ K.mass
```

- **Instantiation for `buildTailIn` and `opTailIn` (`b < 11`)**:
  - `b = 0`: `T.before = bookBefore 0 = 33`, `T.k = Boundary.centers 0 = 29` → `Or.inl (by decide : 28 ≤ 29)`.
  - `b = 1`: `T.before = bookBefore 1 = 18`, `T.k = Boundary.centers 1 = 7` → `Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)`.
  - `2 ≤ b`: `T.before = bookBefore b = 12`, `T.k = Boundary.centers b = 4` → `Or.inr (Or.inr ⟨le_rfl, le_rfl⟩)`.
  - Applying `exactTail` proves `tailExact coreK (buildTailIn k c prev R b f force) = true` and `tailExact coreK (opTailIn k c prev R b f mode) = true` unconditionally for all `(k, c, prev, R, b, f, force, mode)` without enumerating bands.
  - Applying `tailDivides` directly supplies the hypothesis `(hd : tailDiv coreK T c m (forced M) ∣ coreK.mass)` of `Dated.tailFits` (`Uniform2752InteriorJointTailFits.lean:27`).

### 2.2 `Core.masks` and `Core.core` Non-Default Proofs Under `∀ s ∈ sites, s ≤ 65536`

Let `L = lawMass = 2^320` and `D = coreK.den = 1742594033425311077588470333440 = 4096 * 360360 * 32^14`.

1. **Outer `Core.masks` success (`rankTable`)**:
   - At `book = bookOf b ∈ {0, 1, 2, 8}` (`b < 11`) and `d ≤ 4`, `M = buildMaskIn b sup d` has `M.n = Paths.radix book > 0`, `M.k = bookK b ∈ {29, 7, 4} > 0`, `M.after = bookAfter b ∈ {18, 12} > 0`, and `size coreK M > 0`.
   - Therefore `Exact.rankTable book coreK M rfl hk hs ha hd` (`Uniform2752InteriorJointRankAtoms.lean:81`) proves `Core.masks coreK (bookProfiles book) M = some (ideal ...)` — the outer `.getD []` in `mkTab` is never hit on any queried `d ≤ 4`.
   - Furthermore, by `bookOf_radix_eq b` and `bookOf_lookup_eq b` (`Uniform2752InteriorJointLedgerBuild.lean:45–71`), the ideal table at `book = bookOf b` is identical to the physical block-`b` rank table (`Paths.radix b`, `Paths.lookup b`) for every `b ∈ 0..10`.

2. **Inner table & lookup alignment (zero defaulted reads in `Core.cell`)**:
   - When `force ≠ 0` (`1 ≤ force ≤ 4`), `Core.weights` emits only `[(force, m, w_m)]` for `m < active ≤ 5`, and `tabs` populates slot `force` with `mkTab force`. Here `table_forced = 1 = row_forced` and `i = m`, so the exit limit `min (c + m + 1) after` in `mkTab force` covers every `h` passing `h ≤ m + c + 1` and `h ≤ after`.
   - When `force = 0`, `m = 0` emits `[(0, 0, D)]` reading slot `0` (`mkTab 0`, `table_forced = 0, i = 0`, exit limit `min c after`), and each `m ∈ {1..4}` emits `(idx + 1, m - 1, w)` **only** for `(s_val, idx) ∈ sites.zipIdx` with `c * 32 < s_val` (hence `s_val ≠ 0` and `idx < 4`), for which `tabs` populated slot `idx + 1` with `mkTab (idx + 1)` (`table_forced = 1, i = m - 1`, exit limit `min (c + (m - 1) + 1) after = min (c + m) after`, matching `h ≤ m + c + 0` and `h ≤ after`).
   - When `support = 0` (`sites = [0, 0, 0, 0]`), `active = 1`, `weights.take 1 = [[(0, 0, D)]]`, and `tabs` has `mkTab 0` at index `0`.

3. **431-bit cell bound (`t.2.2 < 8 * D * L < 2^424 < 2^431`)**:
   - At table arrival index `i`, each free arrival has at most `4` day choices and each of the `n` tokens has `16 * n` unit atoms, so total rank mass across all 16 masks at fixed `(c, h)` is at most `n * (16 * n)^(c + i + table_forced) * 4^i`.
   - Dividing by `den = n * (16 * n)^(c + i + table_forced) * (2 * 2048)^i * i!` and summing 16 ceilings `⌈t * L / den⌉ ≤ t * L / den + 1` bounds every `MaskTab` sum `vw.2` by
     `vw.2 ≤ L / (1024^i * i!) + 16`.
   - Assume every `s_val ∈ C.sites` satisfies `s_val ≤ 65536 = 2^16`:
     - *Forced branch (`1 ≤ force ≤ 4`)*: for `m ∈ 0..4`, `i = m`, `1` term per `m`, and `w_m ≤ 65536^m * (D / 32^m) = D * 2048^m`. Thus `w_m * vw.2 ≤ D * L * (2048 / 1024)^m / m! + 16 * D * 2048^m = D * L * 2^m / m! + 16 * D * 2048^m`.
     - *Plain branch (`force = 0`)*: at `m = 0`, `i = 0`, `1` term with `w_0 = D`, giving `D * vw.2 ≤ D * L + 16 * D`. For `m ∈ 1..4`, `i = m - 1`, at most `4` active days each with weight `(s_val - 32*c) * acc * (360360 / m) * 32^(14 - m) ≤ 65536^m * (360360 / m) * 32^(14 - m) = D * 2048^m / (4096 * m)`. Multiplying by `4` days and `vw.2 ≤ L / (1024^(m - 1) * (m - 1)!) + 16` gives
       `4 * (D * 2048^m / (4096 * m)) * (L / (1024^(m - 1) * (m - 1)!) + 16) = D * L * 2^m / m! + (64 / (4096 * m)) * D * 2048^m`.
   - Summing over `m ∈ 0..4` in either branch:
     - Non-rounding sum: `D * L * ∑_{m=0}^4 2^m / m! = D * L * (1 + 2 + 2 + 4/3 + 2/3) = 7 * D * L`.
     - Ceiling error sum: at most `5 * 4 * 16 * D * 2048^4 = 320 * D * 2^44 < D * 2^53 ≪ D * 2^320 = D * L`.
     - Total: `t.2.2 < 8 * D * L`. Since `D < 2^101` (`D.bitLength = 101`, specifically `D < 1.32 * 2^100`), `8 * D * L < 8 * 2^101 * 2^320 = 2^424 < 2^431`.
   - By `Exact.coreSuccess` (`Uniform2752InteriorJointCoreEmit.lean:38`), `Core.core coreK C = some out` holds for every `(c, h)` cell.

4. **Shape, absent-forced-mode, and finite-family `site ≤ 65536` obligations (`#589` bullets 3–4)**:
   - *Vector shapes (`f < 8`, `b < 11`)*: `Rates.finish` builds `arrivals` of shape `4 × 44` (`[1, 3, 5, 7].map ... (List.range 44)`) and `charges` (`slots`) of shape `44 × 8` (`(List.range 44)` × `(List.range 8)`). Every live block/flag pair satisfies `b < 11` and `f ∈ labels b ⊆ 0..7` (`f / 2 < 4`, `4 * b + l < 44`), so neither `blockSites` nor `blockSlots` ever hits an out-of-bounds default.
   - *Absent forced modes (`sites.getD l 0 = 0`, [JointForcedModes2752](JointForcedModes2752.md))*: When `sites.getD l 0 = 0` at `day = 4 * b + l`, `(jointLedgers k q c prev).ops b f` sets `forced l = none` (so `emit` emits no `(d + 6, op)` pair). Unfolding `Rates.rates` and `Rates.finish` with `f ∈ labels b` (`f < 8`, `f / 2 < 4`) and `day < 44`, `forced l = some ...` holds iff `7 ≤ k.val + day` (`1024 < (16 * 2^k.val) * 2^day` in `Rates.basic_spec` for `q > 0`, giving `ForcedOps k (jointLedgers k q c prev)` for every `prev`). When `day ≤ 6 - k.val`, `Helpers.site_eq` proves zero non-center helpers can collide with the target path (`compulsoryArr = some (day, ℓ_0)` has zero physical mass), while on `RawPaid` (`(0, x.plain) :: (flagSrc c b x).locals`), `modeForceFree` maps `(d, free l)` to `(0, 2^l)` and `(d + 6, op)` to `(l + 1, 0)`, matching `opMatIn` on every emitted operator.
   - *Finite-family site cap (`site ≤ 65536` on all `9,704` priced cases, [JointSiteCap2752](JointSiteCap2752.md))*: As `#589` notes, arbitrary `Rates.Inputs` with unconstrained `e` can exceed `65536` (e.g. `e = 65537` at `s = j = 11`). On the finite 75-pair priced family (`k : Fin 3`, `4 ≤ q ≤ 28`, `c ∈ cases selected k q`, where `e = c.2.1 ≤ q ≤ 28`), the `1,707,904` arrival prices across all `9,704` cases have exact maximum **`max(site) = 3,681 ≤ 65,536`** (attained at `u = 16, q = 27, j = 4, triple = false, e = 27, flag = 7, date = 15`; with `p ≤ 3,681 < 32,768 / 8`, `(p / 32768)^m / m!` sums over `m = 0..4` to `≤ (8/7 + 1/128) * D * L < 2^421 < 2^431` on the selected grid, while `t.2.2 < 8 * D * L < 2^424 < 2^431` holds under the generic `site ≤ 65536` cap). In Lean, this finite-family precondition is discharged either via `BandRates.Cert` / direct evaluation of `Rates.finish` across the 75 pairs or analytically from `e ≤ q ≤ 28` + `FN`/`FG` maxima.

---

## 3. Codebase Audit of `L.3` Modules Across Active Branches

We audited every `src/Uniform2752Interior*` file across `origin/main` (`5e1514e333`) and active `L.3` branches (`origin/bramcohen/opus-b1-joint-staged`, `b85406219b`, `7b82f55c1e`, `origin/bramcohen/neon-1-joint-prefix`, `origin/bramcohen/astra-w23-m1-joint`, and `origin/bramcohen/carbon-2-joint-glue` @ `6d36b31dc2`):

| Module | Role in `L.3` | Uses `533`-val divisor or `2^421`? | Status |
|---|---|---|---|
| `src/Uniform2752InteriorBandCore.lean` | Defines `coreK` (`field = 431`, `mass = 2^416 * 14!`), `masks`, `cell`, `core` (`t.2.2 < 2^K.field`), `tail`, `tailExact` | **No** (`2^431` and exact per-`(c, m)` `% == 0`) | Clean on `origin/main` |
| `src/Uniform2752InteriorBandCoreCheck.lean` | Regression tests `tail0..tail3` | **No** | Clean on `origin/main` |
| `src/Uniform2752InteriorJointTailExact.lean` | Proves `tailDivides` (`4*(c+m+f)+4*(c-T.k)+17*m ≤ 416`) and `exactTail` (`tailExact K T = true`) | **No** (uses exact `#588` exponent bound) | Clean & compiled across `L.3` branches |
| `src/Uniform2752InteriorJointTailFits.lean` | Proves `tailFits` from `(hd : tailDiv K T c m (forced M) ∣ K.mass)` | **No** (consumes `tailDivides` directly) | Clean & compiled across `L.3` branches |
| `src/Uniform2752InteriorJointCellFields.lean` | Proves `cellWords` and `cellFields` under `(bound : (cell K C rows c h).2.2 < 2^K.field)` | **No** (`2^431` guard) | Clean & compiled across `L.3` branches |
| `src/Uniform2752InteriorJointCoreEmit.lean` | Proves `coreSuccess` & `coreVectors` under `(checkedCell K C c h).2.2 < 2^K.field` | **No** (`2^431` guard) | Clean & compiled across `L.3` branches |
| `src/Uniform2752InteriorJointLedgerBuild.lean` | Defines `coreK`, `bookOf`, `buildMaskIn`, `buildTailIn`, `buildMatIn`, `jointLedgers` | **No** | Clean (`bookOf = 8` fixed @ `6d36b31dc2`) |
| `docs/handoff/carbon-2-m13-m16-for-opus-b1.md` | Prose `M13`–`M16` handoff note (branch-only, not on `origin/main`) | Had prose `533`-val & `2^421` at `f5232030e8` | Updated to `#588`/`#589` @ `6d36b31dc2` |

**Audit Conclusion**: No other `L.3` step or Lean module anywhere in the repository used the old `M13` prose handoff.

---

## 4. Replay Verification (`JointM13HandoffCheck2752.py`)

Running `python3 -I -B tools/replay_notes.py JointM13HandoffCheck2752` executes [JointM13HandoffCheck2752.py](scripts/JointM13HandoffCheck2752.py) (`15`–`25` s measured wall time on 1 CPU core):

- **`M13_TAIL_EXACT`**: Verifies `coreK.mass == 2^416 * 14!` (`v_2 = 427` vs old universal divisor `v_2 = 533`), then exhaustively checks all **`65,270`** `(shape, support, force, c, m)` tuples across `(33, 29)`, `(18, 7)`, `(12, 4)`, confirming `m + f ≤ 14`, `max(e) = 43`, `max(d) = 410 ≤ 416`, and `coreK.mass % div == 0`.
- **`M13_CORE_PACKING`**: Reproduces the `[65536, 65536, 0, 0]` counterexample to `2^421` across all 4 representative books (`422` bits `≥ ⌈29 * D * L / 16⌉ > 2^421`), verifies `7 * D * L + 320 * D * 2048^4 < 8 * D * L < 2^424 < 2^431`, and exhaustively checks all **`192`** `Core.masks` tables and **`27,394`** worst-case capped `(c, h)` `Core.cell` evaluations (`max_bound_bits = 422 < 424 < 431`).

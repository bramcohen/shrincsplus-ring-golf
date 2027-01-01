# Joint `HRef` Soundness for Nontriple First-Slot Payment (`M6`, `6.2.2.4.1` / `6.2.2.12`)

- **Reproducer & Falsification Suite**: [JointHRefSoundnessCheck2752.py](scripts/JointHRefSoundnessCheck2752.py) ([SHA-256](scripts/JointHRefSoundnessCheck2752.sha256))
- **Scope**: Falsification check, exact Lean theorem statements, and transcription-grade paper proof bridging the already-compiled physical catalog/level lemmas on `origin/main` (`Catalog.grid_bill`, `Batch.grid_item`, `LevelSeed`, `LevelRatio`, `LevelPeak`, `LevelRound`, `ParamMenu.menuExact`) to `SieveUpperRef.HRef` / `sieveRef` / `upperRef` for the nontriple branch (`c.1 = false`) of `FirstPayment` (`M6` → `M7`) and `FirstBlockRow` (`M15`).

---

## 1. Stage 3a — Cheapest Falsifying Check & Two Critical Catches Before Lean

Running `python3 -B docs/reduction/scripts/JointHRefSoundnessCheck2752.py` executes `75,798` checks across all `25` loads `q ∈ 4..28` in `15` s:

1. **`small(q, R, m, c_int, g) = small(q, R, m, max(0, c_int), g)` & `LevelValue ≤ levels / 2^224` (`3,140` + `36,735` checks)**:
   - Verifies that `SieveUpperRef.small` taking `c : Int` (in `profilesFor` and `menuOf`) returns the **exact same `Option Tail`** as `small` taking `(c.toNat : Int)` (in `ParamMenu.trial` via `FirstLists.required`, which uses `.toNat` and `ℕ` truncated subtraction), because whenever `c ≤ 0` and `m ≤ q`, `(8 * 0 : Int) < c` is `false` for both `c` and `0`, stopping immediately at `(0, d, falling R m, 2048^m)`.
   - Verifies across all levels `z ≤ k` and `i` that `Sieve.Small.levelValue R m k (4 * g) c.toNat i z ≤ (levels i tail)[min 7 (i + z) - min i 7] / 2^224`.
2. **Falsification Catch #1 — `g = 0, c > 0` Trap in `smallLoop`**:
   - Artificially calling `small 4 4 1 1 0` (`g = 0, c = 1 > 0`) returns `some (1, 1, 0, 2048)` with **`k = 1 ≠ 0`** (because `d = max 1 0 = 1`, `x = 0`, `y = 2048`, and `2048 ≤ 0` is `false`, so `smallLoop` takes the `else` branch!).
   - Therefore, discharging `Batch.grid_item`'s hypothesis `live : b.G.card = 0 → b.k = 0` (`src/Uniform2752InteriorBandGridItem.lean:21`) **must NOT** state an unconditional lemma on `smallLoop` at `g = 0`; instead use `FirstLists.required_le` (`BandRequired.lean:19`: `G = gaps S = ∅ ⇒ demand = 0 ⇒ firstBudget q S = 0`, where `smallLoop` stops at `k = 0`), or even simpler: on every nontriple profile `S` (`Profile.Valid S` and `¬ (S.card = 3 ∧ (missing S).card = 0)`), `(missing S).card > 0` and `(gaps S).card = 4 * (missing S).card ≥ 4 > 0`, making `b.G.card = 0` vacuously false!
3. **Falsification Catch #2 — `sieveRef(q, R)` Has `11` Non-Monotone Dips in `R` (`M16` `LedgerProof.pick` Must Be Trace-Dependent!)**:
   - Across `q ∈ 4..28`, `sieve(q, R + 1)[f][z] < sieve(q, R)[f][z]` occurs **`11` times** (because increasing `R` can cause `smallLoop`'s greedy heuristic to increment `k`, slightly shifting a higher-`z` binomial level).
   - **Direct consequence for `opus-b1` (`M16` `LedgerClose`)**: `LedgerProof.pick : Trace11 → ℕ` **must** use `JointTraceMenu.pickFront` with `endpoint := id`:
     `pick u := (l.menu (addr (c.2.2 / 4) (enter u ⟨c.2.2 / 4, _⟩)).flag).front.rate (enter u ⟨c.2.2 / 4, _⟩).2.2.1.val (exitCap k c (c.2.2 / 4))`
     (**not** a trace-independent constant `R_max`!). With `pick u = R_trace`, `fromTickets k q lo hi (menuAt q (pick u))` and `jointLedgers` (`upperRef q R_trace ...`) evaluate `small` at **the exact same integer `R_trace`**, and at fixed `k_len` `Batch.grid_item` only uses `firstPrice F.early F.late c_in cap ≤ (R_trace : ℚ)` (`FrontRead.firstRate`), avoiding non-monotonicity completely!
4. **Exact `λ = 1` Upper Bound & First-Age Column Inclusion (`3,765` + `32,158` checks)**:
   - Exhaustively verifies across all `k ∈ 0..2`, `j ∈ 1..27`, and all basic-live arc subsets (`s = j + 1 + a ≥ 7 - k`) that `earlyClass(S) = min(2, least_age(S)) ≥ min(2, 6 - k - j) = min(2, menu.first)`, so `Profile.col S = 7 * earlyClass(S) + z1` is always included in `sieveRef`'s sum `∑_{f ∈ 0..2 : min(first, 2) ≤ f} HRef q R caps h (7 * f + z1)`.
   - Moreover, because `Catalog.grid_bill` takes `∀ h ≤ 7, ∑_{i ≤ q} (table h i).bill ≤ fee` and `sieveRef` places `.foldl max 0` over `h ≤ 7` **outside** the sum over `f ≥ min(first, 2)`, the physical nontriple catalog payment for near class `z1 ∈ 0..6` is bounded by `((upperRef q R_trace menu.first false (Wave.Books.capsOf q)).getD z1 0 : ℚ) / 2^224` with **exact multiplier `1`** (`1 ≤ handoff = 257 / 256` with spare headroom!).

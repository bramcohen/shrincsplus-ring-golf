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

---

## 2. Stage 3b — Exact Lean Definitions & Theorem Statements

All declarations below align directly with `src/Uniform2752InteriorBandGridBill.lean`, `src/Uniform2752InteriorBandGridItem.lean`, `src/Uniform2752InteriorBandLevelRound.lean`, `src/Uniform2752InteriorBandEncoded.lean`, `src/Uniform2752InteriorBandSieveUpperRef.lean` (`origin/main`), and `src/Uniform2752InteriorJointFirstPayment.lean` (`origin/bramcohen/opus-b1-joint-staged` at `88288617d9`).

### 2.1 `smallLoop` & `levels` Soundness Against `Sieve.Small.levelValue`

In `namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref` (opening `Uniform2752InteriorBandSieveUpperRef`):

```lean
/-- `SieveUpperRef.small` is invariant under replacing `c : Int` by `(c.toNat : Int)` when `m ≤ q`. -/
theorem small_toNat_eq (q R m : ℕ) (c : Int) (g : ℕ) (hm : m ≤ q) :
    small q R m c g = small q R m (c.toNat : Int) g

/-- Exact loop invariant and termination properties of `SieveUpperRef.small`. -/
theorem small_spec (q R m : ℕ) (c : Int) (g : ℕ)
    (hm : m ≤ q) (hc : c.toNat ≤ 8 * (q - m)) (hg : g = 0 → c ≤ 0) :
    ∃ tail, small q R m c g = some tail ∧
      m + tail.1 ≤ q ∧
      (∀ j < tail.1, 8 * j < c.toNat) ∧
      (g = 0 → tail.1 = 0) ∧
      tail.2.1 = Small.divisor (4 * g) ∧
      tail.2.2.1 = Small.rawNum R m tail.1 (4 * g) ∧
      tail.2.2.2 = Small.rawDen m tail.1 c.toNat

/-- Every binomial level `z ≤ tail.1` of `Small.levelValue` is bounded by `levels i tail / 2^224`. -/
theorem levels_bound (q R m : ℕ) (c : Int) (g : ℕ) (tail : Tail)
    (hSmall : small q R m c g = some tail)
    (hm : m ≤ q) (hc : c.toNat ≤ 8 * (q - m)) (hg : g = 0 → c ≤ 0)
    (i z : ℕ) (hz : z ≤ tail.1) :
    Small.levelValue R m tail.1 (4 * g) c.toNat i z ≤
      (((levels i tail).getD (min 7 (i + z) - min i 7) 0 : ℕ) : ℚ) / (SCALE : ℚ)
```

### 2.2 Single-Column `hrefPrices` (`Large.Ref.Prices q i`) & `HRef` Bill Bound

```lean
/-- Single-column `Prices q i` table reading `mxOf` (short bins) and `bestZero`/`bestAt` (long rows). -/
def hrefPrices (q R : ℕ) (caps : List ℕ) (col h i : ℕ) : Prices q i where
  short k :=
    if k.2.1.length = i ∧ k.2.2.2.1 = col ∧ i ≤ h then
      ((k.2.2.2.2 * (mxOf q R i (Uniform2752InteriorBandSieveShortRef.menuOf caps k)).getD (h - i) 0 : ℕ) : ℚ) /
        ((91 * 26 ^ i * SCALE : ℕ) : ℚ)
    else 0
  long gk low :=
    if gk.2.2 = col ∧ min i 7 ≤ h ∧ low ≤ Uniform2752InteriorBandSieveBinsRef.maxGap gk.1 gk.2.1 then
      let P := profilesFor q R caps gk.1 gk.2.1
      let n := 8 - min i 7
      let best := if i = 0 then bestZero P low n else bestAt i P low n
      ((best.getD (h - min i 7) 0 : ℕ) : ℚ) / ((26 ^ i * SCALE : ℕ) : ℚ)
    else 0
  short_nn _ _ := by split_ifs <;> positivity
  long_nn _ _ _ := by split_ifs <;> positivity
  stop _ _ _ hgt := if_neg (fun h => not_le_of_gt hgt h.2.2)

/-- Per-pick item payment for a single column `col = Profile.col p.1` via `Batch.grid_item`. -/
theorem hrefPrices_pay {ι : Type} {g : Family ι} {J : Finset ι} {x : ι → Arc}
    (b : g.Batch J x) {q R i : ℕ} (hq : q ≤ 28) (K : ℕ → ℕ)
    {p : Pick i} (hDel : Deletes (restOf p) p)
    (hValid : Profile.Valid p.1) (hSize : p.1.card ≤ q)
    (hSkip : ¬ (p.1.card = 3 ∧ (missing p.1).card = 0))
    (hImg : b.fixed.image x = p.1)
    (hG : b.G = gaps p.1)
    (hK : b.k = ((small q R p.1.card (Small.FirstLists.required K q p.1) (missing p.1).card).map Prod.fst).getD 0)
    (hDen : b.denom = Small.denominator (Small.FirstLists.required K q p.1) b.k)
    {r : ℚ} (up : r ≤ (R : ℚ)) {z : ℕ} (hz : z ≤ b.k) :
    (Nat.choose (i + z) i : ℚ) * (b.lists r).price z / 26 ^ (i + z) ≤
      (hrefPrices q R (Uniform2752InteriorBandSieveShortRef.capsOf q K)
        (Profile.col p.1) (min 7 (i + z)) i).rate (restOf p) (code p).1

/-- Total short + long bill at `(h, col)` is bounded by `HRef q R caps h col / 2^224`. -/
theorem hrefPrices_bill_le (q R : ℕ) (hq : q ≤ 28) (caps : List ℕ) (col h : ℕ) (hh : h ≤ 7) :
    ∑ i ∈ Finset.range (q + 1), (hrefPrices q R caps col h i).bill ≤
      (HRef q R caps h col : ℚ) / (SCALE : ℚ)
```

### 2.3 Near-Class Sum `classPrices` & Unified `firstNontriple` Theorem (`M6` → `M7`)

```lean
/-- Near-age column index `z1 ∈ 0..6`: `0` when `S` has no `Direct.near` arc,
    `a.1.val + 1` when `a ∈ S` is the unique `Direct.near` arc of `S`. -/
def nearCol (S : Finset Arc) : ℕ :=
  (Profile.profile S).z

/-- Every basic-live nontriple profile `S` at `(k, j)` in near class `z1 < 7` lies in column
    `7 * f + z1` for a unique `f ∈ {0, 1, 2}` with `min (6 - k.val - j) 2 ≤ f`. -/
theorem firstClass_col_mem {k : Fin 3} {j : ℕ} {S : Finset Arc}
    (hValid : Profile.Valid S)
    (hLive  : ∀ a ∈ S, 7 - k.val ≤ j + 1 + a.1.val) :
    ∃ f < 3, min (6 - k.val - j) 2 ≤ f ∧ Profile.col S = 7 * f + nearCol S

/-- Multi-column `Prices q i` summing `hrefPrices` over `f ∈ {0, 1, 2}` with `min first 2 ≤ f`. -/
def classPrices (q R first : ℕ) (caps : List ℕ) (z1 h i : ℕ) : Prices q i where
  short k := ∑ f ∈ (Finset.range 3).filter (fun f => min first 2 ≤ f),
    (hrefPrices q R caps (7 * f + z1) h i).short k
  long gk low := ∑ f ∈ (Finset.range 3).filter (fun f => min first 2 ≤ f),
    (hrefPrices q R caps (7 * f + z1) h i).long gk low
  short_nn k hk := Finset.sum_nonneg fun f _ => (hrefPrices q R caps (7 * f + z1) h i).short_nn k hk
  long_nn gk hgk low := Finset.sum_nonneg fun f _ => (hrefPrices q R caps (7 * f + z1) h i).long_nn gk hgk low
  stop gk hgk low hgt := Finset.sum_eq_zero fun f _ => (hrefPrices q R caps (7 * f + z1) h i).stop gk hgk low hgt

/-- Main `M6` theorem (`firstNontriple`): exact nontriple counterpart of `FirstPayment.firstTriple`.
    Bounds `(g.frame w).Payment` for all profiles in near class `z1 < 7` at rate
    `firstPrice F.early F.late c e` by `(upperRef q (F.rate c e) (6 - k.val - g.first.val) false K)[z1] / 2^224`
    with exact multiplier `1` (`≤ handoff = 257 / 256`). -/
theorem firstNontriple {ι : Type} [Fintype ι]
    {g : Family ι} {w : Target} {J : Finset ι} {x : ι → Arc}
    {a : Small.FirstLists ι J x 28} (hEnc : g.Encoded a)
    {H : BandSites.Slot → ℚ} {P : ι → ℚ} (hHyp : (g.layout w).model.Hyp H P)
    (D : Finset BandSites.Slot)
    (k : Fin 3) (q : ℕ) (hq : q ≤ 28) (K : ℕ → ℕ)
    (F : Uniform2752InteriorBandFirstTerms.Front) (c e : ℕ)
    (z1 : ℕ) (hz1 : z1 < 7)
    (hSupp : Supported hEnc.catalog.menu q)
    (hNear : ∀ S ∈ a.sets, nearCol S = z1)
    (hLive : ∀ S ∈ a.sets, ∀ arc ∈ S, 7 - k.val ≤ g.first.val + 1 + arc.1.val)
    (hG    : ∀ S ∈ a.sets, a.G S = gaps S)
    (hK    : ∀ S ∈ a.sets, a.k S =
      ((small q (F.rate c e) S.card (Small.FirstLists.required K q S) (missing S).card).map Prod.fst).getD 0)
    (hDen  : ∀ S ∈ a.sets, a.denom S = Small.denominator (Small.FirstLists.required K q S) (a.k S)) :
    (g.frame w).Payment (g.layout w) D false
      (((upperRef q (F.rate c e) (6 - k.val - g.first.val) false K).getD z1 0 : ℚ) / (SCALE : ℚ))
      (BandOrder.firstPrice F.early F.late c e)
```

---

## 3. Stage 3c — Complete Transcription-Grade Paper Proofs

### 3.1 Proofs of `small_toNat_eq`, `small_spec`, and `levels_bound`

1. **`small_toNat_eq`**:
   - If `0 ≤ c`, `(c.toNat : Int) = c` (`Int.toNat_of_nonneg`).
   - If `c < 0`, `c.toNat = 0`. From `hm : m ≤ q`, `¬ (q < m)` and `0 ≤ (8 * (q - m) : Int)`, so both `small q R m c g` and `small q R m 0 g` take the `else` branch of `small` (`SieveUpperRef.lean:51`). If `q = 0`, `smallLoop` has fuel `0` and returns `(0, d, falling R m, B ^ m)` on both sides. If `q = f + 1`, at `k = 0` both `(8 * 0 : Int) < c` and `(8 * 0 : Int) < 0` are `false`, so `smallLoop` immediately returns `(0, d, falling R m, B ^ m)` on both sides.

2. **`small_spec`**:
   - Rewrite by `small_toNat_eq` (`hm`) to `c_nat := c.toNat` (`hc : c_nat ≤ 8 * (q - m)`). In `small` (`SieveUpperRef.lean:51`), `q < m ∨ (8 * (q - m) : Int) < (c_nat : Int)` is `false` by `hm` and `hc`, so `small` returns `some (smallLoop q R m g c_nat d q 0 (falling R m) (B ^ m))` with `d = max 1 (4 * g * 26) = Small.divisor (4 * g)` (`LevelValue.lean:10`).
   - By straightforward induction on `m` (`SieveUpperRef.lean:35` vs `LevelValue.lean:8` + `Finset.prod_range_succ`), `falling R m = Small.fallNat R m`. By `LevelSeed.seed` (`LevelSeed.lean:8`), at `k = 0` we have `num = Small.rawNum R m 0 (4 * g)` and `den = Small.rawDen m 0 c_nat`.
   - Prove the `smallLoop` invariant by induction on `fuel` for generalized `(k, num, den)` satisfying `m + k ≤ q`, `(∀ j < k, 8 * j < c_nat)`, `(g = 0 ∧ k = 0 → c ≤ 0)`, `num = Small.rawNum R m k (4 * g)`, `den = Small.rawDen m k c_nat`:
     - At `fuel = 0` or when `¬ ((8 * k : Int) < c_nat ∧ m + k < q)` or `y * d ≤ x * max d ((k + 1) * 1024)`, `smallLoop` returns `(k, d, num, den)` preserving all invariants.
     - On the recursive step (`8 * k < c_nat`, `m + k < q`), `(c_nat - 8 * k : Int).toNat = c_nat - 8 * k`, `LevelSeed.advance_num` gives `num * ((R - m - k) * 3 * (4 * g)) = Small.rawNum R m (k + 1) (4 * g)`, `LevelSeed.advance_den` gives `den * (2048 * (c_nat - 8 * k)) = Small.rawDen m (k + 1) c_nat`, `m + (k + 1) ≤ q`, and `∀ j < k + 1, 8 * j < c_nat`.
     - If `g = 0`, `hg rfl : c ≤ 0` forces `c_nat = 0`, so at the initial state `k = 0`, `8 * 0 < 0` is `false` and `tail.1 = 0`.

3. **`levels_bound`**:
   - Let `k_len := tail.1`, `N := 4 * g`, `c_nat := c.toNat`. Uniqueness of `Option.some` with `small_spec` gives `∀ j < k_len, 8 * j < c_nat`, `tail.2.1 = Small.divisor N`, `tail.2.2.1 = Small.rawNum R m k_len N`, and `tail.2.2.2 = Small.rawDen m k_len c_nat`.
   - Thus `LevelRound.init_cell` (`LevelRound.lean:16`) yields `Small.Cell R m k_len N c_nat i 0 tail.2.2.1 tail.2.2.2`.
   - In both `levelsLow` (`SieveUpperRef.lean:68-74`, noting `(k_len + 1 - (l + 1)) = k_len - l`) and `levelsTop` (`SieveUpperRef.lean:59-65`), each step `(l, a, b) ↦ (l + 1, a * ((i + l + 1) * (k_len - l) * 1024), b * ((l + 1) * d))` multiplies `a` by `Small.ratioNum k_len i l` and `b` by `Small.ratioDen N l` (`LevelRatio.lean:17-18`), which by `Small.Cell.step` (`LevelRound.lean:19`) produces `Small.Cell R m k_len N c_nat i (l + 1) a' b'`!
   - Also `ceildiv` in `SieveUpperRef.lean:29` and `Uniform2752InteriorBandValue.cdiv` are both `(x + d - 1) / d`.
   - **Case 1 (`i + z < 7`)**: `min 7 (i + z) - min i 7 = z`, and `z < 7 - i ≤ 7 = CUT`. Walking `z` steps of `levelsLow` (at each step `l < z`, `i + l < 7` and `l + 1 ≤ z ≤ k_len`, so `¬ (k_len < l + 1)`) reaches `(z, a_z, b_z)` with `hCell : Small.Cell R m k_len N c_nat i z a_z b_z` and `(levels i tail).getD z 0 = cdiv (a_z * SCALE) b_z`. Applying `hCell.round SCALE (by decide)` (`LevelRound.lean:28`) concludes.
   - **Case 2 (`7 ≤ i + z`)**: Set `l_0 := 7 - min i 7` (`= 7 - i` when `i < 7`, `0` when `7 ≤ i`). Since `7 ≤ i + z` and `z ≤ k_len`, `7 - i ≤ z ≤ k_len`, so at every step `l < l_0` (`i < 7`), `i + l < 7` and `l + 1 ≤ 7 - i ≤ k_len`. Thus `levelsLow` takes `l_0` steps to `(l_0, a_0, b_0)` (`Small.Cell ... l_0 a_0 b_0`) and places `levelsTop i k_len d k_len l_0 a_0 b_0` at index `l_0 = min 7 (i + z) - min i 7` of `levels i tail`!
   - In `levelsTop`, fuel `k_len ≥ k_len - l_0` suffices to step while `l < k_len` and `¬ (ratioNum k_len i l ≤ ratioDen N l)` (`ratioDen N l < ratioNum k_len i l`, hence `ratioDen N l ≤ ratioNum k_len i l`), stopping at `(l_top, a_top, b_top)` (`l_0 ≤ l_top ≤ k_len`) with `hTop : Small.Cell ... l_top a_top b_top`, `(∀ j, 7 - i ≤ j → j < l_top → ratioDen N j ≤ ratioNum k_len i j)`, and `ratioNum k_len i l_top ≤ ratioDen N l_top` (either directly from `p ≤ t`, or from `l_top = k_len` where `k_len - k_len = 0 ⇒ ratioNum = 0 ≤ ratioDen`). Applying **`hTop.tail SCALE (by decide)`** (`LevelRound.lean:34`) at `t := z` (`7 ≤ i + z`) concludes!

---

### 3.2 Proofs of `hrefPrices_pay` and `hrefPrices_bill_le`

1. **`hrefPrices_pay`**:
   Let `caps := capsOf q K` and `c_req := Small.FirstLists.required K q p.1`. By `FirstLists.required_le` (`BandRequired.lean:19`, using `hq` and `hValid`) and `Wave.Books.valid_book` / `menuRoom`, `c_req ≤ 8 * (q - p.1.card)` (or directly: if `b.G.card = 0`, `hG` + `LongNeed.depth_nine` gives `(missing p.1).card = 0` and `gaps p.1 = ∅`, whence `demand = 0` and `c_req = 0`; in fact `hValid` + `hSkip` implies `(missing p.1).card > 0` because the only valid minimal profiles with `missing = ∅` are the 3 triples of size `3`).
   Apply `Batch.grid_item` (`GridItem.lean:18`) with `c := c_req`:
   - `live : b.G.card = 0 → b.k = 0`: if `b.G.card = 0`, `(missing p.1).card = 0` and `c_req = 0`, so `small_spec` gives `b.k = 0`.
   - `den`: `Small.denominator c_req b.k = ↑(∏ j ∈ range b.k, (c_req - 8 * j))` from `∀ j < b.k, 8 * j < c_req` (`small_spec`).
   - **Short branch (`hS : p.1.card ≤ 5 ∧ (missing p.1).card ≤ 36`)**:
     - Unfolding `FirstLists.required` (`if_pos hS`) gives `c_req = (need caps p.1).toNat`. By `small_toNat_eq` (`hSize`), `small q R p.1.card (need caps p.1) (missing p.1).card = some tail` with `tail.1 = b.k`.
     - Since `hDel : Deletes (restOf p) p` deletes `i` distinct elements of `p.1`, `i ≤ p.1.card ≤ 5 ≤ 7`, so `i ≤ min 7 (i + z)` and `min 7 (i + z) - min i 7 = min 7 (i + z) - i`.
     - For `k_bin ∈ keys i` (`k_bin.2.1.length = i`) with `k_bin.2.2.2.1 = Profile.col p.1` and `it := (p.1.card, (missing p.1).card, need caps p.1) ∈ menuOf caps k_bin`:
       `levels_bound` + `hG` (`(gaps p.1).card = 4 * (missing p.1).card`) + `hImg` (`b.fixed.card = p.1.card` via `b.inj`) gives `Small.levelValue R b.fixed.card b.k b.G.card c_req i z ≤ ((terms q R i it.1 it.2.1 it.2.2).getD (min 7 (i + z) - i) 0 : ℚ) / SCALE`.
     - By `SieveBound.le_foldl_max` (`mxOf_getD`), `(terms ...).getD (min 7 (i + z) - i) 0 ≤ (mxOf q R i (menuOf caps k_bin)).getD (min 7 (i + z) - i) 0`. Dividing by `26 ^ i` and multiplying by `(k_bin.2.2.2.2 : ℚ) / 91` matches `(hrefPrices ...).short k_bin`.
   - **Long branch (`hL : ¬ (p.1.card ≤ 5 ∧ (missing p.1).card ≤ 36)`)**:
     - Unfolding `FirstLists.required` (`if_neg hL`) and `Profile.ends` (`NeedBound.lean:18`: `Small.eta (gaps p.1) = endsOf p.1`) gives `c_req = c_long.toNat` where `c_long : Int := 4 * (missing p.1).card - (caps.getD 0 0 / 4 : Nat) - 4 * endsOf p.1`.
     - By `small_toNat_eq` (`hSize`), `small q R p.1.card c_long (missing p.1).card = some tail` with `tail.1 = b.k`.
     - By `LongDomain.gap_mem hValid hSkip`, `g_p := (missing p.1).card ∈ gapList p.1.card (endsOf p.1)`, so `(g_p, tail) ∈ profilesFor q R caps p.1.card (endsOf p.1)` (`if_neg hSize`, `if_neg hL`).
     - Given `low ≤ g_p` with `i = 0 → low = g_p`: we have `min i 7 ≤ min 7 (i + z)` and `low ≤ g_p ≤ maxGap p.1.card (endsOf p.1)`.
       - If `i = 0`: `low = g_p`; since `gapList` is a filter of `List.range 129` (`Nodup`), `(gapList ...).reverse.filterMap ...` has unique pair with `.1 == g_p`, so `bestZero P g_p (8 - 0) = levels 0 tail`.
       - If `i > 0`: `decide (low ≤ g_p) = true`, so `(g_p, tail)` enters the `foldl vmax` of `bestAt i P low (8 - min i 7)`, dominating `levels i tail` coordinatewise!
     - Applying `levels_bound` and dividing by `26 ^ i` gives `b.gridRate R c_req i z ≤ (hrefPrices ...).long (p.1.card, endsOf p.1, Profile.col p.1) low`.

2. **`hrefPrices_bill_le`**:
   At fixed `h ≤ 7` and `col`, split `∑ i ∈ range (q + 1), (hrefPrices q R caps col h i).bill` into the `short` sum and the `long` sum (`Finset.sum_add_distrib`):
   - **Short sum**: Every `k_bin ∈ binKeys` arises from deleting a subset of a chain in `shortSets` of length `≤ MAXM = 5` (`SieveShortRef.lean:45`), so `k_bin.2.1.length ≤ 5` and `keys i = ∅` for `i > 5`. Thus the `short` sum over `i ∈ range (q + 1)` is `≤` the sum over `i ∈ range (MAXM + 1)`. For each `i ≤ 5`, `binKeys` is `Nodup` (`SieveExtraGroup`) and `coefficient k_bin = k_bin.2.2.1`, so:
     `∑ k_bin ∈ keys i, (coefficient k_bin : ℚ) * (hrefPrices q R caps col h i).short k_bin = (extraRef q R caps i h col : ℚ) / (91 * 26 ^ i * SCALE) ≤ (ceildiv (extraRef q R caps i h col) (FAR * NEAR * T ^ i) : ℚ) / SCALE` (using `FAR * NEAR * T ^ i = 91 * 26 ^ i > 0` and `Later.Fees.round_up`).
   - **Long sum**: Since `hq : q ≤ 28`, `1 + min q 33 = q + 1`. For each `i ≤ q`, `domain q i = (Icc i q ×ˢ range 3 ×ˢ range 21).filter (fun gk => keyIn gk.1 gk.2.1 = true)` (`LongDomain.lean:11`). Only `gk.2.2 = col` contributes (and if `col ≥ 21` both sides are `0`). For `M < 34` outside `Icc i q` or `keyIn M eta' = false` or `low > maxGap M eta'`, `SieveBinsRef.bins i M eta' low col = 0` (`SieveBinsRef.lean:55`), and when `(profilesFor q R caps M eta').isEmpty`, `partialRef` contributes `0` while `bestZero`/`bestAt` on `[]` is all `0`s. Thus for `min i 7 ≤ h`:
     `∑ gk ∈ domain q i, longBill i (hrefPrices q R caps col h i).long gk = (partialRef q R caps i (h - min i 7) col : ℚ) / (91 * 26 ^ i * SCALE) ≤ (ceildiv (partialRef q R caps i (h - min i 7) col) (FAR * NEAR * T ^ i) : ℚ) / SCALE` (and `0 ≤ 0` when `h < min i 7`).
   - Summing over `i ≤ q` gives `(mainH q R caps h col : ℚ) / SCALE`, and adding the short bound gives `(HRef q R caps h col : ℚ) / SCALE`!

---

### 3.3 Proofs of `firstClass_col_mem` and `firstNontriple` (`M6` → `M7` & `M15`)

1. **`firstClass_col_mem`**:
   - By `Profile.col_def` (`SieveBinsRef.lean:50`), `Profile.col S = 7 * (Profile.profile S).e + (Profile.profile S).z = 7 * (Profile.profile S).e + nearCol S`, with `f := (Profile.profile S).e < 3`.
   - Every `arc ∈ S` has `7 - k.val ≤ j + 1 + arc.1.val` (`hLive`), hence `6 - k.val - j ≤ arc.1.val`, so `min (6 - k.val - j) 2 ≤ min arc.1.val 2`. Since `(Profile.profile S).e` is the minimum of `2` and `{ arc.1.val | arc ∈ S }`, `min (6 - k.val - j) 2 ≤ f < 3`.

2. **`firstNontriple`**:
   Let `first := 6 - k.val - g.first.val`, `R := F.rate c e`, and `caps := capsOf q K`. Apply `hEnc.catalog.grid_bill` (`GridBill.lean:15`) with `b := q`, `valid := hSupp`, and `table := classPrices q R first caps z1`:
   - **`bd`**: For `S ∈ a.sets`, `hEnc.catalog.menu.count S = ((hEnc.batch S).fixed \ directSet J x).card ≤ (a.fixed S).card = S.card ≤ q` (`a.inj S`, `a.image S`, `hSupp.size S`).
   - **`pay`**: Let `i ≤ q`, `p ∈ hEnc.catalog.menu.picks i`, `z ≤ a.k p.1`. From `Menu.valid`, `hS : p.1 ∈ a.sets` and `hDel : Deletes (restOf p) p`. By `firstClass_col_mem (hSupp.valid p.1 hS) (hLive p.1 hS)` and `hNear p.1 hS`, there is `f₀ ∈ (Finset.range 3).filter (fun f => min first 2 ≤ f)` with `Profile.col p.1 = 7 * f₀ + z1`.
     By `FrontRead.firstRate` (`src/Uniform2752InteriorJointFrontRead.lean:35`), `BandOrder.firstPrice F.early F.late c e ≤ (F.rate c e : ℚ) = (R : ℚ)`.
     Applying `hrefPrices_pay` to `hEnc.batch p.1` gives:
     `(Nat.choose (i + z) i : ℚ) * ((hEnc.batch p.1).lists _).price z / 26 ^ (i + z) ≤ (hrefPrices q R caps (7 * f₀ + z1) (min 7 (i + z)) i).rate (restOf p) (code p).1`.
     Since `(classPrices q R first caps z1 h' i).rate R_rem g_code = ∑ f ∈ (range 3).filter (min first 2 ≤ ·), (hrefPrices q R caps (7 * f + z1) h' i).rate R_rem g_code` (`Finset.sum_add_distrib`, `Finset.mul_sum`), `Finset.single_le_sum` (via `Prices.nn hSupp`) bounds this by `(classPrices ...).rate (restOf p) (code p).1`!
   - **`cap`**: For any `h ≤ 7`, expanding `(classPrices q R first caps z1 h i).bill` and swapping finite sums (`Finset.sum_comm`) gives:
     `∑ i ∈ range (q + 1), (classPrices q R first caps z1 h i).bill = ∑ f ∈ (range 3).filter (min first 2 ≤ ·), ∑ i ∈ range (q + 1), (hrefPrices q R caps (7 * f + z1) h i).bill`.
     By `hrefPrices_bill_le` on each `f`, this is at most:
     `(∑ f ∈ (range 3).filter (min first 2 ≤ ·), HRef q R caps h (7 * f + z1) : ℚ) / SCALE`.
     Since `h ∈ List.range 8` (`CUT + 1 = 8`), `SieveBound.le_foldl_max` bounds that sum by `((List.range 8).map (fun h' => ((List.range 3).map (fun f => if min first 2 ≤ f then HRef q R caps h' (7 * f + z1) else 0)).sum)).foldl max 0 = ((sieveRef q R K).getD (min first 2) []).getD z1 0 = (upperRef q R first false K).getD z1 0` (`hz1 : z1 < 7`, `min first 2 < 3`). Dividing by `SCALE` completes `firstNontriple`!

---

## 4. Concrete Lean Module Plan & Resource Estimate (`M6`)

Because `LevelSeed`, `LevelRatio`, `LevelPeak`, `LevelRound`, `ShortPick`, `BinsPaid`, `LongDomain`, `MixMass`, `MixItem`, `GridItem`, `GridBill`, and `Encoded` are **already compiled on `origin/main`**, `M6` requires only **`2` small parametric Lean modules** (zero `decide` tables!):

| Module (`src/Uniform2752InteriorJoint*.lean`) | Census | Imports | Est. LOC | Est. Raw Bytes | Est. 1-CPU Replay |
|---|---|---|---:|---:|---:|
| `HRefLevels` *(`small_toNat_eq`, `small_spec`, `levels_bound`, `hrefPrices`, `hrefPrices_pay`, `hrefPrices_bill_le`)* | `6.2.2.12` | `BandGridItem`, `BandLevelRound`, `BandSieveUpperRef`, `BandRequired` | `150–210` | `5,200–7,500` B | `4–8` s |
| `NontripleCatalog` *(`firstClass_col_mem`, `classPrices`, `firstNontriple`, unified `FirstPayment` with `firstTriple`)* | `6.2.2.12` | `HRefLevels`, `BandGridBill`, `BandEncoded`, `JointFrontRead`, `JointFirstPayment` | `90–130` | `3,200–4,800` B | `2–6` s |
| **Total (`M6` `HRef` soundness)** | `6.2.2.12` | — | **`240–340`** | **`8,400–12,300` B** *(estimated)* | **`6–14` s** *(estimated)* |

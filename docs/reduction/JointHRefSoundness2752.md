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

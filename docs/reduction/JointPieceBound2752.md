# Joint `pieceBound`, `L.markers` Term Survival (`embed`), and `Fresh.Priced` (`prefixSpec`) at 2,752 (`6.2.2.10`–`6.2.2.12`)

- **Reproducer & Falsification Suite**: [JointPieceBoundCheck2752.py](scripts/JointPieceBoundCheck2752.py) ([SHA-256](scripts/JointPieceBoundCheck2752.sha256))
- **Scope**: Unified check, exact Lean statements, and transcription-grade paper proofs closing **`price` (`pieceBound` / `concreteGroupMean`)**, **`embed` (`L.markers` survival + nontriple rank-tagged `Concrete.Idx G`)**, and **`prefixSpec` (`BandOrder.ties` + `Fresh.Priced` on all physical exits)** for `FibreStagedModel` (`6.2.2.10`–`6.2.2.12`).

---

## 1. Stage 2a — Cheapest Falsifying Check & Two Design Catches Fixed Before Lean

Running `python3 -B docs/reduction/scripts/JointPieceBoundCheck2752.py` executes `520,577` exact rational and geometric checks across all `3` widths `u ∈ {16, 32, 64}` and `25` loads `q ∈ 4..28`:

1. **Exact Interval Factorization & `ownerCancel` Identity (`4,096` full helper-tape states)**:
   - Verifies exact equality between brute-force helper-owner/turn-word expectation (normalized by `(u - 1)^{q - |I|}` as in `startMean`) and the interval product `common * κ * ∏ T(xf, y)` across disjoint `[0, 45)` bit intervals (initial center agreement + divergence bit, fresh helper starts, dated extra arrival + run bits, and chained root/exit transitions).
2. **Falsification Catch #1 — `OuterKey` vs `OccurrenceFiber` Boundary (fixes provisional `d40fad05ed` `RecordEncoder`)**:
   - In `d40fad05ed` (`src/Uniform2752InteriorJointRecordEncoder.lean:24-39`), `small : InjTuple 28 Marker` and `terms : Fin 44 → OrdTerm` were placed inside `OuterKey` while `OccurrenceFiber` lacked active-site witness labels and `OuterKey` lacked token divergence dates, `physicalMask`, and `nearBranch`.
   - **Falsification**: Putting `small` and `terms` inside `OuterKey` while `(F v).cap = M.total I_roots b` sums over all `plan : M.Plan I_roots` multiplies `∑_{v : OuterKey} (F v).common * (F v).cap` by `∏ |L.markers t| > 1` (demonstrated in `check_2(a)`), and omits the witness labels needed to define `(embed xf).label` and the per-label interval partition `D : Intervals J (Fin q) 45`.
   - **Verified Fix**:
     - **`OuterKey` (`v`)** holds ONLY the label-free token & near-mode skeleton: `(core : Core k, masks : Fin 11 → Fin 16, nearBranch : NearBranch, extraDates : Fin 44 → Fin 15, tokenExits : TokenId → Fin 45)`.
     - **`OccurrenceFiber` (`xf`)** holds the monomial choices + witness/extra/guard labels: `(largeArcs, small, terms, reqLabels, compulsoryLabel, guards, extras)` (with `concreteRecover` still recovering `TermIndex q` and `guards` uniquely per draw `(a, r)` so per-draw fiber multiplicity remains `≤ 1`!).
3. **Falsification Catch #2 — Rank-Tagged First-Root Indices in `Concrete.Idx G` (fixes nontriple `rank : ι → ℕ` in `88288617d9` `ConcreteLayout`)**:
   - In `discountedMass` (`src/Uniform2752InteriorJointDiscountedMass.lean:55-60`), `rank : ι → ℕ` is a **single global function of `y : ι`** (independent of `m ∈ L.model.Mon L.first`) that must map every `m ∈ L.model.Mon L.first` bijectively and chronologically onto `Finset.range m.card` (`number` and `markers` hypotheses) while making the Role 3 deduction `d y = (c_a or c_a - e_a) + rank y` a function of `y` alone.
   - **Falsification**: Un-tagged `VArc` fails on any two valid large profiles where the same arc sits at different chronological positions, e.g. `S₁ = {(1, 1), (3, 7)}` (needs `rank (3, 7) = 1`) vs `S₂ = {(1, 1), (2, 3), (3, 7)}` (needs `rank (3, 7) = 2`), and ordered small-marker lists `Fin k → Small.Marker` require position tags so `Finset ι` monomials preserve tuple order (`FirstLists.coeff_eq`).
   - **Verified Fix (`2,337` monomials tested in `check_2(c)`)**: Replace bare `VArc` in `Concrete.Idx G` by:
     `LargeIdx := VArc × Fin 28` (`rank (a, r_l) := r_l.val`) and `SmallIdx := (Fin 28 × Small.Marker) × Fin 29 × Fin 28` (`BandEncoding.Encoding`'s exact tag domain, with `rank ((i, m), sz, r_s) := sz.val + r_s.val`).
     This plugs directly into `Sieve.Small.Encoding` + `FirstLists` (`FirstLists.read` recovers `S` identically without subset-indexing `Idx G`!), keeps `Idx G` finite and small, and makes global `rank : Idx G → ℕ` strictly chronological and bijective onto `range (|S| + k)`.
4. **`L.markers` Term Survival (`900` early `(q, t)` pairs / `236,700` `MKey` bounds + `538` late `EndTree` marks)**:
   - Every nonzero `OrdTerm` on an unresolved non-free slot `t ∈ A ∪ R` survives into `L.model.Mon t` (`{.inl t}` for `.direct`, `{.inr (.inl t)}` for `.outer`, `Later.family` via `Later.vector_eq` for `.earlyPoly m` at `j < t ≤ 35`, and `EndTree.forest` via injective `Concrete.Data.mark t` into `pool t` for `.lateTree m` at `36 ≤ t ≤ 43`), while `t ∉ A ∪ insert L.first R` (resolved or freed slots) forces `OrdTerm.unit` (`slotMass = 1`, `0` sites). At `t = 35`, `Grid.occupied` already excludes `Grid.removed 35 k` (`age = 7, x ∈ {0, 128}`).
5. **Same-Date Separation (`BandOrder.ties`, `1,024` 9-bit word checks + `252` near-endpoint checks) & Exhaustive `Fresh.Priced` (`278,720` checks)**:
   - Confirmed zero same-date site collisions across active `present` sites (after freeing the unique `firstTurn` slot or handling `siteA` via compulsory/separate branch), and confirmed `Fresh.Priced` across all fresh starts (`202,851` checks), universal `d ≥ 11` lag caps (`71,715` checks), short token run exits (`t_div / 4 < 9` for all `d ∈ {9, 10}`), and separate immediate exits (`exitUnit = 1` at `d = 10`, `d ≥ 10` at guard `s = 44`).

---

## 2. Stage 2b — Exact Lean Structure & Theorem Statements

All statements below are typed directly against `origin/bramcohen/opus-b1-joint-staged` (`88288617d9`, `ConcreteLayout.lean`) and `origin/bramcohen/neon-1-joint-prefix` (`d40fad05ed`, `RecordEncoder.lean`, `FibreIntervals.lean`, `HistoryPrefix.lean`, `FibrePaid.lean`, `ProductProof.lean`).

### 2.1 Rank-Tagged `Concrete.Idx G` for Unified Triple & Nontriple `L.first`

In `src/Uniform2752InteriorJointConcreteLayout.lean` (`namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Concrete`), replace bare `VArc` by `LargeIdx ⊕ SmallIdx` so `Sieve.Small.Encoding` (`src/Uniform2752InteriorBandEncoding.lean:10`) and global chronological `firstRank : Idx G → ℕ` (`src/Uniform2752InteriorJointDiscountedMass.lean:55`) work simultaneously for both `c.1 = true` and `c.1 = false`:

```lean
/-- Rank-tagged valid large first-root arc (`r_large < |S| ≤ 28` is chronological rank in `S`). -/
abbrev LargeIdx := VArc × Fin 28

/-- Position- and rank-tagged small first-root marker (`BandEncoding.Encoding` domain for `n = 28`). -/
abbrev SmallIdx := (Fin 28 × Sieve.Small.Marker) × Fin 29 × Fin 28

/-- Full concrete site index type for an outer fiber with `G = o.1.val` active guards. -/
abbrev Idx (G : ℕ) :=
  Slot ⊕ Slot ⊕ MKey ⊕ LargeIdx ⊕ SmallIdx ⊕ (Slot × Fin 14) ⊕ Fin G

/-- Global chronological first-root rank `rank : Idx G → ℕ` required by `discountedMass`. -/
def firstRank {G : ℕ} : Idx G → ℕ
  | .inr (.inr (.inr (.inl (_, r_l))))           => r_l.val
  | .inr (.inr (.inr (.inr (.inl (_, sz, r_s))))) => sz.val + r_s.val
  | _                                            => 0

/-- Canonical `Sieve.Small.Encoding (Idx G) largePool 28` injection for `FirstLists`. -/
def smallEncoding (G : ℕ) :
    Sieve.Small.Encoding (Idx G)
      (Finset.univ.filter fun i : Idx G => ∃ a : LargeIdx, i = .inr (.inr (.inr (.inl a)))) 28 where
  tag := ⟨fun t => .inr (.inr (.inr (.inr (.inl t)))),
          fun _ _ h => by injection h with h; injection h with h; injection h with h; injection h with h; injection h⟩
  fresh t ht := by simp at ht
```

With `roleOf (.inr (.inr (.inr (.inl (a, _))))) := .first d.first ⟨a.1.1.val, _⟩` (`coord := a.1.2.val`) and `roleOf (.inr (.inr (.inr (.inr (.inl ((_, m), _, _)))))) := .first d.first ⟨6 + m.1.val, _⟩` (`coord := m.2.val`), `firstRank` satisfies:

```lean
theorem firstRank_bijOn {G : ℕ} (d : Data G) (w : Target)
    (hFirst : d.ValidFirstLists) :
    ∀ m ∈ (d.lay w).model.Mon (d.lay w).first,
      Set.BijOn (firstRank (G := G)) (↑m : Set (Idx G)) (↑(Finset.range m.card) : Set ℕ)
```

### 2.2 True `OuterKey` vs `OccurrenceFiber` Split (`6.2.2.10` / `M9`)

In `namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History`:

```lean
/-- Near-endpoint branch of `shared k a r L` (`ParamPlace.lean:22`), independent of helper labels. -/
inductive NearBranch : Type
  | none                          -- no retained Direct.near arc
  | free (z : Fin 6) (f : Fin 6)  -- firstTurn at f ≤ z frees slot j + 1 + f
  | compulsory (z : Fin 6)        -- all ob false, ArrivesAt (j + 1 + z) starts compulsory token
  | separate (z : Fin 6)          -- all ob false, ¬ArrivesAt records immediate exit at j + 2 + z
deriving DecidableEq, Fintype

/-- Label-free outer fiber skeleton (`v : OuterKey k q`): fixes `common`, `L : Layout (Idx G)`,
    active root set `I_roots = A ∪ insert L.first R`, center/exit counts `c_at`/`e_at`, and `b`. -/
structure OuterKey (k : Fin 3) (q : ℕ) where
  initCard   : Fin (q + 1)
  core       : Core k
  firstDate  : Fin 28
  triple     : Bool
  masks      : Fin 11 → Fin 16
  nearBranch : NearBranch
  extraDates : Fin 44 → Fin 15
  initExits  : Fin initCard.val → Fin 45
  extraExits : ∀ s : Fin 44, Fin (extraDates s).val → Fin 45
  compExit   : Fin 45  -- used iff `nearBranch = .compulsory z`; `0` otherwise

/-- Label-free token identifiers of an outer key `v`. -/
inductive TokenId {k : Fin 3} {q : ℕ} (v : OuterKey k q) : Type
  | init       (i : Fin v.initCard.val)
  | extra      (s : Fin 44) (i : Fin (v.extraDates s).val)
  | compulsory (z : Fin 6) (h : v.nearBranch = .compulsory z)
deriving DecidableEq

/-- Dependent inner occurrence fiber (`xf : OccurrenceFiber q o v`): holds the first-slot
    and ordinary-slot monomial choices together with all witness, extra-arrival, and guard labels. -/
structure OccurrenceFiber {k : Fin 3} (q : ℕ) (o : Offsets) (v : OuterKey k q) where
  largeArcs : Finset Sieve.Large.Arc
  small     : InjTuple 28 Sieve.Small.Marker
  terms     : Fin 44 → OrdTerm
  largeLabs : ∀ a : Sieve.Large.Arc, a ∈ largeArcs → Fin q
  smallLabs : Fin small.1.val → Fin q
  ordLabs   : ∀ t : Fin 44, Needs (terms t) → Fin q
  guards    : Fin o.1.val → Fin q
  extras    : ∀ s : Fin 44, { f : Fin (v.extraDates s).val → Fin q // Function.Injective f }

theorem concreteRecover_v2 (k : Fin 3) (q : ℕ) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket)
    (i j : RosterFor q u z.2 × TermIndex q)
    (nz_i : termPiece k lo hi menu c u z t a r i ≠ 0)
    (nz_j : termPiece k lo hi menu c u z t a r j ≠ 0)
    (eq : concreteEncV2 k q lo hi menu z a r i = concreteEncV2 k q lo hi menu z a r j) :
    i.2 = j.2 ∧ ∀ g, i.1 (.inr g) = j.1 (.inr g)
```

*(Because `i.2 = (small, terms, extras)` is stored directly in `OccurrenceFiber` together with `guards`, `concreteRecover_v2` projects `i.2 = j.2` and `guards` immediately just as in `d40fad05ed`, preserving per-draw multiplicity `≤ 1` while moving `small` and `terms` inside the inner sum!)*

### 2.3 Exact `L.markers` Term Survival & `embed` Statement (`6.2.2.10` / `6.2.2.12`)

For fixed `(k, q, lo, hi, menu, c, u, z, t)` and admissible `v : OuterKey k q` (meaning `v.initCard.val = z.1.card`, `v.firstDate.val = c.2.2`, `v.triple = c.1`, and `v`'s counts/masks/branch match trace `u` and case `c`), let:
- `G := z.2.1.val`,
- `L := (fiberData k q lo menu c z.2 v).lay (Concrete.target (corePath k v.core))`,
- `A_slots : Finset BandSites.Slot := Finset.univ.filter fun s => s.val < c.2.2 ∧ v.slotActive s`,
- `R_slots : Finset BandSites.Slot := Finset.univ.filter fun s => c.2.2 < s.val ∧ v.slotActive s`,
- `I_roots : Finset BandSites.Slot := A_slots ∪ insert L.first R_slots`,
- `liveSite : Concrete.Idx G → Prop` (`1024 < (16 * 2 ^ k.val) * 2 ^ (L.atSite y).role.date ∧ roleDeduction v y < q ∧ ¬ Grid.removedAt35 y`),
- `M := L.model.prune liveSite`.

```lean
/-- Exact `L.markers` / `M.Mon` term-survival theorem: on every draw `(a, r)` and index `idx`
    with `concreteEncV2 ... a r idx = ⟨v, xf⟩` and `termPiece ... a r idx ≠ 0`:
    1. Every inactive slot `s ∉ I_roots` (`s = j`, freed slot, or resolved `¬ Unres`) has `xf.terms s = .unit`;
    2. Every active pre-first slot `s ∈ A_slots` has `xf.terms s ∈ {.direct, .outer}`, mapping to `{.inl s}` or `{.inr (.inl s)} ∈ M.Mon s`;
    3. At `L.first`, `(xf.largeArcs, xf.small)` satisfies `Profile.Valid xf.largeArcs`, matches `v.triple` and `menu xf.largeArcs`, and maps to `firstMonomial v xf ∈ L.markers L.first ⊆ M.Mon L.first` with `L.coeff L.first (firstMonomial v xf) = firstPieceCoeff q menu v xf`;
    4. Every active middle slot `s ∈ R_slots` with `s.val ≤ 35` has `xf.terms s` equal to `.direct`, `.outer`, or `.earlyPoly m` with `earlyCoeff TK q (leftAt q s.val) m.1 ≠ 0` and `¬ removed 35` on all `k_key ∈ m.1`, mapping into `{.inl s}`, `{.inr (.inl s)}`, or `Later.family key (pool s) (polynomial TK q (leftAt q s.val)) = L.markers s` with equal `L.coeff`;
    5. Every active late slot `s ∈ R_slots` with `36 ≤ s.val` has `xf.terms s` equal to `.direct`, `.outer`, or `.lateTree m` with `m.1 ∈ EndTree.forest (44 - s.val) (1 - (corePath k v.core).dir 43 |>.toNat)`, mapping injectively via `Concrete.Data.mark s` into `L.markers s` with `L.coeff = 1`;
    6. Every site `y` in the resulting plan `planOf v xf : M.Plan I_roots` satisfies `liveSite y`. -/
theorem termsSurvive_into_markers
    (v : OuterKey k q) (xf : OccurrenceFiber q z.2 v)
    (a : Bucket q) (r : Ticket) (idx : RosterFor q u z.2 × TermIndex q)
    (hEnc : concreteEncV2 k q lo hi menu z a r idx = ⟨v, xf⟩)
    (hNz  : termPiece k lo hi menu c u z t a r idx ≠ 0) :
    ∃ hPlan : ValidFiberPlan k q lo menu z v xf,
      (∀ s : Fin 44, ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ ∉ I_roots v → xf.terms s = .unit) ∧
      (∀ y ∈ (planOf v xf hPlan).present, liveSite k q v y) ∧
      (d_firstMass_eq : firstPieceCoeff q menu v xf *
        (∏ s : Fin 44, slotPieceCoeff q v s (xf.terms s)) =
        ∏ r_slot ∈ I_roots v, M.κ r_slot ((planOf v xf hPlan).terms r_slot))

/-- Injective embedding of realizable `OccurrenceFiber` elements (defaulted outside `present`
    and normalized on unrealizables via a disjoint tag or subtype `W_realizable`) into `RecordKey`: -/
def embedFiber (v : OuterKey k q) :
    RealizableFiber k q lo hi menu c u z t v ↪
      RootElim.Model.RecordKey (prunedModel k q lo menu c z.2 v) (I_roots v) (fallbackLabel lo)
```

*(Note on `FibreStagedModel.embed`: in `FibrePaid.lean:113`, restricting `OccurrenceFiber` to the finite subtype `{ xf : OccurrenceFiber q z.2 v // WellFormedPlan v xf }` — where `WellFormedPlan v xf` holds whenever `groupDraw ... ⟨v, xf⟩ ≠ 0` by `termsSurvive_into_markers`, and already defaults unused witness slots — makes `embed : ValidOccurrenceFiber q z.2 v ↪ Model.RecordKey M I_roots (fallbackLabel lo)` literally `RecordKey.pack (fallbackLabel lo) (planOf v xf) (siteLabelOf v xf)`, injective because `plan.terms` uniquely recovers `largeArcs`, `small` via `Encoding.injective`, and `terms` via `s ∉ I_roots → .unit`, while `label` on `plan.present` recovers `largeLabs`, `smallLabs`, `ordLabs`, `extras`, and `guards`!)*

### 2.4 Exact `pieceBound` & `price` Theorem Statement (`6.2.2.10` / `M10`)

For fixed `(v, xf)` with `xf : ValidOccurrenceFiber q z.2 v`:
- Let `D_int : Intervals (IntervalIdx v xf) (Fin q) 45` be the chronological per-label `[0, 45)` bit-interval partition constructed by `chronoIntervals` (`FibreIntervals.lean:24`) from:
  1. Each active site `y ∈ (embed xf).plan.present` on label `l = (embed xf).label y` at date `s = siteDate y`: endpoint-hit interval `[prevDate v xf y, s)` (`0 ≤ prevDate ≤ s ≤ 45`, testing `(2^{s - prevDate} * prevPoint + bits) % 2049 = sitePoint y`; notice when `s = 45`, `[prevDate, 45)` uses helper bit `44` once, justified because `BandCover2752` terminal separation guarantees `l` is neither a date-44 center, exit, `O_43`, nor in `guards`!),
  2. Each extra arrival `(s_arr, idx)` on label `l`: arrival turn bit `[s_arr, s_arr + 1)` (`bit = !(corePath k v.core).dir s_arr`),
  3. If `v.nearBranch = .separate z_age` on witness label `l₀`: non-arriving turn bit `[j + 1 + z_age, j + 2 + z_age)` (`bit = (corePath k v.core).dir (j + 1 + z_age)`),
  4. Each token `tok : TokenId v` on label `l = tokenLabel z.1 xf tok` starting center run at `r_start` (`0` for `.init`, `s_arr + 1` for `.extra`, `j + 2 + z_age` for `.compulsory`) with `t_div = v.tokenExits tok`: run agreement/divergence interval `[r_start, min (t_div + 1) 44)` (requiring agreement with `(corePath k v.core).dir` on `[r_start, min t_div 44)` and opposite bit at `t_div` when `t_div < 44`).

```lean
/-- Exact `pieceBound` hypothesis of `concreteGroupMean` (`FibreIntervals.lean:133`): -/
theorem pieceBound_holds
    (v : OuterKey k q) (xf : ValidOccurrenceFiber q z.2 v)
    (o : Outside k q) (xv : Fin q → Vector11) (rv : Vector11)
    (idx : RosterFor q u z.2 × TermIndex q)
    (hEnc : concreteEncV2 k q lo hi menu z ((splitAll k q).symm (o, xv, rv)).1
              ((splitAll k q).symm (o, xv, rv)).2 idx = ⟨v, xf⟩)
    (hNz  : termPiece k lo hi menu c u z t ((splitAll k q).symm (o, xv, rv)).1
              ((splitAll k q).symm (o, xv, rv)).2 idx ≠ 0) :
    let D := fibreIntervals z.1 v xf
    let W := fibreWordPred k z.1 v xf
    (∀ i, W i (o.1 (D.label i)).1.1 (tapePiece D o i)) ∧
    termPiece k lo hi menu c u z t ((splitAll k q).symm (o, xv, rv)).1
      ((splitAll k q).symm (o, xv, rv)).2 idx ≤
      (∏ b : Fin 11, blockMaskTest v b (rv b) (fun tok => xv (blockTokenLabel z.1 xf o b tok) b)) *
        ((∏ s ∈ I_roots v, (prunedModel k q lo menu c z.2 v).κ s ((embedFiber v xf).plan.terms s)) *
          extraOrderFactor v)

/-- Direct corollary via `concreteGroupMean` + `fibreRankFactor`: discharges `FibreStagedModel.price`
    with `p x y := physTransitionProb k z.1 v x y` and
    `common v := targetNearProb v * runBitsProb v * extraOrderFactor v * ∏ b : Fin 11, exactMaskProb k v b`. -/
theorem fibrePrice_holds
    (v : OuterKey k q) (xf : ValidOccurrenceFiber q z.2 v)
    (hW : embedFiber v xf ∈ liveRecordKeys k q lo hi menu c u z t v) :
    startMean k z.1
      (groupDraw (concreteEncV2 k q lo hi menu z) (termPiece k lo hi menu c u z t) ⟨v, xf⟩) ≤
    commonFactor k v *
      ((∏ s ∈ I_roots v, (prunedModel k q lo menu c z.2 v).κ s ((embedFiber v xf).plan.terms s)) *
        ∏ y ∈ (embedFiber v xf).plan.present, physTransitionProb k z.1 v (embedFiber v xf) y)
```

### 2.5 Exact `BandOrder.ties`, `Fresh.Priced`, and `PhysicalPrefixSpec` Statements (`6.2.2.11` / `M3`)

For `D := fibreHistories lo W_v src_v base_v pos_v` where:
- `W_v : Finset (Model.RecordKey M (I_roots v) (fallbackLabel lo))` is the image under `embedFiber v` of `{ xf | ∃ a r idx, concreteEncV2 ... a r idx = ⟨v, xf⟩ ∧ termPiece ... a r idx ≠ 0 }` (every `x ∈ W_v` has an actual witnessing draw `(a_x, r_x)`!),
- `src_v x hx : x.plan.Sources` sets `heads` to those `y ∈ x.plan.present` whose chronological predecessor `r = latest x.plan.present siteDate y x.label (x.label y)` is `some x_prev` with `rootOwner x_prev = some s_root` (`s_root ∈ I_roots v`) and `0 < M.δ x_prev y`, with `tail y := x_prev`,
- `base_v x y := if y ∈ (src_v x hx).heads then min (physTransitionProb k z.1 v x y) (1 / 2048) else physTransitionProb k z.1 v x y`.

```lean
/-- Exact split `p x y ≤ (src x).charge y + base x y` (`FibreStagedModel.hit`), holding with equality! -/
theorem fibreHit_holds (v : OuterKey k q) :
    ∀ x ∈ W_v, ∀ y ∈ x.plan.present,
      0 ≤ physTransitionProb k z.1 v x y ∧
      physTransitionProb k z.1 v x y ≤ (src_v x ‹x ∈ W_v›).charge y + base_v x y

/-- Same-date distinctness on `M.U (I_roots v) cfg` (`HistoryPrefix.concretePhysicalSpec`'s `ties`),
    proved from the witnessing physical draw `(a_z, r_z)` of `z : D.Ext cfg`. -/
theorem ties_on_fiber (v : OuterKey k q) (cfg : BandSites.Slot → RootElim.Conf (Concrete.Idx G))
    (ok : M.ok (I_roots v) cfg) (z_ext : D.Ext cfg) :
    ∀ x ∈ M.U (I_roots v) cfg, ∀ w ∈ M.U (I_roots v) cfg,
      siteDate v x = siteDate v w → D.labs cfg z_ext x = D.labs cfg z_ext w → x = w

/-- Exact `Fresh.Priced` theorem on every unmatched live site `y` and `agrees`-extension `z_ext`: -/
theorem freshPriced_on_fiber (v : OuterKey k q)
    (cfg : BandSites.Slot → RootElim.Conf (Concrete.Idx G)) (ok : M.ok (I_roots v) cfg)
    (y : Concrete.Idx G) (hy : y ∈ M.U (I_roots v) cfg)
    (free : ∀ s ∈ I_roots v, (cfg s).2 y = none)
    (f : Concrete.Idx G → Fin q)
    (z_ext : D.Ext cfg)
    (hAgree : Labels.Replay.agrees (M.U (I_roots v) cfg)
                (Histories.ordinalRank c.2.2 2049 (siteRec v) (siteTie v) cfg) y f (D.labs cfg z_ext)) :
    let l := D.labs cfg z_ext y
    let r := Labels.Replay.latest (M.U (I_roots v) cfg)
               (Histories.ordinalRank c.2.2 2049 (siteRec v) (siteTie v) cfg) y (D.labs cfg z_ext) l
    Labels.Fresh.Priced (16 * 2 ^ k.val) v.core.1.val (siteDate v y) (sitePoint v y)
      (D.base z_ext.val.1 y) (mainExit z.1 v l r) (separateExit v l r)

/-- Closed `PhysicalPrefixSpec` for `FibreStagedModel.prefixSpec` via `concretePhysicalSpec` + `fiveRoleSeeded`: -/
def fibrePrefixSpec (v : OuterKey k q) :
    (fibreHistories lo (W_v v) (src_v v) (base_v v) (pos_v v)).PhysicalPrefixSpec (baseBill k q c v)
```

---

## 3. Stage 2c — Complete Transcription-Grade Paper Proofs

### 3.1 `firstRank_bijOn`, `termsSurvive_into_markers`, and `embedFiber` (`embed` & `L.markers`)

1. **Proof of `firstRank_bijOn`**:
   - **Triple branch (`c.1 = true`)**: Each `m ∈ L.markers L.first` has the form `fixed S` for `S` with `ordered S ∈ triples` (`|S| = 3`, `small = ∅`). Sorting `S` chronologically by `(a.1.val, a.2.val)` assigns `r_l ∈ {0, 1, 2}` to the three distinct elements of `S`, so `firstRank` maps `m` bijectively onto `Finset.range 3 = Finset.range m.card`.
   - **Nontriple branch (`c.1 = false`)**: Each `m ∈ L.markers L.first = FirstLists.markers` has the form `(smallEncoding G).mon len (fixed S) p` where `S ∈ sets` (`|S| ≤ q ≤ 28`, every `a ∈ S` has age `a.1.val ≤ 5`) and `p ∈ lists S` (`p : Fin k_len → Small.Marker`, `k_len ≤ 28`).
     - On `fixed S`, `r_l` enumerates `0 .. |S| - 1` in strict `(a.1.val, a.2.val)` order, so `firstRank` maps `fixed S` bijectively onto `0 .. |S| - 1`.
     - On `(smallEncoding G).index len (fixed S) p i`, `sz = min (fixed S).card 28 = |S|` (since `(fixed S).card = |S| ≤ q ≤ 28`) and `r_s = ByDate.order (fun j => (p j).1.val) i`. By `ByDate.order_bijective` (`src/Uniform2752InteriorBandByDate.lean`), `i ↦ r_s.val` maps `Fin k_len` bijectively onto `0 .. k_len - 1` with `r_s₁ < r_s₂ → (p i₁).1.val ≤ (p i₂).1.val`.
     - Disjointness of `fixed S` and `(smallEncoding G).index` image (`Encoding.common` and `Encoding.tail` in `src/Uniform2752InteriorBandEncoding.lean:27-35`) gives `m.card = |S| + k_len`, and `firstRank` maps `m` bijectively onto `(0 .. |S| - 1) ∪ (|S| .. |S| + k_len - 1) = Finset.range m.card`.
     - Moreover, every `a ∈ S` has date `j + 1 + a.1.val ≤ j + 6`, whereas every small marker `m_s` has date `j + 1 + (6 + m_s.1.val) ≥ j + 7`, so `firstRank` is strictly compatible with chronological date order across all of `m`.

2. **Proof of `termsSurvive_into_markers`**:
   Let `p := (a, r)`, `tag := (Sum.elim t.2.1 t.2.2, t.1)`, `Y := putCols k idx.1 p tag`, and `d := (fromTickets k q lo hi menu).get Y.1 Y.2`. From `hNz : termPiece ... a r idx ≠ 0`, `forcedDraw ... a r ≠ 0` (so `matchBase` and `S.family.E Y.1 Y.2` hold by `PositiveTerms.forcedTerms`) and `orderedTerm ... Y a r idx.2 ≠ 0`. By `RunPins.orderPins`, each factor of `orderedTerm` is nonzero:
   - **Inactive ordinary slots (`s ∉ I_roots v`)**: Either `s.val = j`, or `v.nearBranch = .free z_age f` with `s.val = j + 1 + f` (`(d.slot s).free`), or `(v.masks ⟨s.val / 4, _⟩).val.testBit (s.val % 4) = false` (`¬ Unres` on `(a, r)` by `RunPins.unresPins` + `ParamSource.physicalBit`). In `JointSlot.slotMass` (`Uniform2752InteriorJointSlot.lean:58-71`), the guard `¬ (t = S.j ∨ S.free ∨ ¬ Unres ...)` is false, so `.direct`, `.outer`, `.earlyPoly`, `.lateTree` all have `slotMass = 0`, forcing `xf.terms s = .unit` with `slotMass = 1`.
   - **Active pre-first slots (`s ∈ A_slots`, `s.val < j`)**: `t = S.j ∨ S.free ∨ ¬ Unres` is false (since `s.val < j` cannot equal `j` or `j + 1 + f`), so `.unit` has `slotMass = 0`; `.earlyPoly` and `.lateTree` require `S.j < t`, so both have `slotMass = 0`. Thus `xf.terms s ∈ {.direct, .outer}`, mapping to `{.inl s}` or `{.inr (.inl s)} ∈ L.model.Mon s` with `L.coeff = 1 = slotMass`.
   - **First slot (`L.first`, `j = c.2.2`)**:
     - If `v.triple = true`: `d.firstMass a xf.small = orderMass ∅ xf.small ≠ 0` forces `xf.small = noLabels` and `d.firstMass = 1`, while `decide (ordered xf.largeArcs ∈ triples) = true` places `fixed xf.largeArcs ∈ L.markers L.first` with `L.coeff = 1`.
     - If `v.triple = false`: `ParamTriple.firstProfile` gives `Profile.Valid xf.largeArcs`, and `d.firstMass a xf.small = seqMass xf.largeArcs d.budget d.length (Small.occupied ...) xf.small ≠ 0` forces `xf.small.1.val = d.length = clipped (firstBudget q xf.largeArcs) (menu xf.largeArcs)` and `p_tup ∈ Small.supported d.length (Small.occupied ...)` (`ParamLabels.seqSeen` gives `Small.inside (p_tup i)`). Hence `(smallEncoding G).mon len (fixed xf.largeArcs) p_tup ∈ FirstLists.markers = L.markers L.first`, and `FirstLists.coeff_eq` (`BandFirstLists.lean:45`) equates `L.coeff` with `tupleWeight = d.firstMass`.
   - **Active middle slots (`s ∈ R_slots`, `j < s.val ≤ 35`)**: `.unit` and `.lateTree` (`36 ≤ t`) have `slotMass = 0`. `.direct` and `.outer` map to `{.inl s}` and `{.inr (.inl s)}`. For `xf.terms s = .earlyPoly m`, `slotMass ≠ 0` implies `m.1 ⊆ Later.Grid.occupied (d.slot s).frame (Event.tapes k a) s.val` and `earlyCoeff TK q (leftAt q s.val) m.1 ≠ 0`.
     - From `m.1 ⊆ Grid.occupied` (`BandLoss.lean:29`), every `k_key ∈ m.1` satisfies `Grid.valid k_key`, `¬ Grid.removed s.val k_key` (excluding `(7, 0)` and `(7, 128)` at `s.val = 35`), and `s.val + 2 + k_key.1.val ≤ 35 + 2 + 7 = 44 ≤ 45`, so each `k_key` lifts uniquely into `Concrete.Data.pool s` (`ConcreteLayout.key_inj`).
     - From `earlyCoeff TK q (leftAt q s.val) m.1 ≠ 0`, `Later.antichain id m.1` and `m.1.card ≤ 4` hold, and the filtered list in `earlyCoeff` (`JointSlot.lean:18`) is nonempty, yielding `(J, wt) ∈ polynomial TK q (leftAt q s.val)` with `Later.Words.represents (Later.weight id) m.1 J`. By `Later.vector_eq` (`BandActual.lean:36`), `Later.vector J = shape id m.1 = shape Concrete.Data.key A_m`, so `shape key A_m ∈ Later.keys (polynomial TK q (leftAt q s.val))` and `A_m ∈ Later.family key (pool s) (...) = L.markers s` with `ConcreteLayout.coeff_early` equal to `earlyCoeff`.
   - **Active late slots (`s ∈ R_slots`, `36 ≤ s.val ≤ 43`)**: `.unit` and `.earlyPoly` (`t < 36`) have `slotMass = 0`; `.direct`/`.outer` map to `{.inl s}`/`{.inr (.inl s)}`. For `xf.terms s = .lateTree m`, `slotMass ≠ 0` gives `m.1 ∈ EndTree.forest (44 - s.val) (1 - ((corePath k v.core).dir 43).toNat)`. By `BandSites.Layout.forest_age`, every `a_mark ∈ m.1` satisfies `a_mark.1 < 44 - s.val ≤ 8`, `0 ≤ a_mark.2 ≤ 2 ^ a_mark.1`, and `s.val + 2 + a_mark.1 ≤ 45`. Therefore `Concrete.Data.mark s a_mark` takes the `if_pos` branch into `pool s` for every `a_mark ∈ m.1` and is injective on `m.1`, placing `m.1.image (mark s) ∈ L.markers s` with `ConcreteLayout.coeff_late = 1 = slotMass`.
   - **Survival under `L.model.prune liveSite`**: For every `y ∈ (planOf v xf).present`, `RetainedWitness.pieceWitness` / `orderPins` produces an actual helper `l : Fin q` on `(a, r)` visiting `(siteDate v y, sitePoint v y)`.
     - If `(16 * 2 ^ k.val) * 2 ^ (siteDate v y) ≤ 1024`, every helper starts in `[0, u)` and at `s = siteDate v y` lies in `[0, u * 2^s) ⊆ [0, 1024]`, whereas `(sitePoint v y)` lies in `2^s * w_0 + 1024 + [0, 2^s] ⊆ [1024, 2048]` (`s ≥ 1` or non-center `l ≠ w_0`), impossible (`BandCover2752`, `check_5(a)`). Hence `1024 < (16 * 2 ^ k.val) * 2 ^ (siteDate v y)`.
     - By the Role 1–5 exclusion theorems on `(a, r)` (`ExtraExclude.extraExclude`, `RequestAway.orderedAway`, `FirstAway.firstAway`, `CrossingSlot.crossingSlot`), helper `l` avoids an excluded subset `E_actual ⊆ Fin q` of cardinality `≥ roleDeduction v y`, so `roleDeduction v y ≤ E_actual.card ≤ q - 1 < q`. And `¬ Grid.removedAt35 y` was established above. Thus `liveSite k q v y` holds for all `y ∈ present`.

3. **Injectivity of `embedFiber`**:
   Given `embedFiber v xf₁ = embedFiber v xf₂`:
   - `congrArg RecordKey.plan` gives `plan.terms` equality on `I_roots v`:
     - At `L.first`, `Encoding.recover` + `Encoding.injective` (`BandEncoding.lean:64-82`) uniquely recover `xf₁.largeArcs = xf₂.largeArcs` and `xf₁.small = xf₂.small`.
     - At `s ∈ A_slots ∪ R_slots`, disjointness of `{.inl s}`, `{.inr (.inl s)}`, and `pool s` (`ConcreteLayout.direct_outer`, `direct_pool`, `outer_pool`, `key_inj`) uniquely recovers `xf₁.terms s = xf₂.terms s`; for `s ∉ I_roots v`, both equal `.unit`.
   - `congrArg RecordKey.label` restricted to `plan.present` (`RecordKey.readPack`) recovers `largeLabs`, `smallLabs`, `ordLabs`, `extras` (evaluated on `.inr (.inr (.inr (.inr (.inr (.inl (s, idx)))))) ∈ Y`), and `guards` (evaluated on `.inr (.inr (.inr (.inr (.inr (.inr g))))) ∈ Y`). Hence `xf₁ = xf₂`.

---

### 3.2 `ties_on_fiber`, Global `siteTie < 318 < 2049`, and `fibreIntervals` (`Intervals.sep`)

1. **Global Injective Tie Code `siteTie : Concrete.Idx G → ℕ` (`< 318 < 2049`)**:
   Define `siteTie` independent of `cfg`:
   - `LargeIdx (a, r_l)` → `r_l.val` (`0..27`)
   - `SmallIdx (_, sz, r_s)` → `min (sz.val + r_s.val) 27` (`0..27`, matching `firstRank` on all legal monomials where `|S| + k_len ≤ q ≤ 28`)
   - `Direct (.inl t)` → `28`
   - `Outer (.inr (.inl t))` → `29`
   - `MKey ⟨(t, ⟨(i, x), _⟩), _⟩` → `30 + (2 ^ i.val - 1 + i.val) + x.val` (`30..292` for `i < 8, x ≤ 2 ^ i.val`)
   - `Extra (s, idx : Fin 14)` → `300 + idx.val` (`300..313`)
   - `Guard (g : Fin G)` → `314 + g.val` (`314..317` for `G ≤ 4`).
   **Proof of `bound` and `unique` in `concretePhysicalSpec`**:
   - Every branch satisfies `siteTie y < 318 < 2049` (`N := 2049`).
   - If `y₁, y₂ ∈ M.U (I_roots v) cfg` have `siteDate v y₁ = siteDate v y₂` and `siteTie y₁ = siteTie y₂`: the disjoint integer ranges `[0, 27]`, `{28}`, `{29}`, `[30, 292]`, `[300, 313]`, `[314, 317]` force `y₁` and `y₂` into the same constructor:
     - First-root sites in `M.U` belong to `(cfg L.first).1 ∈ L.markers L.first`, on which `firstRank` is injective (`firstRank_bijOn`);
     - `.direct t` has `siteDate = t.val` (`t₁ = t₂`); `.outer t` has `siteDate = t.val + 1` (`t₁ = t₂`);
     - `MKey`: for `0 ≤ i₁ < i₂ < 8` and `x₁ ≤ 2 ^ i₁`, `(2 ^ i₁ - 1 + i₁) + x₁ ≤ 2 ^ (i₁ + 1) - 1 + i₁ < 2 ^ i₂ - 1 + i₂ ≤ (2 ^ i₂ - 1 + i₂) + x₂`, so `siteTie` uniquely determines `(i, x)`, and `siteDate = t.val + 2 + i.val` uniquely determines `t`;
     - `Extra`: `siteDate = s.val` and `300 + idx.val` uniquely determine `(s, idx)`;
     - `Guard`: `314 + g.val` uniquely determines `g`.
     Thus `y₁ = y₂`.

2. **Proof of `ties_on_fiber` (`siteDate v x = siteDate v w → label x = label w → x = w`)**:
   Since `z_ext : D.Ext cfg`, `z_ext.val.1 ∈ W_v`, so `z_ext.val.1 = embedFiber v xf` for some witnessing draw `(a, r)` and `idx` with `termPiece ... a r idx ≠ 0`. On `(a, r)` (with `Y = putCols k idx.1 (a, r) tag`), every `y ∈ M.U (I_roots v) cfg ⊆ (embedFiber v xf).plan.present` is realized by helper `l = D.labs cfg z_ext y` at date `s = siteDate v y`, meaning `(Event.path k (a l)).site s = sitePoint v y` (for guards at `s = 44`, via `rosterOK` + `sitesPut` at `s = 44 ≤ 44`; for extras, via `ArrivesAt` at `A_s`; for requests, via `pieceWitness` + `markerPins`/`sitesPut`).
   Hence `siteDate v x = siteDate v w = s` and `label x = label w = l` imply `sitePoint v x = sitePoint v w`:
   - Same-date extras `(s, idx₁)` and `(s, idx₂)` have `xf.extras s` injective on labels, forcing `idx₁ = idx₂`.
   - Guards `g₁, g₂` have `xf.guards` injective on labels (`rosterOK`), forcing `g₁ = g₂`.
   - Guard (`s = 44`, offset in `J = {±512, ±513, ±1024}` from `w_44`) vs non-guard at `s = 44` (`A_44`/`D_44` at `{1024, 1025}` — wait: extras only run `s < 44` and `D` only runs `t < 44`; `O_43` at `±1023`; `X` from `t ∈ 35..42` with `¬ removed 35` at `1024 + [-510, 511] \ {0, 1}`): disjoint points mod `2049` (`Alias29ContactsGuard.noEarlyGuard`, `BandCover2752` terminal check).
   - Extra arrival at `s < 44` (`point = A_s`) vs request at `s`: `A_s` is distinct from `D_s`, `O_{s-1}`, and all ordinary `X_t` (`BandCover2752` same-date separation, `check_4`). Against a first marker at `s = j + 1 + z_age`, `Near.near_A` (`ParamPlace.lean:45`) shows equality `sitePoint = A_s` occurs **only** on the unique `Direct.near` marker in the `allZero` branch (`v.nearBranch ∈ {.compulsory z_age, .separate z_age}`):
     - In `.compulsory z_age`, `RetainedWitness.compulsoryWitness` proves `d.raw.compulsoryArr = some (s, l)`, so `l ∈ d.removeAt s` (`CompulsorySplit.removedIff`) and `l ∉ arrive k a r s \ d.removeAt s`, hence no extra `(s, idx)` has label `l`!
     - In `.separate z_age`, `¬ Helpers.ArrivesAt k r (a l) s`, so `l ∉ arrive k a r s`, contradiction!
   - Two requests at date `s`:
     - Both at `L.first`: same date `s = j + 1 + age` forces equal age `age ∈ 0..8`; distinct arcs/markers at the same age have distinct `0 ≤ x₁ ≠ x₂ ≤ 2 ^ age ≤ 256` and hence distinct `FrameOf.marker` points mod `2049` (`Alias29ContactsMarkDistinct.oneMark`).
     - First marker (`L.first`) vs post-`j` ordinary request (`t ∈ R_slots`): `ParamPlace.sharedSlot` proves overlap occurs only at the near endpoint in the `firstTurn` branch (`v.nearBranch = .free z_age f`) with the single slot `t_free = j + 1 + f`; by definition of `R_slots`, `v.slotActive t_free = false` (`t_free ∉ I_roots v`), so no request from `t_free` is in `M.U`!
     - Two ordinary requests (`D_s`, `O_{s-1}`, `X_{t₁}`, `X_{t₂}`): pairwise distinct points mod `2049` (`BandCover2752`, `check_4`).
   Therefore `x = w`.

3. **Pairwise Disjointness of `fibreIntervals` (`chronoIntervals` / `Intervals.sep`)**:
   On a realizable `xf` (`embedFiber v xf ∈ W_v`), fix any label `l : Fin q` and list its events in strict date order `s_1 < s_2 < ... < s_m ≤ 45` (strict by `ties_on_fiber` + token run exclusivity `RequestAway` / `ExtraExclude`):
   - While a token `tok` on `l` is at center during `[r_start, min t_div 44]`, `l ∈ centersAt k a r s` for `r_start ≤ s ≤ min t_div 44`, so `l` cannot arrive again (`arrive` requires non-center at `s`) and cannot hit any request (`center ≠ requestPoint`) or guard (`l ∉ guardPerm` when `t_div = 44`, because `guardMin` / `Records` separates `centersAt 44` from `guardPerm`).
   - At `t_div < 44`, token `tok` takes turn bit `[t_div, t_div + 1)` into `exitPt = w_{t_div + 1} ± 1`, and by `BandOrder.no_exit` (`BandOrder.lean:33`) cannot reach any request or extra arrival for lags `0..9` (or guard for lags `0..8`), so the next event on `l` has date `s_next ≥ t_div + 10 > t_div + 1 = stop_run`!
   - Similarly, after a separate immediate exit at `t_sep = j + 1 + z_age` (consuming turn bit `[t_sep, t_sep + 1)` into `sepPt`), `no_exit` forces `s_next ≥ t_sep + 11 > t_sep + 1 = stop_sep`.
   - At `s = 45` (a date-45 `MKey` marker), `BandCover2752` terminal check (`BandCover2752.py:42-73`) proves neither `1025 * (site - 0) % 2049` nor `1025 * (site - 1) % 2049` can lie in `{w_44 + δ | δ ∈ {0, 1, -1, ±512, ±513, ±1024}} ∪ {O_43}`, so `l` cannot be a date-44 center, a `t_div = 43` exit, `O_43`, or a guard (`l ∉ guards`). Thus `prevEnd ≤ 44 < 45` and helper `l` is unpinned by `putCols`!
   Consequently every interval `[start_a, stop_a)` on label `l` satisfies `start_a ≤ stop_a ≤ 45` and `stop_a ≤ start_{a+1}`, constructing `fibreIntervals z.1 v xf : Intervals _ (Fin q) 45` via `chronoIntervals` (`FibreIntervals.lean:24`).

---

### 3.3 `pieceBound_holds` & `fibrePrice_holds` (`price`)

Let `p := (splitAll k q).symm (o, xv, rv)` (`a := p.1, r := p.2`) and `Y := putCols k idx.1 p tag`. Assume `hEnc` and `hNz`.
1. **Interval predicate `∀ i, W i (o.1 (D.label i)).1.1 (tapePiece D o i)`**:
   - By `PhysicalWords.actualRead` (`src/Uniform2752InteriorJointActualPositions.lean`), for every label `l : Fin q` **not** pinned by `putCols` (`l ∉ centersAt k a r 44` and `l ∉ guards`), `Y.1 l = a l`, and `tapePiece D o i` equals the physical turn-bit slice of `Event.path k (a l)` on `[D.start i, D.start i + D.len i)`.
   - What about labels `l ∈ centersAt k a r 44 ∪ range guards` that **are** modified by `putCols`? Look at what `putCols` changes (`PlainPins.lean:20-55` / `RunPins.lean:15-40`): `putCols` ONLY modifies **turn bit `44`** (and terminal guard column bits `≥ 44`), leaving **ALL positions `0..44` and ALL turn bits `0..43` unchanged** (`sitesPut` for `s ≤ 44`, `turnPut` for `t < 44`)!
   - And as proved in §3.2(3) (`BandCover2752` terminal separation), **no** label `l ∈ centersAt k a r 44 ∪ range guards` ever carries a date-45 contact (`s = 45`), so every interval `i` on a `putCols`-pinned label `l` has `D.start i + D.len i ≤ 44`, reading ONLY bits `< 44` where `Y.1 l` and `a l` agree identically!
   - Therefore on `(a, r)`:
     - Each token run interval `[r_start, min (t_div + 1) 44)` satisfies the exact target-turn agreement/divergence word predicate;
     - Each arrival `[s_arr, s_arr + 1)` and separate-exit `[t_sep, t_sep + 1)` single-bit interval satisfies its prescribed turn bit;
     - Each endpoint-hit interval `[prevDate, s)` starts at the induction-fixed `prevPoint` (`(o.1 l).1.1` at `0`, `sitePoint x_prev` after a contact, `exitPt` at `t_div + 1`, `sepPt` at `t_sep + 1`) and advances by `tapePiece D o i` to `sitePoint v y` mod `2049`, so `W i` holds!
2. **Pointwise piece bound**:
   - By `RunPins.orderPins` (`RunPins.lean:45`) and `PositiveTerms.forcedTerms`:
     `termPiece ... a r idx = d.firstMass a idx.2.1 * (∏ s : Fin 44, slotMass ... s.val (idx.2.1 s)) * (∏ s : Fin 44, orderMass (arrive k a r s.val \ d.removeAt s) (idx.2.2 s))`.
   - By `termsSurvive_into_markers`, `d.firstMass * ∏ slotMass = ∏_{r_slot ∈ I_roots v} M.κ r_slot ((embedFiber v xf).plan.terms r_slot)`.
   - For each `s : Fin 44`, `orderMass (arrive k a r s.val \ d.removeAt s) (idx.2.2 s) = ((v.extraDates s).val.factorial : ℚ)⁻¹` (since `(idx.2.2 s).1 = v.extraDates s`), multiplying to `extraOrderFactor v`.
   - For each `b : Fin 11`, `RunPins.maskPins` gives `physicalMask k a r b = physicalMask k Y.1 Y.2 b = v.masks b`. Expressing `physicalMask k a r b = v.masks b` via `blockAtom` (`FibreIntervals.lean:163`, `Sites.rankProduct`) on the `BlockNames` active in block `b` (whose labels `blockTokenLabel z.1 xf o b` inject into `Fin q` by active-token distinctness in block `b`) shows `1 = ∏_{b : Fin 11} blockMaskTest v b (rv b) (...)`, giving `pieceBound_holds`!
3. **Applying `concreteGroupMean` + `fibreRankFactor` (`fibrePrice_holds`)**:
   - Plugging `pieceBound_holds` into `FibreIntervals.concreteGroupMean` (`FibreIntervals.lean:121`) bounds `startMean k z.1 (groupDraw ... ⟨v, xf⟩)` by:
     `wordConstant z.1 v.core D W a_const / ((16 * 2 ^ k.val : ℚ) * 2 ^ 44) * (∏ l, firstFactor z.1 v.core (wordFactor D W) l) * ∏ b, avg (avg (blockMaskTest v b))`.
   - By `fibreRankFactor` (`Sites.rankProduct`), `∏ b, avg (avg (blockMaskTest v b)) = ∏ b : Fin 11, exactMaskProb k v b` (independent of `xf`!).
   - In `(wordConstant / (u * 2^44)) * ∏ l, firstFactor`:
     - All run, arrival, and separate-exit bit intervals have owner-independent dyadic probability `2^{-len}`, multiplying across all tokens to `runBitsProb v` (independent of `xf`).
     - Every post-record endpoint interval `[prevDate, s)` (`prevDate > 0`, or after an initial-center exit) has owner-independent probability `step_prob(prevPoint, s - prevDate, sitePoint y) = physTransitionProb k z.1 v (embedFiber v xf) y`.
     - Every fresh-start endpoint interval `[0, s)` on `l ∉ z.1` is averaged by `firstFactor` over `{ owner : Fin u | owner ≠ v.core.1 }`, producing `(u - 1)⁻¹ ∑_{owner ≠ v.core.1} step_prob(owner, s, sitePoint y) = Fresh.rate u v.core.1.val s (sitePoint y) / 2048 = physTransitionProb k z.1 v (embedFiber v xf) y`!
   - Factoring out `a_const = (∏_{r_slot ∈ I_roots v} M.κ ...) * extraOrderFactor v` yields `fibrePrice_holds` with `commonFactor k v := ((16 * 2 ^ k.val : ℚ) * 2 ^ 44)⁻¹ * runBitsProb v * extraOrderFactor v * ∏ b : Fin 11, exactMaskProb k v b`!

---

### 3.4 `fibreHit_holds`, `freshPriced_on_fiber`, and `fibrePrefixSpec` (`prefixSpec`)

1. **Proof of `fibreHit_holds`**:
   - For any `x ∈ W_v` and `y ∈ x.plan.present`, `0 ≤ physTransitionProb k z.1 v x y` holds because `step_prob ≥ 0` and `Fresh.rate ≥ 0`.
   - If `y ∈ (src_v x hx).heads`, let `x_prev := (src_v x hx).tail y` (`x_prev ∈ (x.plan.terms s_root).1` for `s_root ∈ I_roots v`, chronologically immediately preceding `y` on `l = x.label y`, with `0 < M.δ x_prev y`). Since `liveSite k q v y` holds on `x ∈ W_v` (`§3.1`), `M.δ x_prev y = L.model.δ x_prev y = max (2048 * step_prob(sitePoint x_prev, siteDate y - siteDate x_prev, sitePoint y) - 1) 0 / 2048 = max (physTransitionProb k z.1 v x y - 1 / 2048) 0` (`BandEdges`). Adding `base_v x y = min (physTransitionProb k z.1 v x y) (1 / 2048)` equals `physTransitionProb k z.1 v x y` identically!
   - If `y ∉ (src_v x hx).heads`, `(src_v x hx).charge y = 0` and `base_v x y = physTransitionProb k z.1 v x y`.

2. **Proof of `freshPriced_on_fiber`**:
   Let `l := D.labs cfg z_ext y` and `r := Replay.latest (M.U (I_roots v) cfg) (ordinalRank ...) y (D.labs cfg z_ext) l`. By `ExitBudget.movedLatestOn` (`ExitBudget.lean:24`, using `ties_on_fiber` from §3.2 and `frame` from `ArrivalFrame.arrivalFrame` + `MarkerFrame.markerFrame`), `r` equals the **chronological** latest predecessor `Replay.latest (M.U (I_roots v) cfg) (siteDate v) y (D.labs cfg z_ext) l`! Since `M.U (I_roots v) cfg = z_ext.val.1.plan.present`, `r` is the exact chronological predecessor of `y` on label `l` in `z_ext.val.1`:
   - **Case A (`r = none`, `l ∉ z.1`)**: `y` is the first contact on a fresh non-center helper `l`, so `y ∉ heads` and `D.base z_ext.val.1 y = Fresh.rate u v.core.1.val s Z / 2048`, satisfying `Fresh.Priced` by **`Or.inl le_rfl`**.
   - **Case B (`r = none`, `l ∈ z.1`)**: `l` is an initial center (`idx_init : Fin v.initCard.val`) with `t_div = v.initExits idx_init`. Because `z_ext.val.1 ∈ W_v` is realized on `(a, r_t)`, `t_div < s ≤ 45` and `t_div < 44` (a token surviving to `44` cannot hit any site `y` by §3.2), `mainExit z.1 v l none = some (exitPt, t_div)`, and `D.base z_ext.val.1 y = step_prob(exitPt, s - (t_div + 1), Z) = Fresh.exitCost exitPt t_div s Z / 2048`, satisfying `Fresh.Priced` by **`Or.inr (Or.inr ⟨exitPt, t_div, Or.inl rfl, le_rfl⟩)`**.
   - **Case C (`r = some x_prev`, `x_prev` starts a token: extra arrival `(s_arr, idx)` or near first marker in `v.nearBranch = .compulsory z_age`)**: `t_div = v.tokenExits tok < 44` and `t_div < s`, `mainExit z.1 v l (some x_prev) = some (exitPt, t_div)`, and `D.base z_ext.val.1 y = Fresh.exitCost exitPt t_div s Z / 2048`, satisfying `Fresh.Priced` by **`Or.inr (Or.inr ⟨exitPt, t_div, Or.inl rfl, le_rfl⟩)`**.
   - **Case D (`r = some x_prev`, `x_prev` is the near first marker in `v.nearBranch = .separate z_age`)**: `separateExit v l (some x_prev) = some (sepPt, j + 1 + z_age)`, and `D.base z_ext.val.1 y = Fresh.exitCost sepPt (j + 1 + z_age) s Z / 2048`, satisfying `Fresh.Priced` by **`Or.inr (Or.inr ⟨sepPt, j + 1 + z_age, Or.inr rfl, le_rfl⟩)`**.
   - **Case E (`r = some x_prev`, any other predecessor: ordinary D/O/X request, non-token/non-separate first marker, or guard)**:
     - `x_prev` cannot be a guard (`s_prev = 44 < s ⇒ s = 45`, excluded by `BandCover2752` terminal separation).
     - Thus `x_prev` is an earlier root contact (`s_root ∈ I_roots v`, `s_prev < s`).
       - If `y ∈ heads`, `D.base z_ext.val.1 y = min (...) (1 / 2048) ≤ 1 / 2048`, satisfying `Fresh.Priced` by **`Or.inr (Or.inl (min_le_right _ _))`**.
       - If `y ∉ heads`, `M.δ x_prev y = 0`; since `liveSite k q v y` holds and `x_prev` reaches `y` on the witnessing tape `a l`, `BandEdges.Eligible` holds whenever lag `d = s - s_prev ≤ 10` (`t_root + 10 ≤ s` by `BandOrder.no_edge` on ordinary sites, `s - s_prev ≥ 9` on guards, `j ≤ 27` on first markers), which would give `M.δ x_prev y = (2 ^ (11 - d) - 1) / 2048 > 0` (`y ∈ heads`)! Hence `d ≥ 11`, where `2048 * step_prob(X, d, Z) ≤ 1` universally (`check_5(b)`), so `D.base z_ext.val.1 y ≤ 1 / 2048` by **`Or.inr (Or.inl ...)`**!

3. **Assembling `fibrePrefixSpec` via `concretePhysicalSpec` + `fiveRoleSeeded`**:
   - **`excl` (`RoleExclusion`)**: Dispatch on `role y` (`RoleExclusions.lean:103-210`) using prefix-computable center keys `Ckeys(4 * b)`: initial tokens `{ Sum.inl l | l ∈ z.1, 4 * b ≤ v.initExits l }` union arrival sites `{ Sum.inr x_arr ∈ M.U | birthDate x_arr < 4 * b ≤ tokenExit v x_arr }` (all strictly preceding `y` in `ordinalRank` by `PrefixNames.endKeys` for post-first Role 4 and `birthDate < 4 * b ≤ siteDate y` for Roles 1–3).
   - **`Eblk : Fin 9 → Finset (Fin q)` & `limit`**: At prefix `(y, f)`, let `Eblk blk` be the image of `{ tok : TokenId v | (v.tokenExits tok).val < 44 ∧ (v.tokenExits tok).val / 4 = blk.val }` under `(init l ↦ l; arrival x_prev with ordinalRank x_prev < ordinalRank y ↦ f x_prev)`. By `Finset.card_image_le`, `(Eblk blk).card ≤ v.blockExits blk`, so `Bands.adjusted k (fun blk => (Eblk blk).card) ≤ Bands.adjusted k v.blockExits ≤ c.2.1 = inp.e` unconditionally!
   - **`sep`, `l₀`, `only`, `near`**:
     - `sep`: `BandOrder.no_exit` (`BandOrder.lean:33`) proves `reaches exitPt (s - (t_div + 1)) Z → (if g then 9 else 10) ≤ s - (t_div + 1)` (`check_5(c)`).
     - `l₀`: If `v.nearBranch = .separate z_age` and `(cfg L.first).1` contains a `Direct.near` site `x_near` (unique in `(cfg L.first).1` because every `m ∈ L.markers L.first` has `Profile.Valid` / `SingleZero`) with `ordinalRank x_near < ordinalRank y`, set `l₀ := f x_near`; else `l₀ := fallbackLabel lo`. Whenever `separateExit v l (latest ... y f l) = some _`, `latest_spec` gives `r = some x_near`, `ordinalRank x_near < ordinalRank y`, and `l = f x_near = l₀`, discharging `only` and `near` (`t = j + z_age + 1`, `z_age ≤ 5`, `triple → z_age ≤ 1`, and `no_exit` / `44 - (27 + 5 + 2) = 10` for `reaches`)!

---

### 3.5 Closing the Outer Sum `∑_{v : OuterKey k q} (F v).common * (F v).cap` (`6.2.2.10` / `M12`)

Combining `FibreStagedModel` (`F v` with `cap v` from `M8` / `discountedMass`:
`cap v = (∏ t ∈ A_slots, H_slot v t) * (fee v * ((∏ t ∈ R_slots, H_slot v t) * ∏ y ∈ L.model.Y, Q v y / 2048))`)
with `commonFactor k v`:
1. The `G = z.2.1.val` guard sites in `L.model.Y` contribute `(l.rate (finalState u).2.1.val / 2048) ^ G` (uniform across `v` because terminal flag `(finalState u).2.1.val` is fixed by trace `u`).
2. Summing over target core `v.core : Core k` averages the target turns (`((16 * 2 ^ k.val) * 2 ^ 44)⁻¹` cancels the `(16 * 2 ^ k.val) * 2 ^ 44` cardinality of `Core k`!); at block `b_0 = c.2.2 / 4`, averaging `v.nearBranch` target bits produces the exact `Dated.ageNum xs H0 H d / 2 ^ 231` weights up to `handoff = 257 / 256` (`M6` / `M7` + `HistoryBridge.mode_bound`).
3. Within each block `b : Fin 11`, summing over `v.extraDates` (`4` days in block `b`), `blockExtraOrderAverage` (`RecordEncoder.lean:155`, turning `∏_{l<4} (1 / m_l!)` into `1 / m_blk!` summed over merged block orders), local survival/divergence choices `v.tokenExits`, and `v.masks b` via `HistoryBridge.carry` (`HistoryBridge.lean:88`) is bounded block-by-block by `rawJointWeight k q c prev b.val (enter u b) (u.2 b)` (`LedgerBuild.lean:380`), matching `Core.core` (`c_in < bookK b ∧ m_blk < active`) and `Core.tail` (`bookK b ≤ c_in ∨ active ≤ m_blk`)!

---

## 4. Concrete Lean Module Plan & Resource Estimate (`M9'`–`M11'`)

| Module (`src/Uniform2752InteriorJoint*.lean`) | Census | Amends / Imports | Est. LOC | Est. Raw Bytes | Est. 1-CPU Replay |
|---|---|---|---:|---:|---:|
| `ConcreteLayout` *(35-line rank-tag extension)* | `6.2.2.12` | `opus-b1-joint-staged` (`88288617d9`) + `BandEncoding` | `+35–55` | `+1,400–2,400` B | `+1–2` s |
| `RecordEncoder` *(true `OuterKey`/`OccurrenceFiber`)* | `6.2.2.10` | `neon-1-joint-prefix` (`d40fad05ed`) | `160–230` | `5,500–8,500` B | `4–9` s |
| `MarkersSurvive` *(`termsSurvive_into_markers` + `embedFiber`)* | `6.2.2.10/12` | `ConcreteLayout`, `RecordEncoder`, `BandFirstLists`, `BandActual` | `180–260` | `6,000–9,500` B | `6–14` s |
| `PieceBoundClose` *(`ties_on_fiber`, `pieceBound_holds`, `freshPriced_on_fiber`, `fibrePrefixSpec`)* | `6.2.2.10/11` | `MarkersSurvive`, `FibreIntervals`, `HistoryPrefix`, `FibrePaid` | `240–340` | `8,500–13,000` B | `10–22` s |
| **Total (`pieceBound` + `embed` + `prefixSpec`)** | `6.2.2.10–12` | — | **`615–885`** | **`21,400–33,400` B** *(estimated)* | **`21–47` s** *(estimated)* |

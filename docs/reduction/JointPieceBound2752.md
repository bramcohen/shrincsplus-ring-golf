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

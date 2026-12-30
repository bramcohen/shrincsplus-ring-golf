# Vacuity audit: R7 single placement identity and `preparedReader` assembly at 2,752

Audit against `main` at `789f65824b68508b9e6c66cb2f6fd52143cb30a8`. Each
audited declaration is checked for:

1. **Joint satisfiability of hypotheses** (no `False`-producing premise, no
   mutually inconsistent binders, no empty quantification or summation domain),
   with an explicit concrete instance;
2. **Non-triviality of conclusion** (strictly positive or non-tautological on
   concrete witnesses, not a degenerate `0 ≤ 0` or `0 = 0`);
3. **Downstream fit** (whether the proved conclusion matches the exact type and
   mathematical quantity required by downstream consumers on the 2,752 security
   route, and which premises are already supplied elsewhere versus still open).

## Summary verdict

| # | Declaration | File and commit | Verdict |
|---|---|---|---|
| 1a | `Seed.Place`, `Seed.place_placeT` | `src/ReaderPlace2752.lean` (a worker branch, `eb0f8360490b8d657839dcf005889cab375fb750`) | **PASS** (with family-disjointness note on reverse per-family recovery; compatible with physical placements) |
| 1b | `Seed.coupledFour2752_place`, `Seed.ReaderGateP` | `src/ReaderPlace2752.lean` (a worker branch, `eb0f8360490b8d657839dcf005889cab375fb750`) | **PASS** |
| 2 | `ReaderCharge.preparedReader` | `src/Uniform2752ReaderAssembly.lean` (a worker branch, `a226a2d37242e122c609a41b8221a7d3e81d5ca9`) | **PASS** |

---

## 1. Collapsing the R7 cell premises into `Place T` (`eb0f8360490b8d657839dcf005889cab375fb750`)

All declarations in `src/ReaderPlace2752.lean` live in namespace
`Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`.

```lean
def Place (T : Query → BitVec 256) : Prop :=
  Prescribed Δ T ∧ TableWord fams T ∧
    ∀ q, deepAt Δ q = none → gateAt fams q = none → ¬ Gen sk q → T q = bg q

def placeT (Tf : Query → BitVec 256) (q : Query) : BitVec 256 :=
  match deepAt Δ q with
  | some c => @ite _ (kind Δ c.1 ≠ .seed ∧ c.2 = gen Δ c.1) (Classical.propDecidable _)
      (Δ.D c.1 (Δ.U c.1)) (Tf q)
  | none => match gateAt fams q with
    | some s => @ite _ ((fams s.1).Presc s.2) (Classical.propDecidable _) ((fams s.1).word s.2) (Tf q)
    | none => @ite _ (Gen sk q) (Classical.propDecidable _) (Tf q) (bg q)

theorem place_placeT (gd : GateDisj fams Δ) (Tf : Query → BitVec 256) :
    Place fams Δ bg sk (placeT fams Δ bg sk Tf)

theorem coupledFour2752_place (G : ReaderGateP sz K V) (x : K × Coord → Label)
    {n : ℕ} (t : Raw sz Bool) (d : Tp n) (pg : Programs sz) :
    Coupled pg G.sk (destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk G.T d)
      ((schema G.Δ).service d) t x (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d)) n
```

### 1.1 Does each per-family R7 premise follow from `Place T`?

There are two distinct senses of "collapsing `(hD, hQ, cw, hR, hU, Inst/hT/hI)`
to `Place T`": **(A) sufficiency for `Coupled`**, and **(B) literal reverse
recovery of each individual per-family premise at `T₀ = T`**.

* **(A) Sufficiency for `Coupled` (what R7 and R10 actually consume): YES, unconditionally.**
  * `coupled_full4` (`src/Uniform2752CoupledUpper.lean:155` on `main`) never
    takes `hD, hQ, cw, hR, hU, Inst, hT, hI` directly; it takes only the four
    table-level coupling conditions `Prescribed Δ T`, `BgForm Δ sk T`,
    `TableWord fams4 T`, and `Background fams4 bg Δ sk T` (together with
    `ho : Δ.other = gateOther fams4 bg` and `GateDisj fams4 Δ`, proved from
    `rs : RecShape R` and `us : UpShape U` by `gate_disj4`).
  * Given `pl : Place fams4 Δ bg sk T`, `Prescribed Δ T` is `pl.1`,
    `TableWord fams4 T` is `pl.2.1`, `Background` is `background_of_place`
    (dropping `¬ Form q` from `pl.2.2`), and `BgForm` is `bgForm_of_place`
    (`Form q` implies `gateAt fams4 q = none` by `GateDisj`, then `hb : Δ.bg = bg`
    and `pl.2.2` give `T q = Δ.bg q`).
  * Conversely, every `ReaderGateOff` instance (`src/ReaderGateOff2752.lean:175`
    on `main`, carrying `T₀, hN, hD, hQ, cw, hR, hU, Inst, hT, hI`) implies
    `Place fams4 Δ bg sk T`: `prescribed_off` + `prescribed_canon` gives `pl.1`,
    `tableword_off` + `tableword4_cells` gives `pl.2.1`, and for
    `deepAt Δ q = none`, `gateAt fams4 q = none`, `¬ Gen sk q`, one has
    `q ∉ N0 Δ (N1 fams4)` (`not_mem_N0`) and `¬ Inst q` (`mt (hI q)`), so
    `T q = T₀ q = bg q` (`pl.2.2`).

* **(B) Literal reverse implication from `Place fams4 Δ bg sk T` to each per-family premise (`T₀ = T`):**
  * **`Inst`, `hT`, `hI` (and `hN` at `T₀ = T`): YES, unconditionally.**
    Take `Inst := Gen sk`. Then `hN` is `rfl`, `hI : ∀ q, Inst q → Gen sk q` is
    `id`, and `hT : ∀ q, deepAt Δ q = none → gateAt fams4 q = none → ¬ Inst q → T q = bg q`
    is identical to `pl.2.2`.
  * **`hD`: YES, unconditionally.**
    For any `l : Loc` with `kind Δ l ≠ .out` and `kind Δ l ≠ .seed`, injectivity
    of `Bottom.packet` (`src/Uniform2754TransportBottom.lean:16`) implies that
    `(l, gen Δ l)` is the unique `c : DCell` with
    `cellVal c = (deepQuery (l, gen Δ l)).2.toNat`, so
    `deepAt Δ (deepQuery (l, gen Δ l)) = some (l, gen Δ l)`. Applying `pl.1`
    (`Prescribed Δ T`) yields `T (deepQuery (l, gen Δ l)) = Δ.D l (Δ.U l)`.
  * **`hQ`, `cw`, `hR`, `hU`: YES *under pairwise disjointness of the four family decoders* (plus `G.un : UniqueM M` for `cw`); FALSE if two families in `fams4` overlap with conflicting words.**
    * Why: `gateAt fams4 q` (`src/Uniform2752CoupledGate.lean:77`) uses
      `Classical.choose` on `∃ k : Fin 4, ∃ c, (fams4 k).decode q = some c` to
      pick **one** winning family index `k₀`. `TableWord fams4 T` (`pl.2.1`)
      constrains `T q` only for that single `gateAt`-selected family `k₀`.
    * **Small counterexample without family disjointness:** Fix a ring packet
      `r₀ : Ring` (`q₀ := ringQuery r₀`) and set `Q.isQ := (· = r₀)`,
      `Q.Presc r₀` true (`Q.zeros _ := (loc₀, loc₀)`, `Q.Z _ := r₀.x` with
      `r₀.y = r₀.x`, `Q.pnonce := fun _ => True`), `Q.W := fun _ => 1#256`, while
      also putting `R.cells := {q₀}`, `R.Presc := fun _ => True`,
      `R.W := fun _ => 2#256` (`RecShape R` holds by `ring_shape r₀`), with
      `M.kind := fun _ => .none` and `U.cells := ∅`. Let
      `T := placeT fams4 Δ bg sk (fun _ => 0#256)`. By `place_placeT`,
      `Place fams4 Δ bg sk T` holds, yet `T q₀` equals whichever of `1#256` or
      `2#256` `gateAt` chose—so `T q₀ = Q.W r₀` (`hQ`) and `T q₀ = R.W q₀` (`hR`)
      cannot both hold.
    * **On the physical 2,752 gate:** `Q` (degree-7 quarter nonces `0..4`),
      active `M` (`M.kind ∈ {.unary, .half}`), `R` (remaining owner cells), and
      `U` (upper chain, upper tree/judge, and key packets) are pairwise disjoint
      by packet classification ([ReaderMixture2752 §4](ReaderMixture2752.md)), so
      `(fams4 k).decode q = some c` uniquely forces `gateAt fams4 q = some ⟨k, c⟩`.
      Under that disjointness, `hQ`, `hR`, `hU` follow immediately from `pl.2.1`,
      and `cw` follows from `pl.2.1` together with `G.un : UniqueM M`
      (`c.2 = M.word r = T (ringQuery r)`). Moreover, `coupledFour2752_place`
      never needs to recover `hQ, cw, hR, hU` because `coupled_full4` consumes
      `TableWord fams4 T` (`pl.2.1`) directly.

### 1.2 Is `Place T` satisfiable by the actual physical placement?

**YES** — both on closed concrete instances and on the physical 2,752 placement
modeled by `Uniform2752.Machine.Placement` (`src/ReaderPlacement2752.lean`, a
worker branch, `9320fa029ce981a962c95ed9d78196cab4bce59a`) and
`Uniform2752.Reader.Schedule` / `Program` (`src/Uniform2752ReaderPlace.lean`,
`src/Uniform2752ReaderSchedule.lean`, `src/Uniform2752ReaderProgram.lean`, a
worker branch, `c765509ffda2701cde69fee3c999d103707eeb1b`), subject to two
structural requirements noted below.

* **Universal characterization (`Place fams4 Δ bg sk T ↔ T = placeT fams4 Δ bg sk T` under `GateDisj`).**
  * Checking the three `match` arms of `placeT fams4 Δ bg sk T q` at any `q`
    shows that `Place fams4 Δ bg sk T` holds **if and only if**
    `T = placeT fams4 Δ bg sk T` (`Tf := T`):
    1. when `deepAt Δ q = some c`, `placeT` writes `Δ.D c.1 (Δ.U c.1)` on
       non-seed genuine cells (`pl.1`) and `T q` on seeds and non-genuine deep
       cells (`FreeDeep Δ q`);
    2. when `deepAt Δ q = none` and `gateAt fams4 q = some s`, `placeT` writes
       `(fams4 s.1).word s.2` on prescribed cells (`pl.2.1`, since `GateDisj`
       prevents any `deepAt` collision) and `T q` on unprescribed gated cells
       (`FreeGate fams4 q`);
    3. when `deepAt Δ q = none` and `gateAt fams4 q = none`, `placeT` writes
       `T q` on `Gen sk q` and `bg q` on `¬ Gen sk q` (`pl.2.2`).
  * Thus `Place` leaves `T` **completely unconstrained** on the entire free
    exchange set `N0 Δ (N1 fams4)` and on all genuine secret-address forms
    `Gen sk q`.

* **Concrete non-trivial instance.**
  Take `sz := Alias29.U2752.images2752.sizes`, `K := Empty`, `V := Unit`,
  `q_up : Query := ⟨1, 0#512⟩` (`Shape q_up` holds by `q_up.1 ≠ 0`),
  `q_free : Query := ⟨1, 1#512⟩` (`Shape q_free` holds), `U.cells := {q_up, q_free}`,
  `U.chain := fun _ => False`, `U.fixedP := (· = q_up)`,
  `U.W := fun _ => 0xdeadbeef#256`, `R.cells := ∅`, `Q.isQ := fun _ => False`,
  `M.kind := fun _ => .none` (with `M.sel := fun _ _ => ()`),
  `bg := fun _ => 0x1111#256`, `Δ` with `siteOK := fun _ _ => True`,
  `Δ.D := fun _ _ => 0x2222#256`, `Δ.bg := bg`, `Δ.other := gateOther fams4 bg`,
  `sk := 0#256`, and `Tf := fun _ => 0x9999#256`. Then
  `G := ReaderGateP.ofPlaced Δ … bg sk Tf rfl rfl …` inhabits `ReaderGateP`, and
  `G.T = placeT … Tf` takes four distinct values across the four regimes:
  `0x2222#256` on genuine non-seed deep cells, `0xdeadbeef#256` at `q_up`
  (prescribed gated), `0x9999#256` at `q_free` and on seeds / `Gen sk` forms
  (free or installed), and `0x1111#256` on ungated non-deep non-genuine queries.
  On `t := Raw.ask q_up (fun w => Raw.done (w == 0xdeadbeef#256))`, `n := 1`,
  `coupledFour2752_place` non-vacuously forces the coupled destination `destS …`
  and `(schema Δ).service d` to agree on `0xdeadbeef#256` at step `0 < 1` with no
  `InputEvent`.

* **Compatibility with `ReaderPlacement2752` (`9320fa029c`) and `Uniform2752ReaderSchedule` (`c765509ffd`).**
  * In `Uniform2752.Machine.Placement` (`9320fa029c`), `place p y i c` swaps the
    distinguished cell `p.base i` with the adaptive true packet `p.packet y i` in
    each class `i : Fin n`, proving `reply : place p y i (p.packet y i) = y i (p.base i)`
    and `place_sum` (uniform-law invariance).
  * In `Uniform2752.Reader.Schedule` (`c765509ffd`), `T = s.placeUpTo s.n y`
    performs the same triangular swaps on flat tables `Query → BitVec 256` (with
    `Program.ofProgram` extracting an adaptive `Sched` from any ordered
    `OracleComp HashSpec β`), proving:
    * `Sched.placed_tp`: `T (s.tp k T) = y (s.d0 k)` for every `k < s.n` (note
      `s.tp k T` is evaluated on the **placed table `T` itself**);
    * `Sched.placed_off`: `T q = y q` for every unclassified cell
      `s.cls q = none`;
    * `Sched.sum_placeUpTo`: `∑ y, f (s.placeUpTo m y) = ∑ y, f y`.
  * Checking `Place fams4 Δ bg sk T` region by region on the full physical
    placement of [ReaderMixture2752 §2](ReaderMixture2752.md):
    1. **True chain packets (`q = s.tp k T`):** `U.chain q` and `U.phys q` hold
       (`U.Presc q = True`), and setting `U.W (s.tp k T) := y (s.d0 k)` satisfies
       `TableWord` directly by `Sched.placed_tp` / `Placement.reply`.
    2. **Displaced distinguished cells (`s.d0 k ≠ s.tp k T`) and untouched chain-class complements (`s.cls q = some k`, `q ≠ s.tp k T`):**
       Here `T (s.d0 k) = y (s.tp k (s.placeUpTo k y))` (`Placement.displaced`)
       and `T q = y q` elsewhere—independent uniform free words, **not** equal to
       `bg q`. `Place T` holds **provided every cell of every chain class
       (`s.cls q = some k`) is placed in `U.cells`** with `U.phys q = False` off
       `s.tp k T`: then `gateAt fams4 q = some ⟨3, ⟨q, _⟩⟩ ≠ none` and
       `¬ U.Presc q`, so `q ∈ N1 fams4` and `Place` imposes no constraint on `T q`.
       *(Requirement 1: `U.cells`, `Q`, `M`, and `R.cells` must cover **all**
       free cells of upper blocks, chain classes, key classes, and active owner
       blocks—including any deleted middle cells `M.kind r = .none` on active
       blocks that remain in the free exchange set, by placing them in `R.cells`
       with `R.Presc q = False`. Any non-deep, non-`Gen` cell omitted from
       `fams4` has `gateAt fams4 q = none`, forcing `q ∉ N0` and `T q = bg q`.)*
    3. **Installed coefficient and salt seeds:** `Images.install σ D cover ρ …`
       overwrites `request σ addr` (`σ = sk / 2^128`), and genuine salt seeds sit
       at `SaltWire.seed` (`α = sk % 2^128`). Both satisfy `Gen sk q` by
       `request_gen` and `seed_gen` (`src/Uniform2752CoupledInstall.lean:77, 98`
       on `main`), so `¬ Gen sk q` is `False` and `Place` leaves them free to
       carry the installed values; off `request σ addr`, `images_off` preserves
       `bg`.
    4. **Remaining non-deep, ungated, non-genuine queries (`frame q = some l`, `padding = ⟨0, 255#512⟩`, non-genuine `Form` candidates, unused addresses):**
       None of these belongs to `N0`, and on each exterior `ω` the background
       `bg` is defined to carry `selector (l, H l)` on framed message queries and
       the exterior's sampled background words elsewhere, so `T q = bg q` holds.
       *(Requirement 2 / R6–R8 note on `ReaderPlace2752`'s docstring: defining
       `T := placeT fams4 Δ bg sk Tf` in R6 makes `Place` automatic by
       `place_placeT`, but does **not** eliminate the triangular placement proofs
       of `9320fa029c` / `c765509ffd`: R8 still needs those bijections to prove
       that the resulting table `T` has the exact installed marginal law
       `installedDraw (trialStep …)` jointly with `(sk, ρ, coins)`.)*

* **Downstream fit note.** `ReaderGrid2752.lean` on `main` currently takes
  `G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V`. Because
  `ReaderGateP` is a new structure, using `ReaderGateP` with
  `installedPath2752_gates` either replaces `ReaderGateOff` by `ReaderGateP` in
  `coupled_grid` (a 4-line analogue using `coupledFour2752_place`), or wraps any
  `G : ReaderGateP` into `ReaderGateOff` once pairwise family disjointness is
  supplied (`T₀ := G.T`, `Inst := Gen G.sk`, `hN := fun _ _ => rfl`).

---

## 2. `preparedReader` assembly (`a226a2d37242e122c609a41b8221a7d3e81d5ca9`)

`preparedReader` lives in `src/Uniform2752ReaderAssembly.lean:38` (on a worker
branch) in namespace
`Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge`, returning
`Short2755.Primary.RootGame.Alias29.External.Strong2754P.Reader2752 a Q`—the
exact type required by `R` in `Alias29.U2752.images2752_security`
(`src/SecurityClose2752.lean:67` on `main`).

```lean
def preparedReader (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))
    (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (domain : runDomain2752 a ⊆ D)
    (ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x)
    (rows : RowsPremise D Ut Us Ub Uo)
    {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
    (rep : T.Represents (avgKeys nu (Experiment.original D)))
    (hu : ∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k))
    (full : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) →
        0 < T.mass k → T.live k)
    (z : Option T.B → Slot (Q-2)) (idle : (z none).service = none)
    (paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (b : GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu Usable X fee η)
    (transfer : win a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)) :
    Reader2752 a Q
```

### 2.1 Complete inventory of premises: supplied elsewhere vs. still open

| # | Premise(s) in `preparedReader` | Supplied elsewhere (on `main` or a worker branch) | Still open |
|---|---|---|---|
| 1 | `a`, `Q`, `low : 380724 ≤ Q`, `hi : Q - 2 ≤ 2^127` | **Supplied by caller** `images2752_security` (`src/SecurityClose2752.lean:67` on `main`). | None. |
| 2 | `D : Finset Query`, `domain : runDomain2752 a ⊆ D` | `runDomain2752 a`, `book_sub` (all `2^512` one-block queries), and `domain_sub` (`InstallGame.domain … ⊆ runDomain2752 a`) on `main` (`src/Uniform2752RunDomain.lean:35–45`). | **Open (R1, for R8):** Enlarge `D` before sampling to also include `∀ sk, footprint (liftM (images2752.everyMessageSucceeds sk))` (multi-block message queries needed by `retained_win`'s `covers` premise) and all framed message queries of the bounded player/service horizon. |
| 3 | `Ut, Us, Ub` (`UpperRow` at layers 3, 2, 1) and `Uo` (`OwnerRow`) on `layoutDeep D` | `layoutDeep D`, `UpperRow`, `OwnerRow`, `W_congr`, `mem_field`, `mem_leafField` on `main` (`src/Uniform2752MaskUpperWitness.lean`, `src/Uniform2752MaskOwnerWitness.lean`). | **Open (R1):** Construct the physical 2,752 row witnesses `Ut, Us, Ub, Uo` on all `(ρ, sk)` (disabled tags, completed zero sets, normalized owner blocks, isolated exit `exitOne`) and prove `enabled_hi`, `e_hi`, `t_hi`, `nb_F`. |
| 4 | `ft, fs, fb` (`UpperFacts` at `ℓ = 3, 2, 1`) and `fo` (`OwnerFacts`) | `UpperFacts`, `OwnerFacts`, `firstPasses_of_facts`, and `law_of_facts` on `main` (`src/Uniform2752MaskFirstFacts.lean:44–174`; called inside `preparedReader` to supply `Laws` and `lostMass ≤ 2^-160`). | **Open (R2, R3):** Supply `sp : DrawSplit`, `short`, `pairs`, `carry`, and the `loss` bound at layers `3, 2, 1, 0` (**R2**), and prove the machine first-stop `issue` implications excluding completed upper zero witnesses and establishing finite isolated owner exit even on unvisited blocks (**R3**). |
| 5 | `rows : RowsPremise D Ut Us Ub Uo` | **Supplied** on a worker branch: `rowsPremise_any D Ut Us Ub Uo` (`src/Uniform2752ReaderRowsTrivial.lean:20`, `c765509ffda2701cde69fee3c999d103707eeb1b`) inhabits `RowsPremise` unconditionally for any `D, Ut, Us, Ub, Uo`. (`preparedReader` passes `rows` straight into `Reader2752.rows`.) | None for the `RowsPremise` field itself (only merging `rowsPremise_any` to `main`; the physical exposed-record factorization enters `T` and `GridBounds` below). |
| 6 | `{Z : Type}`, `[Fintype Z]`, `T : Tags (RawTable × Experiment.Seed D) Z`, `rep`, `hu`, `full` | `Leaves`, `Tags`, `Tags.xi`, `Tags.rect`, `Tags.amount`, `Tags.expect` on `main` (`src/Uniform2752ReaderPreparation.lean`); generic chain-swap bijections in `ReaderPlacement2752.lean` (`9320fa029c`) and `Uniform2752ReaderPlace`/`Schedule`/`Program.lean` (`c765509ffd`). | **Open (R4):** Construct the concrete physical preparation leaf tree `Z` and live tag bundle `T` (player tape, chain swaps, upper cylinders, deep lifts, owner rebase, decoder-selector weights restricted to usable positive-mass keys) and prove `rep : T.Represents (avgKeys nu (Experiment.original D))`, `hu`, and `full`. |
| 7 | `z : Option T.B → Slot (Q - 2)`, `idle : (z none).service = none`, `paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four` | **Framework and `Four` supplied** on the same worker branch (`a226a2d372`): `padding = ⟨0, 255#512⟩` & `padding_unframed` (`Uniform2752ReaderTicket.lean`), `priced` & `priced_safe` (`Uniform2752ReaderService.lean`), total guarded `policy`, `Panel.channels`/`timed`/`specializes` (`Uniform2752ReaderPanel.lean`), and `ServiceTag.clocked` + `ServiceTag.clocked_four` (`Uniform2752ReaderReplay.lean:104, 130`), which discharges `s.Four` from `padding_unframed`, while `(z none).service := none` discharges `idle` by `rfl`. | **Open (R6):** Instantiate `z` at the concrete physical `Scan` input (`input.oth = pure false`), the concrete 2,752 `Panel` (matching the four-family `schema (Δω ω)` of R7), and the concrete packet `Classifier` `cls` (together with `mark_of_bound` incidence bounds `incidence b.target ≤ ofReal b.rate.hit` so `guarded` keeps the physical output marks active). |
| 8a | `{Ω : Type}`, `[Fintype Ω]`, `[Nonempty Ω]`, `Usable`, `b.count : \|{¬Usable}\| = lostMass F T * \|Ω\|` | `lostMass`, `lost_nn`, `lost_small` (`lostMass F T ≤ 1/2^160`), and `grid_normalize` (using `[Nonempty Ω]` so `0 < Fintype.card Ω`) proved on `a226a2d372` (`Uniform2752ReaderTags.lean`, `Uniform2752ReaderGridTop.lean`). | **Open (R8 / R10):** Construct the common-denominator replicated exterior space `Ω` (`[Fintype Ω]`, `[Nonempty Ω]`) with `H²` pair completions ([ReaderGuards2752 §2](ReaderGuards2752.md)) from `T` and prove `b.count`. |
| 8b | `b.source : castQ (gridMean (fee + ind η)) ≤ ∑ b, castQ (T.w b) * restAt F T Q z hu b` | `ServiceTag.value_split`, `ServiceTag.replay`, `Panel.specializes`, and `Specializes.synchronize` (`4 + i ↔ i` suffix synchronization and terminal core replay) proved on `a226a2d372` (`Uniform2752ReaderReplay.lean`, `Uniform2752ReaderPanel.lean`, `Uniform2752ReaderTicket.lean`). | **Open (R6 / R8 / R10):** Prove the measure-bridge inequality identifying the replicated-grid mean `gridMean (fee + ind η)` (extended by `0` off `Usable`) with the `(T.w b)`-weighted expectation `restAt` of `s.restReward` on `Panel.schemaAt`. |
| 8c | `b.path` (sum-form player-path inequality on `Ω × Fin (2^128) × Fin (2^128)` at `N = Q - 6`, `ε = lostMass F T`) | **Algebraic reduction on `main`:** `Seed.installedPath2752_gates` (`src/ReaderGrid2752.lean:150` on `main`, with `launchDelta (lostMass F T) = 1/2^1500 + 3115008 * 2^40 * floorQ * lostMass F T` by `rfl`!) produces the **exact** conclusion type of `b.path` at `N := Q - 6`, `T := fee`, `ε := lostMass F T`. Further reductions on worker branches: `coupledFour2752_place` (`eb0f836049`), `signal_of_parts` (`b4034c14c7`), `deleted_T0` / `physMid_hit` (`eb0f836049`). | **Open (R7, R9, R10, F, G):** Supply the physical R7 gate (`Δω`, `G` with `Place` and record invariants `AllSites, VarSel, FixedIn, ValOut, UniqueM, PhysLive, RecShape, UpShape`), the R9 sign/verification/residual witnesses (`lastWriter`, `fits`, `hIL`, `so` consuming call floors **G** = `380724` and **F** = `3217187`, `bytes`/`issueLog`/`hη`, and `hIb, hKb, hLb`), and the R10 hit-count, live-fee, and pointwise policy-budget bounds (`hD0, hM, hA, hJ, d0..j0, eD, eM, eA, budget`). |
| 9 | `transfer : win a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean X)` | **Deletion + key-installation transfer supplied** on `a226a2d372`: `Retained.retained_win` (`src/Uniform2752ReaderRetained.lean:114`) proves `win a Q ≤ ofReal floorQ + ofReal biasFactor * installed images2752 a Q D σ sites` (`FAILURE = castQ floorQ` by `failure_floor`; `sites` and `ok` already hold from `book_sub` and `domain_sub` on `main`), and `Coupled.exchange_mixture` (`src/Uniform2752ReaderExchange.lean:46`) proves fibrewise adaptive-exchange sum invariance. Completeness reduction `images2752_complete` is on `main` (`src/SecurityClose2752.lean:17`; `completeness_off_lost` on `e1b36d577e`). | **Open (C, R1, R8):** (i) Inhabit `images2752.Completeness` (**C**, via **K, S, A**); (ii) prove `covers : ∀ sk, footprint (liftM (images2752.everyMessageSucceeds sk)) ⊆ D` (**R1**); (iii) prove the destination marginal bound `installed images2752 a Q D σ sites ≤ castQ (gridMean X)` connecting the exchange destination on `Ω × Fin (2^128) × Fin (2^128)` to `installedDraw (trialStep …)` (**R8**). |

*(Already closed inside `preparedReader` with no further work: **R11** and **R**, including `prepared_comparison`, `source_average`, `grid_normalize`, and the scalar absorption `scalar_top : floorQ + biasFactor * debit (Q - 6) ε ≤ biasFactor * credit ε` checked by `decide +kernel` in `src/Uniform2752ReaderTop.lean:27`.)*

---

### 2.2 Concrete closed satisfying instance and non-triviality

All 28 binders of `preparedReader` are jointly satisfiable with strictly positive
charges (`0 < gridMean X`, `0 < restAt`, `0 < expectedValue … amount`) and zero
degenerate or empty domains:

* Take `a₀ : ShrincsGolf.Adversary images2752.sizes := fun _ => pure none`
  (gives up without submitting a forgery, so `win a₀ Q = 0` by
  `src/ShrincsGolf/Security.lean:95`), `Q := 380724` (`low : 380724 ≤ 380724`,
  `hi : 380722 ≤ 2^127`), and `D := runDomain2752 a₀` (`domain := Subset.rfl`).
* Because `Bank.book ⊆ runDomain2752 a₀` (`book_sub`,
  `src/Uniform2752RunDomain.lean:40`) contains all `2^512` one-block queries,
  every block `J` of `layoutDeep D` (`top`, `suffix`, `branch`, `leaf`) contains
  its `2^256` distinct one-block judge-draw queries `OfferClass.packet l leaf parent x`
  as `x : Fin 4 → BitVec 64` varies (`src/Uniform2752OfferClass.lean:45`), so
  `|J| ≥ 2^256` and `sp : DrawSplit J` (`J ≃ Fin (|J| - 2^256) ⊕ Fin (2^256)`)
  is inhabited on every block.
* Set `Ut, Us, Ub` with `E := Unit`, `enabled := fun _ _ => False`,
  `e := fun _ _ => ()`, `zeros := fun _ => ∅` (`UpperRow.W = False`), and `Uo`
  with `T := Unit`, `N := Unit`, `t := fun _ _ => ()`, `nb := fun _ _ => ()`,
  `exitOne := fun _ _ => True` (`OwnerRow.W = False`). Then `ft, fs, fb, fo`
  hold with `short := fun _ => False` (`pr = 0 ≤ Rates.loss ℓ`,
  `pairs := fun _ _ => Fin.castLEEmb (offers_lt ℓ).le`, `carry := ⟨0, _⟩`, and
  `issue` immediate from `∉ ∅` / `trivial`), and every key `k` is `usable` and
  `strong`.
* Set `rows := rowsPremise_any D Ut Us Ub Uo` (`c765509ffd`).
* Let `K₀ := RawTable × Experiment.Seed D` (`[Fintype K₀]`), `Z := K₀`, `p z`
  the rational point mass of `λ := avgKeys nu (Experiment.original D)` at `z`,
  `key := id` (`rep` holds), `B := {k : K₀ // 0 < p k}`, `w b := p b.1`,
  `tagKey b := b.1`, `live k := 0 < p k`. Since every key is usable, `hu` and
  `full` hold and `lostMass F T = 0` (`∑ b, T.w b = 1` by `tag_total`).
* Let `inp₀ : Wide.Scan2754P.Input point2752` have `inp₀.oth = pure false`
  (`other : 0 ≤ ofReal Alt131.c`). Set `z none := ⟨inp₀, rfl, none⟩` (`idle` by
  `rfl`), and for `some b` set
  `(z (some b)).service := some (ServiceTag.clocked padding x₀ cls₀ (reads padding (Raw.done true) 1) safe₀ base₀ (fun _ _ _ => some 0#256))`
  with `I := Empty`, `cls₀ := fun _ _ _ _ => ⟨0, false, fun _ => False⟩`. Then
  `paid` holds by `ServiceTag.clocked_four padding_unframed …`: the tree
  `reads padding (reads padding (Raw.done true) 1) 4` performs `5` asks at
  `padding = ⟨0, 255#512⟩`, charging `4 * floorQ` on steps `0..3` (`Four`) and
  `restAt F T Q z hu b = castQ floorQ > 0` on suffix step `4 < 380722 = Q - 2`.
* Set `Ω := Unit` (`[Fintype Unit]`, `[Nonempty Unit]`),
  `Usable := fun _ => True`, `X := fun _ _ _ => floorQ` (`gridMean X = floorQ > 0`),
  `fee := fun _ _ _ => floorQ`, and `η := fun _ _ _ => False`:
  * `b.count`: `(0 : ℚ) = 0 * 1`;
  * `b.source`: `castQ floorQ ≤ (∑ b, castQ (T.w b)) * castQ floorQ = castQ floorQ`;
  * `b.path`: `2^256 * floorQ ≤ 0 + 2^256 * floorQ + 2^256 * (1/2^1500) + 2^256 * (6 * 380718 * floorQ^2)`;
  * `transfer`: `win a₀ 380724 = 0 ≤ FAILURE + castQ biasFactor * castQ floorQ`.
* On the resulting `r := preparedReader … : Reader2752 a₀ 380724`,
  `expectedValue λ r.amount = castQ (5 * floorQ) > 0`, confirming both `r.cmp`
  and `r.top` are non-trivially inhabited.

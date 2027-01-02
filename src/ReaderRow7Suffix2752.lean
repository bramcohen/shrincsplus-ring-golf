import ReaderInstalledSuffixBill2752

/-! # `R.13.3` Row-7 Counted-Fee & Visible-Mark Suffix Reduction (`ReaderRow7Suffix2752`)

Transcribes the row-7 priced-desk reduction (`docs/reduction/ReaderDeskCases2752.md` #602,
`docs/reduction/ReaderSuffixBillAudit2752.md` §3.1) into `PhysicalTag.covers` and
`ReaderInstalledSuffixBill2752.remainingReaderHypotheses_of_winner`, discharging all four
`R.13.3` suffix obligations (`h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`)
while preserving `LiveFees.installedFee` and `LiveFees.installed_budget` unchanged:

1. `liveKind_fee_le_floorQ` & `rowFee_r6Row_le_card_floorQ`: every classified `LiveKind`
   step has `(actionTable2752 k.row).k = 1` and `(actionTable2752 k.row).fee ≤ floorQ`, so
   `rowFee (r6Row B GD ω) (Q - 6) ≤ |J_r6 ω| * floorQ`.
2. `row7_covers`: for any uniform row-7 priced desk (`bid es r = ⟨7, true, (· ∈ L es r)⟩`),
   every suffix step has `usesAt ≤ 1` (`usesAt - 1 = 0`, discharging `link`/`saved`/`once`
   via `Fin.elim0`), `rateSum ≥ |row7FeeSet| * floorQ`, and row-7 capacity
   `|L es r| ≤ 2^256 * physicalCap 7` plus visible-key membership discharges `s.marked g u`.
3. `usable_tag_of_fresh_some` & `η_off_of_usable`: discharge `h_usable_tag` and `h_η_off`
   from `∀ e, V.fresh' e = true → (V.tagRow_fresh e).isSome` and `¬ V.B.usable → ¬ η_ev`.
4. `remainingReaderHypotheses_of_row7_winner`: assembles `RemainingReaderHypotheses` from
   the reduced step-count and visible-mark obligations.
-/

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs gridRow)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open _root_.Uniform2752.Reader.ConcreteKernel (matchedPerm2752 matchedPerm2752_spec oldEligible)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp LiveKind rowFee ind h2_2752 h3_2752 Form GridData)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Machine Installed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
attribute [local irreducible] frame

/-! ### 1. Upper bound on `LiveFees.r6Row` by `|J_r6| * floorQ` -/

theorem liveKind_ticks_eq_one (k : LiveKind) : (actionTable2752 k.row).k = 1 := by
  cases k <;> decide +kernel

theorem liveKind_fee_le_floorQ (k : LiveKind) :
    (actionTable2752 k.row).fee ≤ floorQ := by
  have h := (actionTable2752_valid k.row).2.1
  rw [liveKind_ticks_eq_one k, Nat.cast_one, one_mul] at h
  exact h

theorem row0_fee_eq_zero : (actionTable2752 0).fee = 0 := by decide +kernel
theorem row6_fee_eq_floorQ : (actionTable2752 6).fee = floorQ := by decide +kernel
theorem row7_fee_eq_floorQ : (actionTable2752 7).fee = floorQ := by decide +kernel
theorem row11_fee_eq_zero : (actionTable2752 11).fee = 0 := by decide +kernel

theorem row0_ticks_eq_one : (actionTable2752 0).k = 1 := by decide +kernel
theorem row6_ticks_eq_one : (actionTable2752 6).k = 1 := by decide +kernel
theorem row7_ticks_eq_one : (actionTable2752 7).k = 1 := by decide +kernel
theorem row11_ticks_eq_zero : (actionTable2752 11).k = 0 := by decide +kernel

/-- The set of suffix indices classified into a charged `LiveKind` by `r6Kind`. -/
def r6ActiveSet {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω}) (ω : {ω : Ω // B.usable ω}) :
    Finset ℕ :=
  (Finset.range (Q - 6)).filter (fun n => (LiveFees.r6Kind B GD ω n).isSome)

/-- `rowFee (r6Row B GD ω) (Q - 6) ≤ |r6ActiveSet B GD ω| * floorQ`. Unconditional. -/
theorem rowFee_r6Row_le_card_floorQ {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω}) (ω : {ω : Ω // B.usable ω}) :
    rowFee (LiveFees.r6Row B GD ω) (Q - 6) ≤
      ((r6ActiveSet B GD ω).card : ℚ) * floorQ := by
  unfold rowFee r6ActiveSet
  have hcard :
      (((Finset.range (Q - 6)).filter (fun n => (LiveFees.r6Kind B GD ω n).isSome)).card : ℚ) *
        floorQ =
      ∑ n ∈ Finset.range (Q - 6),
        if (LiveFees.r6Kind B GD ω n).isSome then floorQ else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  refine Finset.sum_le_sum fun n _ => ?_
  unfold LiveFees.r6Row
  cases hk : LiveFees.r6Kind B GD ω n with
  | none =>
      simp [row0_fee_eq_zero]
  | some k =>
      simp only [Option.isSome_some, ↓reduceIte]
      exact liveKind_fee_le_floorQ k

/-! ### 2. Uniform Row-7 Priced Desk and `PhysicalTag.covers` -/

/-- A `Snapshot` pays `floorQ` under a uniform row-7 desk iff it is an unframed `ask r`
with `r = padding` or `cached r es = none`. -/
def isRow7FeeSnap {sz : Sizes} {K : Type} : Snapshot sz K → Prop
  | some ((.ask r _, es), _) =>
      (frame r).isSome = false ∧ (r = padding ∨ (cached r es).isSome = false)
  | _ => False

/-- A `Snapshot` invokes the desk's free row-7 bid iff it is an unframed non-padding
uncached non-`Form` `ask r`. -/
def isRow7FreeSnap {sz : Sizes} {K : Type} : Snapshot sz K → Prop
  | some ((.ask r _, es), _) =>
      (frame r).isSome = false ∧ r ≠ padding ∧ (cached r es).isSome = false ∧ ¬ Form r
  | _ => False

/-- The visible `(entries, query)` key seen by `Desk.bid` on a `Snapshot`. -/
def snapVisibleKey {sz : Sizes} {K : Type} : Snapshot (enlarged sz) K → List (Entry sz) × Query
  | some ((.ask r _, es), _) => ((Panel.strip es).map unpackEntry, r)
  | _ => ([], padding)

theorem row7_proposed_ticks_le_one {sz : Sizes}
    (desk : Desk sz) (L : List (Entry sz) → Query → Finset Answer)
    (hbid : ∀ es r, desk.bid es r = ⟨7, true, fun w => w ∈ L es r⟩)
    (s : Snapshot (enlarged sz) Empty) :
    (proposed padding (seedBid desk.quote) s).rate.k ≤ 1 := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · change (actionTable2752 11).k ≤ 1
    rw [row11_ticks_eq_zero]; omega
  cases t with
  | done | sign =>
      change (actionTable2752 0).k ≤ 1
      rw [row0_ticks_eq_one]
  | ask r k =>
      unfold proposed
      split_ifs with h1 h2 h3
      · change (actionTable2752 0).k ≤ 1; rw [row0_ticks_eq_one]
      · change (actionTable2752 6).k ≤ 1; rw [row6_ticks_eq_one]
      · change (actionTable2752 0).k ≤ 1; rw [row0_ticks_eq_one]
      · unfold seedBid
        split_ifs with hf
        · change (actionTable2752 6).k ≤ 1; rw [row6_ticks_eq_one]
        · unfold Desk.quote
          rw [hbid]
          change (actionTable2752 7).k ≤ 1; rw [row7_ticks_eq_one]

theorem row7_proposed_fee_eq {sz : Sizes}
    (desk : Desk sz) (L : List (Entry sz) → Query → Finset Answer)
    (hbid : ∀ es r, desk.bid es r = ⟨7, true, fun w => w ∈ L es r⟩)
    (s : Snapshot (enlarged sz) Empty) :
    (proposed padding (seedBid desk.quote) s).rate.fee =
      if isRow7FeeSnap s then floorQ else 0 := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · simp [isRow7FeeSnap, proposed, silentBid, Bid.rate, row11_fee_eq_zero]
  cases t with
  | done | sign =>
      simp [isRow7FeeSnap, proposed, silentBid, Bid.rate, row0_fee_eq_zero]
  | ask r k =>
      unfold proposed isRow7FeeSnap
      by_cases h1 : (frame r).isSome = true
      · simp [h1, silentBid, Bid.rate, row0_fee_eq_zero]
      · have h1f : (frame r).isSome = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : r = padding
        · simp [h1, h1f, h2, silentBid, Bid.rate, row6_fee_eq_floorQ]
        · by_cases h3 : (cached r es).isSome = true
          · simp [h1, h1f, h2, h3, silentBid, Bid.rate, row0_fee_eq_zero]
          · have h3f : (cached r es).isSome = false := Bool.eq_false_iff.mpr h3
            simp only [h1, h2, h3, ↓reduceIte, h1f, h3f, or_true, and_self]
            unfold seedBid
            split_ifs with hf
            · simp [silentBid, Bid.rate, row6_fee_eq_floorQ]
            · unfold Desk.quote
              rw [hbid]
              simp [Bid.rate, row7_fee_eq_floorQ]

theorem row7_proposed_row_eq {sz : Sizes}
    (desk : Desk sz) (L : List (Entry sz) → Query → Finset Answer)
    (hbid : ∀ es r, desk.bid es r = ⟨7, true, fun w => w ∈ L es r⟩)
    (s : Snapshot (enlarged sz) Empty) :
    (proposed padding (seedBid desk.quote) s).row =
      if isRow7FreeSnap s then 7 else if isRow7FeeSnap s then 6 else if s.isSome then 0 else 11 := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · simp [isRow7FreeSnap, isRow7FeeSnap, proposed, silentBid]
  cases t with
  | done | sign => simp [isRow7FreeSnap, isRow7FeeSnap, proposed, silentBid]
  | ask r k =>
    by_cases fr : (frame r).isSome = true
    · simp [isRow7FreeSnap, isRow7FeeSnap, proposed, silentBid, fr]
    have plain : (frame r).isSome = false := Bool.eq_false_iff.mpr fr
    by_cases pad : r = padding
    · simp [isRow7FreeSnap, isRow7FeeSnap, proposed, silentBid, fr, plain, pad]
    by_cases cachedAsk : (cached r es).isSome = true
    · simp [isRow7FreeSnap, isRow7FeeSnap, proposed, silentBid, fr, plain, pad, cachedAsk]
    have fresh : (cached r es).isSome = false := Bool.eq_false_iff.mpr cachedAsk
    by_cases form : Form r <;>
      simp [isRow7FreeSnap, isRow7FeeSnap, proposed, silentBid, fr, plain, pad, cachedAsk, fresh,
        form, seedBid, Desk.quote, hbid]

theorem row7_proposed_free_eq {sz : Sizes}
    (desk : Desk sz) (L : List (Entry sz) → Query → Finset Answer)
    (hbid : ∀ es r, desk.bid es r = ⟨7, true, fun w => w ∈ L es r⟩)
    (s : Snapshot (enlarged sz) Empty) (hfree : isRow7FreeSnap s) :
    proposed padding (seedBid desk.quote) s =
      ⟨7, true, fun w => w ∈ L (snapVisibleKey s).1 (snapVisibleKey s).2⟩ := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · exact False.elim hfree
  cases t with
  | done | sign => exact False.elim hfree
  | ask r k =>
      rcases hfree with ⟨h1f, h2, h3f, hf⟩
      have h1 : ¬ (frame r).isSome = true := by simp [h1f]
      have h3 : ¬ (cached r es).isSome = true := by simp [h3f]
      simp only [proposed, h1, h2, h3, ↓reduceIte, seedBid, hf, Desk.quote, snapVisibleKey]
      exact hbid ((Panel.strip es).map unpackEntry) r

/-- Suffix index set of fee-paying (`floorQ`) steps on `p.walkViews`. -/
def row7FeeSet {q : ℕ} (p : PhysicalTag images2752.sizes Empty)
    (a : ShrincsGolf.Adversary images2752.sizes) (g : Game Answer) (u : ReaderAtom q) :
    Finset (Fin (q - 4)) :=
  Finset.univ.filter fun j => isRow7FeeSnap (p.walkViews (machinePrograms images2752) a g u j)

/-- Suffix index set of free row-7 visible-key steps on `p.walkViews`. -/
def row7FreeSet {q : ℕ} (p : PhysicalTag images2752.sizes Empty)
    (a : ShrincsGolf.Adversary images2752.sizes) (g : Game Answer) (u : ReaderAtom q) :
    Finset (Fin (q - 4)) :=
  Finset.univ.filter fun j => isRow7FreeSnap (p.walkViews (machinePrograms images2752) a g u j)

/-- `PhysicalTag.covers` specialized to a uniform row-7 priced desk:
discharges `link`/`saved`/`once` unconditionally (`usesAt ≤ 1`), proves
`|row7FeeSet| * floorQ ≤ s.rateSum g u`, and proves `η → s.marked g u` from
visible-key membership in `L`. -/
theorem row7_covers {Z : Type} [Fintype Z] {D : Finset Query}
    {T : Tags (RawTable × Experiment.Seed D) Z}
    (proj : TagLeafProjection T.B)
    (L : T.B → List (Entry images2752.sizes) → Query → Finset Answer)
    (hbid : ∀ b es r, (proj.desk b).bid es r = ⟨7, true, fun w => w ∈ L b es r⟩)
    (hcap : ∀ b es r, ((L b es r).card : ℚ) ≤ 2 ^ 256 * physicalCap 7)
    (a : ShrincsGolf.Adversary images2752.sizes) {q : ℕ} (hq : 4 ≤ q)
    (b : T.B) (g : Game Answer) (u : ReaderAtom q)
    (η : Prop)
    (hmark : η → signal g ((proj.panels D T b).tag (machinePrograms images2752) a q |>.terminalCore g u) ∨
      ∃ j ∈ row7FreeSet (proj.panels D T b) a g u,
        let key := snapVisibleKey ((proj.panels D T b).walkViews (machinePrograms images2752) a g u j)
        u.2.2 (Suffix.idx j) ∈ L b key.1 key.2) :
    (η → ((proj.panels D T b).tag (machinePrograms images2752) a q).marked g u) ∧
      ((row7FeeSet (proj.panels D T b) a g u).card : ℚ) * floorQ ≤
        ((proj.panels D T b).tag (machinePrograms images2752) a q).rateSum g u := by
  let p := proj.panels D T b
  let pg := machinePrograms images2752
  let c := seedBid (proj.desk b).quote
  have huses : ∀ n : ℕ, p.usesAt pg a g u c n - 1 = 0 := by
    intro n
    unfold PhysicalTag.usesAt ticksAt
    split_ifs with hn
    · have hle := row7_proposed_ticks_le_one (proj.desk b) (L b) (hbid b) (p.walkViews pg a g u ⟨n, hn⟩)
      omega
    · rfl
  have hlink : ∀ i, Fin (p.usesAt pg a g u c i - 1) → ℕ :=
    fun i t => Fin.elim0 (huses i ▸ t)
  have hsaved : ∀ i < q - 4, ∀ t, hlink i t < i ∧ p.usesAt pg a g u c (hlink i t) = 0 :=
    fun i _ t => Fin.elim0 (huses i ▸ t)
  have honce : ∀ i < q - 4, ∀ j < q - 4, ∀ t v, hlink i t = hlink j v → i = j ∧ t.val = v.val :=
    fun i _ _ _ t => Fin.elim0 (huses i ▸ t)
  have hcost : ((row7FeeSet p a g u).card : ℚ) * floorQ ≤
      ∑ j : Fin (q - 4), (p.offerAt pg a g u c j).rate.fee := by
    have hsum : ∑ j : Fin (q - 4), (p.offerAt pg a g u c j).rate.fee =
        ((row7FeeSet p a g u).card : ℚ) * floorQ := by
      unfold PhysicalTag.offerAt row7FeeSet
      simp only [row7_proposed_fee_eq (proj.desk b) (L b) (hbid b)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact hsum.ge
  have hev : η → signal g ((p.tag pg a q).terminalCore g u) ∨
      ∃ j : Fin (q - 4), let bd := p.offerAt pg a g u c j
        ((Finset.univ.filter bd.target).card : ℚ) ≤ 2 ^ 256 * physicalCap bd.row ∧
        bd.target (u.2.2 (Suffix.idx j)) := by
    intro hη
    rcases hmark hη with hsig | ⟨j, hj, hmem⟩
    · exact Or.inl hsig
    · refine Or.inr ⟨j, ?_⟩
      have hfree : isRow7FreeSnap (p.walkViews pg a g u j) := (Finset.mem_filter.mp hj).2
      have hoff : p.offerAt pg a g u c j =
          ⟨7, true, fun w => w ∈ L b (snapVisibleKey (p.walkViews pg a g u j)).1
            (snapVisibleKey (p.walkViews pg a g u j)).2⟩ :=
        row7_proposed_free_eq (proj.desk b) (L b) (hbid b) _ hfree
      dsimp only []
      rw [hoff]
      refine ⟨?_, hmem⟩
      have hfilt : Finset.univ.filter (fun w : Answer =>
          w ∈ L b (snapVisibleKey (p.walkViews pg a g u j)).1
            (snapVisibleKey (p.walkViews pg a g u j)).2) =
          L b (snapVisibleKey (p.walkViews pg a g u j)).1
            (snapVisibleKey (p.walkViews pg a g u j)).2 := by
        ext w; simp
      rw [hfilt]
      exact hcap b _ _
  exact p.covers pg a g u c hq (panels_cls D T proj.leaf b) hlink hsaved honce η
    (((row7FeeSet p a g u).card : ℚ) * floorQ) hcost hev

/-! ### 3. Discharging `h_usable_tag` and `h_η_off` -/

/-- Converse of `idle_of_perm`: if `tagRow_fresh` is non-`none` on every `fresh' = true` row,
then `gridTag = none` implies `¬ usable`. -/
theorem usable_tag_of_fresh_some
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (h_fresh_some : ∀ e, S.fresh' e = true → (S.tagRow_fresh e).isSome = true)
    (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) :
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none → ¬ S.B.usable i.1 := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  intro hnone hu
  have hspec := (matchedPerm2752_spec (ConcretePopulationSpec.F a Q input)
    (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q) (Fin S.dk.N)
    S.fresh' S.same' (gridRow (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q) Q
      (Fin S.dk.N) S.P i.1)).2
  have hfr : S.fresh' (matchedPerm2752 (ConcretePopulationSpec.F a Q input)
      (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q) (Fin S.dk.N)
      S.fresh' S.same' (gridRow (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q) Q
        (Fin S.dk.N) S.P i.1)) = true := by
    rw [hspec, oldEligible, decide_eq_true_eq]
    exact hu
  have hsome := h_fresh_some _ hfr
  change S.tagRow_fresh (matchedPerm2752 _ _ _ _ _ S.fresh' S.same'
    (gridRow _ _ _ _ _ S.P i.1)) = none at hnone
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

theorem η_off_of_usable
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (η_ev : S.P.space (Q - 6) → Half → Half → Prop)
    (h_fresh_some : ∀ e, S.fresh' e = true → (S.tagRow_fresh e).isSome = true)
    (h_η_usable : ∀ ω a' s', ¬ S.B.usable ω → ¬ η_ev ω a' s')
    (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) :
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none →
      ¬ η_ev i.1 i.2.1 i.2.2 :=
  fun hnone => h_η_usable i.1 i.2.1 i.2.2 (usable_tag_of_fresh_some S h_fresh_some i hnone)

/-! ### 4. Full `R.13.3` Assembly on the Uniform Row-7 Desk -/

/-- Discharges all four `R.13.3` suffix obligations (`h_usable_tag`, `h_η_off`,
`h_suffix_fee`, `h_suffix_hit`) in `remainingReaderHypotheses_of_winner` from a uniform
row-7 priced desk (`hbid`, `hcap`), non-`none` fresh tags (`h_fresh_some`), usable-gated
`η_ev` (`h_η_usable`), step-count dominance (`h_step_count`), and visible-key mark
coverage (`h_vis_mark`). -/
def remainingReaderHypotheses_of_row7_winner
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (f : OwnerInputs (Member (ConcretePopulationSpec.F a Q input)
      (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; orderedData S.d (offerInputs input f) = S.d)
    (upper_basis :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      Physical.UpperBasis (PoolReadout.Basis a (Replicas V.rows Q (sites a Q))))
    (h_upper_rows :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      UpperRows V.rows Q (sites a Q) V.back (fun z => (V.readout.index z).1) upper_basis)
    (famD :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      FibreHitFamily (LiveFees.installedH0 V.B GD)
        (fun ω _ _ => ∃ hu : V.B.usable ω, ∃ i < Q - 6,
          HitDQ (GD.Δ ⟨ω, hu⟩) (V.B.labels ⟨ω, hu⟩) (V.B.tree ⟨ω, hu⟩) (V.B.suffix ⟨ω, hu⟩)
            (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i))
    (famM :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      MiddleFibreFamily V.B (LiveFees.installedZ V.B GD))
    (famA :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      FibreHitFamily (LiveFees.installedHu V.B GD)
        (fun ω _ _ => ∃ hu : V.B.usable ω, ∃ i < Q - 6,
          HitUp (GD.Δ ⟨ω, hu⟩) (V.B.labels ⟨ω, hu⟩) (V.B.tree ⟨ω, hu⟩) (V.B.suffix ⟨ω, hu⟩)
            (GD.U ⟨ω, hu⟩) i))
    (η_ev : (S.winnerSpec f ordered).P.space (Q - 6) → Half → Half → Prop)
    (L_ev : (S.winnerSpec f ordered).P.space (Q - 6) → Half → Half → Prop)
    (L : (ConcretePopulationSpec.tg a Q input sel).T.B →
      List (Entry images2752.sizes) → Query → Finset Answer)
    (hbid : ∀ b es r, (proj.desk b).bid es r = ⟨7, true, fun w => w ∈ L b es r⟩)
    (hcap : ∀ b es r, ((L b es r).card : ℚ) ≤ 2 ^ 256 * physicalCap 7)
    (h_fresh_some : ∀ e, (S.winnerSpec f ordered).fresh' e = true →
      ((S.winnerSpec f ordered).tagRow_fresh e).isSome = true)
    (h_η_usable : ∀ ω a' s', ¬ (S.winnerSpec f ordered).B.usable ω → ¬ η_ev ω a' s')
    (h_step_count : ∀ b₀ b (i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6)))
        (hu : (S.winnerSpec f ordered).B.usable i.1),
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      let D := domain a Q
      let tg := ConcretePopulationSpec.tg a Q input sel
      let F := ConcretePopulationSpec.F a Q input
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ _ a D Q (Fin V.dk.N) V.P V.obsHead i
      gridTag _ _ a D Q (Fin V.dk.N) V.P V.tagRow i = some b →
        (r6ActiveSet V.B GD ⟨i.1, hu⟩).card ≤
          (row7FeeSet (proj.panels D tg.T b) a g u).card)
    (h_vis_mark : ∀ b₀ b (i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6))),
      let V := S.winnerSpec f ordered
      let D := domain a Q
      let tg := ConcretePopulationSpec.tg a Q input sel
      let F := ConcretePopulationSpec.F a Q input
      let p := proj.panels D tg.T b
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ _ a D Q (Fin V.dk.N) V.P V.obsHead i
      gridTag _ _ a D Q (Fin V.dk.N) V.P V.tagRow i = some b →
        η_ev i.1 i.2.1 i.2.2 →
          signal g ((p.tag (machinePrograms images2752) a (Q - 2)).terminalCore g u) ∨
            ∃ j ∈ row7FreeSet p a g u,
              let key := snapVisibleKey (p.walkViews (machinePrograms images2752) a g u j)
              u.2.2 (Suffix.idx j) ∈ L b key.1 key.2)
    (h_machine : ∀ (ω : {ω // (S.winnerSpec f ordered).B.usable ω}) a' s',
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let w := runTrial V.rows Q (sites a Q) V.back (trials a Q) (ω.1, a', s')
      let pg := machinePrograms images2752
      let h := gridDestP V.B.layer V.B.suffix V.B.tree V.B.labels V.B.gate ω a' s'
      let p := gridServiceP V.B.layer V.B.suffix ω
      let t := V.B.tree ω
      let x := V.B.labels ω
      w.Keep →
        ¬ IGen (key a' s') p t x (Q - 6) →
        (¬ ∃ j < Q - 6, gridIEP V.B.layer V.B.suffix V.B.tree V.B.labels V.B.gate ω a' s' j) →
        (∀ i ≤ Q - 6, real pg (key a' s') h p t i = Run p t x i) →
        ¬ (w.I ∨ L_ev ω.1 a' s') → ¬ η_ev ω.1 a' s' →
        let es := (Run p t x (Q - 6)).1.2
        ∃ (xs : List Answer) (y : Answer) m pk (d : Decoded h m) need log g r T,
          Machine pg (key a' s') h m pk d es need log ∧
          Nonempty (Installed pg (key a' s') h m d es need point2752 xs y (η_ev ω.1 a' s') g r T))
    (UsE : Rows (tagInputs2752 (domain a Q)
        (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
        (paidBase (bank a Q) input) sel).T
      a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N) × Tables (domain a Q) → Prop)
    (hUsE : ∀ e d, (S.winnerSpec f ordered).B.usable (e.1, e.2, d) → UsE e)
    (hL_off : ∀ ω a' s', ¬ (S.winnerSpec f ordered).B.usable ω → ¬ L_ev ω a' s')
    (Nonterm : {e // UsE e} → Half → Half → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (PairEv : {e // UsE e} → Half → Half → Fin (Q - 6) → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (hcovL : ∀ (e : {e // UsE e}) a' s' d, L_ev (e.1.1, e.1.2, d) a' s' →
      (∃ i, Nonterm e a' s' i d) ∨ ∃ v u : Fin (Q - 6), v < u ∧ PairEv e a' s' v u d)
    (hntL : ∀ (e : {e // UsE e}) a' s' (i : Fin (Q - 6)),
      (∑ d : Tp (Q - 6), ind (Nonterm e a' s' i d)) ≤ floorQ ^ 2 * (Fintype.card (Tp (Q - 6)) : ℚ))
    (hpairL : ∀ (e : {e // UsE e}) a' s' (v u : Fin (Q - 6)), v < u →
      (∑ d : Tp (Q - 6), ind (PairEv e a' s' v u d)) ≤
        floorQ ^ 2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp (Q - 6)) : ℚ)) :
    RemainingReaderHypotheses a Q input sel proj (S.winnerSpec f ordered) :=
  remainingReaderHypotheses_of_winner (low := low) (hi := hi) S f ordered
    upper_basis h_upper_rows famD famM famA η_ev L_ev
    (usable_tag_of_fresh_some (S.winnerSpec f ordered) h_fresh_some)
    (η_off_of_usable (S.winnerSpec f ordered) η_ev h_fresh_some h_η_usable)
    (fun b₀ b i hu htag => by
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      let D := domain a Q
      let tg := ConcretePopulationSpec.tg a Q input sel
      let F := ConcretePopulationSpec.F a Q input
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ _ a D Q (Fin V.dk.N) V.P V.obsHead i
      have hcov := (row7_covers proj L hbid hcap a (by omega : 4 ≤ Q - 2) b g u
        (η_ev i.1 i.2.1 i.2.2) (h_vis_mark b₀ b i htag)).2
      have hcnt : ((r6ActiveSet V.B GD ⟨i.1, hu⟩).card : ℚ) ≤
          ((row7FeeSet (proj.panels D tg.T b) a g u).card : ℚ) :=
        Nat.cast_le.mpr (h_step_count b₀ b i hu htag)
      have hfl : (0 : ℚ) ≤ floorQ := by unfold floorQ; positivity
      exact (rowFee_r6Row_le_card_floorQ V.B GD ⟨i.1, hu⟩).trans
        ((mul_le_mul_of_nonneg_right hcnt hfl).trans hcov))
    (fun b₀ b i htag hηi => by
      let V := S.winnerSpec f ordered
      let D := domain a Q
      let tg := ConcretePopulationSpec.tg a Q input sel
      let F := ConcretePopulationSpec.F a Q input
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ _ a D Q (Fin V.dk.N) V.P V.obsHead i
      exact (row7_covers proj L hbid hcap a (by omega : 4 ≤ Q - 2) b g u
        (η_ev i.1 i.2.1 i.2.2) (h_vis_mark b₀ b i htag)).1 hηi)
    h_machine UsE hUsE hL_off Nonterm PairEv hcovL hntL hpairL

#print axioms liveKind_ticks_eq_one
#print axioms liveKind_fee_le_floorQ
#print axioms rowFee_r6Row_le_card_floorQ
#print axioms row7_proposed_ticks_le_one
#print axioms row7_proposed_fee_eq
#print axioms row7_proposed_row_eq
#print axioms row7_proposed_free_eq
#print axioms row7_covers
#print axioms usable_tag_of_fresh_some
#print axioms η_off_of_usable
#print axioms remainingReaderHypotheses_of_row7_winner

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

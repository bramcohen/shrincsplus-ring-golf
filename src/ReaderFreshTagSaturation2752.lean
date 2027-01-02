import ReaderConcretePopulation2752

/-! The normalized tagged-row mass exhausts the fresh part of the installed rows. -/
namespace Uniform2752.Reader.ConcretePopulation

open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves)
open _root_.Uniform2752.Reader.KernelMatch (oldEligible matchedPerm2752 matchedPerm2752_spec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (slots)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open scoped Classical ENNReal BigOperators

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000

private theorem castQ_sum_nonneg {J : Type} [Fintype J] (f : J → ℚ)
    (nn : ∀ j, 0 ≤ f j) : castQ (∑ j, f j) = ∑ j, castQ (f j) := by
  unfold castQ
  rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => Rat.cast_nonneg.mpr (nn j))]

private theorem castQ_inj_nonneg {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : castQ x = castQ y) : x = y := by
  have h := congrArg ENNReal.toReal eq
  unfold castQ at h
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hx),
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hy)] at h
  exact Rat.cast_injective (α := ℝ) h

private theorem probability_sum {X : Type} [Fintype X] (p : ProbComp X) :
    ∑ x, Pr[= x | p] = 1 := by
  have h := ev_const p (1 : ℝ≥0∞)
  rw [expectedValue_def, tsum_fintype] at h
  simpa only [mul_one] using h

private theorem tag_card_mass {E B O : Type} [Fintype E] [Fintype B] [Fintype O]
    (tag : E → Option B) (head : E → O) (weight : B → ℚ)
    (law : B → O → ℝ≥0∞) (nn : ∀ b, 0 ≤ weight b)
    (one : ∀ b, ∑ o, law b o = 1)
    (count : ∀ b o, castQ (((univ.filter fun e => tag e = some b ∧ head e = o).card : ℚ) /
      Fintype.card E) = castQ (weight b) * law b o) :
    ((univ.filter fun e => (tag e).isSome = true).card : ℚ) / Fintype.card E =
      ∑ b, weight b := by
  have tag_mass (b : B) :
      ((univ.filter fun e => tag e = some b).card : ℚ) / Fintype.card E = weight b := by
    let fiber := fun o : O => univ.filter fun e => tag e = some b ∧ head e = o
    have card_eq : (univ.filter fun e => tag e = some b).card = ∑ o, (fiber o).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := head) (t := univ) (fun _ _ => mem_univ _)] <;>
        simp only [fiber, filter_filter, and_comm]
    apply castQ_inj_nonneg (by positivity) (nn b)
    rw [card_eq, Nat.cast_sum, sum_div]
    rw [castQ_sum_nonneg (fun o => ((fiber o).card : ℚ) / Fintype.card E)
      (fun _ => by positivity)]
    simp only [fiber, count]
    rw [← mul_sum, one, mul_one]
  let present := univ.filter fun e => (tag e).isSome = true
  have none_empty : present.filter (fun e => tag e = none) = ∅ := by
    ext e
    simp only [mem_empty, iff_false]
    intro he
    have tag_some : (tag e).isSome = true := (mem_filter.mp (mem_filter.mp he).1).2
    simp [(mem_filter.mp he).2] at tag_some
  have some_filter (b : B) :
      present.filter (fun e => tag e = some b) = univ.filter (fun e => tag e = some b) := by
    ext e
    simp +contextual [present]
  have card_eq : present.card = ∑ b : B, (univ.filter fun e => tag e = some b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _),
      Fintype.sum_option, none_empty, card_empty, zero_add]
    simp only [some_filter]
  change (present.card : ℚ) / Fintype.card E = _
  rw [card_eq, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun b _ => tag_mass b

namespace ConcretePopulationSpec

variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
  {input : Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2.LiveLeaf
    (fun k => usable (F a Q input k)) → _root_.Uniform2752.Reader.Prep.Draw}
  {panels : (tg a Q input sel).T.B → PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)

theorem fresh_some_of_rowCount :
    ∀ e, S.fresh' e = true → (S.tagRow_fresh e).isSome = true := by
  let T := (tg a Q input sel).T
  let D := domain a Q
  let R := Fin S.dk.N
  let E := Rows T a D R
  let fail := F a Q input
  let old := eligible fail T a D R
  let fresh := fun e : E => S.fresh' e = true
  letI : Nonempty R := S.neFin
  letI : Nonempty (Pool a D R) := pool_nonempty a D R
  have rep := (tg a Q input sel).rep_tags
  letI : Nonempty (Tickets T.p) := tickets_pos T.p T.p_nn (leaves_one T rep)
  letI : Nonempty E := by
    change Nonempty (Tickets T.p × Pool a D R)
    infer_instance
  have size_pos : 0 < (Fintype.card E : ℚ) := by
    exact_mod_cast (Fintype.card_pos (α := E))
  have total_weight : ∑ b, T.w b = 1 - lostMass fail T :=
    tag_total fail T rep (tg a Q input sel).hu (tg a Q input sel).full
  let π := matchedPerm2752 fail T a D R S.fresh' S.same'
  have transport : {e : E // old e} ≃ {e : E // fresh e} :=
    π.subtypeEquiv (fun e => by
      change eligible fail T a D R e ↔ S.fresh' (π e) = true
      rw [(matchedPerm2752_spec fail T a D R S.fresh' S.same' e).2,
        oldEligible, decide_eq_true_eq])
  have eq_card : (univ.filter fresh).card = (univ.filter old).card := by
    simpa only [Fintype.card_subtype] using (Fintype.card_congr transport).symm
  have dead : ((univ.filter fun e : E => ¬ old e).card : ℚ) =
      lostMass fail T * Fintype.card E := by
    have h := countDead (E := Pool a D R) T.p T.p_nn (leaves_one T rep)
      (fun z => usable (fail (T.key z)))
    simpa only [Fintype.card_subtype] using h
  have old_mass : ((univ.filter old).card : ℚ) / Fintype.card E = 1 - lostMass fail T := by
    have split : ((univ.filter old).card : ℚ) +
        ((univ.filter fun e : E => ¬ old e).card : ℚ) = Fintype.card E := by
      exact_mod_cast (show (univ.filter old).card +
          (univ.filter fun e : E => ¬ old e).card = Fintype.card E by
        rw [card_filter_add_card_filter_not, card_univ])
    rw [dead] at split
    apply (div_eq_iff size_pos.ne').mpr
    rw [sub_mul, one_mul]
    exact eq_sub_of_add_eq split
  let starts (b : T.B) : ProbComp Starts :=
    tab (fun _ : Message =>
      (config (gameAt fail T Q (slots T a Q panels b) (tg a Q input sel).hu b)).r0Dist)
  let digests (b : T.B) : ProbComp DigTab :=
    tab (fun _ : Salt × Message =>
      optionsAt fail T Q (slots T a Q panels b) b)
  let law (b : T.B) (o : Starts × DigTab) :=
    Pr[= o.1 | starts b] * Pr[= o.2 | digests b]
  have norm (b : T.B) : ∑ o, law b o = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [law]
    simp only [← mul_sum, probability_sum, mul_one]
  have present_mass := tag_card_mass S.tagRow_fresh S.obsHead_fresh T.w law T.w_nn norm
    (fun b o => by
      simpa only [law, starts, digests, mul_assoc] using S.freshRowCount b b o.1 o.2)
  let present := univ.filter fun e : E => (S.tagRow_fresh e).isSome = true
  have subset : present ⊆ univ.filter fresh := by
    intro e he
    have tag_some := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change S.fresh' e = true
    cases h : S.fresh' e with
    | false => simp [S.hdead e h] at tag_some
    | true => rfl
  have same_mass : (present.card : ℚ) / Fintype.card E =
      ((univ.filter fresh).card : ℚ) / Fintype.card E := by
    rw [present_mass, total_weight, eq_card, old_mass]
  have same_card : present.card = (univ.filter fresh).card := by
    have h := congrArg (fun z : ℚ => z * Fintype.card E) same_mass
    simp only [div_mul_cancel₀ _ size_pos.ne'] at h
    exact_mod_cast h
  have filters_eq := Finset.eq_of_subset_of_card_le subset same_card.ge
  intro e he
  have mem : e ∈ univ.filter fresh := mem_filter.mpr ⟨mem_univ _, he⟩
  rw [← filters_eq] at mem
  exact (mem_filter.mp mem).2

end ConcretePopulationSpec

#print axioms ConcretePopulationSpec.fresh_some_of_rowCount
end
end Uniform2752.Reader.ConcretePopulation

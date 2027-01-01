import SignLogInstalledGridPool2752
import Uniform2752ReaderTags

/-! The common unusable set is determined by the source failure counts.
Its relative size is lostMass, hence at most 2^(-160) under the source laws. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000


variable {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
  (p : A → ℚ) (nn : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) (live : A → Prop)

abbrev rowsLive (w : Tickets p × E) := live w.1.1

include nn one in
theorem countDead :
    (Fintype.card {w : Tickets p × E // ¬ rowsLive p live w} : ℚ) =
      (∑ x ∈ univ.filter (fun x => ¬ live x), p x) * Fintype.card (Tickets p × E) := by
  have : Nonempty (Tickets p) := tickets_pos p nn one
  let f := fun x => if ¬ live x then (1 : ℚ) else 0
  have h : (𝔼 w : Tickets p × E, f w.1.1) = ∑ x ∈ univ.filter (fun x => ¬ live x), p x := by
    rw [prodMean]
    simp only [ignoreMean]
    rw [tickets_mean p nn one f, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp [f, mul_ite]
  rw [Fintype.expect_eq_sum_div_card] at h
  have hp : (Fintype.card (Tickets p × E) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [← (div_eq_iff hp).mp h]
  change _ = ∑ w : Tickets p × E, if ¬ rowsLive p live w then (1 : ℚ) else 0
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]

include nn one in
theorem someLive (small : (∑ x ∈ univ.filter (fun x => ¬ live x), p x) < 1) :
    Nonempty {w : Tickets p × E // rowsLive p live w} := by
  have : Nonempty (Tickets p) := tickets_pos p nn one
  by_contra h
  have no (w : Tickets p × E) : ¬ rowsLive p live w := fun hw => h ⟨⟨w,hw⟩⟩
  have eq := countDead (E := E) p nn one live
  rw [Fintype.card_subtype, filter_true_of_mem (fun w _ => no w), card_univ] at eq
  have hp : 0 < (Fintype.card (Tickets p × E) : ℚ) := by exact_mod_cast Fintype.card_pos
  exact (mul_lt_of_lt_one_left hp small).ne eq.symm

section Tags
variable {J Z : Type} [Fintype Z] [DecidableEq J] {keys : ProbComp J}
  (F : J → Failures) (T : Tags J Z)

theorem leaves_one (rep : T.Represents keys) : ∑ z, T.p z = 1 := by
  have h := ev_const keys (1 : ℝ≥0∞)
  rw [T.toLeaves.ev_eq rep] at h
  simp only [mul_one] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => Rat.cast_nonneg.mpr (T.p_nn z)),
    ← Rat.cast_sum] at h
  have nn : 0 ≤ ∑ z, T.p z := sum_nonneg fun z _ => T.p_nn z
  have eq := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr nn), ENNReal.toReal_one] at eq
  exact_mod_cast eq

variable (a : Adversary SignerLog.sub.sizes) (D : Finset Query) (R : Type) (N : ℕ)

abbrev Carrier := Tickets T.p × Pool a D (R × Tp N)

def ready (w : Carrier T a D R N) := usable (F (T.key w.1.1))

variable [Nonempty R]

theorem carrier_nonempty (rep : T.Represents keys) : Nonempty (Carrier T a D R N) := by
  have := tickets_pos T.p T.p_nn (leaves_one T rep)
  have := pool_nonempty a D (R × Tp N)
  unfold Carrier
  infer_instance

variable [Fintype R]

theorem carrier_count (rep : T.Represents keys) :
    (Fintype.card {w : Carrier T a D R N // ¬ ready F T a D R N w} : ℚ) =
      lostMass F T * Fintype.card (Carrier T a D R N) := by
  have := pool_nonempty a D (R × Tp N)
  exact countDead (E := Pool a D (R × Tp N)) T.p T.p_nn (leaves_one T rep)
    (fun z => usable (F (T.key z)))

theorem ready_nonempty (rep : T.Represents keys) (law : Laws keys F) :
    Nonempty {w : Carrier T a D R N // ready F T a D R N w} := by
  have := pool_nonempty a D (R × Tp N)
  exact someLive (E := Pool a D (R × Tp N)) T.p T.p_nn (leaves_one T rep)
    (fun z => usable (F (T.key z))) ((lost_small F T rep law).trans_lt (by norm_num))

#print axioms countDead
#print axioms someLive
#print axioms leaves_one
#print axioms carrier_nonempty
#print axioms carrier_count
#print axioms ready_nonempty
end Tags
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

import Uniform2754BlockLiftSets

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

variable {R X : Type} [CommSemiring R] [Fintype X]

theorem pull_weight (H k d : ℕ) (a b u : R) :
    kept H k d a b 1 * u = kept H k d a b u := by
  simp only [kept,lift,sum_mul,mul_one,mul_assoc]

theorem finite_lift (I : Type) [Fintype I] [DecidableEq I] (H d : ℕ)
    (on : X → Bool) (w : X → R) (u : R) :
    (∑ x : I → X, if (following on x).card+d < H then ∏ i, w (x i) else 0) * u =
      kept H (Fintype.card I) d (mass on w false) (mass on w true) u := by
  rw [←pull_weight,←card_univ,←subset_lift]
  apply congrArg (· * u)
  simp only [card_univ]
  simp_rw [← fixed_set on w]
  have q (S : Finset I) : (if S.card+d < H then
      ∑ x : I → X, if following on x = S then ∏ i, w (x i) else 0 else 0) =
      ∑ x : I → X, if following on x = S then
        (if (following on x).card+d < H then ∏ i, w (x i) else 0) else 0 := by
    by_cases h : S.card+d < H
    · rw [if_pos h]
      apply sum_congr rfl
      intro x _
      split
      · rename_i e;rw [e,if_pos h]
      · rfl
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro x _
      split
      · rename_i e;rw [e,if_neg h]
      · rfl
  simp_rw [q]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp
#print axioms finite_lift

end
end Alias29.U2754.BlockLift


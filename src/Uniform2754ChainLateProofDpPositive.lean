import Uniform2754ChainLateProofDpFold
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Nonnegative point rates give a positive linear operator on activation prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
set_option maxHeartbeats 1200000
variable {rate : ℕ → ℕ → Bool → ℚ}

theorem pooled_nn (hr : ∀ t d v, 0 ≤ rate t d v) (n bucket date dist size : ℕ)
    {r : ℚ} (nr : 0 ≤ r) : 0 ≤ pooled n rate bucket date dist size r := by
  have := hr date dist true
  unfold pooled
  dsimp only
  split <;> positivity

theorem pair_nn (rebate : Bool) (mode : ℕ) : 0 ≤ pairWeight rebate mode := by
  unfold pairWeight
  split <;> split <;> positivity

private theorem ite_nonneg {P : Prop} [Decidable P] {a b : ℚ} (na : 0 ≤ a) (nb : 0 ≤ b) :
    0 ≤ if P then a else b := by split <;> assumption

variable (n j t : ℕ) (coarse : Bool) (h : Hist) (i : ℕ)

theorem actions_nn (hr : ∀ t d v, 0 ≤ rate t d v) {w : ℚ} (nw : 0 ≤ w)
    {f : Output → ℚ} (nf : ∀ o, 0 ≤ f o) :
    0 ≤ actions n j t coarse rate h i w f := by
  have pool (a date dist size : ℕ) :
      let r := rate date dist (decide (t < startDate j ∧ a = 1))
      0 ≤ if a = 1 then pooled n rate (resetBucket j t coarse h) date dist size r else r := by
    dsimp only
    split
    · exact pooled_nn hr _ _ _ _ _ (hr _ _ _)
    · exact hr _ _ _
  unfold actions
  dsimp only
  apply sum_nonneg
  intro mode _
  have modeNN : 0 ≤ w * (if h.pending then pairWeight (rebated j (base j) t h.flags) mode else 1) :=
    mul_nonneg nw (by split; exact pair_nn _ _; exact zero_le_one)
  apply add_nonneg
  · split
    · exact mul_nonneg modeNN (nf _)
    · exact le_rfl
  apply sum_nonneg
  intro a _
  split
  · exact le_rfl
  apply add_nonneg
  · apply ite_nonneg
    · refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg modeNN (Nat.cast_nonneg _))
          (add_nonneg (pool _ _ _ _) (pool _ _ _ _))) (by positivity)) (nf _)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg modeNN (Nat.cast_nonneg _))
          (pool _ _ _ _)) (by split <;> positivity)) (nf _)
      · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg modeNN (Nat.cast_nonneg _))
          (pool _ _ _ _)) (by positivity)) (nf _)
    · exact le_rfl
  · apply ite_nonneg
    · apply sum_nonneg
      intro c _
      apply ite_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg modeNN
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (pool _ _ _ _)) (pool _ _ _ _)) (nf _)
      · exact le_rfl
    · exact le_rfl

theorem actions_mono (hr : ∀ t d v, 0 ≤ rate t d v) {w : ℚ} (nw : 0 ≤ w)
    {f g : Output → ℚ} (le : ∀ o, f o ≤ g o) :
    actions n j t coarse rate h i w f ≤ actions n j t coarse rate h i w g := by
  have eq : g = fun o => f o + (g o - f o) := by funext o; exact (add_sub_cancel _ _).symm
  conv => rhs; rw [eq,actions_add]
  exact le_add_of_nonneg_right (actions_nn _ _ _ _ _ _ hr nw (fun o => sub_nonneg.mpr (le o)))

#print axioms actions_mono
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp

import Uniform2754BlockFoldGeneric

namespace Uniform2754.BlockFold
open Finset
set_option autoImplicit false

variable {S : Type} [Fintype S]
def spend (w v : S → ℚ) := ∑ s, w s * v s
def sendRow (w : S → ℚ) (M : S → S → ℚ) (t : S) :=
  ∑ s, w s * M s t
def excess (M : S → S → ℚ) (x y : S → ℚ) (s : S) :=
  x s - ∑ t, M s t * y t

theorem spend_excess (w : S → ℚ) (M : S → S → ℚ) (x y : S → ℚ) :
    spend w (excess M x y) = spend w x - spend (sendRow w M) y := by
  simp only [spend, excess, sendRow, mul_sub, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem charge_age (D : ℕ) (M : ℕ → S → S → ℚ)
    (w f g : ℕ → S → ℚ)
    (flow : ∀ i < D, w (i+1) = sendRow (w i) (M i))
    (exactRow : ∀ i < D, ∀ s, f i s = ∑ t, M i s t * f (i+1) t) :
    spend (w 0) (g 0) - spend (w 0) (f 0) =
      (∑ i ∈ Finset.range D, spend (w i) (excess (M i) (g i) (g (i+1)))) +
      (spend (w D) (g D) - spend (w D) (f D)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have zero : spend (w D) (excess (M D) (f D) (f (D+1))) = 0 := by
      unfold spend
      apply sum_eq_zero
      intro s _
      simp only [excess, exactRow D (Nat.lt_succ_self D) s, sub_self, mul_zero]
    rw [spend_excess, ← flow D (Nat.lt_succ_self D)] at zero
    have same := sub_eq_zero.mp zero
    rw [ih (fun i hi => flow i (Nat.lt_succ_of_lt hi))
      (fun i hi => exactRow i (Nat.lt_succ_of_lt hi)),
      sum_range_succ, spend_excess (w D) (M D) (g D) (g (D+1)), ← flow D (Nat.lt_succ_self D), same]
    ring

#print axioms spend_excess
#print axioms charge_age
end Uniform2754.BlockFold

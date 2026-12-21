import Uniform2754ChainLateProofDpChoices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Lift individual rate estimates to direct and ordered-pair contributions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I]

def directBill (cc fc : ℚ) (rebate : Bool) (hit far join : ℚ) :=
  ((cc+fc)/2) * hit + (fc * (if rebate then 1/2 else 1)) * far + (cc/2) * join

omit [DecidableEq I] in
theorem direct_pool (S : Finset I) (cc fc : I → ℚ) (rebate : Bool)
    {C F hit far join : ℚ} (cb : ∑ i ∈ S, cc i ≤ C) (fb : ∑ i ∈ S, fc i ≤ F)
    (nh : 0 ≤ hit) (nf : 0 ≤ far) (nj : 0 ≤ join) :
    (∑ i ∈ S, directBill (cc i) (fc i) rebate hit far join) ≤
      directBill C F rebate hit far join := by
  unfold directBill
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_div,sum_add_distrib,←sum_mul,←sum_mul,
    ←sum_mul,←sum_div]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add cb fb) (by positivity)) nh)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fb (by split <;> positivity)) nf))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right cb (by positivity)) nj)

theorem pair_pool (S T : Finset I) (inner outer : I → ℚ) {A B : ℚ}
    (nn : ∀ i ∈ S, 0 ≤ inner i) (nb : 0 ≤ B)
    (ab : ∑ i ∈ S, inner i ≤ A)
    (bb : ∀ i ∈ S, ∑ l ∈ T.erase i, outer l ≤ B) :
    (∑ i ∈ S, ∑ l ∈ T.erase i, inner i * outer l) ≤ A * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ab nb)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (bb i hi) (nn i hi)

variable (n j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (h : Hist) (i mode : ℕ) (f : Output → ℚ) (a : ℕ)

theorem direct_eq (age : a = 1 ∨ 9 ≤ ageAt j t) :
    let s := joined i mode
    let l := picks n j t h a
    let pool := costAt n j t coarse rate h
    directChoices n j t coarse rate h i mode f a =
      directBill (l * pool a t 2049 l) (l * pool a t 1024 l)
        (rebated j (base j) t h.flags && !h.pending)
        (f (out j t h s a false h.pending true 3))
        (f (out j t h s a false true true 0))
        (f (out j t h (s+1) a false h.pending true 1)) := by
  simp only [directChoices,Bool.or_eq_true,decide_eq_true_eq,age,if_true,directBill,mul_add]

theorem pair_eq (c : ℕ) (age : c = 1 ∨ 8 ≤ ageAt j t)
    (room : (if a = c then 1 else 0) < picks n j t h c) :
    let l := picks n j t h a
    let sz := picks n j t h c - (if a = c then 1 else 0)
    let pool := costAt n j t coarse rate h
    pairChoices n j t coarse rate h i mode f a c =
      (l * pool a (t+1) 1024 l) * (sz * pool c (t+1) 1023 sz) *
        f (out j t h (joined i mode) (a+c) true h.pending true 3) := by
  simp only [pairChoices,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,age,room,
    and_self,if_true]
  ring

#print axioms direct_pool
#print axioms pair_pool
#print axioms direct_eq
#print axioms pair_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp

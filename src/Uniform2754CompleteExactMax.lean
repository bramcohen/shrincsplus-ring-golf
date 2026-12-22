import Uniform2754CompleteContraction
import Mathlib.Algebra.BigOperators.Intervals

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset
set_option maxHeartbeats 800000

def reciprocal (a : ℕ) : ℚ := 1 / ((2 : ℚ)^a - 1)

theorem reciprocal_pos {a : ℕ} (h : 1 ≤ a) : 0 < reciprocal a :=
  one_div_pos.mpr (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))

theorem step_nonneg {a : ℕ} (h : 1 ≤ a) : 0 ≤ reciprocal a - reciprocal (a+1) := by
  apply sub_nonneg.mpr
  unfold reciprocal
  apply one_div_le_one_div_of_le (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  exact sub_le_sub (pow_le_pow_right₀ (by norm_num) (Nat.le_succ a)) le_rfl

/-- A truncated polynomial at level a keeps a term when every selected
marker has level at most a. The term's maximum level is m. -/
theorem telescope {m L : ℕ} (hm : 1 ≤ m) (hL : m ≤ L) (x : ℚ) :
    reciprocal m * x = reciprocal L * x +
      ∑ a ∈ Ico 1 L, (reciprocal a - reciprocal (a+1)) * (if m ≤ a then x else 0) := by
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  have eq : (Ico 1 L).filter (fun a => m ≤ a) = Ico m L := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  rw [eq, ← sum_mul]
  have h := sum_Ico_sub reciprocal hL
  rw [sum_sub_distrib] at h ⊢
  rw [← neg_sub (∑ i ∈ Ico m L, reciprocal (i+1)) _, h]
  ring

variable {α : Type}

/-- The full top polynomial and the nonnegative differences of successive
reciprocals recover the exact omitted-maximum weight. -/
theorem exactMax (S : Finset α) (level : α → ℕ) (w : α → ℚ) (L : ℕ)
    (hl : ∀ i ∈ S, 1 ≤ level i ∧ level i ≤ L) :
    ∑ i ∈ S, reciprocal (level i) * w i =
      reciprocal L * ∑ i ∈ S, w i +
      ∑ a ∈ Ico 1 L, (reciprocal a - reciprocal (a+1)) *
        ∑ i ∈ S, if level i ≤ a then w i else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := Ico 1 L), ← sum_add_distrib]
  exact sum_congr rfl fun i hi => telescope (hl i hi).1 (hl i hi).2 _

#print axioms exactMax
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected

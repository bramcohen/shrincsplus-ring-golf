import Uniform2752LargeSweepMoment

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- Reversing one marker in ascending order uniquely recovers every
moment through the requested degree. Only lower entries are read. -/
theorem recover (r w : ℚ) (m u : ℕ → ℚ) (d : ℕ)
    (remove : ∀ k ≤ d, u k = m k + incr r w m k - incr r w u k) :
    ∀ k ≤ d, u k = m k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have same : incr r w m k = incr r w u k := by
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      rw [ih (k-(i+1)) (by omega) (by omega)]
    rw [remove k hk,same,add_sub_cancel_right]

/-- Each designated marker requires at least one unit of degree. -/
def chosen (r : ℚ) (m : ℕ → ℚ) : List ℚ → ℕ → ℚ
  | [] => m
  | w :: ws => incr r w (chosen r m ws)

theorem chosen_zero (r : ℚ) (m : ℕ → ℚ) (ws : List ℚ) (k : ℕ)
    (tooMany : k < ws.length) : chosen r m ws k = 0 := by
  induction ws generalizing k with
  | nil => simp at tooMany
  | cons w ws ih =>
    simp only [List.length_cons] at tooMany
    rw [chosen,incr]
    refine sum_eq_zero fun i hi => ?_
    have lt := mem_range.mp hi
    rw [ih (k-(i+1)) (by omega),mul_zero]

/-- The selected increments preserve the order on nonnegative data. -/
theorem incr_mono {r w : ℚ} (hr : 0 ≤ r) (hw : 0 ≤ w) {m u : ℕ → ℚ}
    (le : ∀ j, m j ≤ u j) (k : ℕ) : incr r w m k ≤ incr r w u k := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le _) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr)
    (pow_nonneg hw _)) (pow_nonneg (by decide) _)

#print axioms recover
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor

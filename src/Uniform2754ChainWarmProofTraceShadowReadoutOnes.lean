import Uniform2754ChainWarmProofTraceShadowReadoutRound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! A concrete bound for the all-ones readout (UNTESTED).
`readK N p q s (fun _ => 1) = p^q * sum_d (q)_(s+d)` is at most `p^q * (3 * q! - 1)`:
the sum of all falling factorials `A q = sum_{j <= q} (q)_j` satisfies `A (q+1) = 1 + (q+1) * A q`
and `A q + 1 <= 3 * q!`. With `readK_upQ_le` this turns the additive rounding bound of the readout
into a number. Consumer: the rounded readout of w7's ShadowClasses / ShadowUpper. -/

namespace WarmCore.Intake.Shadow

/-- The sum of all falling factorials of `q`. -/
def fallTotal (q : ℕ) : ℕ := ∑ j ∈ Finset.range (q + 1), q.descFactorial j

theorem fallTotal_succ (q : ℕ) : fallTotal (q + 1) = 1 + (q + 1) * fallTotal q := by
  unfold fallTotal
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]
  rw [← Finset.mul_sum]
  ring

theorem fallTotal_le (q : ℕ) : fallTotal q + 1 ≤ 3 * q.factorial := by
  induction q with
  | zero => simp [fallTotal]
  | succ q ih =>
    rw [fallTotal_succ, Nat.factorial_succ]
    rcases q with _ | r
    · simp [fallTotal]
    · have h : (r + 2) * (fallTotal (r + 1) + 1) ≤ (r + 2) * (3 * (r + 1).factorial) :=
        Nat.mul_le_mul_left _ ih
      have e1 : (r + 2) * (fallTotal (r + 1) + 1) = (r + 2) * fallTotal (r + 1) + (r + 2) := by
        ring
      have e2 : 3 * ((r + 1 + 1) * (r + 1).factorial) = (r + 2) * (3 * (r + 1).factorial) := by
        ring
      have e3 : (r + 1 + 1) * fallTotal (r + 1) = (r + 2) * fallTotal (r + 1) := by ring
      rw [e2, e3]
      omega

/-- Falling factorials vanish above `q`, so any window of the sum is bounded by the total. -/
theorem sum_window_le (q M s : ℕ) :
    ∑ d ∈ Finset.range M, q.descFactorial (s + d) ≤ fallTotal q := by
  have h1 : ∑ d ∈ Finset.range M, q.descFactorial (s + d)
      = ∑ j ∈ Finset.Ico s (s + M), q.descFactorial j := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  have h2 : ∑ j ∈ Finset.Ico s (s + M), q.descFactorial j
      ≤ ∑ j ∈ Finset.range (s + M), q.descFactorial j :=
    Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
  have h3 : ∀ n, ∑ j ∈ Finset.range n, q.descFactorial j ≤ fallTotal q := by
    intro n
    unfold fallTotal
    rcases le_total n (q + 1) with h | h
    · exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
    · refine le_of_eq (Finset.sum_subset (Finset.range_subset_range.mpr h) ?_).symm
      intro j hj hj'
      have : q < j := by
        have := mt Finset.mem_range.mpr hj'
        omega
      exact Nat.descFactorial_eq_zero_iff_lt.mpr this
  rw [h1]
  exact h2.trans (h3 _)

theorem readK_ones_le (N : ℕ) {p : ℚ} (q s : ℕ) (hp : 0 ≤ p) :
    readK N p q s (fun _ => 1) ≤ p ^ q * (3 * q.factorial - 1) := by
  unfold readK
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp q)
  have h := sum_window_le q (N + 1) s
  have h2 := fallTotal_le q
  have h3 : (∑ d ∈ Finset.range (N + 1), q.descFactorial (s + d) : ℚ) ≤ (fallTotal q : ℚ) := by
    exact_mod_cast h
  have h4 : (fallTotal q : ℚ) + 1 ≤ 3 * q.factorial := by exact_mod_cast h2
  simp only [one_mul]
  push_cast
  linarith

#print axioms fallTotal_succ
#print axioms fallTotal_le
#print axioms sum_window_le
#print axioms readK_ones_le

end WarmCore.Intake.Shadow

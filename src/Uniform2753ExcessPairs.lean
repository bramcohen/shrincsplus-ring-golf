import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
set_option autoImplicit false

/-! Second-order Bonferroni in additive form: for `u i ∈ [0, 1]`,
`∑ u - 1 ≤ ∑_{i<j} u i * u j` over the first `n` indices. -/
namespace Uniform2753.Excess
open Finset BigOperators

/-- The sum of the products over pairs `i < j < n`. -/
def pairs (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, ∑ i ∈ range j, u i * u j

theorem pairs_nonneg {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i) (n : ℕ) : 0 ≤ pairs u n :=
  sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (h0 i) (h0 j)

theorem sum_sub_one_le_pairs {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) (n : ℕ) :
    ∑ i ∈ range n, u i - 1 ≤ pairs u n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    have e : pairs u (n + 1) = pairs u n + (∑ i ∈ range n, u i) * u n := by
      unfold pairs
      rw [sum_range_succ, sum_mul]
    rw [e, sum_range_succ]
    have hP := pairs_nonneg h0 n
    have hT : 0 ≤ ∑ i ∈ range n, u i := sum_nonneg fun i _ => h0 i
    have a := h0 n
    have b := h1 n
    rcases le_total 1 (∑ i ∈ range n, u i) with h | h
    · nlinarith [mul_nonneg a (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg a (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h)]

end Uniform2753.Excess

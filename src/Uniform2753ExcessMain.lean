import Uniform2753ExcessU
import Uniform2753ExcessPairs
set_option autoImplicit false

/-! The excess lemma: for `X j ≥ 0` and `c > 0`, with `u j = min 1 (X j / c)`,
`(∑ X - c)⁺ ≤ ∑ (X j - c)⁺ + c * ∑_{i<j} u i * u j`. All of `c`, `X` and the index range `n` are
parameters. -/
namespace Uniform2753.Excess
open Finset BigOperators

theorem excess_le {c : ℝ} (hc : 0 < c) {X : ℕ → ℝ} (hX : ∀ j, 0 ≤ X j) (n : ℕ) :
    max (∑ j ∈ range n, X j - c) 0 ≤
      ∑ j ∈ range n, pos c (X j) + c * pairs (fun j => u c (X j)) n := by
  have h0 : ∀ j, 0 ≤ u c (X j) := fun j => u_nonneg hc (hX j)
  have h1 : ∀ j, u c (X j) ≤ 1 := fun j => u_le_one c (X j)
  have hs := sum_sub_one_le_pairs h0 h1 n
  have hP := pairs_nonneg h0 n
  have hpos : 0 ≤ ∑ j ∈ range n, pos c (X j) := sum_nonneg fun j _ => pos_nonneg c (X j)
  have key : ∑ j ∈ range n, X j ≤
      c * ∑ j ∈ range n, u c (X j) + ∑ j ∈ range n, pos c (X j) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => le_mul_u_add_pos hc (hX j)
  refine max_le ?_ ?_
  · have := mul_le_mul_of_nonneg_left hs hc.le
    nlinarith [this, key]
  · exact add_nonneg hpos (mul_nonneg hc.le hP)

#print axioms excess_le
end Uniform2753.Excess

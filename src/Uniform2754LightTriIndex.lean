import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
UNTESTED (not built by the author).

The triangular lane index of the 45-lane layout: the pairs `(n, e)` with `n < N`, `e ≤ n` are numbered `n(n+1)/2 + e`,
and a sum over the pairs is the sum over `range (N(N+1)/2)` of the numbered function (`tri_sum`); `tri_sum_reflect`
reads the same sum with the reversed index `N(N+1)/2 - 1 - (n(n+1)/2 + e)`.  For `N = 9` the count is `45`.
No `sorry`.
-/
namespace Uniform2754.LightTriIndex
open Finset

theorem tri_count (N : Nat) : (N + 1) * (N + 1 + 1) / 2 = N * (N + 1) / 2 + (N + 1) := by
  have h : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem tri_sum (g : Nat → Nat) (N : Nat) :
    ∑ n ∈ range N, ∑ e ∈ range (n + 1), g (n * (n + 1) / 2 + e) = ∑ k ∈ range (N * (N + 1) / 2), g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun n => ∑ e ∈ range (n + 1), g (n * (n + 1) / 2 + e)) N, ih, tri_count N,
      Finset.sum_range_add g (N * (N + 1) / 2) (N + 1)]

theorem tri_sum_reflect (g : Nat → Nat) (N : Nat) :
    ∑ n ∈ range N, ∑ e ∈ range (n + 1), g (N * (N + 1) / 2 - 1 - (n * (n + 1) / 2 + e)) =
      ∑ k ∈ range (N * (N + 1) / 2), g k := by
  have h := tri_sum (fun k => g (N * (N + 1) / 2 - 1 - k)) N
  beta_reduce at h
  rw [h]
  exact Finset.sum_range_reflect g (N * (N + 1) / 2)

#print axioms tri_sum
#print axioms tri_sum_reflect
end Uniform2754.LightTriIndex

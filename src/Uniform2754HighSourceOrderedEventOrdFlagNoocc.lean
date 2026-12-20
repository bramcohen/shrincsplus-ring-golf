import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!
The flag identity `X Z - (X - 1) Z_noocc` and its use with a lower bound.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`flag_eq_sub` : `sum (if p s then 1 else X) * w = X * sum w - (X - 1) * sum_{p s} w`
(here `p s` is the no-site-occupied predicate, so `sum_{p} w = Z_noocc`; for `X = 6` this is `6 Z - 5 Z_noocc`).
`flag_le_of_noocc_ge` : if `L <= sum_{p s} w` and `1 <= X`, then flagged `<= X * sum w - (X - 1) * L`.
It refines the crude option A (`L = 0`) as soon as the no-site-occupied sum has a lower bound.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

theorem flag_eq_sub {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ) (w : α → ℝ) :
    ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s =
      X * ∑ s ∈ T, w s - (X - 1) * ∑ s ∈ T with p s, w s := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : p s <;> simp [h] <;> ring

theorem flag_le_of_noocc_ge {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ) (hX : 1 ≤ X)
    (w : α → ℝ) (L : ℝ) (hL : L ≤ ∑ s ∈ T with p s, w s) :
    ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s ≤ X * ∑ s ∈ T, w s - (X - 1) * L := by
  rw [flag_eq_sub]
  have := mul_le_mul_of_nonneg_left hL (show 0 ≤ X - 1 by linarith)
  linarith

#print axioms flag_eq_sub
#print axioms flag_le_of_noocc_ge
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

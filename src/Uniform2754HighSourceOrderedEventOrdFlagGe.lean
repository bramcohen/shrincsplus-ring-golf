import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!
The trivial lower side of the once-only flag.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`flag_ge_sum`   : for `1 <= X` and `0 <= w`, the plain sum is at most the flagged sum (`sum w <= sum (if p then 1 else X) * w`).
`flag_ge_noocc` : `X * sum w - (X - 1) * sum_{p} w <= flagged sum`, equality in fact; here only the inequality needed for lower bounds is stated
as `flagged sum >= sum_{p s} w + X * sum_{not p s} w` via the pointwise identity.
Pairs with `flag_le_mul` (OrdFlagLe): `sum w <= flagged <= X * sum w`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

theorem flag_ge_sum {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ) (hX : 1 ≤ X)
    (w : α → ℝ) (hw : ∀ s, 0 ≤ w s) :
    ∑ s ∈ T, w s ≤ ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s := by
  refine Finset.sum_le_sum fun s _ => ?_
  have := hw s
  by_cases h : p s
  · simp only [h, if_true]; linarith
  · simp only [h, if_false]; nlinarith

theorem flag_split_sum {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ)
    (w : α → ℝ) :
    ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s =
      ∑ s ∈ T with p s, w s + X * ∑ s ∈ T with ¬ p s, w s := by
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : p s <;> simp [h]

#print axioms flag_ge_sum
#print axioms flag_split_sum
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

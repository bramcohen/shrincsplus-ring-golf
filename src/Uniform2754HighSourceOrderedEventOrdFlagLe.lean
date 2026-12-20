import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!
The crude flag bound, option A (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`flag_le_mul` : for `1 <= X` and a nonnegative weight `w` on a finite family `T`, the once-only flagged sum (weight `1` where `p`, `X` elsewhere)
is at most `X` times the plain sum.  This is option A of the upper side: use the plain-gas certificate at a far cut and pay the full factor `X`.
`flag_le_mul_of_le` : with `sum w <= Z`, the flagged sum is at most `X * Z`.
It is the right choice on rows where the window `A_t` is almost surely occupied (the no-site-occupied share is tiny, e.g. `0.0012`), since
`X * Z / Z_flag = X / (X - (X - 1) * share_noocc)` is then about `1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

theorem flag_le_mul {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ) (hX : 1 ≤ X)
    (w : α → ℝ) (hw : ∀ s, 0 ≤ w s) :
    ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s ≤ X * ∑ s ∈ T, w s := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have := hw s
  by_cases h : p s
  · simp only [h, if_true]; nlinarith
  · simp only [h, if_false]; exact le_refl _

theorem flag_le_mul_of_le {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ) (hX : 1 ≤ X)
    (w : α → ℝ) (hw : ∀ s, 0 ≤ w s) (Z : ℝ) (hZ : ∑ s ∈ T, w s ≤ Z) :
    ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s ≤ X * Z :=
  le_trans (flag_le_mul T p X hX w hw) (mul_le_mul_of_nonneg_left hZ (by linarith))

#print axioms flag_le_mul
#print axioms flag_le_mul_of_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

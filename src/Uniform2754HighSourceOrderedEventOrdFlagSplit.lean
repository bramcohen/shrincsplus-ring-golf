import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
The once-only flag as `X * Z - (X - 1) * Z_noocc`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.  Imports OrdChainCoord only.

For a weight `w` on a finite family `T` and a predicate `p` ("no site of `A_t` is occupied"), the flagged sum with weight `1` on `p` and `X` off `p` is
`X * (sum of w) - (X - 1) * (sum of w over p)`.  This is the identity behind "once-only flag = 6 Z - 5 Z_noocc" used for the upper side of the step
(the exact flag, no loss).  `flag_split_le` is the form used as an upper bound when `Zup` bounds the full sum and `Zdown` bounds the noocc sum from below.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

theorem flag_split {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ) (w : α → ℝ) :
    ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s
      = X * ∑ s ∈ T, w s - (X - 1) * ∑ s ∈ T with p s, w s := by
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : p s <;> simp [h] <;> ring

theorem flag_split_le {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] (X : ℝ) (hX : 1 ≤ X)
    (w : α → ℝ) (Zup Zdown : ℝ) (hup : ∑ s ∈ T, w s ≤ Zup) (hdown : Zdown ≤ ∑ s ∈ T with p s, w s) :
    ∑ s ∈ T, (if p s then (1 : ℝ) else X) * w s ≤ X * Zup - (X - 1) * Zdown := by
  rw [flag_split]
  have h1 : X * ∑ s ∈ T, w s ≤ X * Zup := mul_le_mul_of_nonneg_left hup (by linarith)
  have h2 : (X - 1) * Zdown ≤ (X - 1) * ∑ s ∈ T with p s, w s :=
    mul_le_mul_of_nonneg_left hdown (by linarith)
  linarith

#print axioms flag_split
#print axioms flag_split_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

import Uniform2754OrderedTerminalFee
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
UNTESTED (not built by the author).

Piece (5) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`,
"Projected alternative and exceptional histories"): the extra scalar obligation for the date-12 physical
test, on the terminal table already needed at 36,

    sum_{k+h <= 77} T[k,h] (77)_(k+h) / (k! * 2048^(k+h))  <=  2^-25

with `T[k,h] = table8(k,h) / h!` (`OrderedAssign.tariffT`).  The review's forecast is
`1.706317e-8` against `2.980232e-8` allowed.  The table is a parameter `t8` (to be `Partial.table8`);
the numeric inequality itself is a separate evaluation, not proved here.

* `dateTwelveSum t8 N`: the left side with population `N` in place of 77;
* `DateTwelveBound t8`: the obligation at `N = 77`;
* lemmas: nonnegativity, monotone in the table, and the obligation transfers down to any smaller table.

Consumer: the overflow debit of the ordered branch (the review: "announced overflow debit assumes the
displayed scalar inequality is validated on the retained table"); the numeric evaluation against
`Partial.table8` is the next step.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

/-- One term `T[k,h] (N)_(k+h) / (k! * 2048^(k+h))`. -/
def dateTwelveTerm (t8 : ℕ → ℕ → ℚ) (N k h : ℕ) : ℚ :=
  tariffT t8 k h * ((N.descFactorial (k + h) : ℚ) / ((k.factorial : ℚ) * 2048 ^ (k + h)))

/-- The sum over `k + h <= N`. -/
def dateTwelveSum (t8 : ℕ → ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ p ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ N),
    dateTwelveTerm t8 N p.1 p.2

/-- The obligation: the sum at population 77 is at most `2^-25`. -/
def DateTwelveBound (t8 : ℕ → ℕ → ℚ) : Prop := dateTwelveSum t8 77 ≤ 1 / 2 ^ 25

theorem tariffT_mono {t8 t8' : ℕ → ℕ → ℚ} (h : ∀ k h, t8 k h ≤ t8' k h) (k m : ℕ) :
    tariffT t8 k m ≤ tariffT t8' k m := by
  unfold tariffT
  have hf : (0 : ℚ) ≤ (m.factorial : ℚ) := by positivity
  first
    | exact div_le_div_of_nonneg_right (h k m) hf
    | (gcongr; exact h k m)
    | gcongr

theorem dateTwelveTerm_nonneg {t8 : ℕ → ℕ → ℚ} (h8 : ∀ k h, 0 ≤ t8 k h) (N k h : ℕ) :
    0 ≤ dateTwelveTerm t8 N k h := by
  unfold dateTwelveTerm
  have := tariffT_nonneg h8 k h
  positivity

theorem dateTwelveSum_nonneg {t8 : ℕ → ℕ → ℚ} (h8 : ∀ k h, 0 ≤ t8 k h) (N : ℕ) :
    0 ≤ dateTwelveSum t8 N :=
  sum_nonneg fun p _ => dateTwelveTerm_nonneg h8 N p.1 p.2

theorem dateTwelveTerm_mono {t8 t8' : ℕ → ℕ → ℚ} (h : ∀ k h, t8 k h ≤ t8' k h) (N k m : ℕ) :
    dateTwelveTerm t8 N k m ≤ dateTwelveTerm t8' N k m := by
  unfold dateTwelveTerm
  exact mul_le_mul_of_nonneg_right (tariffT_mono h k m) (by positivity)

theorem dateTwelveSum_mono {t8 t8' : ℕ → ℕ → ℚ} (h : ∀ k h, t8 k h ≤ t8' k h) (N : ℕ) :
    dateTwelveSum t8 N ≤ dateTwelveSum t8' N :=
  sum_le_sum fun p _ => dateTwelveTerm_mono h N p.1 p.2

/-- The obligation for a bigger table gives it for every smaller table. -/
theorem DateTwelveBound.of_le {t8 t8' : ℕ → ℕ → ℚ} (h : ∀ k h, t8 k h ≤ t8' k h)
    (hb : DateTwelveBound t8') : DateTwelveBound t8 :=
  (dateTwelveSum_mono h 77).trans hb

#print axioms tariffT_mono
#print axioms dateTwelveSum_nonneg
#print axioms dateTwelveSum_mono
#print axioms DateTwelveBound.of_le

end Uniform2754.OrderedAssign

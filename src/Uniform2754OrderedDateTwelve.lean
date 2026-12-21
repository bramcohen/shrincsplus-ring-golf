import Uniform2754OrderedTerminalFee
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
  exact mul_nonneg (tariffT_nonneg h8 k h) (by positivity)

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

/-- The sum regrouped as `k` outside and `h < N + 1 - k` inside (the shape a term-by-term evaluation
runs over). -/
theorem dateTwelveSum_eq (t8 : ℕ → ℕ → ℚ) (N : ℕ) :
    dateTwelveSum t8 N = ∑ k ∈ range (N + 1), ∑ h ∈ range (N + 1 - k), dateTwelveTerm t8 N k h := by
  have inner : ∀ k ∈ range (N + 1),
      ∑ h ∈ range (N + 1), (if k + h ≤ N then dateTwelveTerm t8 N k h else 0) =
        ∑ h ∈ range (N + 1 - k), dateTwelveTerm t8 N k h := by
    intro k _
    rw [← Finset.sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext h
    simp only [mem_filter, mem_range]
    omega
  unfold dateTwelveSum
  rw [Finset.sum_filter, Finset.sum_product]
  exact sum_congr rfl fun k hk => inner k hk

/-- **Term by term**: bound each term by `b k h`; if the `b` sum is at most `2^-25`, so is the date-twelve
sum.  A numeric evaluation supplies `b` (for instance exact rationals against `Partial.table8`). -/
theorem dateTwelveBound_of_terms {t8 : ℕ → ℕ → ℚ} (b : ℕ → ℕ → ℚ)
    (hb : ∀ k h, k + h ≤ 77 → dateTwelveTerm t8 77 k h ≤ b k h)
    (hsum : ∑ k ∈ range 78, ∑ h ∈ range (78 - k), b k h ≤ 1 / 2 ^ 25) : DateTwelveBound t8 := by
  unfold DateTwelveBound
  rw [dateTwelveSum_eq]
  refine le_trans ?_ hsum
  refine sum_le_sum fun k hk => sum_le_sum fun h hh => hb k h ?_
  simp only [mem_range] at hk hh
  omega

#print axioms tariffT_mono
#print axioms dateTwelveSum_nonneg
#print axioms dateTwelveSum_mono
#print axioms DateTwelveBound.of_le
#print axioms dateTwelveSum_eq
#print axioms dateTwelveBound_of_terms

end Uniform2754.OrderedAssign

import Uniform2754OrderedOmission
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
/-!
UNTESTED (not built by the author).

Piece (9) of the ordered branch: the positive-prefix reserve constants `J` and `H`, from
`docs/Uniform2754ChainRepairPhysicalPositive.md`:

* "At most `J = 2*27*binom(32,4) = 1,941,840` incoming states can be tested at a date";
* "`H = sum_{k+x+r<=28} 2*27*(r+1)*(29-k-x)*(r+k+2) = 661779072`" (partial ends);
* "an exact-arithmetic schedule using threshold `eps` at load `q` may reserve `((7+3)J + 21*8H) * eps`".

The two numeric values are stated as theorems (`reserveJ_eq`, `reserveH_eq`, kernel evaluation, no
`native_decide`), so the document's constants are checked.  `omissionPlaces_le_total` shows the per-date
counts of `OrderedOmission` are all below the total `10J + 21*8H` places.

Consumer: the omission debit of the ordered branch (`OrderedOmission.omissionPlaces` takes `J`, `H`); the
reserve `reserveSchedule` bounds the omitted prefix mass.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedOmission
open Finset

/-- `J = 2 * 27 * binom(32, 4)`. -/
def reserveJ : ℕ := 2 * 27 * Nat.choose 32 4

/-- `H = sum_{k + x + r <= 28} 2 * 27 * (r + 1) * (29 - k - x) * (r + k + 2)`. -/
def reserveH : ℕ :=
  ∑ k ∈ range 29, ∑ x ∈ range (29 - k), ∑ r ∈ range (29 - k - x),
    2 * 27 * (r + 1) * (29 - k - x) * (r + k + 2)

/-- The reserve for threshold `eps`: `((7+3) J + 21 * 8 H) * eps`. -/
def reserveSchedule (eps : ℚ) : ℚ := ((10 * reserveJ + 21 * (8 * reserveH) : ℕ) : ℚ) * eps

theorem reserveJ_eq : reserveJ = 1941840 := by
  unfold reserveJ
  first | decide +kernel | rfl

theorem reserveH_eq : reserveH = 661779072 := by
  unfold reserveH
  first
    | decide +kernel
    | rfl
    | norm_num [Finset.sum_range_succ]

theorem reserveSchedule_nonneg {eps : ℚ} (h : 0 ≤ eps) : 0 ≤ reserveSchedule eps := by
  unfold reserveSchedule
  exact mul_nonneg (Nat.cast_nonneg _) h

theorem reserveSchedule_mono {eps eps' : ℚ} (h : eps ≤ eps') : reserveSchedule eps ≤ reserveSchedule eps' := by
  unfold reserveSchedule
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem reserveSchedule_zero : reserveSchedule 0 = 0 := by
  unfold reserveSchedule; simp

/-- Every per-date place count is below the total `10 J + 21 * 8 H`. -/
theorem omissionPlaces_le_total (t J H : ℕ) : omissionPlaces t J H ≤ 10 * J + 21 * (8 * H) := by
  unfold omissionPlaces; split_ifs <;> omega

theorem omissionPlaces_reserve_le (t : ℕ) :
    omissionPlaces t reserveJ reserveH ≤ 10 * reserveJ + 21 * (8 * reserveH) :=
  omissionPlaces_le_total t _ _

#print axioms reserveJ_eq
#print axioms reserveH_eq
#print axioms reserveSchedule_mono
#print axioms omissionPlaces_le_total

end Uniform2754.OrderedOmission

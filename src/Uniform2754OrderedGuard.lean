import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
/-!
UNTESTED (not built by the author).

Piece (10) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`):
the guard-age replacement at dates 33..36 and the cohort unit counts of the 37..44 extension.

* "A guard position may now be needed at age `44 - t`, so replace `max(delta, l+L)` by `min(delta, 44-t)`":
  `guardAge`;
* "At `s = 40` or `44` the most recent release cohort receives sixteen units, the next eight or sixteen
  respectively, and the pooled older group eight": `cohortUnits s c` (`c = 0` the most recent cohort,
  `c = 1` the next, any larger `c` the pooled older group).

Consumer: the lane fee of the 33..36 band (`OrderedAssignFee.laneFee` reads `max(delta, l+L)` at 27..32; at
33..36 it reads `guardAge`) and the reserve multipliers of the 37..44 extension.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedGuard

/-- The age at which a guard position is needed at review date `t` (dates 33..36). -/
def guardAge (delta t : ℕ) : ℕ := min delta (44 - t)

/-- Reserve units of the release cohort `c` at `s = 40` or `44` (`c = 0` the most recent). -/
def cohortUnits (s c : ℕ) : ℕ :=
  if c = 0 then 16 else if c = 1 then (if s = 40 then 8 else 16) else 8

theorem guardAge_le_delta (delta t : ℕ) : guardAge delta t ≤ delta := min_le_left _ _

theorem guardAge_le_gap (delta t : ℕ) : guardAge delta t ≤ 44 - t := min_le_right _ _

theorem guardAge_anti {delta t t' : ℕ} (h : t ≤ t') : guardAge delta t' ≤ guardAge delta t := by
  unfold guardAge
  exact min_le_min le_rfl (Nat.sub_le_sub_left h 44)

theorem guardAge_eq_delta {delta t : ℕ} (h : delta ≤ 44 - t) : guardAge delta t = delta :=
  min_eq_left h

theorem cohortUnits_ge_eight (s c : ℕ) : 8 ≤ cohortUnits s c := by
  unfold cohortUnits; split_ifs <;> omega

theorem cohortUnits_le_sixteen (s c : ℕ) : cohortUnits s c ≤ 16 := by
  unfold cohortUnits; split_ifs <;> omega

theorem cohortUnits_latest (s : ℕ) : cohortUnits s 0 = 16 := by
  unfold cohortUnits; simp

theorem cohortUnits_older (s : ℕ) {c : ℕ} (h : 2 ≤ c) : cohortUnits s c = 8 := by
  unfold cohortUnits
  have a : c ≠ 0 := by omega
  have b : c ≠ 1 := by omega
  simp [a, b]

/-- The `s = 44` units dominate the `s = 40` units, cohort by cohort. -/
theorem cohortUnits_forty_le_fortyfour (c : ℕ) : cohortUnits 40 c ≤ cohortUnits 44 c := by
  unfold cohortUnits; split_ifs <;> omega

#print axioms guardAge_anti
#print axioms cohortUnits_ge_eight
#print axioms cohortUnits_forty_le_fortyfour

end Uniform2754.OrderedGuard

import Uniform2754OrderedAssignFee
import Uniform2754OrderedGuard
/-!
UNTESTED (not built by the author).

Piece (12) of the ordered branch: the lane fee at every review date, gluing `OrderedAssignFee.laneFee`
(dates 27..32, `2^(-min(11, max(delta, l+L) - u))`) to `OrderedGuard.guardAge` (dates 33..36, where
"replace `max(delta, l+L)` by `min(delta, 44-t)`").

* `laneFeeLate delta t u = 2^(-min(11, guardAge delta t - u))`;
* `laneFeeAt t delta l L u`: the early formula up to date 32, the late one after;
* `laneFeeAt_early`, `laneFeeAt_late`: the two cases;
* `laneFeeAt_pos`, `laneFeeAt_le_one`;
* `laneFee_le_laneFeeLate`: at a late date the guard fee is at least the early formula's fee (the guard age
  `min(delta, 44-t)` is at most `max(delta, l+L)`), so it is the larger, more expensive charge.

Consumer: the fee of an assigned marker in the ordered half of `Link.OrderedSound` at all dates 27..36;
it multiplies into `OrderedAssignFee.assignFee` and `OrderedTerminalFee.terminalFee`.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Uniform2754.OrderedGuard

/-- The lane fee at dates 33..36: `2^(-min(11, guardAge delta t - u))`. -/
def laneFeeLate (delta t u : ℕ) : ℚ := 1 / 2 ^ min 11 (guardAge delta t - u)

/-- The lane fee at review date `t`. -/
def laneFeeAt (t delta l L u : ℕ) : ℚ :=
  if t ≤ 32 then laneFee delta l L u else laneFeeLate delta t u

theorem laneFeeAt_early {t : ℕ} (h : t ≤ 32) (delta l L u : ℕ) :
    laneFeeAt t delta l L u = laneFee delta l L u := by
  unfold laneFeeAt; simp [h]

theorem laneFeeAt_late {t : ℕ} (h : 33 ≤ t) (delta l L u : ℕ) :
    laneFeeAt t delta l L u = laneFeeLate delta t u := by
  have : ¬ t ≤ 32 := by omega
  unfold laneFeeAt; simp [this]

theorem laneFeeLate_pos (delta t u : ℕ) : 0 < laneFeeLate delta t u := by
  unfold laneFeeLate; positivity

theorem laneFeeLate_le_one (delta t u : ℕ) : laneFeeLate delta t u ≤ 1 := by
  unfold laneFeeLate
  rw [div_le_one (by positivity)]
  first
    | exact one_le_pow₀ (by norm_num)
    | exact one_le_pow_of_one_le (by norm_num) _

theorem laneFeeAt_pos (t delta l L u : ℕ) : 0 < laneFeeAt t delta l L u := by
  unfold laneFeeAt
  split_ifs
  · exact laneFee_pos delta l L u
  · exact laneFeeLate_pos delta t u

theorem laneFeeAt_le_one (t delta l L u : ℕ) : laneFeeAt t delta l L u ≤ 1 := by
  unfold laneFeeAt
  split_ifs
  · exact laneFee_le_one delta l L u
  · exact laneFeeLate_le_one delta t u

/-- At a late date the guard fee is at least the early formula's fee. -/
theorem laneFee_le_laneFeeLate (delta l L t u : ℕ) :
    laneFee delta l L u ≤ laneFeeLate delta t u := by
  unfold laneFee laneFeeLate guardAge
  have h : min 11 (min delta (44 - t) - u) ≤ min 11 (max delta (l + L) - u) := by omega
  have p : (0 : ℚ) < 2 ^ min 11 (min delta (44 - t) - u) := by positivity
  rw [div_le_div_iff₀ (by positivity) p]
  have : (2 : ℚ) ^ min 11 (min delta (44 - t) - u) ≤ 2 ^ min 11 (max delta (l + L) - u) := by
    first
      | exact pow_le_pow_right₀ (by norm_num) h
      | exact pow_le_pow_right (by norm_num) h
  linarith

#print axioms laneFeeAt_early
#print axioms laneFeeAt_late
#print axioms laneFeeAt_pos
#print axioms laneFeeAt_le_one
#print axioms laneFee_le_laneFeeLate

end Uniform2754.OrderedAssign

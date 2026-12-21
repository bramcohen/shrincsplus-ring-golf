import Uniform2754OrderedOmission
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
/-!
UNTESTED (not built by the author).

Piece (23): the last-contact factor of the projected alternative, from `docs/Uniform2754ChainRepairPhysicalEndReview.md`,
"Projected alternative and exceptional histories": "Conditional on the target through t and on all helper paths the
last target contact must be in at most 2q possible positions.  Target directions after t have not been tested.  This
gives the necessary factor `2q / 2^min(11, 46 - t)`."

* `projFactor t q = 2q / 2^min 11 (46 - t)`;
* `projFactor_nonneg`, `projFactor_mono_q` (more load, larger factor), `projFactor_mono_t` (later date, larger factor:
  fewer untested directions);
* `projFactor_eq_contact_first` for `t <= 35` it is `2q/2048`, the first-batch terminal contact factor of
  `OrderedOmission.contactFactor false q`; `projFactor_36_eq_contact_second` at date 36 it is `2q/1024`, the
  second-batch factor `contactFactor true q`;
* `projFactor_le_contact_second`: for `t <= 36` the factor is at most `2q/1024`.

Consumer: the projected alternative price next to `OrderedPrice.orderedPrice`/`usedPrice` (the projected branch is
multiplied by this factor), and a consistency link with the omission contact factors.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedOmission

/-- The last-contact factor `2q / 2^min(11, 46 - t)` of the projected alternative. -/
def projFactor (t q : ℕ) : ℚ := 2 * (q : ℚ) / 2 ^ min 11 (46 - t)

theorem projFactor_nonneg (t q : ℕ) : 0 ≤ projFactor t q := by
  unfold projFactor
  have h1 : (0 : ℚ) ≤ 2 * (q : ℚ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have h2 : (0 : ℚ) ≤ 2 ^ min 11 (46 - t) := pow_nonneg (by norm_num) _
  exact div_nonneg h1 h2

theorem projFactor_mono_q {q q' : ℕ} (h : q ≤ q') (t : ℕ) : projFactor t q ≤ projFactor t q' := by
  unfold projFactor
  have hq : (q : ℚ) ≤ (q' : ℚ) := by exact_mod_cast h
  have h1 : 2 * (q : ℚ) ≤ 2 * (q' : ℚ) := by linarith
  have hc : (0 : ℚ) ≤ 2 ^ min 11 (46 - t) := pow_nonneg (by norm_num) _
  first
    | exact div_le_div_of_nonneg_right h1 hc
    | gcongr

theorem projFactor_mono_t {t t' : ℕ} (h : t ≤ t') (q : ℕ) : projFactor t q ≤ projFactor t' q := by
  unfold projFactor
  have h1 : (0 : ℚ) ≤ 2 * (q : ℚ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hpos : (0 : ℚ) < 2 ^ min 11 (46 - t') := by positivity
  have hexp : min 11 (46 - t') ≤ min 11 (46 - t) := by omega
  have hle : (2 : ℚ) ^ min 11 (46 - t') ≤ 2 ^ min 11 (46 - t) := by
    first
      | exact pow_le_pow_right₀ (by norm_num) hexp
      | exact pow_le_pow_right (by norm_num) hexp
  first
    | exact div_le_div_of_nonneg_left h1 hpos hle
    | exact div_le_div_of_le_left h1 hpos hle
    | gcongr

theorem projFactor_eq_contact_first {t : ℕ} (h : t ≤ 35) (q : ℕ) :
    projFactor t q = contactFactor false q := by
  have hm : min 11 (46 - t) = 11 := by omega
  unfold projFactor contactFactor
  rw [hm]
  norm_num

theorem projFactor_36_eq_contact_second (q : ℕ) : projFactor 36 q = contactFactor true q := by
  have hm : min 11 (46 - 36) = 10 := by decide
  unfold projFactor contactFactor
  rw [hm]
  norm_num

theorem projFactor_le_contact_second {t : ℕ} (h : t ≤ 36) (q : ℕ) :
    projFactor t q ≤ contactFactor true q :=
  (projFactor_mono_t h q).trans (le_of_eq (projFactor_36_eq_contact_second q))

#print axioms projFactor_nonneg
#print axioms projFactor_mono_q
#print axioms projFactor_mono_t
#print axioms projFactor_eq_contact_first
#print axioms projFactor_le_contact_second

end Uniform2754.OrderedOmission

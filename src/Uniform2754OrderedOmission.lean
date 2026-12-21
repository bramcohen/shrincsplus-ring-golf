import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

Piece (7) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`):
the omission place counts and the terminal-contact factors.

* "For the ordered branch take `J` and `H` from the positive-prefix reserve.  A count of `10J` plus
  `4*8H` covers all eight ordinary stages through 32 ...  At 33-36 use `10J` plus `3*8H`" and, for the
  extension to 37-44, "the additional prefix omission count is `3J` plus `6*8H`".  These are worst-case
  place counts, independent of visited states: `omissionPlaces t J H` for review date `t`.
* "The same necessary terminal contact costs at most `2q/2048` for the first batch and `2q/1024` for the
  second": `contactFactor`.

`J` and `H` stay parameters (from the positive-prefix reserve).

Consumer: the omission debit of the ordered branch (the review charges one omission debit per prefix
calculation); it sits next to `OrderedAssignFee`, `OrderedTerminalFee` and `OrderedDateTwelve`.  Nothing else
uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedOmission

/-- The worst-case omission place count at review date `t` (dates 27..44). -/
def omissionPlaces (t J H : ℕ) : ℕ :=
  if t ≤ 32 then 10 * J + 4 * (8 * H)
  else if t ≤ 36 then 10 * J + 3 * (8 * H)
  else 3 * J + 6 * (8 * H)

/-- The terminal-contact factor: `2q/2048` for the first batch (`false`), `2q/1024` for the second. -/
def contactFactor (second : Bool) (q : ℕ) : ℚ := 2 * (q : ℚ) / (if second then 1024 else 2048)

theorem omissionPlaces_early {t : ℕ} (h : t ≤ 32) (J H : ℕ) :
    omissionPlaces t J H = 10 * J + 32 * H := by
  unfold omissionPlaces; simp only [h, if_true]; omega

theorem omissionPlaces_mid {t : ℕ} (h1 : 33 ≤ t) (h2 : t ≤ 36) (J H : ℕ) :
    omissionPlaces t J H = 10 * J + 24 * H := by
  unfold omissionPlaces
  have a : ¬ t ≤ 32 := by omega
  simp only [a, h2, if_false, if_true]; omega

theorem omissionPlaces_late {t : ℕ} (h : 37 ≤ t) (J H : ℕ) :
    omissionPlaces t J H = 3 * J + 48 * H := by
  unfold omissionPlaces
  have a : ¬ t ≤ 32 := by omega
  have b : ¬ t ≤ 36 := by omega
  simp only [a, b, if_false]; omega

theorem omissionPlaces_mono {t : ℕ} {J J' H H' : ℕ} (hJ : J ≤ J') (hH : H ≤ H') :
    omissionPlaces t J H ≤ omissionPlaces t J' H' := by
  unfold omissionPlaces; split_ifs <;> omega

theorem omissionPlaces_zero (t : ℕ) : omissionPlaces t 0 0 = 0 := by
  unfold omissionPlaces; split_ifs <;> omega

theorem contactFactor_nonneg (second : Bool) (q : ℕ) : 0 ≤ contactFactor second q := by
  unfold contactFactor
  have h1 : (0 : ℚ) ≤ 2 * (q : ℚ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have h2 : (0 : ℚ) ≤ (if second = true then 1024 else 2048) := by split_ifs <;> norm_num
  exact div_nonneg h1 h2

theorem contactFactor_second (q : ℕ) : contactFactor true q = 2 * contactFactor false q := by
  unfold contactFactor
  first
    | (show (2 : ℚ) * q / 1024 = 2 * (2 * q / 2048); ring)
    | (simp; ring)
    | simp

theorem contactFactor_mono (second : Bool) {q q' : ℕ} (h : q ≤ q') :
    contactFactor second q ≤ contactFactor second q' := by
  unfold contactFactor
  have : (q : ℚ) ≤ q' := by exact_mod_cast h
  have hd : (0 : ℚ) < (if second then 1024 else 2048) := by split_ifs <;> norm_num
  have hn : 2 * (q : ℚ) ≤ 2 * (q' : ℚ) := by linarith
  first
    | exact div_le_div_of_nonneg_right hn hd.le
    | (gcongr)

#print axioms omissionPlaces_early
#print axioms omissionPlaces_mid
#print axioms omissionPlaces_late
#print axioms omissionPlaces_mono
#print axioms contactFactor_second
#print axioms contactFactor_mono

end Uniform2754.OrderedOmission

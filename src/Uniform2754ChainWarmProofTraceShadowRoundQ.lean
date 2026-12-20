import Mathlib.Data.Rat.Floor

/-! Upward rounding of a rational to a multiple of `2^-e` (UNTESTED).
Consumer: rational `M` and `A` entries of the class recurrence (ShadowClasses, ShadowUpper),
rounded up at every step; the rounded entry dominates the exact one. -/

namespace WarmCore.Intake.Shadow

/-- Round `x` up to the next multiple of `1 / 2^e`. -/
def upQ (e : ℕ) (x : ℚ) : ℚ := (⌈x * 2 ^ e⌉ : ℚ) / 2 ^ e

theorem upQ_ge (e : ℕ) (x : ℚ) : x ≤ upQ e x := by
  have hp : (0 : ℚ) < 2 ^ e := by positivity
  unfold upQ
  rw [le_div_iff₀ hp]
  exact Int.le_ceil _

theorem upQ_lt (e : ℕ) (x : ℚ) : upQ e x < x + 1 / 2 ^ e := by
  have hp : (0 : ℚ) < 2 ^ e := by positivity
  unfold upQ
  rw [div_lt_iff₀ hp, add_mul, one_div, inv_mul_cancel₀ hp.ne']
  exact Int.ceil_lt_add_one _

theorem upQ_mono (e : ℕ) {x y : ℚ} (h : x ≤ y) : upQ e x ≤ upQ e y := by
  have hp : (0 : ℚ) < 2 ^ e := by positivity
  unfold upQ
  apply div_le_div_of_nonneg_right _ hp.le
  exact_mod_cast Int.ceil_mono (mul_le_mul_of_nonneg_right h hp.le)

theorem upQ_nonneg (e : ℕ) {x : ℚ} (h : 0 ≤ x) : 0 ≤ upQ e x :=
  le_trans h (upQ_ge e x)

/-- Rounding a sum of rounded terms: a stored upper bound stays an upper bound. -/
theorem upQ_add_le (e : ℕ) {x y a b : ℚ} (hx : x ≤ a) (hy : y ≤ b) :
    x + y ≤ upQ e (a + b) :=
  le_trans (add_le_add hx hy) (upQ_ge e _)

#print axioms upQ_ge
#print axioms upQ_lt
#print axioms upQ_mono
#print axioms upQ_nonneg
#print axioms upQ_add_le

end WarmCore.Intake.Shadow

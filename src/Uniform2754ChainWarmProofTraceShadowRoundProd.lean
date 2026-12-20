import Uniform2754ChainWarmProofTraceShadowRoundQ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounded products (UNTESTED).
A route step multiplies a stored rounded entry by a rounded cube rate and rounds the result up
again. `upQ_upQ`: rounding is idempotent. `upQ_mul_ge`: the rounded product dominates the exact
product of the underlying nonnegative values. `upQ_mul_error`: with errors `d` on both factors the
product of the rounded factors exceeds the exact product by at most `d (x + y) + d^2`.
Consumer: the one-step rounding bound for the upper-rounded class recurrence (w7's ShadowClasses /
ShadowUpper), which combines these with `readK_upQ_le` per route step. -/

namespace WarmCore.Intake.Shadow

theorem upQ_upQ (e : ℕ) (x : ℚ) : upQ e (upQ e x) = upQ e x := by
  have h2 : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold upQ
  have : (⌈x * 2 ^ e⌉ : ℚ) / 2 ^ e * 2 ^ e = (⌈x * 2 ^ e⌉ : ℚ) := div_mul_cancel₀ _ h2
  rw [this, Int.ceil_intCast]

theorem upQ_mul_ge (e : ℕ) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ upQ e (upQ e x * upQ e y) := by
  refine le_trans ?_ (upQ_ge e _)
  exact mul_le_mul (upQ_ge e x) (upQ_ge e y) hy (le_trans hx (upQ_ge e x))

theorem upQ_mul_error (e : ℕ) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    upQ e x * upQ e y ≤ x * y + (1 / 2 ^ e) * (x + y) + (1 / 2 ^ e) ^ 2 := by
  have h1 := upQ_ge e x
  have h2 := upQ_ge e y
  have h3 := upQ_lt e x
  have h4 := upQ_lt e y
  set d : ℚ := 1 / 2 ^ e with hd
  have hd0 : 0 ≤ d := by positivity
  nlinarith [mul_le_mul h3.le h4.le (le_trans hy h2) (by linarith)]

theorem upQ_mul_lt (e : ℕ) (u v : ℚ) : upQ e (u * v) < u * v + 1 / 2 ^ e := upQ_lt e (u * v)

#print axioms upQ_upQ
#print axioms upQ_mul_ge
#print axioms upQ_mul_error
#print axioms upQ_mul_lt

end WarmCore.Intake.Shadow

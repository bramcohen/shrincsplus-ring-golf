import Uniform2754ChainWarmProofTraceShadowWeightReadout
import Uniform2754ChainWarmProofTraceShadowRoundQ
import Mathlib.Tactic.Linarith

/-! Readout with rounded-up entries (UNTESTED).
If every coefficient `K d` is replaced by `upQ e (K d)`, the readout only goes up, and by at most
`2^-e * p^q * sum_{d <= N} (q)_(s+d)`; with a relative bound `K' d <= c * K d` on nonnegative
coefficients the readout is at most `c` times the exact readout.
Consumer: the upper-rounded class recurrence of w7's ShadowClasses / ShadowUpper, whose
per-load readout is `readK` of the rounded entries. -/

namespace WarmCore.Intake.Shadow

/-- Rounding every coefficient up can only raise the readout. -/
theorem readK_upQ_ge (N e : ℕ) {p : ℚ} (q s : ℕ) (hp : 0 ≤ p) (K : ℕ → ℚ) :
    readK N p q s K ≤ readK N p q s (fun d => upQ e (K d)) :=
  readK_mono N q s hp fun d => upQ_ge e (K d)

/-- A relative bound on the coefficients gives the same relative bound on the readout. -/
theorem readK_scale_le (N : ℕ) {p : ℚ} (q s : ℕ) (hp : 0 ≤ p) {K K' : ℕ → ℚ} (c : ℚ)
    (h : ∀ d, K' d ≤ c * K d) : readK N p q s K' ≤ c * readK N p q s K := by
  rw [← readK_smul]
  exact readK_mono N q s hp h

/-- Rounding up to a multiple of `2^-e` costs at most `2^-e` per coefficient, so the readout
rises by at most `2^-e` times the readout of the constant vector `1`. -/
theorem readK_upQ_le (N e : ℕ) {p : ℚ} (q s : ℕ) (hp : 0 ≤ p) (K : ℕ → ℚ) :
    readK N p q s (fun d => upQ e (K d))
      ≤ readK N p q s K + (1 / 2 ^ e) * readK N p q s (fun _ => 1) := by
  rw [← readK_smul, ← readK_add]
  exact readK_mono N q s hp fun d => by
    have := upQ_lt e (K d)
    linarith

#print axioms readK_upQ_ge
#print axioms readK_scale_le
#print axioms readK_upQ_le

end WarmCore.Intake.Shadow

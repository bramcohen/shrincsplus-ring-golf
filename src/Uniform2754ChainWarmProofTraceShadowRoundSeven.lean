import Uniform2754ChainWarmProofTraceShadowRoundChain
import Mathlib.Algebra.GeomSum.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Seven-stage closed form (UNTESTED).
For the cube rounding factor `a = 1 + eps` with `0 <= eps <= 1/128` (the stages use `eps = 2^-24`):
`(1 + eps)^7 <= 1 + 8 * eps` (`seven_pow_le`), and the seven-stage rounded orbit satisfies
`roundIter e a x0 7 <= (1 + 8 * eps) * (x0 + 7 / 2^e)` for `x0 >= 0` (`roundIter_seven`).
Consumer: the seven-stage rounded cube-rate recurrence of w7's ShadowClasses / ShadowUpper, as a
single explicit factor `1 + 8 * 2^-24` plus an explicit additive term. -/

namespace WarmCore.Intake.Shadow

theorem seven_pow_le {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 128) : (1 + ε) ^ 7 ≤ 1 + 8 * ε := by
  have e : (1 + ε) ^ 7
      = 1 + 7 * ε + 21 * ε ^ 2 + 35 * ε ^ 3 + 35 * ε ^ 4 + 21 * ε ^ 5 + 7 * ε ^ 6 + ε ^ 7 := by
    ring
  have hle : ε ≤ 1 := by linarith
  have p3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hle (by norm_num)
  have p4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hle (by norm_num)
  have p5 : ε ^ 5 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hle (by norm_num)
  have p6 : ε ^ 6 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hle (by norm_num)
  have p7 : ε ^ 7 ≤ ε ^ 2 := pow_le_pow_of_le_one h0 hle (by norm_num)
  have p2 : ε ^ 2 ≤ ε * (1 / 128) := by nlinarith
  rw [e]
  linarith

theorem roundIter_seven (e : ℕ) {ε : ℚ} (x0 : ℚ) (hx : 0 ≤ x0) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 128) :
    roundIter e (1 + ε) x0 7 ≤ (1 + 8 * ε) * (x0 + 7 / 2 ^ e) := by
  have ha : 0 ≤ 1 + ε := by linarith
  have h := roundIter_le e x0 ha 7
  have hp := seven_pow_le h0 h1
  have hsum : ∑ i ∈ Finset.range 7, (1 + ε) ^ i ≤ 7 * (1 + 8 * ε) := by
    have : ∀ i ∈ Finset.range 7, (1 + ε) ^ i ≤ 1 + 8 * ε := by
      intro i hi
      have hi7 : i ≤ 7 := by have := Finset.mem_range.mp hi; omega
      exact le_trans (pow_le_pow_right₀ (by linarith) hi7) hp
    have := Finset.sum_le_card_nsmul _ _ _ this
    simpa using this
  have hd : (0 : ℚ) ≤ 1 / 2 ^ e := by positivity
  have h2 : (1 / 2 ^ e) * ∑ i ∈ Finset.range 7, (1 + ε) ^ i ≤ (1 / 2 ^ e) * (7 * (1 + 8 * ε)) :=
    mul_le_mul_of_nonneg_left hsum hd
  have h3 : (1 + ε) ^ 7 * x0 ≤ (1 + 8 * ε) * x0 := mul_le_mul_of_nonneg_right hp hx
  have h4 : (1 / 2 ^ e) * (7 * (1 + 8 * ε)) = (1 + 8 * ε) * (7 / 2 ^ e) := by ring
  nlinarith

#print axioms seven_pow_le
#print axioms roundIter_seven

end WarmCore.Intake.Shadow

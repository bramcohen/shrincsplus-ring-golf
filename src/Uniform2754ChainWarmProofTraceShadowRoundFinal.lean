import Uniform2754ChainWarmProofTraceShadowRoundReadout
import Uniform2754ChainWarmProofTraceShadowRoundSeven

/-! Seven-stage rounding loss of the readout as one number (UNTESTED).
For rates with row sums at most `W = 1 + 2^-24` and seven stages, the loss bound of
`readK_vec` is at most `(1 + 8 * 2^-24) * (d0 + 7 / 2^e) * (p^q * (3 * q! - 1))`.
Consumer: the certificate's seven-stage rounding loss in w7's ShadowClasses / ShadowUpper: one
explicit factor to compare against the gate. -/

namespace WarmCore.Intake.Shadow

theorem geom_seven_le {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 128) :
    ∑ i ∈ Finset.range 7, (1 + ε) ^ i ≤ 7 * (1 + 8 * ε) := by
  have hp := seven_pow_le h0 h1
  have : ∀ i ∈ Finset.range 7, (1 + ε) ^ i ≤ 1 + 8 * ε := by
    intro i hi
    have hi7 : i ≤ 7 := by have := Finset.mem_range.mp hi; omega
    exact le_trans (pow_le_pow_right₀ (by linarith) hi7) hp
  have := Finset.sum_le_card_nsmul _ _ _ this
  simpa using this

theorem loss_seven_le (e : ℕ) {ε d0 : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 128) (hd0 : 0 ≤ d0) :
    (1 + ε) ^ 7 * d0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range 7, (1 + ε) ^ i
      ≤ (1 + 8 * ε) * (d0 + 7 / 2 ^ e) := by
  have hp := seven_pow_le h0 h1
  have hs := geom_seven_le h0 h1
  have hd : (0 : ℚ) ≤ 1 / 2 ^ e := by positivity
  have h2 : (1 / 2 ^ e) * ∑ i ∈ Finset.range 7, (1 + ε) ^ i ≤ (1 / 2 ^ e) * (7 * (1 + 8 * ε)) :=
    mul_le_mul_of_nonneg_left hs hd
  have h3 : (1 + ε) ^ 7 * d0 ≤ (1 + 8 * ε) * d0 := mul_le_mul_of_nonneg_right hp hd0
  have h4 : (1 / 2 ^ e) * (7 * (1 + 8 * ε)) = (1 + 8 * ε) * (7 / 2 ^ e) := by ring
  nlinarith

theorem readK_vec_seven (e N : ℕ) {p : ℚ} (q s : ℕ) (hp : 0 ≤ p) (S : Finset ℕ)
    (w : ℕ → ℕ → ℚ) (hw : ∀ j i, 0 ≤ w j i) {d0 : ℚ}
    (hW : ∀ j, ∑ i ∈ S, w j i ≤ 1 + 1 / 2 ^ 24) (hd0 : 0 ≤ d0) (x v : ℕ → ℕ → ℚ)
    (hx : ∀ k j, x (k + 1) j = ∑ i ∈ S, w j i * x k i)
    (hv : ∀ k j, v (k + 1) j = upQ e (∑ i ∈ S, w j i * v k i))
    (h0 : ∀ j, v 0 j ≤ x 0 j + d0) :
    readK N p q s (v 7) ≤ readK N p q s (x 7)
      + ((1 + 8 / 2 ^ 24) * (d0 + 7 / 2 ^ e)) * (p ^ q * (3 * q.factorial - 1)) := by
  have hε0 : (0 : ℚ) ≤ 1 / 2 ^ 24 := by positivity
  have hε1 : (1 : ℚ) / 2 ^ 24 ≤ 1 / 128 := by norm_num
  have hW0 : (0 : ℚ) ≤ 1 + 1 / 2 ^ 24 := by linarith
  have h := readK_vec e N q s hp S w hw hW hd0 x v hx hv h0 7 hW0
  have hl := loss_seven_le e hε0 hε1 hd0
  have hpq : 0 ≤ p ^ q * (3 * (q.factorial : ℚ) - 1) := by
    have : (1 : ℚ) ≤ 3 * q.factorial := by
      have := Nat.factorial_pos q
      have h1 : (1 : ℚ) ≤ q.factorial := by exact_mod_cast this
      linarith
    exact mul_nonneg (pow_nonneg hp q) (by linarith)
  have e8 : (1 + 8 * (1 / 2 ^ 24 : ℚ)) = 1 + 8 / 2 ^ 24 := by ring
  rw [e8] at hl
  have := mul_le_mul_of_nonneg_right hl hpq
  linarith

#print axioms geom_seven_le
#print axioms loss_seven_le
#print axioms readK_vec_seven

end WarmCore.Intake.Shadow

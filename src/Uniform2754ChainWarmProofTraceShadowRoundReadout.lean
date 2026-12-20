import Uniform2754ChainWarmProofTraceShadowRoundVec
import Uniform2754ChainWarmProofTraceShadowReadoutOnes

/-! Rounded readout error as one explicit bound (UNTESTED).
`readK_err`: if `K' d <= K d + D` for all `d` (`D >= 0`) the readouts satisfy
`readK K' <= readK K + D * (p^q * (3 * q! - 1))`. `readK_vec`: for the exact and stored vectors of a
rounded recurrence (`vec_error`) the per-load readout error after `k` stages is at most
`(W^k * d0 + 2^-e * sum_{i<k} W^i) * (p^q * (3 * q! - 1))`.
Consumer: the per-load gross of the upper-rounded class recurrence in w7's ShadowClasses /
ShadowUpper (the seven-stage rounding loss of the certificate, `k = 7`). -/

namespace WarmCore.Intake.Shadow

theorem readK_err (N : ℕ) {p : ℚ} (q s : ℕ) (hp : 0 ≤ p) (K K' : ℕ → ℚ) {D : ℚ} (hD : 0 ≤ D)
    (h : ∀ d, K' d ≤ K d + D) :
    readK N p q s K' ≤ readK N p q s K + D * (p ^ q * (3 * q.factorial - 1)) := by
  have h1 : readK N p q s K' ≤ readK N p q s (fun d => K d + D * 1) :=
    readK_mono N q s hp fun d => by simpa using h d
  have h2 : readK N p q s (fun d => K d + D * 1)
      = readK N p q s K + D * readK N p q s (fun _ => 1) := by
    rw [readK_add N p q s K (fun _ => D * 1)]
    congr 1
    exact readK_smul N p q s D (fun _ => 1)
  have h3 : D * readK N p q s (fun _ => 1) ≤ D * (p ^ q * (3 * q.factorial - 1)) :=
    mul_le_mul_of_nonneg_left (readK_ones_le N q s hp) hD
  linarith

theorem readK_vec (e N : ℕ) {p : ℚ} (q s : ℕ) (hp : 0 ≤ p) (S : Finset ℕ) (w : ℕ → ℕ → ℚ)
    (hw : ∀ j i, 0 ≤ w j i) {W d0 : ℚ} (hW : ∀ j, ∑ i ∈ S, w j i ≤ W) (hd0 : 0 ≤ d0)
    (x v : ℕ → ℕ → ℚ)
    (hx : ∀ k j, x (k + 1) j = ∑ i ∈ S, w j i * x k i)
    (hv : ∀ k j, v (k + 1) j = upQ e (∑ i ∈ S, w j i * v k i))
    (h0 : ∀ j, v 0 j ≤ x 0 j + d0) (k : ℕ) (hW0 : 0 ≤ W) :
    readK N p q s (v k) ≤ readK N p q s (x k)
      + (W ^ k * d0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range k, W ^ i)
        * (p ^ q * (3 * q.factorial - 1)) := by
  have hD : 0 ≤ W ^ k * d0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range k, W ^ i := by
    have : 0 ≤ ∑ i ∈ Finset.range k, W ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hW0 i
    positivity
  exact readK_err N q s hp (x k) (v k) hD fun d => vec_error e S w hw hW hd0 x v hx hv h0 k d

#print axioms readK_err
#print axioms readK_vec

end WarmCore.Intake.Shadow

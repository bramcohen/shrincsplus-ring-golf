import Uniform2754ChainWarmProofTraceShadowRoundStep
import Uniform2754ChainWarmProofTraceShadowRoundIter

/-! Rounded vector recurrence over several stages (UNTESTED).
`x k` is the exact vector, `v k` the stored upper-rounded vector: `x (k+1) j = sum_i w j i * x k i`
and `v (k+1) j = upQ e (sum_i w j i * v k i)` with rates `w >= 0`.
`vec_dominates`: `x k j <= v k j` at every stage. `vec_error`: if every row sum of `w` is at most
`W` and the initial error is at most `d0`, then `v k j <= x k j + W^k * d0 + 2^-e * sum_{i<k} W^i`.
Consumer: the seven-stage upper-rounded class recurrence of w7's ShadowClasses / ShadowUpper, for a
whole vector of class entries (apply with `k = 7`). -/

namespace WarmCore.Intake.Shadow

theorem vec_dominates (e : ℕ) {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ) (hw : ∀ j i, 0 ≤ w j i)
    (x v : ℕ → ι → ℚ)
    (hx : ∀ k j, x (k + 1) j = ∑ i ∈ S, w j i * x k i)
    (hv : ∀ k j, v (k + 1) j = upQ e (∑ i ∈ S, w j i * v k i))
    (h0 : ∀ j, x 0 j ≤ v 0 j) : ∀ k j, x k j ≤ v k j := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro j
    rw [hx, hv]
    exact stepQ_ge e S (w j) (x k) (v k) (hw j) fun i _ => ih i

theorem vec_error (e : ℕ) {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ) (hw : ∀ j i, 0 ≤ w j i)
    {W d0 : ℚ} (hW : ∀ j, ∑ i ∈ S, w j i ≤ W) (hd0 : 0 ≤ d0)
    (x v : ℕ → ι → ℚ)
    (hx : ∀ k j, x (k + 1) j = ∑ i ∈ S, w j i * x k i)
    (hv : ∀ k j, v (k + 1) j = upQ e (∑ i ∈ S, w j i * v k i))
    (h0 : ∀ j, v 0 j ≤ x 0 j + d0) (k : ℕ) (j : ι) :
    v k j ≤ x k j + (W ^ k * d0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range k, W ^ i) := by
  have hW0 : 0 ≤ W := by
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi⟩ := hS
      exact le_trans (Finset.sum_nonneg fun i _ => hw j i) (hW j)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      simpa [hS] using hW j
  let D : ℕ → ℚ := fun k => W ^ k * d0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range k, W ^ i
  have hD0 : ∀ k, 0 ≤ D k := fun k => by
    have : 0 ≤ ∑ i ∈ Finset.range k, W ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hW0 i
    positivity
  have hDs : ∀ k, D (k + 1) = W * D k + 1 / 2 ^ e := fun k => by
    show W ^ (k + 1) * d0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range (k + 1), W ^ i
        = W * (W ^ k * d0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range k, W ^ i) + 1 / 2 ^ e
    rw [geom_succ]; ring
  show v k j ≤ x k j + D k
  induction k generalizing j with
  | zero => simpa [D] using h0 j
  | succ k ih =>
    rw [hv, hx]
    have h1 := stepQ_err e S (w j) (x k) (v k) (D k) (hw j) fun i _ => ih i
    have h2 : D k * ∑ i ∈ S, w j i ≤ D k * W := mul_le_mul_of_nonneg_left (hW j) (hD0 k)
    have h3 := hDs k
    have h4 : D k * W = W * D k := mul_comm _ _
    linarith

#print axioms vec_dominates
#print axioms vec_error

end WarmCore.Intake.Shadow

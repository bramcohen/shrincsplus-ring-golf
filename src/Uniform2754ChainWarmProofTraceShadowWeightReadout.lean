import Uniform2754ChainWarmProofTraceShadowExpand
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! Weight-sum readout `p^q * sum_{d <= N} K d * (q)_(s+d)` (UNTESTED).
The reusable form of the formal-run readout: nonnegativity, monotonicity in the coefficients,
linearity, and cut-off invariance for `q <= N`. Consumer: w7's `evalK` / gross bound
(ShadowRun, ShadowUpper, ShadowClasses), the per-load certificate at the top cut-off `N`. -/

namespace WarmCore.Intake.Shadow

/-- The readout of a coefficient vector `K` at load `q`, shifted by the touched count `s`. -/
noncomputable def readK (N : ℕ) (p : ℚ) (q s : ℕ) (K : ℕ → ℚ) : ℚ :=
  p ^ q * ∑ d ∈ Finset.range (N + 1), K d * (q.descFactorial (s + d) : ℚ)

theorem readK_trunc {q N M : ℕ} (p : ℚ) (s : ℕ) (K : ℕ → ℚ) (hq : q ≤ N) (hNM : N ≤ M) :
    readK M p q s K = readK N p q s K := by
  unfold readK
  rw [sum_trunc (s := s) K hq hNM]

theorem readK_nonneg (N : ℕ) {p : ℚ} (q s : ℕ) {K : ℕ → ℚ} (hp : 0 ≤ p) (hK : ∀ d, 0 ≤ K d) :
    0 ≤ readK N p q s K :=
  mul_nonneg (pow_nonneg hp q)
    (Finset.sum_nonneg fun d _ => mul_nonneg (hK d) (Nat.cast_nonneg _))

theorem readK_mono (N : ℕ) {p : ℚ} (q s : ℕ) {K K' : ℕ → ℚ} (hp : 0 ≤ p)
    (h : ∀ d, K d ≤ K' d) : readK N p q s K ≤ readK N p q s K' :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (Nat.cast_nonneg _))
    (pow_nonneg hp q)

theorem readK_add (N : ℕ) (p : ℚ) (q s : ℕ) (K K' : ℕ → ℚ) :
    readK N p q s (fun d => K d + K' d) = readK N p q s K + readK N p q s K' := by
  unfold readK
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

theorem readK_smul (N : ℕ) (p : ℚ) (q s : ℕ) (c : ℚ) (K : ℕ → ℚ) :
    readK N p q s (fun d => c * K d) = c * readK N p q s K := by
  unfold readK
  have h : ∑ d ∈ Finset.range (N + 1), c * K d * (q.descFactorial (s + d) : ℚ)
      = c * ∑ d ∈ Finset.range (N + 1), K d * (q.descFactorial (s + d) : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [h]
  ring

/-- Sum of readouts over a finite family: the aggregate over classes. -/
theorem readK_sum (N : ℕ) (p : ℚ) (q s : ℕ) {ι : Type*} (S : Finset ι) (K : ι → ℕ → ℚ) :
    readK N p q s (fun d => ∑ i ∈ S, K i d) = ∑ i ∈ S, readK N p q s (K i) := by
  unfold readK
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

#print axioms readK_trunc
#print axioms readK_nonneg
#print axioms readK_mono
#print axioms readK_add
#print axioms readK_smul
#print axioms readK_sum

end WarmCore.Intake.Shadow

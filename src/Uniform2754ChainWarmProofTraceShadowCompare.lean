import Uniform2754ChainWarmProofTraceShadowScale

namespace WarmCore.Intake.Shadow.AgePoly
open Finset

def multiplier (b v : ℕ) := b^v * (Nat.factorial 9 / v.factorial)

theorem multiplier_eq (b v : ℕ) (hv : v ≤ 9) :
    multiplier b v = b^v * Nat.descFactorial 9 (9-v) := by
  have h := Nat.factorial_mul_descFactorial (show 9-v ≤ 9 by omega)
  rw [Nat.sub_sub_self hv] at h
  unfold multiplier
  congr 1
  exact Nat.div_eq_of_eq_mul_left (Nat.factorial_pos v) (h.symm.trans (Nat.mul_comm _ _))

variable {σ : Type}

theorem compare {a b U m M B : ℕ} (ha : 0 < a) (hm : m ≤ M) (hM : M ≤ min 9 U)
    (N base : ℕ) (src : ℕ → ℕ → σ) (K : σ → ℕ → ℚ)
    (Z W : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (S : ℚ) (hS : 0 < S) (y : ℕ)
    (hp : ∀ v ≤ m, agePlane N base src ((b : ℚ)/a) K U v (m-v) =
      (C v (m-v) : ℚ) / (a : ℚ)^(U-v) / S)
    (hz : ∀ v ≤ m, Lane B (m-v) (Z v) (C v (m-v)) (W v))
    (cap : ∑ v ∈ range (M+1), multiplier b v * W v < B)
    (test : (∑ v ∈ range (M+1), B^v * (multiplier b v * Z v)) / B^m % B ≤
      (a^U * Nat.factorial 9) * y) :
    ageY N base src ((b : ℚ)/a) K U m ≤ (y : ℚ) / S := by
  rw [Lane.diagonal hm Z W C _ hz cap] at test
  have hd : 0 < (a : ℚ)^U * Nat.factorial 9 :=
    mul_pos (pow_pos (by exact_mod_cast ha) _) (by exact_mod_cast Nat.factorial_pos _)
  have e : ageY N base src ((b : ℚ)/a) K U m =
      ((∑ v ∈ range (m+1), multiplier b v * C v (m-v) : ℕ) : ℚ) /
        ((a : ℚ)^U * Nat.factorial 9) / S := by
    rw [ageY, Nat.cast_sum, sum_div, sum_div]
    apply sum_congr rfl
    intro v hv
    simp only [mem_range] at hv
    have h9 : v ≤ 9 := by omega
    rw [hp v (by omega), div_mul_eq_mul_div,
        AgeTerm.diagonal_scale h9 _ _ _ _ (by exact_mod_cast ha.ne'),
        Nat.sub_add_cancel (show v ≤ U by omega), multiplier_eq b v h9]
    push_cast
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hS.le
  apply (div_le_iff₀ hd).mpr
  rw [mul_comm (y : ℚ)]
  exact_mod_cast test

#print axioms compare
end WarmCore.Intake.Shadow.AgePoly

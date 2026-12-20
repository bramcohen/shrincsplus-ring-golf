import Uniform2754CarrierThirdMoment

/-! Nonnegative moment coefficients let us pay each physical target
independently before summing over a band. -/
namespace Uniform2754.CarrierThird
open Polynomial Finset
noncomputable section

def Positive (P : BiQ) := ∀ t s, 0 ≤ ((P.coeff t).coeff s)

theorem Positive.add {P Q : BiQ} (hp : Positive P) (hq : Positive Q) :
    Positive (P+Q) := by
  intro t s
  simp only [coeff_add]
  exact add_nonneg (hp t s) (hq t s)

theorem Positive.mul {P Q : BiQ} (hp : Positive P) (hq : Positive Q) :
    Positive (P*Q) := by
  intro t s
  rw [coeff_mul,finsetSum_coeff]
  refine sum_nonneg fun i _ => ?_
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hp _ _) (hq _ _)

theorem one_pos : Positive 1 := by
  intro t s
  rw [coeff_one]
  split <;> simp [coeff_one]
  split <;> simp

theorem Positive.pow {P : BiQ} (hp : Positive P) (n : ℕ) : Positive (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_pos
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem x_pos : Positive X := by
  intro t s
  rw [coeff_X]
  split <;> simp [coeff_one]
  split <;> simp

theorem inner_pos : Positive (C X) := by
  intro t s
  rw [coeff_C]
  split <;> simp [coeff_X]
  split <;> simp

theorem scalar_pos (q : ℚ) (h : 0 ≤ q) : Positive (scalar q) := by
  intro t s
  rw [scalar,RingHom.comp_apply,coeff_C]
  split
  · rw [coeff_C]
    split <;> simp [h]
  · simp

theorem two_pos : Positive 2 := by
  simpa only [map_ofNat] using scalar_pos 2 (by norm_num)

theorem three_pos : Positive 3 := by
  simpa only [map_ofNat] using scalar_pos 3 (by norm_num)

theorem moments_pos (a b c d : ℕ) : Positive (A^a * B^b * (D+2*S)^c * D^d) := by
  have hA : Positive A := one_pos.add x_pos
  have hB : Positive B := (one_pos.add inner_pos).add x_pos
  have third := scalar_pos (1/3) (by norm_num)
  have hS : Positive S := third.mul inner_pos
  have hD : Positive D := third.mul ((three_pos.add inner_pos).add x_pos)
  exact (((hA.pow a).mul (hB.pow b)).mul ((hD.add (two_pos.mul hS)).pow c)).mul (hD.pow d)

#print axioms moments_pos
end
end Uniform2754.CarrierThird

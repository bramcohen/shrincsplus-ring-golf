import Uniform2754OrderedGapRate
import Uniform2754ChainRepairGapClipCost
import Uniform2754OrderedGapPolynomial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch Polynomial
noncomputable section
set_option maxHeartbeats 2600000
variable {n u b : ℕ} {g : Fin n → Status}

/-- Mask choices of one total degree, with the factor from the successor bound included. -/
def degreeMass (g : Fin n → Status) (u b r : ℕ) : ℚ :=
  ∑ p : Pick (Fin n), if load p false + load p true = r
    then weight g u b p * 16^r else 0

private theorem mass_eq (g : Fin n → Status) (u b r : ℕ) :
    degreeMass g u b r = (∏ j : Fin n, (1 + C (loadRate g u b j) * Polynomial.X)).coeff r := by
  have e := polynomial (C : ℚ →+* Polynomial ℚ) (C 16 * Polynomial.X) (C 16 * Polynomial.X) g u b
  have id (j : Fin n) :
      1 + C (sideRate (g j) u b (some false)) * (C 16 * Polynomial.X) +
        C (sideRate (g j) u b (some true)) * (C 16 * Polynomial.X) =
        1 + C (loadRate g u b j) * Polynomial.X := by
    rw [loadRate,map_mul,map_add]
    ring
  simp only [id] at e
  rw [← e,finsetSum_coeff]
  refine sum_congr rfl fun p _ => ?_
  rw [←pow_add,mul_pow,←map_pow,←mul_assoc,←map_mul,coeff_C_mul_X_pow]
  by_cases h : load p false + load p true = r
  · simp [h]
  simp [h,Ne.symm h]

def grantMass (n r : ℕ) : ℚ := ((2*(n:ℚ)+12)/128)^r / r.factorial

theorem degreeMass_le (hu : Width u) (hb : b < 11) (h : Limit4 b g) (r : ℕ) :
    degreeMass g u b r ≤ grantMass n r := by
  rw [mass_eq]
  exact (coeff_prod_bound univ _ rate_nn r).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (sum_nonneg fun i _ => rate_nn i) (rate_sum hu hb h) _) (by positivity))

/-- Charge discarded states against a nonnegative continuation at each new load. -/
theorem charge_growth (hu : Width u) (hb : b < 11) (h : Limit4 b g)
    {w : Paired.Window} (hw : Describes b g w) (t : ℕ) (L : ℕ → ℚ) (pos : ∀ a,0 ≤ L a) :
    (∑ p : Pick (Fin n), weight g u b p *
       (16^(load p false + load p true) * L (min n (t+(load p false + load p true))))) ≤
      ∑ r ∈ range (n+1), grantMass n r * L (min n (t+r)) := by
  refine le_trans (b:=∑ r ∈ range (n+1), degreeMass g u b r * L (min n (t+r))) ?_
    (sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (degreeMass_le hu hb h r) (pos _))
  simp only [degreeMass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun p _ => ?_)
  by_cases e : weight g u b p = 0
  · simp [e]
  have z := capLoads hw e
  rw [sum_ite_eq,if_pos (mem_range.mpr (by omega)),mul_assoc]

#print axioms degreeMass_le
#print axioms charge_growth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

import Uniform2754CarrierFourthPaths

/-! Transfer the future reuse variable through the marks created by
the current path. This is the rational form of the packed scatter. -/
namespace Uniform2754.CarrierDerivative.FourthMenu
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1500000

def factor (v x y : ℕ) : ℚ :=
  ∑ j ∈ range (v+1), if y=x+j then (v.choose j : ℚ) else 0

theorem factor_nn (v x y : ℕ) : 0 ≤ factor v x y :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem scatter_row (L V y : ℕ) (rs : List FourthMenu) :
    row L V y rs = ∑ v ∈ range (V+1), ∑ x ∈ range (V-v+1),
      cost L v x rs * factor v x y := by
  simp only [row,factor,mul_sum,mul_ite,mul_zero]

theorem truncate (P : ℚ[X]) (n : ℕ) (zero : ∀ x, n < x → P.coeff x = 0) :
    P = ∑ x ∈ range (n+1), C (P.coeff x) * X^x := by
  ext x
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  · exact zero x (by omega)

theorem scatter_charge (q : ℚ) (P : ℚ[X]) (n v y : ℕ)
    (zero : ∀ x, n < x → P.coeff x = 0) :
    (C q * (1+X)^v * P).coeff y =
      ∑ x ∈ range (n+1), q * P.coeff x * factor v x y := by
  conv_lhs => rw [truncate P n zero]
  rw [mul_sum,finsetSum_coeff,add_comm (1:ℚ[X]),add_pow]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,sum_mul,finsetSum_coeff,factor,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : C q * (X^j * (1:ℚ[X])^(v-j) * (v.choose j : ℚ[X])) *
      (C (P.coeff x) * X^x) = C (q * P.coeff x * (v.choose j : ℚ)) * X^(x+j) := by
    rw [one_pow,pow_add,map_mul,map_mul,map_natCast]
    ring
  rw [e,coeff_C_mul_X_pow,mul_ite,mul_zero]

#print axioms scatter_charge
end
end Uniform2754.CarrierDerivative.FourthMenu

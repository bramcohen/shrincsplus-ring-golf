import Alias29Powers
import Alias29PortCostSound
namespace Uniform2753.Service.Fee.Ordinary
open Alias29.Signing Alias29.SearchCost
noncomputable section

theorem hardCap : rate 3744996 ^ (1506183:ℕ) ≤ 160 := by
  refine le_trans ?_ (by norm_num : (2:ℝ)^(7:ℕ) ≤ 160)
  rw [rate_pow,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem baseCap {n : ℕ} (h : n ≤ 2*S) : (n:ℝ)/S ≤ 160 := by
  rw [div_le_iff₀ S_pos]
  have b : n ≤ 160*S := h.trans (Nat.mul_le_mul_right S (by decide))
  exact_mod_cast b

#print axioms hardCap
#print axioms baseCap
end
end Uniform2753.Service.Fee.Ordinary

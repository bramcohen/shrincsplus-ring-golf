import Uniform2752LargeFirstDirectionCharge

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff

/-- Different tapes can contribute to the same history. The required budget is
pointwise on histories and only counts compatible tapes. -/
theorem pool_histories {I H : Type} [Fintype H] (D : Finset I) (fits : I → H → Prop)
    (weight bill : I → ℚ) (price : H → ℚ) (scale : ℚ)
    (scale0 : 0 ≤ scale) (price0 : ∀ x, 0 ≤ price x)
    (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (localBill : ∀ i ∈ D, bill i ≤ scale * ∑ x with fits i x, price x)
    (budget : ∀ x, (∑ i ∈ D with fits i x, weight i) ≤ 1) :
    (∑ i ∈ D, weight i * bill i) ≤ scale * ∑ x, price x := by
  calc
    _ ≤ ∑ i ∈ D, weight i * (scale * ∑ x with fits i x, price x) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (localBill i hi) (weight0 i hi)
    _ = scale * ∑ x, (∑ i ∈ D with fits i x, weight i) * price x := by
      simp only [sum_filter,mul_left_comm (weight _) scale,← mul_sum]
      congr 1
      simp only [mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_right (budget x) (price0 x)).trans_eq (one_mul _)) scale0

end Tariff
#print axioms Tariff.pool_histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

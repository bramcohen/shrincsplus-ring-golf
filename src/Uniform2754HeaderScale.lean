import Uniform2754HeaderWindows
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable {I J : Type} [Fintype I] [Fintype J] (μ : Law I) (x : J → I → ℚ)
def liftScore (j : J) (i : I) := ratio * x j i
theorem cut_scale (v : ℚ) : cut cutoff (ratio*v) = ratio * cut width v := by
  unfold cut cutoff
  rw [mul_min_of_nonneg _ _ ratio_pos.le,mul_left_comm (2:ℚ)]
theorem fee_scale (v : ℚ) : fee cutoff (ratio*v) = ratio * fee width v := by
  unfold fee
  rw [cut_scale]
  unfold cutoff
  have h := ratio_pos.ne'
  have w : width ≠ 0 := by decide +kernel
  field_simp
omit [Fintype I] [Fintype J] in
theorem lit_scale : lit cutoff (liftScore x) = liftScore (lit width x) := by
  funext j i
  simp only [Moment.lit,liftScore,cut_scale,mul_div_assoc]
theorem bill_scale : μ.ev (bill cutoff (liftScore x)) = ratio * μ.ev (bill width x) := by
  unfold Moment.bill liftScore
  simp only [fee_scale,←mul_sum,RootGame.mul]
theorem sum_scale : μ.ev (sumAt (liftScore x)) = ratio * μ.ev (sumAt x) := by
  unfold sumAt liftScore
  simp only [←mul_sum,RootGame.mul]
variable [DecidableEq J]
theorem pair_scale : pairs μ (liftScore x) = ratio^2 * pairs μ x := by
  unfold pairs liftScore
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  split
  · rw [mul_zero]
  rw [←RootGame.mul]
  congr 1
  funext i
  ring
theorem joint_scale (joint : pairs μ (lit width x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit width x)))^2) :
    pairs μ (lit cutoff (liftScore x)) ≤ (1+1/10^6)*(μ.ev (sumAt (lit cutoff (liftScore x))))^2 := by
  rw [lit_scale,pair_scale,sum_scale,mul_pow,mul_left_comm (1+1/10^6:ℚ)]
  exact mul_le_mul_of_nonneg_left joint (sq_nonneg _)
#print axioms joint_scale
#print axioms bill_scale
end
end Short2755.Primary.RootGame.Alias29.Draw2754

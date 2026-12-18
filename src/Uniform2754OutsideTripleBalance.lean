import Uniform2754OutsideTripleResidualSplit
import Uniform2754FinalBalance21
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Contacts Batch Finset
noncomputable section
set_option maxHeartbeats 2400000

def rebate : ℚ := (totalOrdered - actualThree) * 10^6
theorem rebate_nonneg : 0 ≤ rebate :=
  mul_nonneg (sub_nonneg.mpr actualLe) (by norm_num)

theorem signedOutside : (∑ j ∈ outsideFour, outsideDelta j) =
    (totalOrdered * 10^6 - 1031400322/10^6) +
    (outsideGap * 10^6 - 281366118/10^6) +
    ((outsideMinor + outsideLong) * 10^6 - 100712670/10^6) +
    (outsideEdge * 10^6 - 824) - 130890/10^6 - rebate := by
  have h := outsideSigned
  rw [actualSplit,residualSplit] at h
  unfold rebate
  linarith only [h]

def fee (j : Fin 44) := tableCost (remaining j) * 10^6
theorem layers (j : Fin 44) (_ : j ∈ outsideFour) :
    tableCost (remaining j) ≤ fee j / 10^6 := by
  unfold fee
  rw [mul_div_cancel_right₀ _ (by norm_num)]

theorem feeSum : ∑ j ∈ outsideFour, fee j =
    (totalOrdered + totalResidual) * 10^6 - rebate := by
  have h := outsideSigned
  rw [actualSplit] at h
  simp only [outsideDelta,sum_sub_distrib,outsideReference] at h
  unfold fee rebate
  rw [add_comm (223761 / 100 : ℚ),sub_add_cancel] at h
  exact h.symm.trans (by ring)

theorem funding (loadCharge : Fin 26 → ℚ) {x y r : ℚ}
    (orderedPaid : totalOrdered * 10^6 ≤ x)
    (restPaid : totalResidual * 10^6 ≤ y) (refund : r ≤ rebate)
    (pool : (∑ i,loadCharge i) + x + y - r ≤ 467218678/10^5) :
    (∑ i,loadCharge i) + ∑ j ∈ outsideFour, fee j ≤ 467218678/10^5 := by
  rw [feeSum]
  linarith only [orderedPaid,restPaid,refund,pool]

#print axioms signedOutside
#print axioms funding
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

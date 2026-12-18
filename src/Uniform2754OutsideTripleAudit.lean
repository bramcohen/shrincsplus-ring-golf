import Uniform2754OutsideTripleBalance
import Uniform2754OutsideTripleResidualGuard
import Uniform2754OutsideTripleOrdered
import Uniform2754OutsideTripleTotals
import Uniform2754OutsideTripleShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

/-- These unconditional ceilings quantify the gap in the elementary relaxations. -/
theorem coarseTotals :
    totalOrdered * 10^6 ≤ 136306 * 10^29 ∧ totalResidual * 10^6 ≤ 256046 * 10^29 :=
  ⟨orderedNumeric,residualGuardNumeric⟩

theorem wholeGuard : tableCost otherLayers * 10^6 ≤ 256046 * 10^29 := by
  have f : 0 ≤ tableCost actualFour := by
    unfold tableCost
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro i _
    refine mul_nonneg (by unfold Load.commonPrice Load.common; positivity) ?_
    unfold actualFour
    split
    · exact le_rfl
    exact sum_nonneg (fun _ _ => paidNonneg ..)
  have g := guardTotal
  rw [actual_split] at g
  exact (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left f).trans g)
    (by norm_num : (0:ℚ) ≤ 10^6)).trans (by decide +kernel)

theorem signedGuard : (∑ j ∈ outsideFour,outsideDelta j) ≤
    256046 * 10^29 - 223761/100 := by
  have h := wholeGuard
  rw [outsideSigned] at h
  exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans h)

def routeRefund :=
  ((∑ j,tableCost (orderedRoutes j)) - ∑ j,tableCost (physicalRoutes j)) * 10^6

theorem refund_eq : rebate = routeRefund := by
  simp only [rebate,routeRefund,routeTotals.1,actualThree,physical_eq]

/-- The remaining numerical task after eliminating all ranks and guarding duplicate names. -/
theorem pooledRoutes :
    smallBill deepRate ≤ (467218678/10^5)/10^6 ↔
    (∑ i : Fin 26,retainedAt i) +
      ((∑ j,tableCost (orderedRoutes j)) + ∑ j,tableCost (residualRoutes j)) * 10^6 -
      routeRefund ≤ 467218678/10^5 := by
  rw [←refund_eq,←routeTotals.1,←routeTotals.2,pooledSigned]
  have h := outsideSigned
  rw [actualSplit] at h
  unfold rebate
  constructor <;> intro p <;> linarith only [h,p]

#print axioms coarseTotals
#print axioms signedGuard
#print axioms pooledRoutes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

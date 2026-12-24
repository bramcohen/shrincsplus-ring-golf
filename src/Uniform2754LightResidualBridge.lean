import Uniform2754LightCompletePrice
import Uniform2754LightIncompletePrice
import Uniform2754OutsideTripleEdgePrice

/-! UNTESTED. The outside residual equals the complete and gap ledgers
plus the edge term, so ledger bounds give a bound on the residual. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem residual_bridge : totalResidual * 10^6 =
    totalCost otherRows + totalCost gapRows + outsideEdge * 10^6 := by
  rw [completeRows_actual, gapRows_actual, residualSplit]
  ring

theorem residual_le {c g L : ℚ} (hc : totalCost otherRows ≤ c)
    (hg : totalCost gapRows ≤ g) (late : Edge.late * 10^6 ≤ L) :
    totalResidual ≤ (c + g + L + 9199/1000) / 10^6 := by
  have b := residual_bridge
  have e := Edge.edgeBound
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 10^6)]
  linarith only [b, e, hc, hg, late]

#print axioms residual_bridge
#print axioms residual_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

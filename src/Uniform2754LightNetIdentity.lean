import Uniform2754LightTriplePrice
import Uniform2754LightCompletePrice
import Uniform2754LightIncompletePrice
import Uniform2754OutsideTripleResidualSplit

/-! The net table cost equals the three exact ledgers plus the edge term. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem netIdentity : tableCost otherLayers * 10^6 =
    totalCost tripleRows + totalCost otherRows + totalCost gapRows + outsideEdge * 10^6 := by
  rw [actualSplit, residualSplit, tripleRows_actual, completeRows_actual, gapRows_actual]
  ring

theorem netIdentity_exact :
    tableCost otherLayers * 10^6 = totalCost exactRows + outsideEdge * 10^6 := by
  rw [splitTotal]
  exact netIdentity

#print axioms netIdentity
#print axioms netIdentity_exact

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

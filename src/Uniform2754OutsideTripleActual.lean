import Uniform2754OutsideTripleLateTotal
import Uniform2754OutsideTripleLedger
import Uniform2754OutsideTripleInteriorActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

theorem actualResidualCeiling : totalResidual * 10^6 ≤ 796950607140023393114578002819 := by
  have h := Repair.Interior.checked
  unfold Repair.Interior.physicalCeiling at h
  linarith only [h,Edge.edgeBound,Window.Late.checked]

theorem actualOutsideCeiling :
    (∑ j ∈ outsideFour,outsideDelta j) ≤ 826431574858520323208165635986 := by
  have h := actualResidualCeiling
  rw [residualSplit] at h
  rw [signedOutside]
  linarith only [h,Window.Prefix.checked,rebate_nonneg]

#print axioms actualOutsideCeiling
#print axioms actualResidualCeiling
#print axioms Window.Prefix.checked
#print axioms ledgerRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

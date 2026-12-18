import Uniform2754OutsideTripleDestinationJointMasks
import Uniform2754OutsideTripleHeterogeneous
import Uniform2754OutsideTripleMandatoryAdjacent
import Uniform2754OutsideTripleMandatoryOffer
import Uniform2754OutsideTripleMandatoryPost
import Uniform2754OutsideTriplePooled
import Uniform2754OutsideTripleRepairAge
import Uniform2754OutsideTripleRepairAlias
import Uniform2754OutsideTripleRepairFree
import Uniform2754OutsideTripleSharpTotal
import Uniform2754OutsideTripleTwoTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

theorem secondCeilings :
    totalOrdered * 10^6 ≤ 316236874780696994351416426422 ∧
    totalResidual * 10^6 ≤ 383034 * 10^26 ∧
    (∑ j ∈ outsideFour,outsideDelta j) ≤ 383034 * 10^26 - 223761/100 :=
  ⟨Tensor.checked,TwoCut.residualNumber,TwoCut.signed⟩

/-- Conditional target, allowing overage in any component if the others compensate.
The directed history experiment suggests 982.889307 for the first term. -/
theorem programSlippage (price : Fin 44 → Rates)
    (h : ∀ j k i,Age.active j k i → Age.pays j k i (price j k i))
    {x y : ℚ} (ord : Age.subtotal price * 10^6 ≤ 982889307/10^6 + x)
    (res : totalResidual * 10^6 - rebate ≤ 1254720693/10^6 + y) :
    (∑ j ∈ outsideFour,outsideDelta j) ≤ x+y := by
  have q := mul_le_mul_of_nonneg_right (Age.program price h) (by norm_num : (0:ℚ) ≤ 10^6)
  rw [signedOutside]
  rw [residualSplit] at res
  linarith only [q,ord,res]

#print axioms programSlippage
#print axioms secondCeilings
#print axioms Age.fromProgram
#print axioms Repair.pooled
#print axioms Repair.localDrop
#print axioms Parity.priced
#print axioms DestinationGuard.jointHistoryBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

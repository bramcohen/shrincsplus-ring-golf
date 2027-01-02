import Uniform2754OutsideTripleDepleteLocal
import Uniform2754OutsideTripleDepleteWhole
import Uniform2754OutsideTripleExceptionLoad
import Uniform2754OutsideTripleExceptionCenter
import Uniform2754OutsideTripleTierFiber
import Uniform2754OutsideTripleExceptionOffer
import Uniform2754OutsideTripleFinish
import Uniform2754OutsideTripleFivePins
import Uniform2754OutsideTripleLoadBandRelease
import Uniform2754OutsideTripleLoadBandTiers
import Uniform2754OutsideTripleTierCost
import Uniform2754OutsideTripleWindowTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

theorem currentCeilings :
    totalOrdered * 10^6 ≤ 237771042470956699707790501892 ∧
    totalResidual * 10^6 ≤ 383034 * 10^26 ∧
    (∑ j ∈ outsideFour,outsideDelta j) ≤ 383034 * 10^26 - 223761/100 :=
  ⟨Window.checked,TwoCut.residualNumber,TwoCut.signed⟩

/-- Both deviations are signed. This interface takes estimates for the
actual history program and for the residual after the duplicate rebate. -/
theorem correctedSlippage (price : Fin 44 → Rates)
    (h : ∀ j k i,Age.active j k i → Age.pays j k i (price j k i))
    {x y : ℚ} (ord : Age.subtotal price * 10^6 ≤ 1013381/1000 + x)
    (res : totalResidual * 10^6 - rebate ≤ 1224229/1000 + y) :
    (∑ j ∈ outsideFour,outsideDelta j) ≤ x+y := by
  have q := mul_le_mul_of_nonneg_right (Age.program price h) (by norm_num : (0:ℚ) ≤ 10^6)
  rw [signedOutside]
  rw [residualSplit] at res
  linarith only [q,ord,res]

#print axioms currentCeilings
#print axioms correctedSlippage
#print axioms Repair.offerCost
#print axioms Repair.allTagged
#print axioms Repair.syntheticPins
#print axioms Repair.wholeRepair
#print axioms Window.bookedPrice
#print axioms Parity.word
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

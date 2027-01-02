import Uniform2754OutsideTripleDepleteLocal
import Uniform2754OutsideTripleDepleteWhole
import Uniform2754OutsideTripleExceptionLoad
import Uniform2754OutsideTripleExceptionTagged
import Uniform2754OutsideTripleExceptionUnion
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
import Uniform2754OutsideTripleFivePins
import Uniform2754OutsideTripleLoadBandRelease
import Uniform2754OutsideTripleLoadBandTiers
import Uniform2754OutsideTripleTierCost
import Uniform2754OutsideTripleWindowTotal
import Uniform2754OutsideTripleEdgePrice
import Uniform2754OutsideTripleInteriorApply
import Uniform2754OutsideTriplePrefixTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
section
open Finset Contacts Batch
section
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

open Finset Contacts Batch Repair
open _root_.Alias29.Digest (Ticket)
/-- Later requests exclude the first three assigned helpers. -/
def flatRates (i : Fin 28) (d : ℕ) : ℚ :=
  ((i.val+1-min d 3:ℕ):ℚ)/2047

def commonPrice (G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ) :=
  ∑ j,tableCost (projected G (fun i => extraFactor (i.val+1) (flatRates i)) j)

/-- Signed slippage in the same unscaled millionths as outsideDelta.
The three price terms are not interchangeable. Layer zero is already paid.
Use this with independently verified history comparisons. -/
theorem ledger (price : Fin 44 → Rates)
    (h : ∀ j k i, Age.active j k i → Age.pays j k i (price j k i))
    {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ}
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (CommonQuote j.val k (i.val+1) (flatRates i) (G j k i))) :
    (∑ j ∈ outsideFour,outsideDelta j) ≤
      (Age.subtotal price + commonPrice G + Edge.late) * 10^6 +
        9199/1000 - 223761/100 - rebate := by
  have q := Age.program price h
  have res : totalResidual ≤ commonPrice G + outsideEdge :=
    commonResidual flatRates (by intros;unfold flatRates;positivity) cells
  have e := Edge.edgeBound
  rw [signedOutside]
  rw [residualSplit] at res
  linarith only [q,res,e]

theorem ledgerRoom (price : Fin 44 → Rates)
    (h : ∀ j k i, Age.active j k i → Age.pays j k i (price j k i))
    {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ}
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (CommonQuote j.val k (i.val+1) (flatRates i) (G j k i)))
    (paid : (Age.subtotal price + commonPrice G + Edge.late) * 10^6 ≤ 3052411/1000 + rebate) :
    (∑ j ∈ outsideFour,outsideDelta j) ≤ 824 := by
  linarith only [ledger price h cells,paid]

#print axioms ledgerRoom
#print axioms Window.Prefix.checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

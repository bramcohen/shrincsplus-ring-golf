import Uniform2754ChainRadiusProofJointShiftRow
import Uniform2754ChainRadiusProofJointShiftRoll
import Uniform2754ChainRadiusProofJointShiftDeckValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open Paired.Duty.Numeric
theorem continuationEq (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) :
    continuation (familyMenus R (oneBook R)) i n d =
      toScalar (rowUnit R n) (continuationFee R i n d) := by
  funext inc fst w
  simp only [continuation,Paired.Duty.Numeric.toScalar,continuationFee,rowPriceEq]

theorem naturalChecked {R : ℕ} (hr : 0 < R) :
    Due PhysicalSum.ChainRim.guide (naturalDeck R) := by
  intro i n lo hi d b hb g h
  refine (familyChecked R _ (onePaid hr) i n lo hi d b hb g h).trans_eq ?_
  unfold familyDeck deck naturalDeck deckFee deckUnit
  split
  · simp only [onLast,rowPriceEq]
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  rw [continuationEq,Paired.Duty.Numeric.earlyEq hu n b.val _ hb]

theorem naturalRetain {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + dutyPrice (naturalDeck gridUnit) + 123/1000 :=
  exactPrice hu (naturalChecked (by decide))
#print axioms naturalRetain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


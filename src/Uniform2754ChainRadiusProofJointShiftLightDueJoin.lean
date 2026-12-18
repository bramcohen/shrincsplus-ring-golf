import Uniform2754ChainRadiusProofJointShiftLightDuePair0
import Uniform2754ChainRadiusProofJointShiftLightDueOne2
import Uniform2754ChainRadiusProofJointShiftLightDueOne3
import Uniform2754ChainRadiusProofJointShiftLightDueOne4
import Uniform2754ChainRadiusProofJointShiftLightDueOne5
import Uniform2754ChainRadiusProofJointShiftLightDuePair4
import Uniform2754ChainRadiusProofJointShiftLightDuePair5
import Uniform2754ChainRadiusProofJointShiftLightDuePair6
import Uniform2754ChainRadiusProofJointShiftLightDuePair7
import Uniform2754ChainRadiusProofJointShiftLightDueOne9
import Uniform2754ChainRadiusProofJointShiftLightDueRow
import Uniform2754ChainRadiusProofJointShiftLightDueMenus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool





open Bands.Cohorts.ChainRim
set_option Elab.async false
set_option maxHeartbeats 12000000

theorem allFrontDue (d : Fin 4) (m : Mask) (hm : d ∈ m) : frontOK d m := by
  have each : ∀ n : Fin 16, ∀ j : Fin 4, j ∈ masked n → frontOK j (masked n) := by
    intro n
    fin_cases n
    · exact frontEach0
    · exact frontEach1
    · exact frontEach2
    · exact frontEach3
    · exact frontEach4
    · exact frontEach5
    · exact frontEach6
    · exact frontEach7
    · exact frontEach8
    · exact frontEach9
    · exact frontEach10
    · exact frontEach11
    · exact frontEach12
    · exact frontEach13
    · exact frontEach14
    · exact frontEach15

  rw [← maskSlot_ok m] at hm ⊢
  exact each _ _ hm

theorem allRearDue : AllRear := by
  have each : ∀ n : Fin 16, ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked n) l.val) (masked n) a.val := by
    intro n
    fin_cases n
    · exact rearEach0
    · exact rearEach1
    · exact rearEach2
    · exact rearEach3
    · exact rearEach4
    · exact rearEach5
    · exact rearEach6
    · exact rearEach7
    · exact rearEach8
    · exact rearEach9
    · exact rearEach10
    · exact rearEach11
    · exact rearEach12
    · exact rearEach13
    · exact rearEach14
    · exact rearEach15

  intro v l hl a ha
  rw [← maskSlot_ok v]
  exact each _ ⟨l,by omega⟩ ⟨a,by omega⟩

#print axioms allFrontDue
#print axioms allRearDue
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

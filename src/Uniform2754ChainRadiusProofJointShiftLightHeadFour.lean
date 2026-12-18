import Uniform2754ChainRadiusProofJointShiftLightHead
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk



theorem fourHead : ∀ d : Fin 4, ∀ c μ : Fin 5, μ.val ≤ c.val →
    ∀ big far, headCheck 4 d c.val μ.val big far = true := by decide +kernel

theorem frontFour (r : ℕ) (d : Fin 4) (b : ℕ) (m : Mask) (hr : r ≤ 4-b) :
    emptyFront r 4 d b m 1 := by
  refine checkedFront r 4 d b m hr fun μ h => ?_
  exact fourHead d ⟨4-b,by omega⟩ ⟨μ,by omega⟩ h

#print axioms frontFour
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


import Uniform2754ChainRadiusProofJointShiftLightFourLive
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






def liveLimit : ℕ → ℕ → ℕ
  | 0,0 => gridUnit * 45 / 10^19
  | 1,0 => gridUnit * 39 / 10^18
  | 1,1 => gridUnit * 26 / 10^16
  | 2,1 => gridUnit * 124 / 10^16
  | 2,2 => gridUnit * 41 / 10^15
  | _,_ => 0

def passedLive (c s : ℕ) :=
  ∀ A : Fin (4-c+1), ∀ f : Fin 4,
    fourLive gridUnit (4-c) A.val s (f.val+1) ≤ liveLimit c s

theorem price00 : passedLive 0 0 := by
  unfold passedLive
  decide +kernel
#print axioms price00

end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

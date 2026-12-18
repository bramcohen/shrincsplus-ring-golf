import Uniform2754ChainRadiusProofJointShiftLightTrial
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

theorem trialNoDue0 : ∀ m : Mask, (0:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 0 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue1 : ∀ m : Mask, (1:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 1 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue2 : ∀ m : Mask, (2:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 2 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue3 : ∀ m : Mask, (3:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 3 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue : ∀ d : Fin 4, ∀ m : Mask, d∈m →
    ∀ b : Fin 2, emptyFront 0 3 d (b.val+2) m 1 := by
  intro d
  fin_cases d
  · exact trialNoDue0
  · exact trialNoDue1
  · exact trialNoDue2
  · exact trialNoDue3
#print axioms trialNoDue
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

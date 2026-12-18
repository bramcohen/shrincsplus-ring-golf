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

theorem frontEach10 : ∀ d : Fin 4, d∈masked 10 → frontOK d (masked 10) := by
  rw [show masked 10 = {1,3} by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach10 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 10) l.val) (masked 10) a.val := by
  intro l a
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 10) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 10 = {1,3} by decide +kernel]
  fin_cases a <;> 
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel


#print axioms frontEach10
#print axioms rearEach10

end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

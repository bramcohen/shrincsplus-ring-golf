import Uniform2754ChainRadiusProofJointShiftLightDueWords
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

theorem frontEach5 : ∀ d : Fin 4, d∈masked 5 → frontOK d (masked 5) := by
  rw [show masked 5 = {0,2} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({0,2} : Mask) → shortPack d {0,2} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach5 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 5) l.val) (masked 5) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 5) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 5 = {0,2} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach5
#print axioms rearEach5

theorem frontEach6 : ∀ d : Fin 4, d∈masked 6 → frontOK d (masked 6) := by
  rw [show masked 6 = {1,2} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({1,2} : Mask) → shortPack d {1,2} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach6 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 6) l.val) (masked 6) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 6) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 6 = {1,2} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach6
#print axioms rearEach6

theorem frontEach7 : ∀ d : Fin 4, d∈masked 7 → frontOK d (masked 7) := by
  rw [show masked 7 = {0,1,2} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({0,1,2} : Mask) → shortPack d {0,1,2} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach7 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 7) l.val) (masked 7) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 7) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 7 = {0,1,2} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach7
#print axioms rearEach7

end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

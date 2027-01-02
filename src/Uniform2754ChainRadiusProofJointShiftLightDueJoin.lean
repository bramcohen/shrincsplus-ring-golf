import Uniform2754ChainRadiusProofJointShiftLightDueMenus
import Uniform2754ChainRadiusProofJointShiftLightDueWords
import Uniform2754ChainRadiusProofJointShiftLightDueRow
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

section
theorem frontEach14 : ∀ d : Fin 4, d∈masked 14 → frontOK d (masked 14) := by
  rw [show masked 14 = {1,2,3} by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach14 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 14) l.val) (masked 14) a.val := by
  intro l a
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 14) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 14 = {1,2,3} by decide +kernel]
  fin_cases a <;> 
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel


#print axioms frontEach14
#print axioms rearEach14

end

section
theorem frontEach12 : ∀ d : Fin 4, d∈masked 12 → frontOK d (masked 12) := by
  rw [show masked 12 = {2,3} by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach12 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 12) l.val) (masked 12) a.val := by
  intro l a
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 12) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 12 = {2,3} by decide +kernel]
  fin_cases a <;> 
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel


#print axioms frontEach12
#print axioms rearEach12

end

section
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

end

section
theorem frontEach8 : ∀ d : Fin 4, d∈masked 8 → frontOK d (masked 8) := by
  rw [show masked 8 = {3} by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach8 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 8) l.val) (masked 8) a.val := by
  intro l a
  have lim : lateClass (masked 8) l.val ≤ 1 := by
    unfold lateClass
    split <;> omega
  generalize lateClass (masked 8) l.val = n at lim ⊢
  rw [show masked 8 = {3} by decide +kernel]
  fin_cases a <;> interval_cases n <;>
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel


#print axioms frontEach8
#print axioms rearEach8

end

section
theorem frontEach0 : ∀ d : Fin 4, d∈masked 0 → frontOK d (masked 0) := by
  rw [show masked 0 = ∅ by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach0 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 0) l.val) (masked 0) a.val := by
  intro l a
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 0) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 0 = ∅ by decide +kernel]
  fin_cases a <;> 
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel

theorem frontEach1 : ∀ d : Fin 4, d∈masked 1 → frontOK d (masked 1) := by
  rw [show masked 1 = {0} by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach1 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 1) l.val) (masked 1) a.val := by
  intro l a
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 1) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 1 = {0} by decide +kernel]
  fin_cases a <;> 
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel


#print axioms frontEach1
#print axioms rearEach1

end

section
theorem frontEach9 : ∀ d : Fin 4, d∈masked 9 → frontOK d (masked 9) := by
  rw [show masked 9 = {0,3} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({0,3} : Mask) → shortPack d {0,3} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach9 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 9) l.val) (masked 9) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 9) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 9 = {0,3} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach9
#print axioms rearEach9

theorem frontEach11 : ∀ d : Fin 4, d∈masked 11 → frontOK d (masked 11) := by
  rw [show masked 11 = {0,1,3} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({0,1,3} : Mask) → shortPack d {0,1,3} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach11 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 11) l.val) (masked 11) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 11) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 11 = {0,1,3} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach11
#print axioms rearEach11

theorem frontEach13 : ∀ d : Fin 4, d∈masked 13 → frontOK d (masked 13) := by
  rw [show masked 13 = {0,2,3} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({0,2,3} : Mask) → shortPack d {0,2,3} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach13 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 13) l.val) (masked 13) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 13) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 13 = {0,2,3} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach13
#print axioms rearEach13

theorem frontEach15 : ∀ d : Fin 4, d∈masked 15 → frontOK d (masked 15) := by
  rw [show masked 15 = {0,1,2,3} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({0,1,2,3} : Mask) → shortPack d {0,1,2,3} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach15 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 15) l.val) (masked 15) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 15) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 15 = {0,1,2,3} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach15
#print axioms rearEach15

end

section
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

end

section
theorem frontEach4 : ∀ d : Fin 4, d∈masked 4 → frontOK d (masked 4) := by
  rw [show masked 4 = {2} by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach4 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 4) l.val) (masked 4) a.val := by
  intro l a
  have lim : lateClass (masked 4) l.val ≤ 1 := by
    unfold lateClass
    split <;> omega
  generalize lateClass (masked 4) l.val = n at lim ⊢
  rw [show masked 4 = {2} by decide +kernel]
  fin_cases a <;> interval_cases n <;>
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel


#print axioms frontEach4
#print axioms rearEach4

end

section
theorem frontEach3 : ∀ d : Fin 4, d∈masked 3 → frontOK d (masked 3) := by
  rw [show masked 3 = {0,1} by decide +kernel]
  have all : ∀ d : Fin 4, d∈({0,1} : Mask) → shortPack d {0,1} := by
    unfold shortPack
    decide +kernel
  exact fun d h => shortEq d _ (all d h)

theorem rearEach3 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 3) l.val) (masked 3) a.val := by
  intro l
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 3) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 3 = {0,1} by decide +kernel]
  apply longEq
  simp [longPack,BatchMenu.DueWords.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel
#print axioms frontEach3
#print axioms rearEach3

end

section
theorem frontEach2 : ∀ d : Fin 4, d∈masked 2 → frontOK d (masked 2) := by
  rw [show masked 2 = {1} by decide +kernel]
  unfold frontOK
  decide +kernel

theorem rearEach2 : ∀ l : Fin 2, ∀ a : Fin 3, rearOK (lateClass (masked 2) l.val) (masked 2) a.val := by
  intro l a
  have h : ¬ PhysicalSum.ChainRim.PackedRow.isolated (masked 2) := by
    unfold PhysicalSum.ChainRim.PackedRow.isolated
    decide +kernel
  rw [lateClass,if_neg h]
  rw [show masked 2 = {1} by decide +kernel]
  fin_cases a <;> 
    simp [rearOK,finalRows4,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots] <;>
    decide +kernel


#print axioms frontEach2
#print axioms rearEach2

end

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

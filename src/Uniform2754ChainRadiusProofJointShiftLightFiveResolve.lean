import Uniform2754ChainRadiusProofJointShiftLightFiveGroup
import Uniform2754ChainRadiusProofJointShiftLightFiveSet0
import Uniform2754ChainRadiusProofJointShiftLightFiveSet1
import Uniform2754ChainRadiusProofJointShiftLightFiveSet2
import Uniform2754ChainRadiusProofJointShiftLightFiveSet3
import Uniform2754ChainRadiusProofJointShiftLightFiveSet4
import Uniform2754ChainRadiusProofJointShiftLightFiveSet5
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


theorem completeFront5 : FrontFivePending := by
  intro d m hm
  rw [← maskSlot_ok m] at hm ⊢
  generalize maskSlot m = n at hm ⊢
  fin_cases n
  · change d ∈ masked 0 at hm
    change FrontDue5 d (masked 0)
    rw [show masked 0 = (∅ : Mask) by decide +kernel] at hm ⊢
    exact False.elim (notMem_empty d hm)
  · change d ∈ masked 1 at hm
    change FrontDue5 d (masked 1)
    rw [show masked 1 = ({0} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    subst d
    · exact front5_1_0
  · change d ∈ masked 2 at hm
    change FrontDue5 d (masked 2)
    rw [show masked 2 = ({1} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    subst d
    · exact front5_2_1
  · change d ∈ masked 3 at hm
    change FrontDue5 d (masked 3)
    rw [show masked 3 = ({0,1} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact front5_3_0
    · exact front5_3_1
  · change d ∈ masked 4 at hm
    change FrontDue5 d (masked 4)
    rw [show masked 4 = ({2} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    subst d
    · exact front5_4_2
  · change d ∈ masked 5 at hm
    change FrontDue5 d (masked 5)
    rw [show masked 5 = ({0,2} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact front5_5_0
    · exact front5_5_2
  · change d ∈ masked 6 at hm
    change FrontDue5 d (masked 6)
    rw [show masked 6 = ({1,2} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact front5_6_1
    · exact front5_6_2
  · change d ∈ masked 7 at hm
    change FrontDue5 d (masked 7)
    rw [show masked 7 = ({0,1,2} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact front5_7_0
    · exact front5_7_1
    · exact front5_7_2
  · change d ∈ masked 8 at hm
    change FrontDue5 d (masked 8)
    rw [show masked 8 = ({3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    subst d
    · exact front5_8_3
  · change d ∈ masked 9 at hm
    change FrontDue5 d (masked 9)
    rw [show masked 9 = ({0,3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact front5_9_0
    · exact front5_9_3
  · change d ∈ masked 10 at hm
    change FrontDue5 d (masked 10)
    rw [show masked 10 = ({1,3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact front5_10_1
    · exact front5_10_3
  · change d ∈ masked 11 at hm
    change FrontDue5 d (masked 11)
    rw [show masked 11 = ({0,1,3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact front5_11_0
    · exact front5_11_1
    · exact front5_11_3
  · change d ∈ masked 12 at hm
    change FrontDue5 d (masked 12)
    rw [show masked 12 = ({2,3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact front5_12_2
    · exact front5_12_3
  · change d ∈ masked 13 at hm
    change FrontDue5 d (masked 13)
    rw [show masked 13 = ({0,2,3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact front5_13_0
    · exact front5_13_2
    · exact front5_13_3
  · change d ∈ masked 14 at hm
    change FrontDue5 d (masked 14)
    rw [show masked 14 = ({1,2,3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact front5_14_1
    · exact front5_14_2
    · exact front5_14_3
  · change d ∈ masked 15 at hm
    change FrontDue5 d (masked 15)
    rw [show masked 15 = ({0,1,2,3} : Mask) by decide +kernel] at hm ⊢
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact front5_15_0
    · exact front5_15_1
    · exact front5_15_2
    · exact front5_15_3

theorem completeRear5 : RearFivePending := by
  intro v l a hl ha
  let x : Fin 4 := ⟨a,by omega⟩
  rw [← maskSlot_ok v]
  generalize maskSlot v = n
  fin_cases n
  · change RearDue5 (lateClass (masked 0) l) (masked 0) a
    rw [show masked 0 = (∅ : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated ∅ := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_0_0 x
  · change RearDue5 (lateClass (masked 1) l) (masked 1) a
    rw [show masked 1 = ({0} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_1_0 x
  · change RearDue5 (lateClass (masked 2) l) (masked 2) a
    rw [show masked 2 = ({1} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {1} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_2_0 x
  · change RearDue5 (lateClass (masked 3) l) (masked 3) a
    rw [show masked 3 = ({0,1} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0,1} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_3_0 x
  · change RearDue5 (lateClass (masked 4) l) (masked 4) a
    rw [show masked 4 = ({2} : Mask) by decide +kernel]
    have small : lateClass {2} l ≤ 2 := by
      unfold lateClass
      split <;> omega
    generalize lateClass {2} l = y at small ⊢
    interval_cases y
    · exact rear5_4_0 x
    · exact rear5_4_1 x
    · exact rear5_4_2 x
  · change RearDue5 (lateClass (masked 5) l) (masked 5) a
    rw [show masked 5 = ({0,2} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0,2} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_5_0 x
  · change RearDue5 (lateClass (masked 6) l) (masked 6) a
    rw [show masked 6 = ({1,2} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {1,2} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_6_0 x
  · change RearDue5 (lateClass (masked 7) l) (masked 7) a
    rw [show masked 7 = ({0,1,2} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0,1,2} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_7_0 x
  · change RearDue5 (lateClass (masked 8) l) (masked 8) a
    rw [show masked 8 = ({3} : Mask) by decide +kernel]
    have small : lateClass {3} l ≤ 2 := by
      unfold lateClass
      split <;> omega
    generalize lateClass {3} l = y at small ⊢
    interval_cases y
    · exact rear5_8_0 x
    · exact rear5_8_1 x
    · exact rear5_8_2 x
  · change RearDue5 (lateClass (masked 9) l) (masked 9) a
    rw [show masked 9 = ({0,3} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0,3} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_9_0 x
  · change RearDue5 (lateClass (masked 10) l) (masked 10) a
    rw [show masked 10 = ({1,3} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {1,3} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_10_0 x
  · change RearDue5 (lateClass (masked 11) l) (masked 11) a
    rw [show masked 11 = ({0,1,3} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0,1,3} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_11_0 x
  · change RearDue5 (lateClass (masked 12) l) (masked 12) a
    rw [show masked 12 = ({2,3} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {2,3} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_12_0 x
  · change RearDue5 (lateClass (masked 13) l) (masked 13) a
    rw [show masked 13 = ({0,2,3} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0,2,3} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_13_0 x
  · change RearDue5 (lateClass (masked 14) l) (masked 14) a
    rw [show masked 14 = ({1,2,3} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {1,2,3} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_14_0 x
  · change RearDue5 (lateClass (masked 15) l) (masked 15) a
    rw [show masked 15 = ({0,1,2,3} : Mask) by decide +kernel]
    have no : ¬ PhysicalSum.ChainRim.PackedRow.isolated {0,1,2,3} := by
      unfold PhysicalSum.ChainRim.PackedRow.isolated
      decide +kernel
    rw [lateClass,if_neg no]
    exact rear5_15_0 x
#print axioms completeFront5
#print axioms completeRear5
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

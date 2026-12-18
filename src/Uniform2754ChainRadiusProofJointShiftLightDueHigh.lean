import Uniform2754ChainRadiusProofJointShiftLightDueMenus
import Uniform2754ChainRadiusProofJointShiftLightHeadFour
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




def topFront (x h : ℕ) := if x=2 then upF 1 2 h else 0

theorem frontDueLe (d : Fin 4) (m : Mask) (ok : frontOK d m) (x h : ℕ)
    (hx : x ≤ 2) (hh : h ≤ x) :
    groupInitial 1 4 d 2 m false x 0 h ≤ topFront x h := by
  by_cases h2 : x = 2
  · subst x
    unfold groupInitial
    refine Finset.sup_le fun t ht => ?_
    exact ok ⟨t,mem_range.mp ht⟩ ⟨h,by omega⟩
  have low := frontFour 1 d 2 m (by decide) false ⟨x,by omega⟩ ⟨h,by omega⟩ hh
  exact (show groupInitial 1 4 d 2 m false x 0 h = 0 from low).le.trans (Nat.zero_le _)

def dueGroup (y a g : ℕ) :=
  sumTo (fun r => sparseCell 4 2 y a r .short topFront (rearHigh g a)) 5

theorem dueGroupLe (d : Fin 4) (lim : ℕ) (m v : Mask) (y a : ℕ)
    (fm : frontOK d m) (gm : rearOK (lateClass v lim) v a) (budget : a ≤ 2) :
    integerGroupG 1 4 d 2 lim m v 2 y a ≤ dueGroup y a v.card := by
  unfold integerGroupG dueGroup
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · simp only [sparseCell,loopEq]
    refine sum_le_sum fun r _ => sum_le_sum fun x _ => sum_le_sum fun h hh => ?_
    rw [mem_range] at hh
    split
    · apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (frontDueLe d m fm x h (by omega) (by omega)))
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact gm ⟨2-x+a+r,by omega⟩ ⟨y-(h-r),by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
    exact le_rfl
  intro B _ h
  simp only [sparseCell,loopEq]
  refine sum_eq_zero fun r hr => sum_eq_zero fun x hx => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk hr hx
  split
  · cases B
    · contradiction
    · simp [leftWeight, Region.left,show ¬12 < x by omega]
    · simp [rightWeight, Region.right,show ¬12 < 2-x+a+r by omega]
  rfl

#print axioms dueGroupLe
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


import Uniform2754ChainRadiusProofJointShiftLightMenuPrice
import Uniform2754ChainRadiusProofJointShiftLightFiveMenus
import Uniform2754ChainWarmProofFiveTightGuards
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.FiveTightPool



def fiveGroup (D y a f g : ℕ) := sumTo (fun r => upperCell D y a r f g) 6

theorem fiveGroupLe (d : Fin 4) (b lim : ℕ) (m v : Mask) (D y a : ℕ)
    (first : m ∈ Bands.first d) (small : lim ≤ 3) (budget : D+a ≤ 5) :
    integerGroup 5 d b lim m v D y a ≤ fiveGroup D y a m.card v.card := by
  unfold integerGroup fiveGroup
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · refine sum_le_sum fun r _ => ?_
    exact upperCellBound (count:=5-b) (lim:=lim) budget (by omega)
      (frontMenu d m first) (fun _ => backMenu v lim small)
  intro B _ h
  simp only [sparseCell,loopEq]
  refine sum_eq_zero fun r hr => sum_eq_zero fun x hx => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk hr hx
  split
  · cases B
    · contradiction
    · simp [leftWeight, Region.left,show ¬12 < x by omega]
    · simp [rightWeight, Region.right,show ¬12 < D-x+a+r by omega]
  rfl


theorem liveMenu5 (d : Fin 4) (b : ℕ) (m : Mask) (first : m ∈ Bands.first d) :
    MenuBound 5 0 b d m (fun g D j a => fiveGroup D j a m.card g) := by
  intro v lim D j a hlim _ _ hD _
  exact fiveGroupLe d b lim m v D j a first (by omega) hD

theorem frontDueLe5 (d : Fin 4) (m : Mask) (ok : FrontDue5 d m) (c x h : ℕ)
    (hc : 2≤c) (hc' : c≤3) (hx : x ≤ 3) (hh : h ≤ x) :
    groupInitial 1 5 d c m false x 0 h ≤ upFront5 x h := by
  by_cases h2 : 2≤x
  · unfold groupInitial
    refine Finset.sup_le fun t ht => ?_
    rw [mem_range] at ht
    have he : 2+(c-2)=c := by omega
    have b := ok ⟨c-2,by omega⟩ ⟨t,by omega⟩ ⟨x,by omega⟩ ⟨h,by omega⟩ h2 hh
    dsimp only at b
    rwa [he] at b
  have low := frontFive 1 d (5-c) m (by omega) false ⟨x,by omega⟩ ⟨h,by omega⟩ hh
  rw [show 5-(5-c)=c by omega] at low
  exact (show groupInitial 1 5 d c m false x 0 h = 0 from low).le.trans (Nat.zero_le _)

def dueGroup5 (g D y a : ℕ) :=
  sumTo (fun r => sparseCell 5 D y a r .short upFront5 (upRear5 g a)) 6

theorem dueGroupLe5 (d : Fin 4) (lim b D : ℕ) (m v : Mask) (y a : ℕ)
    (fm : FrontDue5 d m) (gm : RearDue5 (lateClass v lim) v a) (budget : D+a ≤ 5)
    (low : 2≤D) (high : D≤b) (hb : b≤3) :
    integerGroupG 1 5 d b lim m v D y a ≤ dueGroup5 v.card D y a := by
  unfold integerGroupG dueGroup5
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · simp only [sparseCell,loopEq]
    refine sum_le_sum fun r _ => sum_le_sum fun x _ => sum_le_sum fun h hh => ?_
    rw [mem_range] at hh
    split
    · apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (frontDueLe5 d m fm (5-b) x h (by omega) (by omega) (by omega) (by omega)))
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact gm ⟨D-x+a+r,by omega⟩ ⟨y-(h-r),by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
    exact le_rfl
  intro B _ h
  simp only [sparseCell,loopEq]
  refine sum_eq_zero fun r hr => sum_eq_zero fun x hx => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk hr hx
  split
  · cases B
    · contradiction
    · simp [leftWeight, Region.left,show ¬12 < x by omega]
    · simp [rightWeight, Region.right,show ¬12 < D-x+a+r by omega]
  rfl

#print axioms dueGroupLe5
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


import Uniform2754ChainWarmProofSixCell
import Uniform2754ChainRadiusProofJointShiftLightMenuPrice
import Uniform2754ChainRadiusProofJointShiftLightSixMenus
import Uniform2754ChainWarmProofSixGuards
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.SixPool



def sixGroup (D y a f g : ℕ) := sumTo (fun r => upperCell D y a r f g) 7

theorem sixGroupLe (d : Fin 4) (b lim : ℕ) (m v : Mask) (D y a : ℕ)
    (first : m ∈ Bands.first d) (small : lim ≤ 4) (budget : D+a ≤ 6) :
    integerGroup 6 d b lim m v D y a ≤ sixGroup D y a m.card v.card := by
  unfold integerGroup sixGroup
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · refine sum_le_sum fun r _ => ?_
    exact upperCellBound (count:=6-b) (lim:=lim) budget (by omega)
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


theorem liveMenu6 (d : Fin 4) (b : ℕ) (m : Mask) (first : m ∈ Bands.first d) :
    MenuBound 6 0 b d m (fun g D j a => sixGroup D j a m.card g) := by
  intro v lim D j a hlim _ _ hD _
  exact sixGroupLe d b lim m v D j a first (by omega) hD


theorem frontDueLe6 (d : Fin 4) (m : Mask) (ok : FrontDue6 d m) (r c x h : ℕ)
    (h1 : 1≤r) (h2 : r≤2) (hc : 2*r≤c) (hc' : c≤4) (hx : x ≤ 6-2*r) (hh : h ≤ x) :
    groupInitial r 6 d c m false x 0 h ≤ upFront6 r (min m.card 2) x h := by
  by_cases h3 : 2≤x
  · unfold groupInitial
    refine Finset.sup_le fun t ht => ?_
    rw [mem_range] at ht
    exact ok r c (r+t) h1 h2 hc hc' (by omega) (by omega) x h h3 hx hh
  have low := frontSix r d (6-c) m (by omega) false ⟨x,by omega⟩ ⟨h,by omega⟩ hh
  rw [show 6-(6-c)=c by omega,if_neg (show r≠0 by omega)] at low
  exact (show groupInitial r 6 d c m false x 0 h = 0 from low).le.trans (Nat.zero_le _)

def dueGroup6 (r f g D y a : ℕ) :=
  sumTo (fun j => sparseCell 6 D y a j .short (upFront6 r f) (upRear6 g a)) 7

theorem dueGroupLe6 (d : Fin 4) (r lim b D : ℕ) (m v : Mask) (y a : ℕ)
    (fm : FrontDue6 d m) (gm : RearDue6 (lateClass v lim) v) (budget : D+a ≤ 6)
    (low : 2≤D) (high : D≤b) (hb : b+2*r≤6) (hr : 1≤r) :
    integerGroupG r 6 d b lim m v D y a ≤ dueGroup6 r (min m.card 2) v.card D y a := by
  unfold integerGroupG dueGroup6
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · simp only [sparseCell,loopEq]
    refine sum_le_sum fun r' _ => sum_le_sum fun x _ => sum_le_sum fun h hh => ?_
    rw [mem_range] at hh
    split
    · apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (frontDueLe6 d m fm r (6-b) x h hr (by omega) (by omega) (by omega) (by omega) (by omega)))
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact gm (D-x+a+r') (y-(h-r')) a (by omega) (by omega) (by omega) (by omega) (by omega)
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

#print axioms dueGroupLe6
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


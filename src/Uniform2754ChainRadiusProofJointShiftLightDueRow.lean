import Uniform2754ChainRadiusProofJointShiftLightDueMenus
import Uniform2754ChainRadiusProofJointShiftLightHeadFour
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
section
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




set_option maxHeartbeats 850000
set_option Elab.async false

def dueRow (z : Cell) (g k : ℕ) :=
  sumTo (fun a => sumTo (fun j =>
    let x := dueGroup j a g
    if x=0 then 0 else x *
       (Nat.factorial 2 * z.ctx.extra.descFactorial a) *
        sleepy (bare z.ctx.active) (tailSleep z 2 k a) (z.ctx.recent-k-a) j *
        2048^(4*4-(2+a+tailSleep z 2 k a))) 5) (z.ctx.extra+1)

def AllRear := ∀ v : Mask, ∀ l ≤ 1, ∀ a ≤ 2, rearOK (lateClass v l) v a

theorem dueRowLe (z : Cell) (d : Fin 4) (m v : Mask) (k : ℕ)
    (fm : frontOK d m) (gm : AllRear) (small : z.limit ≤ 1) (budget : z.ctx.extra ≤ 2) :
    directRowG 1 z 4 d 2 m v 2 k ≤ dueRow z v.card k := by
  simp only [directRowG,dueRow,sumTo_eq,dotDigitG]
  refine sum_le_sum fun a ha => sum_le_sum fun j _ => ?_
  rw [mem_range] at ha
  have h := dueGroupLe d z.limit m v j a fm (gm v _ small a (by omega)) (by omega)
  split
  · next e => rw [e] at h; simp [Nat.eq_zero_of_le_zero h]
  iterate 3 apply Nat.mul_le_mul_right
  exact h

def dueTable (s A t : ℕ) (a : Bool) (k : ℕ) :=
  ∑ v : Mask, sumTo (fun j =>
    multiply (cubeRank s v 0 (if a then t else t-1) j) (fun _ =>
      dueRow (neutral 4 0 s 1 2 A 0 t j) v.card k)) 2

def dueFee (s A : ℕ) : OwnerFee :=
  fun _ t a _ k => topDiv (dueTable s A t a k) gridUnit (LatePair.Joint.common (2^500) 4)

theorem dueFeeBound (d : Fin 4) (m : Mask) (s A t : ℕ) (a : Bool) (k : ℕ)
    (fm : frontOK d m) (gm : AllRear) (hs : s≤1) :
    quoteFees gridUnit 4 d m 1 2 s A 0 t a 2 k ≤ dueFee s A 0 t a 2 k := by
  rw [quoteFeesEq]
  unfold cubeFees dueFee
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simp only [cubeTable,dueTable,sumTo_eq,multiplyEq,if_neg (by decide : ¬(1:ℕ)=0)]
  refine sum_le_sum fun v _ => ?_
  rw [show 4+1=2+3 by rfl,sum_range_add _ 2 3]
  have z (j : ℕ) : cubeRank s v 0 (if a then t else t-1) (2+j)=0 := by
    simp only [cubeRank,if_neg (show ¬ 2+j ≤ s+0 by omega)]
  simp only [z,zero_mul,sum_const_zero,add_zero]
  refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
  have cap (z : ℕ) : (if 4-(4-s-0) ≤ 5 then 4-(4-s-0) else z) ≤ 1 := by
    rw [if_pos (show 4-(4-s-0) ≤ 5 by omega)];omega
  exact dueRowLe (neutral 4 d s 1 2 A 0 t j) d m v k fm gm (cap _)
    (by change 4-s-0-(2-0) ≤ 2;omega)

def dueLimit (s : ℕ) := if s=0 then 0 else gridUnit * 5 / 10^16

#print axioms dueFeeBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

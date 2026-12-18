import Uniform2754ChainRadiusProofJointShiftLightBulk
import Uniform2754ChainRadiusProofJointShiftLightSingle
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk


def threeTable (d : Fin 4) (b f s A p t : ℕ) (a : Bool) (k : ℕ) :=
  ∑ v : Mask, sumTo (fun j =>
    multiply (cubeRank s v p (if a then t else t-1) j) (fun _ =>
      threeRow (neutral 3 d s 0 b A p t j) f v.card k)) 2

def threeFee (R : ℕ) (d : Fin 4) (b f s A p t : ℕ) (a : Bool) (k : ℕ) :=
  topDiv (threeTable d b f s A p t a k) R (LatePair.Joint.common (2^500) 3)

theorem threeFeeBound (R : ℕ) (d : Fin 4) (m : Mask) (s A t : ℕ) (a : Bool) (k : ℕ)
    (first : m ∈ Bands.first d) (hs : s≤1) :
    quoteFees R 3 d m 0 (3-s) s A (1-s) t a 2 k ≤
      threeFee R d (3-s) m.card s A (1-s) t a k := by
  rw [quoteFeesEq]
  unfold cubeFees threeFee
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simp only [cubeTable,threeTable,sumTo_eq,multiplyEq,if_true]
  refine sum_le_sum fun v _ => ?_
  rw [show 3+1=4 by rfl]
  have eq : s+(1-s)=1 := by omega
  rw [sum_range_add _ 2 2]
  have z (j : ℕ) : cubeRank s v (1-s) (if a then t else t-1) (2+j)=0 := by
    simp only [cubeRank,if_neg (show ¬ 2+j ≤ s+(1-s) by omega)]
  simp only [z,zero_mul,sum_const_zero,add_zero]
  refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ (threeRowLe _ _ _ _ _ _ first ?_ ?_)
  · change 3-s-(1-s)-((3-s)-(1-s))=0
    omega
  · interval_cases s <;> rfl

#print axioms threeFeeBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

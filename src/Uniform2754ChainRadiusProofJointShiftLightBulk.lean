import Uniform2754ChainRadiusProofJointShiftLightQuoteTest
import Uniform2754ChainWarmProofBulkFronts
import Uniform2754ChainWarmProofBulkRears
import Uniform2754ChainWarmProofBulkCell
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

def threeGroup (y f g : ℕ) := sumTo (fun r => upperCell 2 y 0 r f g) 4
theorem threeGroupLe (d : Fin 4) (b : ℕ) (m v : Mask) (y : ℕ)
    (first : m ∈ Bands.first d) :
    integerGroup 3 d b 1 m v 2 y 0 ≤ threeGroup y m.card v.card := by
  unfold integerGroup threeGroup
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · refine sum_le_sum fun r _ => ?_
    exact upperCellBound (count:=3-b) (lim:=1) (by decide) (by omega)
      (frontMenu d m first) (fun _ => backMenu v 1 le_rfl)
  intro B _ h
  simp only [sparseCell,loopEq]
  refine sum_eq_zero fun r _ => sum_eq_zero fun x _ => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk
  split
  · cases B
    · contradiction
    · simp [leftWeight, Region.left,show ¬12 < x by omega]
    · simp [rightWeight, Region.right,show ¬12 < 2-x+r by omega]
  rfl

def threeRow (z : Cell) (f g k : ℕ) :=
  sumTo (fun j => threeGroup j f g * (Nat.factorial 2 * z.ctx.extra.descFactorial 0) *
    sleepy (bare z.ctx.active) (tailSleep z 2 k 0) (z.ctx.recent-k-0) j *
      2048^(4*3-(2+0+tailSleep z 2 k 0))) 4

theorem threeRowLe (z : Cell) (d : Fin 4) (b : ℕ) (m v : Mask) (k : ℕ)
    (first : m ∈ Bands.first d) (ex : z.ctx.extra=0) (lim : z.limit=1) :
    directRow z 3 d b m v 2 k ≤ threeRow z m.card v.card k := by
  simp only [directRow,threeRow,sumTo_eq,ex,zero_add,sum_range_one,dotDigit,lim]
  refine sum_le_sum fun j _ => ?_
  iterate 3 apply Nat.mul_le_mul_right
  exact threeGroupLe d b m v j first

#print axioms threeRowLe
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

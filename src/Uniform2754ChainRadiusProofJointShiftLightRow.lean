import Uniform2754ChainRadiusProofJointShiftLightMask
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


def joinedRow (f : ℕ) (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l : Mask) (D k : ℕ) (w : Mask → ℕ) :=
  sumTo (fun a => sumTo (fun j =>
    multiply (sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j) (fun _ =>
      joinedGroup f n d b z.limit l D j a w * (D.factorial * z.ctx.extra.descFactorial a) *
        2048^(4*n-(D+a+tailSleep z D k a)))) (n+1)) (z.ctx.extra+1)

theorem joinedRowEq (f : ℕ) (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l : Mask) (D k : ℕ) (w : Mask → ℕ) :
    joinedRow f z n d b l D k w =
      ∑ v, w v * (if f=0 then directRow z n d b l v D k else directRowG f z n d b l v D k) := by
  by_cases h : f=0 <;>
    simp only [joinedRow,sumTo_eq,multiplyEq,joinedGroupEq,h,if_true,if_false,
      directRow,directRowG,dotDigit,dotDigitG,sum_mul,mul_sum] <;>
    rw [sum_comm (s:=univ)] <;>
    refine sum_congr rfl fun a _ => ?_
  all_goals
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
    ac_rfl

def joinedTable (r n : ℕ) (d : Fin 4) (l : Mask) (s b A p t : ℕ) (a : Bool) (D k : ℕ) :=
  sumTo (fun j =>
    joinedRow r (neutral n d s r b A p t j) n d b l D k
      (fun v => cubeRank s v p (if a then t else t-1) j)) (min n (s+p)+1)

theorem joinedTableEq (r n : ℕ) (d : Fin 4) (l : Mask) (s b A p t : ℕ) (a : Bool) (D k : ℕ) :
    joinedTable r n d l s b A p t a D k = cubeTable r n d l s b A p t a D k := by
  simp only [joinedTable,cubeTable,sumTo_eq,joinedRowEq,multiplyEq]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_subset (range_mono (by omega)) ?_
  intro j hj hn
  simp only [mem_range] at hj hn
  simp [cubeRank,show ¬j ≤ s+p by omega]

#print axioms joinedTableEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

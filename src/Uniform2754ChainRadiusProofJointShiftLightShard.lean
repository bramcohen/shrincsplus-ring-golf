import Uniform2754ChainRadiusProofJointShiftLightThree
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



def shardRow (f g i h : ℕ) :=
  let x := h-i
  let e := max (1-i) x
  sumTo (fun j => threeGroup j f g * 2 *
    sleepy (bare i) e x j * 2048^(10-e)) 4

def shard (R f s y h : ℕ) :=
  topDiv (∑ v : Mask, sumTo (fun i =>
    multiply (cubeRank s v (1-s) y i) (fun _ => shardRow f v.card i h)) 2)
    R (LatePair.Joint.common (2^500) 3)

theorem shardEq (R : ℕ) (d : Fin 4) (f s A t : ℕ) (a : Bool) (k : ℕ)
    (hs : s≤1) (ht : t≤A) :
    threeFee R d (3-s) f s A (1-s) t a k =
      shard R f s (if a then t else t-1) (1+A-t-k) := by
  unfold threeFee threeTable shard
  refine congrArg (fun x => topDiv x R (LatePair.Joint.common (2^500) 3)) ?_
  refine sum_congr rfl fun v _ => ?_
  simp only [sumTo_eq,multiplyEq]
  refine sum_congr rfl fun i hi => congrArg (Nat.mul _) ?_
  rw [mem_range] at hi
  let z := neutral 3 d s 0 (3-s) A (1-s) t i
  have recent : z.ctx.recent-k-0=1+A-t-k-i := by
    change 3-i-(3-s-(1-s))+(3-s-(3-s)+A-t)-k-0 = _
    omega
  have age : tailSleep z 2 k 0=max (1-i) (1+A-t-k-i) := by
    unfold tailSleep
    rw [recent]
    change max (3-i-(2+0)) _ = _
    rw [show 3-i-(2+0)=1-i by omega]
  change threeRow z f v.card k = _
  have step (b : ℕ) : 4*3-(2+0+b)=10-b := by omega
  have active : z.ctx.active = i := rfl
  simp only [threeRow,shardRow,recent,age,Nat.descFactorial_zero,mul_one,step,active,
    show Nat.factorial 2 = 2 by rfl]
#print axioms shardEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

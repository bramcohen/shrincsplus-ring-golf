import Uniform2754ChainRadiusProofJointShiftLightCube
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





def sparseFast (q p y s r : ℕ) (b : Region) (F G : ℕ → ℕ → ℕ) :=
  sumTo (fun a => sumTo (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      multiply (leftWeight b r a h * rightWeight b s r e j) (fun _ =>
        multiply (raiseTicket q a (F a h)) (fun _ => raiseTicket q e (G e j)))
    else 0) (a+1)) (q+1)

theorem sparseFastEq (q p y s r : ℕ) (b : Region) (F G : ℕ → ℕ → ℕ) :
    sparseFast q p y s r b F G = sparseCell q p y s r b F G := by
  simp only [sparseFast,sparseCell,sumTo_eq,loopEq,multiplyEq]
  refine sum_congr rfl fun a _ => sum_congr rfl fun h _ => ?_
  split
  · ac_rfl
  · rfl

theorem sparseLinear (q p y s r : ℕ) (b : Region) (F : ℕ → ℕ → ℕ)
    (G : Mask → ℕ → ℕ → ℕ) (w : Mask → ℕ) :
    sparseFast q p y s r b F (fun e j => ∑ v, multiply (w v) (fun _ => G v e j)) =
      ∑ v, w v * sparseCell q p y s r b F (G v) := by
  simp only [sparseFastEq,sparseCell,loopEq,multiplyEq,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun h _ => ?_
  split
  · next ok =>
    simp only [if_pos ok,raiseTicket,sum_mul,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    ac_rfl
  · next no => simp [no]

#print axioms sparseLinear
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

def earlyBlock (f n : ℕ) (d : Fin 4) (b : ℕ) (l : Mask) (big : Bool) (z i : ℕ) :=
  if f = 0 then initialRows n d (n-b) l big z 0 i else groupInitial f n d (n-b) l big z 0 i

def lateBlock (f n lim : ℕ) (big : Bool) (a : ℕ) (w : Mask → ℕ) (e i : ℕ) :=
  ∑ v : Mask, multiply (w v) (fun _ =>
    if f = 0 then finalRows n (lateClass v lim) v big e a i
    else finalRows4 n (lateClass v lim) v big e a i)

def joinedGroup (f n : ℕ) (d : Fin 4) (b lim : ℕ) (l : Mask) (D j a : ℕ) (w : Mask → ℕ) :=
  ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, sumTo (fun r =>
    sparseFast n D j a r B (earlyBlock f n d b l B.high) (lateBlock f n lim B.high a w)) (n+1)

theorem joinedGroupEq (f n : ℕ) (d : Fin 4) (b lim : ℕ) (l : Mask) (D j a : ℕ) (w : Mask → ℕ) :
    joinedGroup f n d b lim l D j a w =
    ∑ v, w v * (if f=0 then integerGroup n d b lim l v D j a
      else integerGroupG f n d b lim l v D j a) := by
  by_cases h : f=0 <;>
    simp only [joinedGroup,sumTo_eq,h,if_true,if_false,integerGroup,integerGroupG,mul_sum] <;>
    rw [sum_comm (s:=univ)] <;>
    refine sum_congr rfl fun B _ => ?_ 
  all_goals
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun r _ => ?_
    unfold lateBlock earlyBlock
    simp only [h,if_true,if_false]
  · exact sparseLinear n D j a r B (fun z i => initialRows n d (n-b) l B.high z 0 i) (fun v e i => finalRows n (lateClass v lim) v B.high e a i) w
  · exact sparseLinear n D j a r B (fun z i => groupInitial f n d (n-b) l B.high z 0 i) (fun v e i => finalRows4 n (lateClass v lim) v B.high e a i) w
#print axioms joinedGroupEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

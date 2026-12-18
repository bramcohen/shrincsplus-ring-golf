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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

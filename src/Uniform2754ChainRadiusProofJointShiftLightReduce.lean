import Uniform2754ChainRadiusProofJointShiftLightCut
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




theorem cutCube (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) :
    cached R n d w s m r ≤ cutLanes n d w (n-w.k) L (cubeFees R n d m r (n-w.k) s w.x) := by
  rw [cutCache R n d w s m r L ok]
  unfold cutLanes
  exact sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun D _ => sum_le_sum fun k _ =>
    Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (cubeFeesBound _ _ _ _ _ _ _ _ _ _ _ _ _))
      (Nat.mul_le_mul_left _ (cubeFeesBound _ _ _ _ _ _ _ _ _ _ _ _ _)))

def frontThree (R : ℕ) (i : Fin 3) (d : Fin 4) (inc fst : Bool) (w : Window) (E L : ℕ) :=
  let z := advance w E L
  let H := fun t : Bool => if t then L else E
  if z.k≤1 then
    ∑ s ∈ range (z.k+1), ∑ m ∈ Paired.Duty.selected d inc fst,
      if (Partial.due inc d m).card = 0 then
        weight 5 (Event.width i) w.k H 3 (3-z.k) (E+L) s (Partial.due inc d m) m *
          cutLanes 3 d z (3-z.k) 1 (cubeFees R 3 d m 0 (3-z.k) s z.x)
      else 0
  else 0

theorem boundThree (R : ℕ) (i : Fin 3) (d : Fin 4) (inc fst : Bool) (w : Window) (E L : ℕ)
    (hi : w.k+E+L≤3) :
    contracted 5 R i 3 d inc fst w E L ≤ frontThree R i d inc fst w E L := by
  by_cases lo : 2≤w.k+E+L
  · rw [zeroSmallContract R i d inc fst w E L lo hi]
    exact Nat.zero_le _
  have hl : (advance w E L).k≤1 := by simp only [advance]; omega
  unfold contracted frontThree
  dsimp only
  rw [if_pos hl]
  refine sum_le_sum fun s _ => sum_le_sum fun m hm => ?_
  split
  · next h =>
    rw [h]
    refine Nat.mul_le_mul_left _ (cutCube _ _ _ _ _ _ _ _ ?_)
    have dm : d∈m := (mem_filter.mp (mem_filter.mp hm).1).2
    have z := trialNoDue d m dm ⟨3-(advance w E L).k-2,by omega⟩
    dsimp only at z
    rwa [show 3-(advance w E L).k-2+2=3-(advance w E L).k by omega] at z
  · next h =>
    have hx : ¬(Partial.due inc d m).card * 2 ≤ E+L := by omega
    simp [weight,eligibleWeight,hx,show E+L≤5 by omega]

#print axioms boundThree
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

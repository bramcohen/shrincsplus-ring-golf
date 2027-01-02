import Uniform2754ChainRadiusProofJointShiftLightTrial
import Uniform2754ChainRadiusProofJointShiftLightSum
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

theorem trialOne0 : ∀ m : Mask, (0:Fin 4)∈m →
    ∀ r b : Fin 2, emptyFront r.val 3 0 b.val m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialOne1 : ∀ m : Mask, (1:Fin 4)∈m →
    ∀ r b : Fin 2, emptyFront r.val 3 1 b.val m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialOne2 : ∀ m : Mask, (2:Fin 4)∈m →
    ∀ r b : Fin 2, emptyFront r.val 3 2 b.val m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialOne3 : ∀ m : Mask, (3:Fin 4)∈m →
    ∀ r b : Fin 2, emptyFront r.val 3 3 b.val m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialOne : ∀ d : Fin 4, ∀ m : Mask, d∈m →
    ∀ r b : Fin 2, emptyFront r.val 3 d b.val m 1 := by
  intro d
  fin_cases d
  · exact trialOne0
  · exact trialOne1
  · exact trialOne2
  · exact trialOne3
#print axioms trialOne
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


theorem emptyCache (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) (h : n-w.k≤L) :
    cached R n d w s m r = 0 := by
  unfold cached splitLanes
  refine sum_eq_zero fun p _ => sum_eq_zero fun t _ => sum_eq_zero fun D hD =>
    sum_eq_zero fun k _ => ?_
  have hd := mem_range.mp hD
  have z (a : Bool) := noFee ok R s w.x p t a D k (by omega)
  simp only [z,mul_zero,add_zero]

theorem zeroSmallContract (R : ℕ) (i : Fin 3) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) (lo : 2≤w.k+E+L) (hi : w.k+E+L≤3) :
    contracted 5 R i 3 d inc fst w E L = 0 := by
  unfold contracted
  dsimp only
  refine sum_eq_zero fun s _ => sum_eq_zero fun m hm => ?_
  have h : d∈m := (mem_filter.mp (mem_filter.mp hm).1).2
  let r := (Partial.due inc d m).card
  by_cases g : r≤1
  · have e : 3-(advance w E L).k ≤ 1 := by unfold advance;dsimp;omega
    have z := trialOne d m h ⟨r,by omega⟩ ⟨3-(advance w E L).k,by omega⟩
    rw [emptyCache R 3 d (advance w E L) s m r 1 z e,mul_zero]
  · have u : ¬ r*2 ≤ E+L := by omega
    have uu : ¬ (Partial.due inc d m).card*2 ≤ E+L := u
    simp [weight,eligibleWeight,uu,show E+L≤5 by omega]

#print axioms zeroSmallContract
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754LightKernelTile
import Uniform2754LightWeightTile

/-! UNTESTED. The occupancy powers are common to the four hit prices within a group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def kernelPrice (q : ℕ) (p : Menu) (K : LaneTable) : WeightTable :=
  fun w n e =>
    let y := min w.y (q-w.k-w.x-n)
    let t := if y = 0 then 0 else w.ty
    _root_.Uniform2754.LightCost.sumTo (fun g =>
      _root_.Uniform2754.LightCost.sumTo (fun d =>
        let v := K w.k n e g d
        if v = 0 then 0 else p g (4+16*d+4*w.tx+t) * v) 4 *
      (p g 2 ^ w.x * p g 3 ^ y * S ^ (q-w.k-w.x-n-y))) 6

theorem kernelPrice_eq (q : ℕ) (p : Menu) (K : LaneTable) (w : Window) (n e : ℕ) :
    kernelPrice q p K w n e = kernelWeight q p K w n e := by
  simp only [kernelPrice, lightSumTo_eq, kernelWeight, sum_mul]
  refine sum_congr rfl fun g _ => sum_congr rfl fun d _ => ?_
  by_cases zero : K w.k n e g d = 0
  · simp only [zero, if_pos rfl, zero_mul, mul_zero]
  · simp only [if_neg zero, recordFactor]
    ac_rfl

theorem kernelPrice_read {u b q : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (w : Window) (n e : ℕ) (ok : kernelTile u b p i j K w.k n e = true) :
    kernelPrice q p K w n e = laneWeight u b q p i j w n e := by
  rw [kernelPrice_eq, ← kernelWeight_eq]
  have eq := (kernelTile_iff _ _ _ _ _ _ _ _ _).mp ok
  unfold kernelWeight
  refine sum_congr rfl fun g hg => sum_congr rfl fun d hd => ?_
  rw [eq g (mem_range.mp hg) d (mem_range.mp hd)]

#print axioms kernelPrice_read
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightArrivalStride

/-! UNTESTED. A table checked at a larger load covers each smaller load by changing just the first count. The order of all arrival digits is preserved. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def strideTable (q r : ℕ) (T : Window → ℕ → ℕ → ℕ) :=
  fun w => T (strideWindow q r w)

theorem checkArrival_stride {u b q r : ℕ} {w : Window} {data : ℕ → ℕ → ℕ}
    (size : w.k+w.x+w.y+w.z ≤ q) (hy : w.y = 0 → w.ty = 0) (hz : w.z = 0 → w.tz = 0)
    (room : q-w.k-w.x ≤ r)
    (checked : checkArrivalTable u b r (strideWindow q r w) data = true) :
    checkArrivalTable u b q w data = true := by
  simp only [checkArrivalTable, List.all_eq_true, List.mem_range, beq_iff_eq] at checked ⊢
  intro n hn e he
  rw [← arrival_stride u b q r w n e size hy hz room (by omega) (by omega)]
  exact checked n (by simp only [strideWindow]; omega) e he

theorem arrivalTile_stride {u b q r k x : ℕ} {T : Window → ℕ → ℕ → ℕ}
    (valid : k+x ≤ q) (room : q-k-x ≤ r)
    (checked : arrivalTile u b r T (r-(q-k-x)) 0 = true) :
    arrivalTile u b q (strideTable q r T) k x = true := by
  simp only [arrivalTile, List.all_eq_true, List.mem_range] at checked ⊢
  intro y hy z hz a ha c hc
  apply checkArrival_stride (r := r)
  · change k+x+y+z ≤ q
    omega
  · intro zero
    change y = 0 at zero
    change a = 0
    simp [tagRangeSize, zero] at ha
    omega
  · intro zero
    change z = 0 at zero
    change c = 0
    simp [tagRangeSize, zero] at hc
    omega
  · exact room
  · exact checked y (by omega) z (by omega) a ha c hc

#print axioms arrivalTile_stride
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

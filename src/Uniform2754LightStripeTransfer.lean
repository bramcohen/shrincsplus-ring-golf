import Uniform2754LightArrivalTransfer
import Uniform2754LightStockStripes

/-! UNTESTED. All loads through a chosen maximum can share one table of stripe certificates, including the two stages with restricted labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FitMenu
theorem limitedArrivalTile_stride {u b q r k x : ℕ} {limit : ℕ → ℕ} {T : Window → ℕ → ℕ → ℕ}
    (valid : k+x ≤ q) (room : q-k-x ≤ r)
    (checked : limitedArrivalTile u b r limit T (r-(q-k-x)) 0 = true) :
    limitedArrivalTile u b q limit (strideTable q r T) k x = true := by
  simp only [limitedArrivalTile, List.all_eq_true, List.mem_range] at checked ⊢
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
    have ht : c < tagRangeSize z := lt_of_lt_of_le hc (min_le_left _ _)
    simp [tagRangeSize, zero] at ht
    omega
  · exact room
  · exact checked y (by omega) z (by omega) a ha c hc


#print axioms limitedArrivalTile_stride
end FitMenu

namespace FittedLoad


def strideData (t top : Fin 28) (T : Arrivals) : Arrivals :=
  fun i b => FitMenu.strideTable (t.val+1) (top.val+1) (T i b)

theorem stripeTest_transfer {t top : Fin 28} {T : Arrivals} {i : Fin 3} {b : ℕ}
    (size : t.val ≤ top.val)
    (ok : ∀ j ≤ top.val+1, stripeTest top T i b j = true) (k : ℕ) (hk : k ≤ t.val+1) :
    stripeTest t (strideData t top T) i b k = true := by
  have checked := ok (top.val+1-(t.val+1-k-0)) (by omega)
  unfold stripeTest at checked ⊢
  split
  · rename_i small
    rw [if_pos small] at checked
    exact FitMenu.limitedArrivalTile_stride (q := t.val+1) (k := k) (x := 0)
      (r := top.val+1) (T := T i b)
      (by omega) (by omega) checked
  · rename_i large
    rw [if_neg large] at checked
    exact FitMenu.arrivalTile_stride (q := t.val+1) (k := k) (x := 0)
      (r := top.val+1) (by omega) (by omega) checked

#print axioms stripeTest_transfer
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightSharedArrivals

/-! UNTESTED. Check a stripe using the number of remaining slots as its packing parameter. The late digit stride drops to remaining+1 even when the invoice load is larger. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def compactArrivals (q : ℕ) (T : ℕ → Arrivals) : Arrivals := fun i b w =>
  let r := q-w.k-w.x
  T r i b (FitMenu.strideWindow q r w)

def compactStripe (T : ℕ → Arrivals) (i : Fin 3) (b r : ℕ) :=
  if b ≤ 2 then
    FitMenu.limitedArrivalTile (Event.width i) b r (FitMenu.tailLimit b) (T r i b) 0 0
  else FitMenu.arrivalTile (Event.width i) b r (T r i b) 0 0

theorem compactStripe_sound (t : Fin 28) (T : ℕ → Arrivals) (i : Fin 3) (b k : ℕ)
    (hk : k ≤ t.val+1) (ok : compactStripe T i b (t.val+1-k) = true) :
    stripeTest t (compactArrivals (t.val+1) T) i b k = true := by
  let r := t.val+1-k
  have room : t.val+1-k-0 ≤ r := by omega
  have idx : r-(t.val+1-k-0) = 0 := by omega
  unfold stripeTest
  by_cases small : b ≤ 2
  · rw [if_pos small]
    have check : FitMenu.limitedArrivalTile (Event.width i) b r (FitMenu.tailLimit b)
        (T r i b) (r-(t.val+1-k-0)) 0 = true := by
      rw [idx]
      simpa only [compactStripe, if_pos small] using ok
    simpa only [FitMenu.limitedArrivalTile, compactArrivals, FitMenu.strideTable, r, Nat.sub_zero] using
      FitMenu.limitedArrivalTile_stride (q := t.val+1) (k := k) (x := 0) (by omega) room check
  · rw [if_neg small]
    have check : FitMenu.arrivalTile (Event.width i) b r (T r i b) (r-(t.val+1-k-0)) 0 = true := by
      rw [idx]
      simpa only [compactStripe, if_neg small] using ok
    simpa only [FitMenu.arrivalTile, compactArrivals, FitMenu.strideTable, r, Nat.sub_zero] using
      FitMenu.arrivalTile_stride (q := t.val+1) (k := k) (x := 0) (by omega) room check

#print axioms compactStripe_sound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

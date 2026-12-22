import Uniform2754LightTenStripes
import Uniform2754LightStripeTransfer

/-! UNTESTED. One set of ten maximum-load stripes supplies both arrival fields of every smaller invoice. The other invoice checks still use the requested load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def sharedArrivals (top t : Fin 28) (T : Arrivals) : Arrivals :=
  stripeArrivals (strideData t top (tenArrivals T))

theorem TenStripes.tiles {top : Fin 28} {T : Arrivals} (ok : TenStripes top T)
    (t : Fin 28) (size : t.val ≤ top.val) (i : Fin 3) :
    (∀ b, 1 ≤ b → b ≤ 2 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      FitMenu.limitedArrivalTile (Event.width i) b (t.val+1) (FitMenu.tailLimit b)
        (sharedArrivals top t T i b) k x = true) ∧
    (∀ b, 3 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      FitMenu.arrivalTile (Event.width i) b (t.val+1)
        (sharedArrivals top t T i b) k x = true) := by
  constructor
  · intro b lo hi k hk x hx
    have test := stripeTest_transfer size (ok.all i b lo (by omega)) (k+x) (by omega)
    rw [sharedArrivals, stripeArrivals, FitMenu.limitedArrivalTile_merge]
    simpa only [stripeTest, if_pos hi] using test
  · intro b lo hi k hk x hx
    have test := stripeTest_transfer size (ok.all i b (by omega) hi) (k+x) (by omega)
    rw [sharedArrivals, stripeArrivals, FitMenu.arrivalTile_merge]
    simpa only [stripeTest, if_neg (show ¬ b ≤ 2 by omega)] using test

#print axioms TenStripes.tiles
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

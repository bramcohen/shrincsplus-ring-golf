import Uniform2754LightArrivalMerge

/-! UNTESTED. Both arrival checks now use q+1 representative tiles, one for each sum k+x. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem arrivalTile_merge (u b q : ℕ) (T : Window → ℕ → ℕ → ℕ) (k x : ℕ) :
    arrivalTile u b q (mergeArrivals T) k x = arrivalTile u b q T (k+x) 0 := by
  have counts : q-(k+x)-0 = q-k-x := by omega
  simp only [arrivalTile, counts, checkArrival_merge, mergeWindow]

theorem limitedArrivalTile_merge (u b q : ℕ) (limit : ℕ → ℕ) (T : Window → ℕ → ℕ → ℕ)
    (k x : ℕ) :
    limitedArrivalTile u b q limit (mergeArrivals T) k x =
      limitedArrivalTile u b q limit T (k+x) 0 := by
  have counts : q-(k+x)-0 = q-k-x := by omega
  simp only [limitedArrivalTile, counts, checkArrival_merge, mergeWindow]

#print axioms arrivalTile_merge
#print axioms limitedArrivalTile_merge
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

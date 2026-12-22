import Uniform2754LightLiveTile
import Uniform2754LightLaneCaps

/-! UNTESTED. Use the numeric tile with the two fixed-k lane readers. The lane and cap menus may differ. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightPriceDigits (liveTile liveGate liveScale livePass_eq)

theorem laneTile_live (D R q scale k x : ℕ) (p prev : Menu)
    (T : _root_.Uniform2754.LightCountBill.Counts) (K : Bool → LaneTable) (row : ℕ → ℕ) :
    laneTile D R q scale k x p prev T K row =
      liveTile D R q scale k x p prev T (fun h => K h k) row := by
  simp only [laneTile, laneGate, liveTile, liveGate, liveScale, livePass_eq,
    Nat.shiftLeft_eq, Nat.pow_mul]

theorem pairedCapTile_live (u b q : ℕ) (base prev : Menu) (T : WeightTable)
    (K : Bool → LaneTable) (row : ℕ → ℕ) (k x : ℕ) :
    pairedCapTile u b q base T (fun h => kernelPrice q prev (K h)) row k x =
      liveTile (den u b) (16*radix b) q (1000 * advanceUnit u b q 1) k x base prev
        (countView T k x) (fun h => K h k) row := by
  rw [pairedCapTile_lanes, laneTile_live]

#print axioms pairedCapTile_live
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

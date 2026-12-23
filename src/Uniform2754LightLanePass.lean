import Uniform2754LightWeightedPrice

/-! UNTESTED. The second occupancy count is clipped before the split loop. Reapplying the price projection cannot change it or its label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightCountBill (pass)
open _root_.Uniform2754.LightPriceDigits (price lanePass)

private theorem projected_live (q k x y a c n e : ℕ) (p : Menu) (K : LaneTable) :
    let j := min y (q-x-(k+n))
    numericPrices q k x p K j a (if j = 0 then 0 else c) n e =
      _root_.Uniform2754.LightPriceDigits.price q k x n j p (K k n) a (if j = 0 then 0 else c) e := by
  let j := min y (q-x-(k+n))
  have bound : j ≤ q-k-x-n := by unfold j; omega
  change numericPrices q k x p K j a (if j = 0 then 0 else c) n e =
    _root_.Uniform2754.LightPriceDigits.price q k x n j p (K k n) a (if j = 0 then 0 else c) e
  by_cases h : j = 0
  · simp only [numericPrices, min_eq_left bound, if_pos h]
  · simp only [numericPrices, min_eq_left bound, if_neg h]

theorem lanePass_eq (D R q k x y a c : ℕ) (p : Menu) (T : ℕ → ℕ → ℕ) (K : LaneTable) :
    pass D R q k x y a c T (numericPrices q k x p K) =
      lanePass D R q k x y a c p T (K k) := by
  simp only [_root_.Uniform2754.LightCountBill.pass, lanePass, projected_live, weightedPrice_eq]

#print axioms lanePass_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

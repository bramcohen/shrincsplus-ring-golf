import Uniform2754LightWeightedLanes
import Uniform2754LightProjectedPrice

/-! UNTESTED. The arrival split can be moved inside the price formula because neither the menu factors nor the binary scale depends on the split. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightPriceDigits (price weighted weightedPrice)

theorem weightedPrice_eq (q k x n y : ℕ) (p : Menu) (T : ℕ → ℕ)
    (K : ℕ → ℕ → ℕ → ℕ) (a c : ℕ) :
    _root_.Uniform2754.LightCost.sumTo (fun e => if T e = 0 then 0 else T e * _root_.Uniform2754.LightPriceDigits.price q k x n y p K a c e) (n+1) =
      weightedPrice q k x n y p T K a c := by
  have left (v w : ℕ) : (if v = 0 then 0 else v*w) = v*w := by
    by_cases h : v = 0 <;> simp [h]
  have right (v w : ℕ) : (if v = 0 then 0 else w*v) = w*v := by
    by_cases h : v = 0 <;> simp [h]
  simp only [weightedPrice, _root_.Uniform2754.LightPriceDigits.price, _root_.Uniform2754.LightPriceDigits.weighted, lightSumTo_eq, left, right]
  simp only [sum_mul, mul_sum]
  rw [sum_comm (s := range (n+1))]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm (s := range (n+1))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  ac_rfl

#print axioms weightedPrice_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

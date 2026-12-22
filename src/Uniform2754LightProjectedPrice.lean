import Uniform2754LightPriceDigits
import Uniform2754LightCountBridge
import Uniform2754LightKernelPrice

/-! UNTESTED. The numerical table reader is total, including labels that have not yet been normalized by the caller. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def numericPrices (q k x : ℕ) (p : Menu) (K : LaneTable) : _root_.Uniform2754.LightCountBill.Prices :=
  fun y a c n e =>
    let j := min y (q-k-x-n)
    _root_.Uniform2754.LightPriceDigits.price q k x n j p (K k n) a (if j = 0 then 0 else c) e

theorem numericPrices_eq (q k x : ℕ) (p : Menu) (K : LaneTable) :
    numericPrices q k x p K = priceView (kernelPrice q p K) k x := by
  funext y a c n e
  simp only [numericPrices, _root_.Uniform2754.LightPriceDigits.price, priceView, kernelPrice,
    lightSumTo_eq, S]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => Nat.mul_assoc _ _ _

#print axioms numericPrices_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

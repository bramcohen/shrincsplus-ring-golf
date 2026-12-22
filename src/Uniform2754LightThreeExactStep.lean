import Uniform2754LightThreeExactCost
import Uniform2754LightLiveFit
import Uniform2754LightMenuChain

/-! UNTESTED. At load three the first successor can be calculated
without storing any of the terminal tags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
namespace FitMenu

theorem fit_eq_on_domain (q D : ℕ) (p : Menu) (f r : Bool → Window → ℕ)
    (same : ∀ h w, domain q w → f h w = r h w) :
    fit q D p f = fit q D p r := by
  funext g j
  rw [fit, fit]
  split
  · rfl
  · have cmp (a : ℕ) : field (need q D p f) q g j ≤ a ↔ field (need q D p r) q g j ≤ a := by
      rw [field_le, field_le]
      constructor
      · intro ok h w hw hg hj
        simpa only [need, same h w hw] using ok h w hw hg hj
      · intro ok h w hw hg hj
        simpa only [need, same h w hw] using ok h w hw hg hj
    exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

def threeStep (u : ℕ) (p : Menu) :=
  liveFit 3 (1000 * advanceUnit u 6 3 1) p (fun h w =>
    999 * _root_.Uniform2754.LightCost.sumTo (threeCost u 6 w h true) 4)

theorem threeStep_eq (u : ℕ) (base : ℕ → Menu)
    (neutral : ∀ g, ∀ j < 4, base 0 g j = S) :
    chain u 3 base Lthree 1 = threeStep u (base 1) := by
  rw [chain, threeStep, liveFit_eq]
  apply fit_eq_on_domain
  intro h w hw
  rw [lightSumTo_eq]
  apply congrArg (fun n : ℕ => 999 * n)
  refine sum_congr rfl fun n _ => ?_
  rw [chain]
  exact three_cost_eq (base 0) neutral u 6 w h true n hw

#print axioms threeStep_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

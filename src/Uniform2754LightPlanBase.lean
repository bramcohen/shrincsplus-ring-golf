import Uniform2754LightPlanRows
import Uniform2754LightBaseMenus

/-! UNTESTED. NEEDS THE w6-base-menus OVERLAY: `Uniform2754LightBaseMenus` is generated from
generators/base_menus/generate.py and is not in git. No other module imports this file.
The row-cap packed plan with the fitted bases `Sources.BaseMenus.base` (loads seven to 28 archived fits, four to
six new fits, the rest unit slopes). The plan keeps `now : Current`, the flight premise, the cuts and the row
checks of `PackedPlan.ofRows` as hypotheses; only the base menus are fixed. Validity needs no condition on the
base values, so what remains per load is the 24 row bounds and the grid-charge room. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def PackedPlan.ofBase
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) (K : GridInvoice.WidthPolicy)
    (cuts : Thresholds) (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((mixedLoads cuts depth BaseMenus.base).inputs t).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K gridValues + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    PackedPlan p :=
  PackedPlan.ofRows now K cuts flight depth BaseMenus.base rows cap checked totals room

theorem PackedPlan.ofBase_base
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) (K : GridInvoice.WidthPolicy)
    (cuts : Thresholds) (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((mixedLoads cuts depth BaseMenus.base).inputs t).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K gridValues + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    (PackedPlan.ofBase (p := p) now K cuts flight depth rows cap checked totals room).base = BaseMenus.base :=
  rfl

#print axioms PackedPlan.ofBase
#print axioms PackedPlan.ofBase_base
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

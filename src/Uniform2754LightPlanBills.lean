import Uniform2754LightPlanRows

/-! UNTESTED. Taking the rows to be the actual bills of the mixed loads, the row checks of
`PackedPlan.ofRows` hold by `le_rfl`; what remains is the per-load total of the 24 bills against the cap and the
grid-charge room. The base stays a parameter (pass `fittedBase%`). No `sorry`. -/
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

def PackedPlan.ofBills
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) (K : GridInvoice.WidthPolicy)
    (cuts : Thresholds) (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu) (cap : Fin 28 → ℕ)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j =>
        (((mixedLoads cuts depth base t).inputs t).bill t (j/3) (j%3)).2).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K gridValues + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    PackedPlan p :=
  PackedPlan.ofRows now K cuts flight depth base
    (fun t b i => (((mixedLoads cuts depth base t).inputs t).bill t b i).2) cap
    (fun _ _ _ _ _ _ => le_rfl) totals room

#print axioms PackedPlan.ofBills
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

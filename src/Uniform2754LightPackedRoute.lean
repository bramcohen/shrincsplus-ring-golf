import Uniform2754LightMixedLoads
import Uniform2754ChainPhysicalInvoiceBudget

/-! UNTESTED. The packed route in one statement. Load three uses the explicit result and loads four to
twenty-eight use the packed checks (`mixedLoads`). The conclusion is exactly the hypothesis
`retainedPriceBound` of `Physical.Prices.low`, so it plugs straight into the fee chain.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

/-- The retained ledger is paid by the warm and terminal prices once the pooled ticket ceiling of the mixed
loads fits beside the grid invoice. -/
theorem packed_route_retained
    (p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.exactRows)
    (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (room : GridInvoice.charge grid K Y +
      (FittedLoad.pooledCeiling (mixedLoads cuts depth base) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000 :=
  FittedLoad.retained_unpacked now good (mixedLoads cuts depth base)
    (fun t _ => mixed_valid cuts depth base t (flight t)) room

#print axioms packed_route_retained
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

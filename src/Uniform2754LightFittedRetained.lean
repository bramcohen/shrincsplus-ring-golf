import Uniform2754LightFittedLoad
import Uniform2754LightBatchedRetained

/-! UNTESTED. The final retained-ledger step for the fitted invoice, split from `FittedLoad` so that the fitted
invoice itself does not import the batched physical invoice.  Unchanged statement and proof. No `sorry`. -/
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
open LeanBridge (binding)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical (batchedTargets)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

namespace FittedLoad

theorem retained (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → FittedLoad)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → (A t).Valid t)
    (room : GridInvoice.charge grid K Y +
      (TicketInputs.pooled (fun t => (A t).inputs t) : ℚ) / 10^9 ≤
      batchedTargets.warm + batchedTargets.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 :=
  TicketInputs.batched_retained now good (fun t => (A t).inputs t)
    (fun t lo => ⟨(A t).cuts, (A t).last, valid_inputs (ok t lo)⟩) room

#print axioms retained
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

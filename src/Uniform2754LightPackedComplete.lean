import Uniform2754LightPackedFinal
import Uniform2754LightCompleteFour

/-! UNTESTED. The final assembly with the `complete` field replaced by the owner's per-load obligations.
Load four costs nothing (`CompleteInvoice.paid_four`), so only `Paid i ticks` for loads five and later is a
hypothesis (those certificates belong to the complete-price owner). `batchedTargets.complete` is
`(Prices.targets exactRows).complete` by the structure update, so `complete_from_five` applies unchanged.
`three`, `incomplete`, `late`, `plan` and `deep` stay as in `packed_route_batchedFit`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

theorem packed_route_batchedFit_from_five
    (three : totalCost tripleRows ≤ batchedTargets.three)
    (later : ∀ i : Fin 25, 0 < i.val → ∃ ticks, CompleteInvoice.Paid i ticks)
    (incomplete : totalCost gapRows ≤ batchedTargets.gap)
    (late : Edge.late * 10^6 ≤ batchedTargets.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan batchedTargets)
    (deep : largeBill (during deepRate) ≤ (batchedDeep) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  packed_route_batchedFit three (CompleteInvoice.complete_from_five later) incomplete late plan deep

#print axioms packed_route_batchedFit_from_five
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

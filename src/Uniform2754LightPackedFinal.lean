import Uniform2754LightPackedAssembly
import Uniform2754ChainPhysicalInvoiceBatched

/-! UNTESTED. The assembly restated against the real final targets `batchedTargets` and consumed by `batchedFit`.
The fields `three`, `complete`, `incomplete` and `late` of `Inputs batchedTargets` stay hypotheses named after
the fields; `retained` is discharged by a `PackedPlan` over `batchedTargets` (the packed route). `deep` is the
high-load bound taken by `batchedFit`. The field map is in `Uniform2754LightPackedAssembly`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

theorem packed_route_batchedFit
    (three : totalCost tripleRows ≤ batchedTargets.three)
    (complete : totalCost otherRows ≤ batchedTargets.complete)
    (incomplete : totalCost gapRows ≤ batchedTargets.gap)
    (late : Edge.late * 10^6 ≤ batchedTargets.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan batchedTargets)
    (deep : largeBill (during deepRate) ≤ (batchedDeep) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  batchedFit ⟨three, complete, incomplete, late, plan.retained⟩ deep

#print axioms packed_route_batchedFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

import Uniform2754LightPackedComplete
import Uniform2754LightActiveBills
import Uniform2754ChainLateProofDpPooled

/-! UNTESTED. The late inputs are the conclusions of weightedDirect,
weightedProjection and weightedIncomplete_of_root. This interface
takes those bounds separately from the generated proofs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem packed_route_from_owners
    (three : totalCost tripleRows ≤ batchedTargets.three)
    (later : ∀ i : Fin 25, 0 < i.val → ∃ ticks, CompleteInvoice.Paid i ticks)
    (bills : Assembly.Stem.D1.Bills)
    (check : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      Major.threshold k.val j.val ≤ i.val+1 →
      Assembly.Stem.D1.weighted bills i j k ≤ (_root_.Uniform2754.D1.cells i j k : ℚ) / 10^8)
    (direct : Late.Rows.pooled Late.direct ≤ 723609753)
    (projection : Late.Rows.pooled Late.projected ≤ 89609654)
    (inc : Late.Rows.pooled Late.incomplete ≤ 384789314)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan batchedTargets)
    (deep : largeBill (during deepRate) ≤ batchedDeep / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine packed_route_batchedFit_from_five three later
    (Assembly.Stem.D1.paid_active bills check) ?_ plan deep
  exact Late.Rows.pooledFitAt 723609753 89609654 384789314 direct projection inc
    (by norm_num [batchedLateTicks])

#print axioms packed_route_from_owners
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

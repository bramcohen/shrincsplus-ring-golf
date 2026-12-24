import Uniform2754ChainPhysicalInvoiceWarmRetained
import Uniform2754ChainPhysicalInvoiceFit
set_option autoImplicit false

/- `Inputs warmTargets` from the five price inequalities, the retained one coming from the warm proof
with `Temperature.selected`, for the ten-load deck `chargedDeck`. The per-row charge bounds `q` and
their sum are the remaining hypotheses (no lemma on the midpoint branch supplies them). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum
open scoped Classical
noncomputable section

theorem warmInputsTen
    (three : totalCost tripleRows ≤ warmTargets.three)
    (complete : totalCost otherRows ≤ warmTargets.complete)
    (incomplete : totalCost gapRows ≤ warmTargets.gap)
    (late : Edge.late * 10^6 ≤ warmTargets.late)
    {q : Fin 28 → ℚ}
    (cost : ∀ i : Fin 28, 3 ≤ i.val+1 →
      Bands.Cohorts.ChainRim.Radius.rowCharge i ≤ q i)
    (budget : (∑ i ∈ univ.filter (fun i : Fin 28 => 3 ≤ i.val+1), q i) ≤
      Bands.Cohorts.ChainRim.Radius.target) :
    Inputs warmTargets := by
  have terminal : ChainRim.PackedRow.dutyPrice Bands.Cohorts.ChainRim.Radius.chargedDeck ≤
      warmTargets.terminal := by
    rw [warmTerminal]
    exact Bands.Cohorts.ChainRim.Radius.allocation cost budget
  exact ⟨three, complete, incomplete, late,
    warmRetainedSelected Bands.Cohorts.ChainRim.Radius.tenDue terminal⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

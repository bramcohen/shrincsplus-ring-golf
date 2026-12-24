import Uniform2754ChainPhysicalInvoiceWarm
import Uniform2754ChainRimWarmSelected
import Uniform2754ChainWarmProofCompleteWarm
import Uniform2754ChainRadiusProofTenBudget
set_option autoImplicit false

/- The retained input of the warm targets, after the repair of `Current` (`Temperature.selected`).
Remaining hypotheses: `Due guide E` for the deck and `dutyPrice E ≤ terminal` (117.578906). For the
ten-load deck `chargedDeck` the first is `Radius.tenDue` and the second is `Radius.allocation`,
which needs the per-row charge bounds `rowCharge i ≤ q i` (rows with i+1 ≥ 3) and `∑ q ≤ target`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum
open scoped Classical
noncomputable section

theorem warmTerminal :
    warmTargets.terminal = Bands.Cohorts.ChainRim.Radius.target := by
  simp [warmTargets, Prices.targets, Bands.Cohorts.ChainRim.Radius.target]

theorem warmWarm : warmTargets.warm = 958920/1000 := rfl

theorem warmRetainedSelected {E : ChainRim.PackedRow.LossDeck}
    (due : Bands.Cohorts.ChainRim.PackedRow.Due ChainRim.guide E)
    (terminal : ChainRim.PackedRow.dutyPrice E ≤ warmTargets.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ warmTargets.warm + warmTargets.terminal + 123/1000 := by
  have h := Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.WarmTail.close
    Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.afterNine ChainRim.Temperature.selected due
    Bands.Cohorts.ChainRim.Adjusted.Tight.allRemaining
  rw [warmWarm]
  linarith only [h, terminal]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

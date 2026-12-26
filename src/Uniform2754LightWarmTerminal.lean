import Uniform2754LightNaturalTerminal
import Uniform2754ChainPhysicalInvoiceBatched

/-! UNTESTED. Apply this to WarmTail.warmRetained now and
natural_terminal_of_rows. No grid price or width policy is required. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical (batchedTargets)
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

theorem retained_of_warm_terminal
    (warm : ∀ {E : LossDeck}, Due PhysicalSum.ChainRim.guide E →
      (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + dutyPrice E + 123/1000)
    {cap : Fin 28 → ℕ}
    (terminal : dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9)
    (room : (∑ t, cap t) ≤ 117578906000) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 := by
  have paid : dutyPrice (naturalDeck gridUnit) ≤ batchedTargets.terminal := by
    refine terminal.trans ?_
    calc
      _ ≤ (117578906000 : ℚ) / 10^9 :=
        div_le_div_of_nonneg_right (by exact_mod_cast room) (by positivity)
      _ = batchedTargets.terminal := by
        change (117578906000 : ℚ) / 10^9 = 117578906 / 10^6
        norm_num
  exact (warm (naturalChecked (R := gridUnit) (by decide))).trans
    (add_le_add (add_le_add le_rfl paid) le_rfl)

#print axioms retained_of_warm_terminal

open Lean

/-- With the completed warm invoice and pair-rate correction imported,
`warmRetained% terminal room` supplies the retained field from the natural
deck bound and the integer cap sum. The replay is internal to the invoice. -/
macro "warmRetained% " terminal:term:max room:term:max : term => do
  let warm := mkIdent `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.WarmTail.warmRetained
  let now := mkIdent `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature.selected
  `(retained_of_warm_terminal (fun {E} due => $warm $now due) $terminal $room)

end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

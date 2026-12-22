import Uniform2754LightTicketBudget
import Uniform2754ChainPhysicalInvoiceBatched

/-! UNTESTED. Match the retained premise of batchedFit. The two
prices share one budget, so neither requires its own rounding margin. -/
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
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical (batchedTargets)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace TicketInputs

def pooled (A : Fin 28 → TicketInputs) : ℕ :=
  ∑ t : Fin 28, if 2 ≤ t.val then (A t).ceiling t else 0

theorem joined_pooled (A : Fin 28 → TicketInputs)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → ∃ cuts Z, (A t).Valid t cuts Z) :
    (∑ t, joined t) ≤ (pooled A : ℚ) / 10^9 := by
  unfold pooled
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun t _ => ?_
  by_cases lo : 2 ≤ t.val
  · obtain ⟨cuts, Z, valid⟩ := ok t lo
    rw [if_pos lo]
    exact joined_le lo valid
  · simp only [if_neg lo, joined_small t (by omega), Nat.cast_zero, zero_div, le_refl]

theorem batched_retained (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → TicketInputs)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → ∃ cuts Z, (A t).Valid t cuts Z)
    (room : GridInvoice.charge grid K Y + (pooled A : ℚ) / 10^9 ≤
      batchedTargets.warm + batchedTargets.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 := by
  refine (joinedTotal now good).trans (add_le_add ?_ le_rfl)
  exact (add_le_add le_rfl (joined_pooled A ok)).trans room

#print axioms batched_retained
end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

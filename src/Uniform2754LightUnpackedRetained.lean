import Uniform2754LightUnpackedTickets
import Uniform2754LightFittedLoad

/-! UNTESTED. No bounds on packed column widths or gross counts
are needed. Loads three through nineteen take the saved settings. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical (batchedTargets)

namespace FittedLoad

structure Unpacked (A : FittedLoad) (t : Fin 28) : Prop where
  first : FirstSource (t.val+1) A.first
  terminal : TerminalSource (t.val+1) A.last
  bases : ∀ i, ∀ j ≤ 6, FitMenu.Positive (A.base i j)
  saved : t.val ≤ 18 → A.cuts = settingsAt t
  flight : 19 ≤ t.val → Reuse.Check grid A.cuts t

theorem Unpacked.joined_le {A : FittedLoad} {t : Fin 28} (ok : A.Unpacked t) (lo : 2 ≤ t.val) :
    joined t ≤ ((A.inputs t).ceiling t : ℚ) / 10^9 := by
  refine TicketInputs.joined_grid t lo A.cuts A.first
    (fun i => FitMenu.chain (Event.width i) (t.val+1) (A.base i) A.last)
    A.last ok.first ok.terminal ?_ ?_ ok.saved ok.flight
  · intro i
    exact FitMenu.terminal _ _ _ _ (ok.bases i 0 (by decide))
  · intro i m hm
    exact FitMenu.step i _ _ _ m hm (ok.bases i (m+1) hm)

theorem retained_unpacked (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → FittedLoad)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → (A t).Unpacked t)
    (room : GridInvoice.charge grid K Y +
      (TicketInputs.pooled (fun t => (A t).inputs t) : ℚ) / 10^9 ≤
      batchedTargets.warm + batchedTargets.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 := by
  have total : (∑ t, joined t) ≤
      (TicketInputs.pooled (fun t => (A t).inputs t) : ℚ) / 10^9 := by
    unfold TicketInputs.pooled
    rw [Nat.cast_sum, Finset.sum_div]
    refine sum_le_sum fun t _ => ?_
    by_cases lo : 2 ≤ t.val
    · rw [if_pos lo]
      exact (ok t lo).joined_le lo
    · simp only [if_neg lo, joined_small t (by omega), Nat.cast_zero, zero_div, le_refl]
  refine (joinedTotal now good).trans (add_le_add ?_ le_rfl)
  exact (add_le_add le_rfl total).trans room

#print axioms retained_unpacked
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightCachedChain
import Uniform2754LightMenuBill
import Uniform2754LightUnpackedRetained

/-! UNTESTED. The pooled comparison needs only the 28 natural caps.
Each load checks its own tags and bill independently. -/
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
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace FittedLoad

abbrev Tags := Fin 3 → ℕ → ℕ → ℕ

def cachedInputs (A : FittedLoad) (t : Fin 28) (tags : Tags) :=
  TicketInputs.ofGrid t A.cuts A.first (fun i => FitMenu.cached (A.base i) (tags i))

theorem cached_ceiling (A : FittedLoad) (t : Fin 28) (tags : Tags)
    (checked : ∀ i, FitMenu.CacheOK (Event.width i) (t.val+1) (A.base i) A.last (tags i)) :
    (A.inputs t).ceiling t ≤ (A.cachedInputs t tags).ceiling t := by
  refine FitMenu.ceiling_mono (A.inputs t) (fun i => FitMenu.cached (A.base i) (tags i)) t ?_
  intro i m hm g j
  rw [(checked i).exact m hm]
  exact le_rfl

theorem retained_cached (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → FittedLoad) (cap : Fin 28 → ℕ)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → (A t).Unpacked t)
    (bills : ∀ t : Fin 28, 2 ≤ t.val → ∃ tags : Tags,
      (∀ i, FitMenu.CacheOK (Event.width i) (t.val+1) ((A t).base i) (A t).last (tags i)) ∧
      ((A t).cachedInputs t tags).ceiling t ≤ cap t)
    (room : GridInvoice.charge grid K Y + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤
      batchedTargets.warm + batchedTargets.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 := by
  refine retained_unpacked now good A ok (le_trans (add_le_add le_rfl ?_) room)
  have pooled : TicketInputs.pooled (fun t => (A t).inputs t) ≤ ∑ t, cap t := by
    unfold TicketInputs.pooled
    refine sum_le_sum fun t _ => ?_
    split
    · rename_i lo
      obtain ⟨tags, checked, bound⟩ := bills t lo
      exact ((A t).cached_ceiling t tags checked).trans bound
    · exact Nat.zero_le _
  exact div_le_div_of_nonneg_right (by exact_mod_cast pooled) (by positivity)

#print axioms retained_cached
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

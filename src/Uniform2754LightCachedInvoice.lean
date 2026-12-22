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

/-- Each cached stage can be checked independently. The final sum
uses the supplied row bounds without evaluating the tag recurrence. -/
theorem pooled_of_cached_rows (A : Fin 28 → FittedLoad) (tags : Fin 28 → Tags)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (cache : ∀ t : Fin 28, 2 ≤ t.val → ∀ i,
      FitMenu.CacheOK (Event.width i) (t.val+1) ((A t).base i) (A t).last (tags t i))
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((A t).cachedInputs t (tags t)).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6) :
    pooledCeiling A ≤ ∑ t, cap t := by
  unfold pooledCeiling
  refine sum_le_sum fun t _ => ?_
  split
  · rename_i lo
    exact ((A t).cached_ceiling t (tags t) (cache t lo)).trans
      (TicketInputs.ceiling_of_rows ((A t).cachedInputs t (tags t))
        t (rows t) (cap t) (checked t lo) (totals t lo))
  · exact Nat.zero_le _

#print axioms pooled_of_cached_rows

theorem retained_cached {budget : ℚ} (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → FittedLoad) (cap : Fin 28 → ℕ)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → (A t).Unpacked t)
    (bills : ∀ t : Fin 28, 2 ≤ t.val → ∃ tags : Tags,
      (∀ i, FitMenu.CacheOK (Event.width i) (t.val+1) ((A t).base i) (A t).last (tags i)) ∧
      ((A t).cachedInputs t tags).ceiling t ≤ cap t)
    (room : GridInvoice.charge grid K Y + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤
      budget) :
    (∑ i : Fin 26, retainedAt i) ≤ budget + 123/1000 := by
  refine retained_unpacked now good A ok (le_trans (add_le_add le_rfl ?_) room)
  have pooled : pooledCeiling A ≤ ∑ t, cap t := by
    unfold pooledCeiling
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

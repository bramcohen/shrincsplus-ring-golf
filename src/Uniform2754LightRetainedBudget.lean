import Uniform2754LightPaidFromCaps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank



open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
namespace Later
/-- UNTESTED.  The overall retained bound from per-load integer ceilings: if every load satisfies
`joined t <= c t / 10^9` and the integers sum to at most `117578906000` (that is `target * 10^9`), then the
retained sum is within the invoice plus `target` plus `123/1000`. -/
theorem retained_of_ceilings (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (c : Fin 28 → ℕ)
    (hc : ∀ t, joined t ≤ (c t : ℚ) / 10^9)
    (budget : (∑ t, c t) ≤ 117578906000) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + target + 123/1000 := by
  refine (joinedTotal now good).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  calc (∑ t, joined t) ≤ ∑ t, (c t : ℚ) / 10^9 := sum_le_sum fun t _ => hc t
    _ = ((∑ t, c t : ℕ) : ℚ) / 10^9 := by rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (117578906000 : ℚ) / 10^9 := by
      gcongr
      exact_mod_cast budget
    _ = target := by norm_num [target]

#print axioms retained_of_ceilings
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

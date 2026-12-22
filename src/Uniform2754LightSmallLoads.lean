import Uniform2754LightRetainedBudget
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
/-- UNTESTED.  The joined invoice of loads 0 and 1 is zero: it is the measured price there, and the forward rate
vanishes while `t.val + 1 <= 2`. -/
theorem joined_small (t : Fin 28) (h : t.val < 2) : joined t = 0 := by
  have hm : measured t = 0 := by
    have h' : t.val + 1 ≤ 2 := by omega
    simp [measured, forwardRate, h']
  have hj : joined t = measured t := by
    obtain ⟨v, hv⟩ := t
    change v < 2 at h
    interval_cases v <;> rfl
  rw [hj, hm]

/-- UNTESTED.  `retained_of_ceilings` with ceilings needed only from load two on. -/
theorem retained_of_ceilings_from_two (now : Current) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted grid K Y) (c : Fin 28 → ℕ)
    (hc : ∀ t : Fin 28, 2 ≤ t.val → joined t ≤ (c t : ℚ) / 10^9)
    (budget : (∑ t, c t) ≤ 117578906000) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + target + 123/1000 := by
  refine retained_of_ceilings now good (fun t => if t.val < 2 then 0 else c t) ?_ ?_
  · intro t
    by_cases h : t.val < 2
    · simp [h, joined_small t h]
    · have := hc t (by omega)
      simpa [h] using this
  · exact (sum_le_sum fun t _ => by split_ifs <;> simp).trans budget

#print axioms joined_small
#print axioms retained_of_ceilings_from_two
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754LightJoinedSplit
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
/-- UNTESTED.  The per-load bounds `joined t <= fiveReference t + δ t`, from per-piece caps for the loads
`t = 2 .. 18` and a hypothesis for the loads outside that range (`joined t = measured t` there). -/
theorem verified_of_caps (cap : Fin 28 → ℕ → ℚ) (δ : Fin 28 → ℚ)
    (hcap : ∀ t : Fin 28, 2 ≤ t.val → t.val ≤ 18 → ∀ p ∈ range 8,
      subtotal grid (settingsAt t) t p ≤ cap t p)
    (hsum : ∀ t : Fin 28, 2 ≤ t.val → t.val ≤ 18 → ∑ p ∈ range 8, cap t p ≤ fiveReference t + δ t)
    (hout : ∀ t : Fin 28, ¬ (2 ≤ t.val ∧ t.val ≤ 18) → joined t ≤ fiveReference t + δ t) :
    ∀ t, joined t ≤ fiveReference t + δ t := by
  intro t
  by_cases h : 2 ≤ t.val ∧ t.val ≤ 18
  · exact (joined_le_of_caps t h.1 h.2 (cap t) (hcap t h.1 h.2)).trans (hsum t h.1 h.2)
  · exact hout t h

/-- UNTESTED.  `joinedPaid` from per-piece caps, the cap sums, the loads outside `2 .. 18` and the net budget. -/
theorem joinedPaid_of_caps (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (cap : Fin 28 → ℕ → ℚ) (δ : Fin 28 → ℚ)
    (hcap : ∀ t : Fin 28, 2 ≤ t.val → t.val ≤ 18 → ∀ p ∈ range 8,
      subtotal grid (settingsAt t) t p ≤ cap t p)
    (hsum : ∀ t : Fin 28, 2 ≤ t.val → t.val ≤ 18 → ∑ p ∈ range 8, cap t p ≤ fiveReference t + δ t)
    (hout : ∀ t : Fin 28, ¬ (2 ≤ t.val ∧ t.val ≤ 18) → joined t ≤ fiveReference t + δ t)
    (net : (∑ t, δ t) ≤ 4114198599 / 10^9) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + target + 123/1000 :=
  joinedPaid now good δ (verified_of_caps cap δ hcap hsum hout) net

#print axioms verified_of_caps
#print axioms joinedPaid_of_caps
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

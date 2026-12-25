import Uniform2754LightSmallLoads
import Uniform2752LightRetainedBudget

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightSmallLoads`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightSmallLoads`. Original note:  -/
set_option autoImplicit false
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
/-- UNTESTED.  `retained_of_ceilings_at (A := A) (hA := hA)` with ceilings needed only from load two on. -/
theorem retained_of_ceilings_from_two_at (A : ℕ) {T : ℚ} (hA : (A : ℚ) / 10^9 ≤ T) (now : Current) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted grid K Y) (c : Fin 28 → ℕ)
    (hc : ∀ t : Fin 28, 2 ≤ t.val → joined t ≤ (c t : ℚ) / 10^9)
    (budget : (∑ t, c t) ≤ A) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + T + 123/1000 := by
  refine retained_of_ceilings_at (A := A) (hA := hA) now good (fun t => if t.val < 2 then 0 else c t) ?_ ?_
  · intro t
    by_cases h : t.val < 2
    · simp [h, joined_small t h]
    · have := hc t (by omega)
      simpa [h] using this
  · exact (sum_le_sum fun t _ => by split_ifs <;> simp).trans budget

#print axioms retained_of_ceilings_from_two_at
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


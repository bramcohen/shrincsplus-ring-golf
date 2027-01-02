import Uniform2754ChainRadiusProofJointShiftLightJoinedRows
import Uniform2754ChainRadiusProofJointShiftJoined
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



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank



open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
namespace Later
theorem joinedTotal (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + (∑ t, joined t) + 123/1000 :=
  (warmTotal now validated good).trans
    (add_le_add (add_le_add le_rfl (sum_le_sum fun i _ => joinedBound i)) le_rfl)

theorem joinedPaid (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (δ : Fin 28 → ℚ)
    (verified : ∀ t, joined t ≤ fiveReference t + δ t)
    (net : (∑ t,δ t) ≤ 4114198599 / 10^9) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + target + 123/1000 := by
  refine (joinedTotal now good).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine (sum_le_sum (s:=univ) (fun i _ => verified i)).trans ?_
  rw [sum_add_distrib,fiveSum]
  exact (add_le_add le_rfl net).trans (by norm_num [target])

#print axioms joinedTotal
#print axioms joinedPaid
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

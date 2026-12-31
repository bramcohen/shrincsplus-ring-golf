import RetainLoadStructure2752
import RetainRefinedCapsProof2752
import Uniform2752LightSmallLoads
import Uniform2754ChainRadiusProofJointShiftLightPriceThree
import Uniform2754ChainRadiusProofJointShiftLightFourOnce
import Uniform2754ChainRadiusProofJointShiftLightFiveTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open Sweep
open Bulk.Capped (grid validated)
open PhysicalSum.ChainRim.Temperature (Current)
open RetainRefinedCaps2752 (ticks)

def ScoresAt (S : Thresholds) (t : Fin 28) : Prop :=
  ∀ i, RetainPacked2752.fastScore
    (config grid i (t.val+1) (S i t).1 (S i t).2) sixRows (tables (t.val+1)) ≤ target t i

theorem joined_tickets (S : Thresholds)
    (ok : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid S t)
    (store : ∀ t : Fin 28, 19 ≤ t.val → Reuse.ready grid S t)
    (score : ∀ t : Fin 28, 6 ≤ t.val+1 → ScoresAt (loadCuts S t) t)
    (t : Fin 28) (ht : 2 ≤ t.val) : joined t ≤ refinedCap t := by
  by_cases hi : 6 ≤ t.val+1
  · exact (loadStructure S t hi (ok t) (store t)).trans
      (refinedSubtotal grid (loadCuts S t) t hi (score t hi))
  have small : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases small with rfl | rfl | rfl
  · exact paidJoinedThree.trans (by decide +kernel)
  · exact paidJoinedFourOnce.trans (by decide +kernel)
  · exact FiveCandidate.paidJoinedFive.trans (by decide +kernel)

theorem retained_tickets (S : Thresholds)
    (ok : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid S t)
    (store : ∀ t : Fin 28, 19 ≤ t.val → Reuse.ready grid S t)
    (score : ∀ t : Fin 28, 6 ≤ t.val+1 → ScoresAt (loadCuts S t) t)
    (now : Current) {K : Bulk.GridInvoice.WidthPolicy} {Y : Bulk.GridInvoice.Values}
    (good : Bulk.GridInvoice.Accepted grid K Y) :
    (∑ i : Fin 26, retainedAt i) ≤
      Bulk.GridInvoice.charge grid K Y + 114847216979 / 10^9 + 123/1000 :=
  retained_of_ceilings_from_two_at 114847216979 le_rfl now good
    (fun t => ticks (t.val+1)) (joined_tickets S ok store score) (by decide +kernel)

#print axioms joined_tickets
#print axioms retained_tickets
end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

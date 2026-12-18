import Uniform2754ChainRadiusProofJointShiftLightTotal
import Uniform2754ChainRadiusProofJointShiftLightSmallUse3to5
import Uniform2754ChainRadiusProofJointShiftLightSmallUse6to7
import Uniform2754ChainRadiusProofJointShiftLightUse8to8
import Uniform2754ChainRadiusProofJointShiftLightUse9to9
import Uniform2754ChainRadiusProofJointShiftLightUse10to10
import Uniform2754ChainRadiusProofJointShiftLightUse11to17
import Uniform2754ChainRadiusProofJointShiftReplayQ18
import Uniform2754ChainRadiusProofJointShiftReplayQ19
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
def joined (t : Fin 28) : ℚ :=
  match t.val with
  | 2 => ∑ p ∈ range 8, subtotal grid settings3 2 p
  | 3 => ∑ p ∈ range 8, subtotal grid settings4 3 p
  | 4 => ∑ p ∈ range 8, subtotal grid settings5 4 p
  | 5 => ∑ p ∈ range 8, subtotal grid settings6 5 p
  | 6 => ∑ p ∈ range 8, subtotal grid settings7 6 p
  | 7 => ∑ p ∈ range 8, subtotal grid settings8 7 p
  | 8 => ∑ p ∈ range 8, subtotal grid settings9 8 p
  | 9 => ∑ p ∈ range 8, subtotal grid settings10 9 p
  | 10 => ∑ p ∈ range 8, subtotal grid settings11 10 p
  | 11 => ∑ p ∈ range 8, subtotal grid settings12 11 p
  | 12 => ∑ p ∈ range 8, subtotal grid settings13 12 p
  | 13 => ∑ p ∈ range 8, subtotal grid settings14 13 p
  | 14 => ∑ p ∈ range 8, subtotal grid settings15 14 p
  | 15 => ∑ p ∈ range 8, subtotal grid settings16 15 p
  | 16 => ∑ p ∈ range 8, subtotal grid settings17 16 p
  | 17 => ∑ p ∈ range 8, subtotal grid settings18 17 p
  | 18 => ∑ p ∈ range 8, subtotal grid settings19 18 p
  | _ => measured t

theorem joinedBound (t : Fin 28) : measured t ≤ joined t := by
  fin_cases t
  · exact le_rfl
  · exact le_rfl
  · exact entire grid settings3 2 flight3
  · exact entire grid settings4 3 flight4
  · exact entire grid settings5 4 flight5
  · exact entire grid settings6 5 flight6
  · exact entire grid settings7 6 flight7
  · exact entire grid settings8 7 flight8
  · exact entire grid settings9 8 flight9
  · exact entire grid settings10 9 flight10
  · exact entire grid settings11 10 flight11
  · exact entire grid settings12 11 flight12
  · exact entire grid settings13 12 flight13
  · exact entire grid settings14 13 flight14
  · exact entire grid settings15 14 flight15
  · exact entire grid settings16 15 flight16
  · exact entire grid settings17 16 flight17
  · exact entire grid settings18 17 flight18
  · exact entire grid settings19 18 flight19
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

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

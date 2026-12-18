import Uniform2754ChainRadiusProofJointShiftWhole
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






/-- Rounded comparison schedule. No stage price is inferred from a forecast. -/
def fiveReference (t : Fin 28) : ℚ :=
  (([0,0,5,763,19844,232208,1668992,8457553,32801050,100881815,261930691,599609167,1180259253,2120821285,3289089150,4577893315,5852787824,7267472219,8447677669,9528364544,10463003386,10651947646,9743583707,9469674618,9009923581,6951792537,7952517236,5952297343] : List ℕ)[t.val]! : ℚ)/10^9

theorem fiveSum : (∑ i, fiveReference i) = 113464707401 / 10^9 := by
  norm_num [Fin.sum_univ_succ,fiveReference]

theorem fiveBudget (now : Current) {D : Books} (ok : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) (δ : Fin 28 → ℚ)
    (verified : ∀ t,(∑ p ∈ range 8,hybridStage 5 D H t p) ≤ fiveReference t + δ t)
    (net : (∑ t,δ t) ≤ 4114198599 / 10^9) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y + target + 123/1000 := by
  refine (hybridTotal 5 now ok good H all).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine (sum_le_sum (s:=univ) (fun i _ => verified i)).trans ?_
  rw [sum_add_distrib,fiveSum]
  exact (add_le_add le_rfl net).trans (by norm_num [target])

#print axioms fiveBudget
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

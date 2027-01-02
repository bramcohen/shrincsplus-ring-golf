import Uniform2754ChainRadiusProofJointShiftJoined
import Uniform2754ChainRadiusProofJointShiftReplayTotal
import Uniform2754ChainRadiusProofJointShiftExactBill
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


def stageCost (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    eventWord D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem byStage (D : Books) (H : Thresholds) (t : Fin 28) :
    loadReplay D H t = ∑ p ∈ range 8,stageCost D H t p := by
  unfold stageCost loadReplay
  split
  · next h => simp [h]
  · next h =>
    simp only [if_neg h,replayWords,mul_sum,←sum_mul]
    rw [sum_comm (s:=range 8)]
    apply congrArg (· * (10^6:ℚ))
    exact sum_congr rfl fun i _ => sum_comm

theorem totalStage (now : Current) {D : Books} (ok : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) (cost : Fin 28 → ℕ → ℚ)
    (verified : ∀ t,∀ p < 8, stageCost D H t p ≤ cost t p) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y +
      (∑ t, ∑ p ∈ range 8,cost t p) + 123/1000 := by
  refine (warmTotal now ok good).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine sum_le_sum fun t _ => (loadUpper D ok H t (all t)).trans ?_
  rw [byStage]
  exact sum_le_sum fun p hp => verified t p (mem_range.mp hp)
#print axioms totalStage
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

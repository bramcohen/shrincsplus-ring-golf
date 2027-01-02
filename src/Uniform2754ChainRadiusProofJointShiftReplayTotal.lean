import Uniform2754ChainRadiusProofJointShiftJoined
import Uniform2754ChainRadiusProofJointShiftStreamRates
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

abbrev Thresholds := Fin 3 → Fin 28 → ℕ × ℕ

def Check (D : Books) (H : Thresholds) (t : Fin 28) :=
  3 ≤ t.val+1 → ∀ i : Fin 3, (List.range 6).all
    (binding D (Event.width i) (t.val+1) (H i t).1 (H i t).2).test = true

def loadReplay (D : Books) (H : Thresholds) (t : Fin 28) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    replayPrice D gridUnit i (t.val+1) (H i t).1 (H i t).2 d)) * 10^6

theorem loadUpper (D : Books) (hD : Correct D) (H : Thresholds) (t : Fin 28) (ok : Check D H t) :
    measured t ≤ loadReplay D H t := by
  unfold measured loadReplay
  by_cases h : t.val+1 ≤ 2
  · simp [h,forwardRate]
  simp only [forwardRate,if_neg h]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (paidReplay D hD _ _ _ _ _ _ (by omega) (ok (by omega) i)) (Load.capPos i)

theorem replayBudget (now : Current) {D : Books} (hD : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) (δ : Fin 28 → ℚ)
    (verified : ∀ t, loadReplay D H t ≤ surveyReference t + δ t) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y +
      (113023461225 / 10^9 + ∑ i, δ i) + 123/1000 :=
  checkedDelta now hD good δ (fun t => (loadUpper D hD H t (all t)).trans (verified t))
#print axioms replayBudget
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

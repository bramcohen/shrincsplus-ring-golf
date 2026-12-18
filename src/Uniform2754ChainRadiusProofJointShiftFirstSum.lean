import Uniform2754ChainRadiusProofJointShiftArrHorner
import Uniform2754ChainRadiusProofJointShiftSlicedTotal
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







def groupedInput (u b q : ℕ) (v : Marked → ℕ) (y : Marked) :=
  let R := packedInput u b q v y 1 + 1
  _root_.Alias29.Radix.unpack R (packedInput u b q v y R)

def groupedStage (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (v : Marked → ℕ) :=
  let u := Event.width i
  let G := slicedRoll C u q (fun h _ w => WideFinal.invoice C R i q d h false w) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    slicedCost C u b.val q (Paired.Duty.start y) false false (groupedInput u b.val q v y) G n

theorem groupedStageBound (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4)
    (b : Fin 11) (v : Marked → ℕ) (hc : C ≤ 8) (hb : b.val < 7) (hq : q ≤ 28) :
    (∑ s ∈ allMarked q, v s * deckFee R i q d b s) ≤ groupedStage C R i q d b v := by
  refine (foldedRates R i q d b (by omega) (allMarked q) v).le.trans ?_
  unfold groupedStage
  dsimp only
  refine sum_le_sum fun y hy => sum_le_sum fun n _ => ?_
  have pp : groupedInput (Event.width i) b.val q v y =
      groupedWord (Event.width i) b.val q (allMarked q) v y := packedInputRead _ _ _ _ _ hy
  rw [pp, costEq C (Event.width i) b.val q _ _ _ _ _ _ hc (by omega) hq,
      rollEqSliced C _ _ _ _ hc hq]
  exact hybridEnough C _ _ _ _ _ _ _ _ _ n
    (hybridRollBound C _ _ _ _ (fun h w => WideFinal.rowBound C R i q d h false w) _)

#print axioms groupedStageBound
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

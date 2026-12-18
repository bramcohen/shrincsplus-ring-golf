import Uniform2754ChainRadiusProofJointShiftRepeat
import Uniform2754ChainRadiusProofJointShiftWideMenu
import Uniform2754ChainRadiusProofJointShiftEventScope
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





def hybridDeck (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (s : Marked) :=
  if b.val=7 then WideFinal.invoice C R i q d false true (Paired.Duty.start s) else
    hybridPass C (Event.width i) b.val q (Paired.Duty.start s) false false
      (hybridRoll C (Event.width i) q (fun h _ w => WideFinal.invoice C R i q d h false w)
        (7-(b.val+1)))

theorem hybridDeckBound (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (s : Marked) :
    deckFee R i q d b s ≤ hybridDeck C R i q d b s := by
  unfold deckFee hybridDeck
  split
  · exact WideFinal.rowBound C R i q d false true _
  exact hybridEarlyBound C _ _ _ _ _ (fun h w => WideFinal.rowBound C R i q d h false w) _

def hybridEvent (C : ℕ) (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l *
      ((Event.width i-1)^(q-l) * hybridDeck C R i q d 0 (origin l))
    (z:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let z := ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t (b.val-1) s *
      hybridDeck C R i q d b s
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem hybridEventBound (C : ℕ) (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4)
    (p : ℕ) : eventWord D R i q e t d p ≤ hybridEvent C D R i q e t d p := by
  unfold eventWord hybridEvent
  split
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact sum_le_sum fun l _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (hybridDeckBound C R i q d _ _))
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  exact sum_le_sum fun s _ => Nat.mul_le_mul_left _ (hybridDeckBound C R i q d _ _)

def hybridStage (C : ℕ) (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    hybridEvent C D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem hybridStageBound (C : ℕ) (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :
    stageCost D H t p ≤ hybridStage C D H t p := by
  unfold stageCost hybridStage
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (hybridEventBound C D _ i _ _ _ d p) (Load.capPos i)

theorem hybridTotal (C : ℕ) (now : Current) {D : Books} (ok : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y +
      (∑ t, ∑ p ∈ range 8,hybridStage C D H t p) + 123/1000 :=
  totalStage now ok good H all _ (fun t p _ => hybridStageBound C D H t p)
#print axioms hybridTotal
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

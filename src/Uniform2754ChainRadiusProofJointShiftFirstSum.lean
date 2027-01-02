import Uniform2754ChainRadiusProofJointShiftArrHorner
import Uniform2754ChainRadiusProofJointShiftWhole
import Uniform2754ChainRadiusProofJointShiftSliced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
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





def slicedDeck (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (s : Marked) :=
  if b.val=7 then WideFinal.invoice C R i q d false true (Paired.Duty.start s) else
    slicedPass C (Event.width i) b.val q (Paired.Duty.start s) false false
      (slicedRoll C (Event.width i) q (fun h _ w => WideFinal.invoice C R i q d h false w)
        (7-(b.val+1)))


theorem slicedDeckEq (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (s : Marked)
    (hc : C ≤ 8) (hq : q ≤ 28) (hb : b.val ≤ 7) :
    slicedDeck C R i q d b s = hybridDeck C R i q d b s := by
  unfold slicedDeck hybridDeck
  split
  · rfl
  rw [rollEqSliced _ _ _ _ _ hc hq]
  exact passEq C _ _ _ _ _ _ _ hc hb hq

def slicedEvent (C : ℕ) (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l *
      ((Event.width i-1)^(q-l) * slicedDeck C R i q d 0 (origin l))
    (z:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let z := ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t (b.val-1) s *
      slicedDeck C R i q d b s
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)


theorem slicedEventEq (C : ℕ) (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4)
    (p : ℕ) (hc : C ≤ 8) (hq : q ≤ 28) :
    slicedEvent C D R i q e t d p = hybridEvent C D R i q e t d p := by
  unfold slicedEvent hybridEvent
  split
  · simp only [slicedDeckEq C R i q d 0 _ hc hq (by decide)]
  have h : (⟨7-p,by omega⟩ : Fin 11).val ≤ 7 := by simp
  simp only [slicedDeckEq C R i q d ⟨7-p,by omega⟩ _ hc hq h]

def slicedStage (C : ℕ) (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    slicedEvent C D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6


theorem slicedStageEq (C : ℕ) (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) (hc : C ≤ 8) :
    slicedStage C D H t p = hybridStage C D H t p := by
  simp only [slicedStage,hybridStage,slicedEventEq C D gridUnit _ (t.val+1) _ _ _ p hc (by omega)]

theorem slicedBudget (C : ℕ) (hc : C ≤ 8) (now : Current) {D : Books} (ok : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) (δ : Fin 28 → ℚ)
    (verified : ∀ t,(∑ p ∈ range 8,slicedStage C D H t p) ≤ surveyReference t + δ t) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y +
      (113023461225 / 10^9 + ∑ i, δ i) + 123/1000 := by
  refine replayBudget now ok good H all δ fun t => ?_
  rw [byStage]
  refine le_trans (sum_le_sum fun p _ => ?_) (verified t)
  rw [slicedStageEq _ _ _ _ _ hc]
  exact hybridStageBound C D H t p
#print axioms slicedBudget
end Reuse
end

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

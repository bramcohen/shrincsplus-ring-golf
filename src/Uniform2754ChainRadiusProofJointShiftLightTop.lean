import Uniform2754ChainRadiusProofJointShiftLightSaved
import Uniform2754ChainRadiusProofJointShiftFirstSum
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






def compressedEvent (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=0 ∨ p=7 then slicedEvent 5 D R i q e t d p else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let z := groupedStage 5 R i q d b (prescribed D (Event.width i) q e t (b.val-1))
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem compressedEventBound (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4)
    (p : ℕ) (hq : q ≤ 28) :
    eventWord D R i q e t d p ≤ compressedEvent D R i q e t d p := by
  unfold compressedEvent
  split
  · rw [slicedEventEq _ _ _ _ _ _ _ _ _ (by decide) hq]
    exact hybridEventBound 5 D R i q e t d p
  · next h =>
    rw [eventWord,if_neg (show p≠7 by omega)]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact groupedStageBound 5 R i q d ⟨7-p,by omega⟩ _ (by decide)
      (show 7-p<7 by omega) hq

def compressedStage (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    compressedEvent D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem compressedStageBound (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :
    stageCost D H t p ≤ compressedStage D H t p := by
  unfold stageCost compressedStage
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (compressedEventBound D _ i _ _ _ d p (by omega)) (Load.capPos i)


theorem compressedBudget (now : Current) {D : Books} (ok : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) (δ : Fin 28 → ℚ)
    (verified : ∀ t,(∑ p ∈ range 8,compressedStage D H t p) ≤ fiveReference t + δ t)
    (net : (∑ t,δ t) ≤ 4114198599 / 10^9) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y + target + 123/1000 := by
  refine (totalStage now ok good H all (compressedStage D H)
    (fun t p _ => compressedStageBound D H t p)).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine (sum_le_sum (s:=univ) (fun i _ => verified i)).trans ?_
  rw [sum_add_distrib,fiveSum]
  exact (add_le_add le_rfl net).trans (by norm_num [target])

#print axioms compressedBudget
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



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







theorem gateBound (i : Fin 3) (j : ℕ) (hj : j<6) :
    Guard (Event.width i) (j+1) 14 := by
  fin_cases i <;> interval_cases j <;> unfold Guard <;> dsimp only <;> decide +kernel

def ready (D : Books) (H : Thresholds) (t : Fin 28) :=
  ∀ i (j : Fin 6),
    HasLight (binding D (Event.width i) (t.val+1) (H i t).1 (H i t).2) j.val

def flight (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=0 ∨ p=7 then slicedEvent 5 D R i q e t d p else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed D (Event.width i) q e t (b.val-1)
    let z := lightStage 5 R 14 i q d b (encodeYoung q v)
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem flightEq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ)
    (hq : q ≤ 28) (hp : p < 8)
    (r : ∀ j : Fin 6, HasLight (binding D (Event.width i) q e t) j.val) :
    flight D R i q e t d p = compressedEvent D R i q e t d p := by
  unfold flight compressedEvent
  split
  · rfl
  · dsimp only
    have hj : 7-p-1 < 6 := by omega
    have hg : Guard (Event.width i) (7-p) 14 := by
      simpa only [show 7-p-1+1 = 7-p by omega] using gateBound i (7-p-1) hj
    let v := prescribed D (Event.width i) q e t (7-p-1)
    have hs : Stored q v (encodeYoung q v) := r ⟨7-p-1,hj⟩
    rw [lightStageEq 5 R 14 i q d ⟨7-p,by omega⟩ v _ hq hg hs]

def flightStage (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    flight D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem flightCost (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ)
    (r : ready D H t) (hp : p < 8) :
    flightStage D H t p = compressedStage D H t p := by
  unfold flightStage compressedStage
  split
  · rfl
  · refine congrArg (· * (10^6:ℚ)) (sum_congr rfl fun i _ => ?_)
    refine congrArg (Load.commonPrice i t * ·) (sum_congr rfl fun d _ => ?_)
    apply congrArg (Load.unitCap i * ·)
    exact flightEq _ _ _ _ _ _ _ _ (by omega) hp (r i)

theorem flightUpper (D : Books) (hD : Correct D) (H : Thresholds) (t : Fin 28)
    (ok : Check D H t) (r : ready D H t) :
    measured t ≤ ∑ p ∈ range 8, flightStage D H t p := by
  refine (loadUpper _ hD _ t ok).trans ?_
  rw [byStage]
  exact sum_le_sum fun p hp => (compressedStageBound _ _ _ _).trans
    (flightCost _ _ _ _ r (mem_range.mp hp)).symm.le

#print axioms flightUpper
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

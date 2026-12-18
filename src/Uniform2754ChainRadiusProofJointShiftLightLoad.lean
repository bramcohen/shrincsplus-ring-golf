import Uniform2754ChainRadiusProofJointShiftLightWalk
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


namespace Later


def rootCost (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ) :=
  walk 5 (Event.width i) q (fun h _ w => WideFinal.invoice 5 R i q d h false w) 7
    false false (Paired.Duty.start (origin l))

theorem rootCostEq (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ)
    (hq : q ≤ 28) (hl : l ≤ q) :
    rootCost R i q d l = slicedDeck 5 R i q d 0 (origin l) := by
  have hw : valid (Paired.Duty.start (origin l)) q := by
    simpa [valid,Paired.Duty.start,origin] using hl
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide +kernel
  rw [rootCost,walkEq _ _ _ _ (by decide) hu hq _ _ _ _ hw]
  rfl

def ticket (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * rootCost R i q d l)
    (z:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ)
  else if p=0 then slicedEvent 5 D R i q e t d p else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed D (Event.width i) q e t (b.val-1)
    let z := completeStage 5 R i q d b (encodeYoung q v)
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem ticketEq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ)
    (hq : q ≤ 28) :
    ticket D R i q e t d p = flight D R i q e t d p := by
  by_cases h : p=7
  · simp only [ticket,flight,h,or_true,if_true,slicedEvent]
    congr 2
    exact sum_congr rfl fun l hl => by rw [rootCostEq _ _ _ _ l hq (by have := mem_range.mp hl;omega)]
  by_cases g : p=0
  · simp [ticket,flight,h,g]
  simp only [ticket,flight,h,g,or_self,if_false]
  rw [completeStageEq 5 R i q d ⟨7-p,by omega⟩ _ (by decide) (by dsimp;omega) hq]

def stage (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    ticket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem stageEq (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :
    stage D H t p = flightStage D H t p := by
  unfold stage flightStage
  simp only [ticketEq D gridUnit _ (t.val+1) _ _ _ p (by omega)]

theorem load (D : Books) (H : Thresholds) (t : Fin 28)
    (h : measured t ≤ ∑ p ∈ range 8, flightStage D H t p) :
    measured t ≤ ∑ p ∈ range 8, stage D H t p := by
  simpa only [stageEq] using h
#print axioms load
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

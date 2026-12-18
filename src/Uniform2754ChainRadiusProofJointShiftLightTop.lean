import Uniform2754ChainRadiusProofJointShiftLightSaved
import Uniform2754ChainRadiusProofJointShiftCompressed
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

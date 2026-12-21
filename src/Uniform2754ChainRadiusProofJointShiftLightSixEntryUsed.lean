import Uniform2754ChainRadiusProofJointShiftLightSixTransfer
import Uniform2754ChainRadiusProofJointShiftLightSixMonoS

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


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)

open WideFinal
namespace Six

namespace TaggedOK
open WideFinal.SmallLane
/-- At fixed occupied population the post-arrival index is the same
    on both sides. Only the incoming coefficient and the x guard vary. -/
theorem entryRowS_reduce {slots q : ℕ} {Z : ℕ → WideFinal.SmallLane.Panel}
    (i : Fin 3) (off : Bool) (w : Window) (r : ℕ)
    (dom : incomingWord 16 7 q w r ≤ incomingWord 16 7 q (reduceS (usedS w) w) r) :
    entryRowS slots i q (usedS w) Z off w r ≤
      entryRowS slots i q (usedS w) Z off (reduceS (usedS w) w) r := by
  let v := reduceS (usedS w) w
  unfold entryRowS collectRowFrom
  dsimp only
  by_cases good : w.k+r%(q+1)+r/(q+1)+slots ≤ q ∧ w.k+w.x+r%(q+1)+r/(q+1) ≤ q
  · have good' : v.k+r%(q+1)+r/(q+1)+slots ≤ q ∧ v.k+v.x+r%(q+1)+r/(q+1) ≤ q := by
      simp only [v,reduceS]
      omega
    rw [if_pos good,if_pos good']
    refine Nat.mul_le_mul_right _ ?_
    unfold rowWeight
    dsimp only
    rw [if_pos good.2,if_pos good'.2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ dom)
  rw [if_neg good]
  exact Nat.zero_le _

/-- For each S and k the entry bill uses only y = 0, 1, 2 with k+y ≤ S.
    This includes k = q when the zero-degree fee must be retained. -/
theorem readyEndS_of_reduced {slots q : ℕ} {Z : ℕ → WideFinal.SmallLane.Panel}
    {V : SFee} (i : Fin 3)
    (dom : ∀ w : Window, tagged q w → w.tx = 0 →
      ∀ r, incomingWord 16 7 q w r ≤ incomingWord 16 7 q (reduceS (usedS w) w) r)
    (pay : ∀ k S y : ℕ, k+slots ≤ q → y ≤ 2 → k+y ≤ S → S ≤ q → ∀ off : Bool,
      sumTo (entryRowS slots i q S Z off
        ⟨k,0,y,S-k-y,0,if y=0 then 0 else 2,if S-k-y=0 then 0 else 2⟩) ((q+1)^2)
          ≤ V off k S) :
    ReadyEndS slots i q Z V := by
  intro off w hw
  have validS : usedS w ≤ q := hw.1
  rw [sumTo_eq]
  by_cases hk : w.k+slots ≤ q
  · have h := pay w.k (usedS w) (min w.y 2) hk (min_le_right _ _)
      (by unfold usedS; omega) validS off
    rw [sumTo_eq] at h
    refine le_trans (sum_le_sum fun r _ => ?_) h
    let a : Window := ⟨w.k,w.x,w.y,w.z,0,w.ty,w.tz⟩
    have ha : tagged q a :=
      ⟨hw.1,Nat.zero_le _,hw.2.2.1,hw.2.2.2.1,fun _ => rfl,
        hw.2.2.2.2.2.1,hw.2.2.2.2.2.2⟩
    exact entryRowS_reduce (slots := slots) (Z := Z) i off w r (dom a ha rfl r)
  refine le_trans (b := 0) (le_of_eq (sum_eq_zero fun r _ => ?_)) (Nat.zero_le _)
  unfold entryRowS collectRowFrom
  dsimp only
  rw [if_neg (by omega)]

#print axioms readyEndS_of_reduced
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754ChainRadiusProofJointShiftLightSixEntryPanel
import Uniform2754ChainRadiusProofJointShiftLightSixMono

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
/-- The same incoming-word comparison used for the later stages suffices
    for the entry panel at b = 7. The first tag does not enter capCode. -/
theorem panelTotal_le_reduce (q : ℕ) (Z : WideFinal.SmallLane.Panel)
    (dom : ∀ w : Window, tagged q w → w.tx = 0 →
      ∀ r, incomingWord 16 7 q w r ≤ incomingWord 16 7 q (reduce q w) r)
    (off : Bool) (w : Window) (hw : tagged q w) :
    panelTotal q Z off w ≤ panelTotal q Z off (reduce q w) := by
  let a : Window := ⟨w.k,w.x,w.y,w.z,0,w.ty,w.tz⟩
  have ha : tagged q a := by
    unfold tagged valid at hw ⊢
    exact ⟨hw.1,Nat.zero_le _,hw.2.2.1,hw.2.2.2.1,fun _ => rfl,
      hw.2.2.2.2.2.1,hw.2.2.2.2.2.2⟩
  rw [← entryTriangle_eq_panelTotal 0 q Z off w,
    ← entryTriangle_eq_panelTotal 0 q Z off (reduce q w),
    entryTriangle_eq,entryTriangle_eq,sumTo_eq,sumTo_eq]
  refine sum_le_sum fun r _ => ?_
  unfold collectRowAt
  dsimp only
  by_cases good : w.k+r%(q+1)+r/(q+1)+2 ≤ q ∧ w.k+w.x+r%(q+1)+r/(q+1) ≤ q
  · have good' : (reduce q w).k+r%(q+1)+r/(q+1)+2 ≤ q ∧
        (reduce q w).k+(reduce q w).x+r%(q+1)+r/(q+1) ≤ q := by
      simp only [reduce]
      omega
    rw [if_pos good,if_pos good']
    refine Nat.mul_le_mul_right _ ?_
    unfold rowWeight
    dsimp only
    rw [if_pos good.2,if_pos good'.2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (dom a ha rfl r))
  rw [if_neg good]
  exact Nat.zero_le _

/-- Check only three choices of y for each nonempty row span.
    This one family of totals covers every event width. -/
theorem readyEndAt_of_reduced {q : ℕ} {Z : WideFinal.SmallLane.Panel} {V : CountFee}
    (dom : ∀ w : Window, tagged q w → w.tx = 0 →
      ∀ r, incomingWord 16 7 q w r ≤ incomingWord 16 7 q (reduce q w) r)
    (pay : ∀ k : ℕ, k+2 ≤ q → ∀ y : ℕ, y ≤ 2 → ∀ off : Bool,
      panelTotal q Z off ⟨k,0,y,q-k-y,0,if y=0 then 0 else 2,if q-k-y=0 then 0 else 2⟩
        ≤ V off k) :
    ∀ i : Fin 3, ReadyEndAt i q Z V := by
  apply readyEndAt_of_panel
  intro off w hw
  by_cases hk : w.k+2 ≤ q
  · exact (panelTotal_le_reduce q Z dom off w hw).trans
      (pay w.k hk (min w.y 2) (min_le_right _ _) off)
  have zero : entrySpan q w = 0 := by
    unfold entrySpan
    have := le_max_left 2 w.x
    omega
  unfold panelTotal
  rw [zero]
  exact Nat.zero_le _

#print axioms readyEndAt_of_reduced
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

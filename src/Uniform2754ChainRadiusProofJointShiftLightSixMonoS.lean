import Uniform2754ChainRadiusProofJointShiftLightSixMono
import Uniform2754ChainRadiusProofJointShiftLightSixClass
/-!
UNTESTED (not built by the author).

The extreme-window reduction of SixMono at fixed used population S (w2 interface): MonoRunS, taggedCountS_of_reduced,
monoRunS_of_incoming. No sorry.
-/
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


namespace Six

/-- UNTESTED.  The used population of a window. -/
def usedS (w : Window) : ℕ := w.k+w.x+w.y+w.z

/-- UNTESTED.  The reduced window at fixed used population `S`: no `x`, the `y` part capped at `2`, the rest of
the used population in `z`, tags `2` on the nonempty parts.  (w2's extreme window, `S` kept fixed.) -/
def reduceS (S : ℕ) (w : Window) : Window :=
  ⟨w.k,0,min w.y 2,S-w.k-min w.y 2,0,if min w.y 2=0 then 0 else 2,
    if S-w.k-min w.y 2=0 then 0 else 2⟩

/-- UNTESTED.  Every tagged window with `tx = 0` costs at most its reduced window at the same used population. -/
def MonoRunS (u b q : ℕ) (F : SFee) : Prop :=
  ∀ (h : Bool) (w : Window), tagged q w → w.tx = 0 →
    countRunS u b q F (usedS w) h w ≤ countRunS u b q F (usedS w) h (reduceS (usedS w) w)

/-- UNTESTED.  With `MonoRunS`, `TaggedCountS` follows from the reduced windows at every fixed `S`:
`x = 0`, `y ≤ 2`, `z = S-k-y`, at most three per `(k, S)`. -/
theorem taggedCountS_of_reduced (u b q : ℕ) (F G : SFee) (hm : MonoRunS u b q F)
    (ext : ∀ (k S y : ℕ), y ≤ 2 → k+y ≤ S → S ≤ q → ∀ h : Bool,
      countRunS u b q F S h ⟨k,0,y,S-k-y,0,if y=0 then 0 else 2,if S-k-y=0 then 0 else 2⟩ ≤ G h k S) :
    TaggedCountS u b q F G := by
  intro k x y z hsum ty tz h hy hz
  have hty : ty.val ≤ 3 := Nat.lt_succ_iff.mp ty.isLt
  have htz : tz.val ≤ 3 := Nat.lt_succ_iff.mp tz.isLt
  have ht : tagged q ⟨k,x,y,z,0,ty,tz⟩ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · unfold valid; dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · intro _; rfl
    · exact hy
    · exact hz
  exact (hm h _ ht rfl).trans (ext k.val (k.val+x.val+y.val+z.val) (min y.val 2) (min_le_right _ _)
    (by omega) hsum h)

/-- UNTESTED.  `MonoRunS` from the coefficientwise dominance of the incoming word by the incoming word of the
reduced window at the same `S`.  The fee read at `min q (S+n)` is the same on both sides. -/
theorem monoRunS_of_incoming (u b q : ℕ) (F : SFee)
    (hI : ∀ w : Window, tagged q w → w.tx = 0 →
      ∀ r, incomingWord u b q w r ≤ incomingWord u b q (reduceS (usedS w) w) r) :
    MonoRunS u b q F := by
  intro h w hw htx
  unfold countRunS
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun n _ => ?_
  unfold lineCost
  by_cases hc : w.k+w.x+n ≤ q
  · have hc' : (reduceS (usedS w) w).k+(reduceS (usedS w) w).x+n ≤ q := by simp only [reduceS]; omega
    rw [if_pos hc, if_pos hc']
    refine Nat.mul_le_mul_left _ ?_
    rw [sumTo_eq, sumTo_eq]
    exact sum_le_sum fun e _ => Nat.mul_le_mul_right _ (hI w hw htx _)
  · rw [if_neg hc]
    exact Nat.zero_le _

#print axioms taggedCountS_of_reduced
#print axioms monoRunS_of_incoming
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

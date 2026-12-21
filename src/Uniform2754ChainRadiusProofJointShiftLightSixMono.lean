import Uniform2754ChainRadiusProofJointShiftLightSixRun
/-!
UNTESTED (not built by the author).

Interface for lifting the counter route beyond load 6: `MonoRun` is the domination hypothesis (every tagged window costs at most its
reduced window), and `taggedCount_of_reduced` reduces `TaggedCount` to the reduced windows, at most three per `k`.
No `sorry`.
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

/-- UNTESTED.  The reduced window of a window: no `x`, the `y` part capped at `2`, all remaining
population in `z`, tags `2` on the nonempty parts (the reduction announced for the terminal route). -/
def reduce (q : ℕ) (w : Window) : Window :=
  ⟨w.k,0,min w.y 2,q-w.k-min w.y 2,0,if min w.y 2=0 then 0 else 2,
    if q-w.k-min w.y 2=0 then 0 else 2⟩

/-- UNTESTED.  The monotonicity hypothesis: every tagged window with `tx = 0` costs at most its
reduced window. -/
def MonoRun (u b q : ℕ) (F : CountFee) : Prop :=
  ∀ (h : Bool) (w : Window), tagged q w → w.tx = 0 →
    countRun u b q F h w ≤ countRun u b q F h (reduce q w)

/-- UNTESTED.  With `MonoRun`, `TaggedCount` follows from the windows `x = 0`, `y ≤ 2`, `z = q-k-y`
with tags `2` on the nonempty parts: at most three per `k`. -/
theorem taggedCount_of_reduced (u b q : ℕ) (F G : CountFee) (hm : MonoRun u b q F)
    (ext : ∀ (k : Fin (q+1)) (y : ℕ), y ≤ 2 → k.val+y ≤ q → ∀ h : Bool,
      countRun u b q F h ⟨k,0,y,q-k-y,0,if y=0 then 0 else 2,if q-k-y=0 then 0 else 2⟩ ≤ G h k) :
    TaggedCount u b q F G := by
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
  exact (hm h _ ht rfl).trans (ext k (min y.val 2) (min_le_right _ _) (by omega) h)

#print axioms taggedCount_of_reduced

/-- UNTESTED.  `MonoRun` from coefficientwise dominance of the incoming word by the reduced window's
incoming word (the form checked numerically): the run cost depends on the window only through
`k`, the cutoff `k + x + n <= q` (weaker for `x = 0`) and the incoming word. -/
theorem monoRun_of_incoming (u b q : ℕ) (F : CountFee)
    (hI : ∀ w : Window, tagged q w → w.tx = 0 →
      ∀ r, incomingWord u b q w r ≤ incomingWord u b q (reduce q w) r) :
    MonoRun u b q F := by
  intro h w hw htx
  unfold countRun
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun n _ => ?_
  unfold lineCost
  by_cases hc : w.k+w.x+n ≤ q
  · have hc' : (reduce q w).k+(reduce q w).x+n ≤ q := by simp only [reduce]; omega
    rw [if_pos hc, if_pos hc']
    refine Nat.mul_le_mul_left _ ?_
    rw [sumTo_eq, sumTo_eq]
    exact sum_le_sum fun e _ => Nat.mul_le_mul_right _ (hI w hw htx _)
  · rw [if_neg hc]
    exact Nat.zero_le _

#print axioms monoRun_of_incoming
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

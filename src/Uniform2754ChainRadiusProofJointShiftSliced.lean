import Uniform2754ChainRadiusProofJointShiftRepeat
import Uniform2754ChainRadiusProofJointShiftHybridWord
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



def slicedCost (C : ℕ) (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
     ∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4, slicedBill C u b q w i j M n s h t *
       F h true (Paired.Duty.fullStep w q (w.k+n) s (if s=w.k+n then 0 else t.val))
  else 0



theorem costEq (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel)
    (n : ℕ) (hc : C ≤ 8) (hb : b ≤ 7) (hq : q ≤ 28) :
    slicedCost C u b q w i j M F n = hybridCost C u b q w i j M F n := by
  unfold slicedCost hybridCost
  split
  · next good =>
    refine congrArg (_ * ·) (sum_congr rfl fun s hs => sum_congr rfl fun h _ =>
      sum_congr rfl fun t _ => ?_)
    rw [slicedEq C u b q w i j M n s h t hc hb (by omega) (Nat.le_of_lt_succ (mem_range.mp hs))]
  exact rfl

def slicedPass (C u b q : ℕ) (w : Window) (i j : Bool) (G : Paired.Duty.Numeric.Kernel) :=
  ∑ n ∈ range (q+1), slicedCost C u b q w i j (incomingWord u b q w) G n

theorem passEq (C u b q : ℕ) (w : Window) (i j : Bool) (G : Paired.Duty.Numeric.Kernel)
    (hc : C ≤ 8) (hb : b ≤ 7) (hq : q ≤ 28) :
    slicedPass C u b q w i j G = hybridPass C u b q w i j G := by
  unfold slicedPass hybridPass
  exact sum_congr rfl fun n _ => costEq C u b q w i j _ G n hc hb hq

def slicedRoll (C u q : ℕ) (G : Paired.Duty.Numeric.Kernel) : ℕ → Paired.Duty.Numeric.Kernel
  | 0 => G
  | n+1 => fun i j w => slicedPass C u (7-(n+1)) q w i j (slicedRoll C u q G n)

theorem rollEqSliced (C u q : ℕ) (G : Paired.Duty.Numeric.Kernel) (n : ℕ)
    (hc : C ≤ 8) (hq : q ≤ 28) : slicedRoll C u q G n = hybridRoll C u q G n := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    funext i j w
    rw [slicedRoll,hybridRoll,ih]
    exact passEq C u (7-(n+1)) q w i j (hybridRoll C u q G n) hc (by omega) hq
#print axioms rollEqSliced
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

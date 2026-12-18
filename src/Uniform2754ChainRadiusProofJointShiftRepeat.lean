import Uniform2754ChainRadiusProofJointShiftHybrid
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
set_option maxHeartbeats 420000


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




local notation "Next" => Paired.Duty.Numeric.Kernel
def hybridPass (C u b q : ℕ) (w : Window) (i j : Bool) (G : Next) :=
  ∑ n ∈ range (q+1), hybridCost C u b q w i j (incomingWord u b q w) G n


theorem exactPass (u b q : ℕ) (w : Window) (i j : Bool) (F : Next) :
    Paired.Duty.Numeric.advanceFee u b q w i j F =
      ∑ r ∈ range ((q+1)^2), incomingWord u b q w r * targetWord u b q w i j F r := by
  simp only [Paired.Duty.Numeric.advanceFee,incomingWord,targetWord,mul_ite,mul_zero,mul_assoc]

theorem hybridPassBound (C u b q : ℕ) (w : Window) (i j : Bool) (F G : Next)
    (p : ∀ h w,F h true w ≤ G h true w) :
    Paired.Duty.Numeric.advanceFee u b q w i j (Paired.Duty.Numeric.selectPaid F) ≤ hybridPass C u b q w i j G := by
  rw [exactPass]
  simp only [rateEq,normalIssue,foldAll]
  unfold hybridPass
  exact sum_le_sum fun n _ => hybridEnough C u b q w i j (incomingWord u b q w) F G n p

theorem hybridAgain (C u b q : ℕ) (w : Window) (i : Bool) (F G : Next)
    (p : ∀ h w,F h true w ≤ G h true w) :
    Paired.Duty.Numeric.advanceFee u b q w i true F ≤ hybridPass C u b q w i true G := by
  rw [exactPass]
  simp only [paidAgain,normalIssue,foldAll]
  unfold hybridPass
  exact sum_le_sum fun n _ => hybridEnough C u b q w i true (incomingWord u b q w) F G n p

def hybridRoll (C u q : ℕ) (F : Next) : ℕ → Next
  | 0 => F
  | t+1 => fun i j w => hybridPass C u (7-(t+1)) q w i j (hybridRoll C u q F t)

theorem hybridRollBound (C u q : ℕ) (F G : Next) (p : ∀ h w,F h true w ≤ G h true w)
    (n : ℕ) : ∀ h w, rollFee u q F n h true w ≤ hybridRoll C u q G n h true w := by
  induction n with
  | zero => exact p
  | succ n ih =>
    intro h w
    rw [rollFee,hybridRoll]
    exact hybridAgain C u (7-(n+1)) q w h (rollFee u q F n) (hybridRoll C u q G n) ih

theorem hybridEarlyBound (C u q b : ℕ) (F G : Next) (p : ∀ h w,F h true w ≤ G h true w)
    (w : Window) :
    earlyFee u q b F w ≤ hybridPass C u b q w false false (hybridRoll C u q G (7-(b+1))) :=
  hybridPassBound C u b q w false false (rollFee u q F (7-(b+1)))
    (hybridRoll C u q G (7-(b+1))) (hybridRollBound C u q F G p (7-(b+1)))
#print axioms hybridEarlyBound
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

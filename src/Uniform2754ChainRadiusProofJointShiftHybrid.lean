import Uniform2754ChainRadiusProofJointShiftMix
import Uniform2754ChainRadiusProofJointShiftCoarseLean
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



def broadBill (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (n s : ℕ) (h : Bool) (t : Fin 4) :=
  ∑ e ∈ range (n+1), M (lane q n e) * upperWord u b w.k (fun a => if a then n-e else e) i j h t s

def hybridCost (C : ℕ) (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
     ∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4, (if n ≤ C then bill u b q w i j M n s h t else broadBill u b q w i j M n s h t) *
       F h true (Paired.Duty.fullStep w q (w.k+n) s (if s=w.k+n then 0 else t.val))
  else 0


theorem broadEnough (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (n s : ℕ)
    (h : Bool) (t : Fin 4) (hs : s ≤ w.k+n) :
    bill u b q w i j M n s h t ≤ broadBill u b q w i j M n s h t := by
  refine sum_le_sum fun e he => Nat.mul_le_mul_left _ (modeWide _ _ _ _ _ _ _ _ _ ?_)
  have he' := mem_range.mp he
  simp [populationSize];omega

theorem hybridEnough (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F G : Paired.Duty.Numeric.Kernel) (n : ℕ) (p : ∀ h w,F h true w ≤ G h true w) :
    foldedCost u b q w i j M F n ≤ hybridCost C u b q w i j M G n := by
  unfold foldedCost hybridCost
  split
  · refine Nat.mul_le_mul_left _ (sum_le_sum fun s hs => sum_le_sum fun h _ => sum_le_sum fun t _ =>
        Nat.mul_le_mul ?_ (p _ _))
    split
    · exact le_rfl
    exact broadEnough _ _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hs))
  exact le_rfl

theorem hybridRates (C : ℕ) (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (hb : b.val ≠ 7) (I : Finset Marked) (v : Marked → ℕ) :
    let u := Event.width i
    let F := rollFee u q (continuationFee R i q d) (7-(b.val+1))
    (∑ s ∈ I,v s * deckFee R i q d b s) ≤
      ∑ y ∈ I.image young, ∑ n ∈ range (q+1),
        hybridCost C u b.val q (Paired.Duty.start y) false false (groupedWord u b.val q I v y) F n := by
  dsimp only
  rw [foldedRates R i q d b hb]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    hybridEnough _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => le_rfl)
#print axioms hybridRates
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

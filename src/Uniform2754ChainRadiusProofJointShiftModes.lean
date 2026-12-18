import Uniform2754ChainRadiusProofJointShiftAge
import Uniform2754ChainRadiusProofJointShiftTags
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


def issue (u b q : ℕ) (w : Window) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :=
  let e := r%(q+1)
  let l := r/(q+1)
  let n := fun a : Bool => if a then l else e
  let k := populationSize w.k n
  if w.k+w.x+e+l ≤ q then
    (den u b)^(q-(e+l)) * (16*radix b)^(q-(w.k+e+l)) *
      ∑ s ∈ range (k+1), ∑ h : Bool, ∑ t : Fin 4, modeWord u b w.k n i j s h t *
         F h true (Paired.Duty.fullStep w q k s t.val)
  else 0

theorem rateEq (u b q : ℕ) (w : Window) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :
    targetWord u b q w i j (Paired.Duty.Numeric.selectPaid F) r = issue u b q w i j F r := by
  simp only [targetWord,issue,rankFold]

theorem paidAgain (u b q : ℕ) (w : Window) (i : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :
    targetWord u b q w i true F r = issue u b q w i true F r := by
  rw [←rateEq]
  simp only [targetWord,sharedAmount,Paired.Duty.Numeric.selectPaid,Paired.paid,Bool.true_or,if_true]

theorem ageRates (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (hb : b.val ≠ 7) (I : Finset Marked) (v : Marked → ℕ) :
    let u := Event.width i
    let F := rollFee u q (continuationFee R i q d) (7-(b.val+1))
    (∑ s ∈ I,v s * deckFee R i q d b s) =
      ∑ y ∈ I.image young, ∑ r ∈ range ((q+1)^2), groupedWord u b.val q I v y r *
        issue u b.val q (Paired.Duty.start y) false false F r := by
  simp only [ageDeck R i q d b hb,rateEq]
#print axioms ageRates
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

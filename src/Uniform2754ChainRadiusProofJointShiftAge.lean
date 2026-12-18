import Uniform2754ChainRadiusProofJointShiftAdd
import Uniform2754ChainRadiusProofJointShiftStream
import Uniform2754ChainRadiusProofJointShiftLinkWild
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

def incomingWord (u b q : ℕ) (w : Window) (r : ℕ) :=
  _root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w u b q)
    (Paired.Duty.RefinedGate.capCode w u b q) r

def targetWord (u b q : ℕ) (w : Window) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :=
  let e := r%(q+1)
  let l := r/(q+1)
  let n := fun a : Bool => if a then l else e
  if w.k+w.x+e+l ≤ q then
    (den u b)^(q-(e+l)) * (16*radix b)^(q-(w.k+e+l)) * sharedAmount u b q w i j n F
  else 0

theorem stripTail (u b q : ℕ) (s : Marked) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) :
    advanceFee u b q (Paired.Duty.start s) i j F =
      ∑ r ∈ range ((q+1)^2), incomingWord u b q (Paired.Duty.start s) r *
        targetWord u b q (Paired.Duty.start (young s)) i j F r := by
  unfold Paired.Duty.Numeric.advanceFee
  refine sum_congr rfl fun r _ => ?_
  simp only [incomingWord,targetWord,Paired.Duty.start,young,sharedAmount,Paired.Duty.fullStep]
  simp only [mul_ite,mul_zero,mul_assoc]
  rfl

def groupedWord (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) (r : ℕ) :=
  ∑ s ∈ I.filter (fun s => young s = y), v s * incomingWord u b q (Paired.Duty.start s) r

theorem ageSplit (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (i j : Bool)
    (F : Paired.Duty.Numeric.Kernel) :
    (∑ s ∈ I, v s * advanceFee u b q (Paired.Duty.start s) i j F) =
      ∑ y ∈ I.image young, ∑ r ∈ range ((q+1)^2), groupedWord u b q I v y r *
        targetWord u b q (Paired.Duty.start y) i j F r := by
  have maps : ∀ s ∈ I,young s ∈ I.image young := fun s h => mem_image_of_mem _ h
  rw [←sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun y _ => ?_
  simp only [groupedWord,sum_mul]
  rw [sum_comm (s:=range ((q+1)^2))]
  refine sum_congr rfl fun s h => ?_
  rw [stripTail,mul_sum]
  simp only [(mem_filter.mp h).2,mul_assoc]

theorem ageDeck (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (hb : b.val ≠ 7) (I : Finset Marked) (v : Marked → ℕ) :
    let u := Event.width i
    let F := Paired.Duty.Numeric.selectPaid (rollFee u q (continuationFee R i q d) (7-(b.val+1)))
    (∑ s ∈ I,v s * deckFee R i q d b s) =
      ∑ y ∈ I.image young, ∑ r ∈ range ((q+1)^2), groupedWord u b.val q I v y r *
        targetWord u b.val q (Paired.Duty.start y) false false F r := by
  intro u F
  simp only [deckFee,if_neg hb,earlyFee]
  exact ageSplit u b.val q I v false false F

#print axioms ageDeck
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

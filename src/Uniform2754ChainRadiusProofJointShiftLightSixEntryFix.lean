-- Copy of SixEntry.lean with the names collect, budget and within qualified as WideFinal.SmallLane.* (the unqualified names resolved to other definitions
-- inside namespace Later.Six.TaggedOK). Built on Bram's Mac: 0 errors, fewLe with the standard axioms.
import Uniform2754ChainRadiusProofJointShiftLightSixLedger
import Uniform2754ChainRadiusProofJointShiftLightSixTransfer
import Uniform2754ChainRadiusProofJointShiftLightSixSeed
import Uniform2754ChainRadiusProofJointShiftLightSixPaidMore1
import Uniform2754ChainRadiusProofJointShiftLightSixPaidMore0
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
set_option maxHeartbeats 35000000
set_option Elab.async false

theorem collectedLe (k e l : ℕ) (off : Bool) (h : k+e+l≤4) :
    WideFinal.SmallLane.collect ceiling6 k e l off ≤ WideFinal.SmallLane.budget k e l off := by
  have ok : WideFinal.SmallLane.within e l := by
    have he : e≤4 := by omega
    have hl : l≤4 := by omega
    interval_cases e <;> interval_cases l <;> try omega
    · exact within00
    · exact within01
    · exact within02
    · exact within03
    · exact within04
    · exact within10
    · exact within11
    · exact within12
    · exact within13
    · exact within20
    · exact within21
    · exact within22
    · exact within30
    · exact within31
    · exact within40
  exact (tallyBound _ _ _ _ 2 _ h (by decide) SmallLane.zero).trans (ok ⟨k,by omega⟩ off)
def fewRow (off : Bool) (w : Window) (x : ℕ) :=
  let e := x%7
  let l := x/7
  if w.k+e+l+2 ≤ 6 ∧ w.k+w.x+e+l ≤ 6 then
    rowWeight 6 16 w x * WideFinal.SmallLane.budget w.k e l off
  else 0

def fewPrice (off : Bool) (w : Window) :=
  let f := fewRow off w
  f 0 + f 1 + f 2 + f 3 + f 4 + f 7 + f 8 + f 9 + f 10 + f 14 + f 15 + f 16 + f 21 + f 22 + f 28
theorem fewLe (off : Bool) (w : Window) :
    rowCharge 6 ceiling6 off w ≤ fewPrice off w := by
  unfold rowCharge
  rw [sumTo_eq]
  refine le_trans (b:=∑ x ∈ range 49,fewRow off w x) (sum_le_sum fun x _ => ?_) ?_
  · unfold collectRow fewRow
    dsimp only
    split
    · exact Nat.mul_le_mul_left _ (collectedLe _ _ _ _ (by omega))
    exact le_rfl
  have sub : ({0,1,2,3,4,7,8,9,10,14,15,16,21,22,28} : Finset ℕ) ⊆ range 49 := by decide
  rw [← sum_subset sub (f:=fewRow off w) (by
    intro x _ h
    simp only [mem_insert,mem_singleton] at h
    unfold fewRow
    dsimp only
    rw [if_neg (by omega)])]
  simp [fewPrice,add_assoc]


#print axioms fewLe

def endCell (k : ℕ) (off : Bool) :=
  ∀ x y z : Fin 7, ∀ ty tz : Fin 4,
    k+x.val+y.val+z.val ≤ 6 → (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
    fewPrice off ⟨k,x,y,z,0,ty,tz⟩ ≤ sixSeed off k
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius



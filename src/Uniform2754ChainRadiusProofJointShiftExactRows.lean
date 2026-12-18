import Uniform2754ChainRadiusProofJointShiftFast
import Uniform2754ChainRadiusProofJointShiftMass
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

def chargeWord (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (b : Fin 11) :=
  ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t (b.val-1) s * deckFee R i q d b s

theorem chargeWordEq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (b : Fin 11) :
    let E := naturalDeck R i q d
    replayAt D (Event.width i) q e t (b.val-1) (instant E (fullMax q E) b) =
      (chargeWord D R i q e t d b:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ) := by
  intro E
  rw [combinedRow]
  simp only [chargeWord,Nat.cast_sum,Nat.cast_mul,sum_div,E,naturalDeck]
  exact sum_congr rfl fun s _ => div_mul_div_comm _ _ _ _

def rootWord (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) :=
  ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * deckFee R i q d 0 (origin l))

theorem rootWordEq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) :
    let E := naturalDeck R i q d
    Fast.table (quoteTable D) (Event.width i) q (2^192)
      (Inverse.choose (slim D (Event.width i) q e t)) 7 (instant E (fullMax q E) 0) =
      (rootWord R i q d:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ) := by
  intro E
  let u := Event.width i
  let K := Inverse.choose (slim D u q e t)
  let J := Machine.gate q (Limit.limit K)
  change Forward.seed u q J (instant E (fullMax q E) 0) = _
  unfold Forward.seed rootMix rootWord
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,sum_div]
  refine sum_congr rfl fun l hl => ?_
  have good : Sound (origin l) q := rootValid (Nat.lt_succ_iff.mp (mem_range.mp hl))
  have h : J 7 (origin l) = true := by simp [J,Machine.gate,good,Limit.limit,K,Inverse.choose]
  have c : (if l=0 then 0 else instant E (fullMax q E) 0 (chooseRow J 7 (origin l))) =
      E 0 (origin l) := by
    split
    · next hl0 => subst l; exact (noStart ..).symm
    simp only [chooseRow,h,if_true,instant]
  change (q.choose l:ℚ)*(((u-1:ℕ):ℚ)^(q-l)*(if l=0 then 0 else
    instant E (fullMax q E) 0 (chooseRow J 7 (origin l))))/(u:ℚ)^q = _
  rw [c]
  unfold E naturalDeck u
  ring
#print axioms rootWordEq
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754ChainRadiusProofJointShiftLightFiveDayProof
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



namespace PackedDays


def part (t : Fin 28) (i : Fin 3) (W : Counter) (p : ℕ) (k : Fin (t.val+2)) :=
  let q := t.val+1
  let b : Fin 11 := ⟨7-p,by omega⟩
  let v := column q true (middleDay i q b W) k.val
  let y := (v:ℚ)/((2^192 * deckUnit gridUnit i q b:ℕ):ℚ)
  Load.commonPrice i t * (4 * (Load.unitCap i * y)) * 10^6

theorem parts (t : Fin 28) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ)
    (h0 : p ≠ 0) (h7 : p ≠ 7) : scaled t i W P p = ∑ k, part t i W p k := by
  simp only [scaled,price,if_neg h0,if_neg h7,total,sumTo_eq,part,←Fin.sum_univ_eq_sum_range,
    Nat.cast_sum,sum_div,mul_sum,sum_mul]

theorem combine (t : Fin 28) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ)
    (h0 : p ≠ 0) (h7 : p ≠ 7) (B : Fin (t.val+2) → ℕ) (cap : ℕ)
    (ok : ∀ k, part t i W p k ≤ (B k:ℚ)/10^15) (sum : ∑ k,B k ≤ cap*10^6) :
    scaled t i W P p ≤ (cap:ℚ)/10^9 := by
  rw [parts t i W P p h0 h7]
  refine (sum_le_sum fun k _ => ok k).trans ?_
  rw [← sum_div,←Nat.cast_sum]
  have h : (↑(∑ k,B k) : ℚ) ≤ (cap:ℚ)*10^6 := by exact_mod_cast sum
  linarith only [h]

#print axioms combine
end PackedDays
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

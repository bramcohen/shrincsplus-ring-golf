import TrioJointCap
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)
open Shared RootIndividual
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000
variable (i : Fin 31)
def fourthEarlier (B : Helpers i) (R : Matrix (load i)) :=
    if relay 4 0 B then 0 else fullEarlier lawTrim i B R
def jointMass (B : Helpers i) (R : Matrix (load i)) : ℚ :=
    if relay 4 0 B then
      (((earlyKeys i B R).card * middleWidth i B R * (lateKeys i B R).card : ℕ):ℚ)^2
    else 0
def squareCeiling : ℕ → ℕ
  | 16 => 78058549121
  | 17 => 113869309411
  | 18 => 164279436927
  | _ => 0
def jointCount (q : ℕ) : ℚ :=
  680 * q.choose 4 * 2049^3 / 2048^12 * squareCeiling q
def jointEstimate := umean (Helpers i) (fun B => umean (Matrix (load i)) (jointMass i B)) ≤ jointCount (load i)
def jointFee := Cells.weight Windows.G i * (jointCount (load i) * d .equal)
theorem jointAllowance (h : jointEstimate i) :
    amount i (fullEarlier lawTrim i) ≤ amount i (fourthEarlier i) + jointFee i := by
  unfold amount jointFee
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (repricing .equal).1.le))
  rw [←umean_mul_right,←umean_add]
  apply umean_mono
  intro B
  rw [←umean_mul_right,←umean_add]
  apply umean_mono
  intro R
  by_cases hp : relay 4 0 B
  · simpa only [fourthEarlier,jointMass,if_pos hp,zero_add] using jointCap i B R
  simp only [fourthEarlier,jointMass,if_neg hp,zero_mul,add_zero,le_refl]
theorem jointSum : jointFee 6 + jointFee 7 + jointFee 8 ≤ 483421/10^9 := by decide +kernel
theorem chargeJoint (h6 : jointEstimate 6) (h7 : jointEstimate 7) (h8 : jointEstimate 8) :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) + amount 8 (fourthEarlier 8) + 483421/10^9 := by
  linarith only [jointAllowance 6 h6,jointAllowance 7 h7,jointAllowance 8 h8,jointSum]
#print axioms chargeJoint
end
end Short2755.Primary.TrioCross

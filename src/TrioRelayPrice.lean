import TrioUniform
import TrioLongRate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Shared
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000
variable (i : Fin 31)
def exceptionalRelay (B : Helpers i) := relay 4 7 B ∨ relay 5 0 B
def relayFee := Cells.weight Windows.G i *
    ((relayRate 4 7 (load i)+relayRate 5 0 (load i)) * countMax i)
def ordinaryEarlier (B : Helpers i) (R : Matrix (load i)) :=
    if exceptionalRelay i B then 0 else fullEarlier lawTrim i B R
theorem relayAllowance (hi : layer i=0) :
    amount i (fullEarlier lawTrim i) ≤ amount i (ordinaryEarlier i) + relayFee i := by
  unfold amount relayFee
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  have nn : 0 ≤ countMax i := mul_nonneg (sq_nonneg _) (repricing .equal).1.le
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (relayProbability (q:=load i) 4 7) (relayProbability (q:=load i) 5 0)) nn))
  rw [←umean_add,←umean_mul_right,←umean_add]
  apply umean_mono
  intro B
  rw [←umean_const (Matrix (load i)) (((if relay 4 7 B then 1 else 0) +
      (if relay 5 0 B then 1 else 0)) * countMax i),←umean_add]
  apply umean_mono
  intro R
  unfold ordinaryEarlier exceptionalRelay
  by_cases hp : relay 4 7 B
  · simp only [hp,true_or,if_true,zero_add]
    split
    · linarith only [earlierCap i B R hi,nn]
    · simpa using earlierCap i B R hi
  by_cases hq : relay 5 0 B
  · simpa only [hp,hq,or_true,if_pos,if_false,if_true,zero_add,one_mul] using earlierCap i B R hi
  simp only [hp,hq,or_self,if_false,zero_mul,add_zero,le_refl]
theorem relaySum : relayFee 6 + relayFee 7 + relayFee 8 ≤ 46/10^7 := by decide +kernel
theorem chargeRelays :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (ordinaryEarlier 6) + amount 7 (ordinaryEarlier 7) + amount 8 (ordinaryEarlier 8) + 46/10^7 := by
  linarith only [relayAllowance 6 (by decide),relayAllowance 7 (by decide),relayAllowance 8 (by decide),relaySum]
#print axioms chargeRelays
end
end Short2755.Primary.TrioCross

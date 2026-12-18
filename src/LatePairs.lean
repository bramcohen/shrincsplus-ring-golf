import ModelFinish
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

variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i))
theorem keptPositive (p q : Phys) : 0 ≤ exactTerm lawTrim i B R p q := by
  have hd := (repricing .equal).1
  unfold exactTerm
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (mul_nonneg (keptNN _ _ _ _) (keptNN _ _ _ _))
  rw [FullGuard.pairLookup]
  split
  · unfold FullGuard.tabSecond
    positivity
  · exact mul_nonneg (Trio.meanNN _) (Trio.meanNN _)

def remaining41 := if relay 4 0 B then 0 else through41 i lawTrim B R

theorem complementBound : fourthEarlier i B R ≤
    step43 i lawTrim B R + step42 i lawTrim B R + remaining41 i B R := by
  unfold fourthEarlier remaining41
  split
  · rw [add_zero]
    unfold step43 step42
    apply add_nonneg <;> apply sum_nonneg <;> intro p _ <;> apply sum_nonneg <;>
      intro q _ <;> split <;> first | exact le_rfl | exact keptPositive i B R _ _
  · exact (classify i lawTrim B R).le

def pairedTotal := amount i (step43 i lawTrim) + amount i (step42 i lawTrim)
theorem complementPrice :
    amount i (fourthEarlier i) ≤ pairedTotal i + amount i (remaining41 i) := by
  unfold pairedTotal amount
  rw [←mul_add,←mul_add,←umean_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply umean_mono
  intro b
  rw [←umean_add,←umean_add]
  exact umean_mono fun r => complementBound i b r

theorem complementAll :
    FullGuard.three fourthEarlier ≤
      (pairedTotal 6 + pairedTotal 7 + pairedTotal 8) + FullGuard.three remaining41 := by
  unfold FullGuard.three
  apply (add_le_add (add_le_add (complementPrice 6) (complementPrice 7)) (complementPrice 8)).trans
  exact le_of_eq (by ac_rfl)
#print axioms complementAll
end
end Short2755.Primary.TrioCross

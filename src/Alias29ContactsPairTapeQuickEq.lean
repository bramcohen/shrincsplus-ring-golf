import Alias29ContactsPairTapeQuick
import Alias29ContactsPairTapeMemo
namespace Alias29.PairLite.Tape
theorem skipEq (a b : ℕ) : skip a b=a*b := by unfold skip;split <;> simp [*]
theorem quickEq (A : Cells) (u q D n : ℕ) : quick A u q D n=roll A u q D n := by
  induction n with
  | zero => exact memoEq _
  | succ n ih => simp only [quick,roll,memoEq,ih,short,skipEq]; rfl
theorem quickTotalEq (A : Cells) (u q D : ℕ) (seen : Bool) :
    quickTotal A u q D seen = result A u q D seen := by
  rw [quickTotal,quickEq];rfl
#print axioms quickTotalEq
end Alias29.PairLite.Tape

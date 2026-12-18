import Uniform2754PairedLowSparse
import Alias29ContactsPairRegistryEq
import Alias29ContactsPairTapeQuickEq
import Alias29ContactsPairStrideProof
import Alias29FastTerminalEq
namespace Alias29.PairLite.Tape.P1
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
theorem sparseEq (u b : ℕ) (B : Rates) (f k x y d e : ℕ) :
    sparse registered u b B f k x y d e = charge registered u b B false false f k x y d e := by
  simp only [sparse,skipEq]
  split
  · rename_i p
    rw [charge,slabPayEq registered registered_ok,paid,contracted,dotEq _ _ _ _ _ _ (show e<groups false d from Nat.lt_succ_of_le p),seriesAcc]
  exact rfl
theorem sparseRollEq (u q D n : ℕ) : sparseRoll registered u q D n=roll registered u q D n := by
  induction n with
  | zero => rw [sparseRoll,memoEq,fastFinishEq];rfl
  | succ n ih => simp only [sparseRoll,roll,memoEq,ih,row,canonEq,sparseEq,skipEq]; rfl
theorem totalEq (u q D : ℕ) : total u q D = result registered u q D false := by
  rw [total,sparseRollEq];rfl
theorem eqQuick (u q D : ℕ) : total u q D = quickTotal registered u q D false := by
  rw [totalEq,quickTotalEq]
#print axioms totalEq
end Alias29.PairLite.Tape.P1

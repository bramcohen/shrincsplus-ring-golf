import Uniform2754RimArithmeticDefShutSideValues
import Uniform2754RimArithmeticDefShutTargetValues
import Uniform2754RimArithmeticDefSidePool

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1200000

/-- Two possible closed primary positions have weight eight each. Each
packed parity evaluation counted sixteen copies, so halve the total. -/
def sideOne (c i : ℕ) : ℤ :=
  (parityDigit c 1 i (shutSidePairs c) + parityDigit c 1 i (shutTargetPairs c)) / 2

theorem sideOne_pool (c i : ℕ) (hc : c ≤ 77) :
    sideOne c i = Pool.eval Pool.sidePatterns (fun p => (kernel p c 1 i : ℤ)) := by
  have hs : parityDigit c 1 i (shutSidePairs c) =
      selections 4 (fun p => (kernel (halfOpen false p) c 1 i : ℤ)) := by
    rw [shutSidePairs_eq _ hc,shutSidePair]
    simp only [shutSidePacked,shutSideBank_eval]
    exact parityDigit_eq _ (halfOpen_length false) c 1 i (by omega)
  have ht : parityDigit c 1 i (shutTargetPairs c) =
      selections 4 (fun p => (kernel (halfOpen true p) c 1 i : ℤ)) := by
    rw [shutTargetPairs_eq _ hc,shutTargetPair]
    simp only [shutTargetPacked,shutTargetBank_eval]
    exact parityDigit_eq _ (halfOpen_length true) c 1 i (by omega)
  rw [sideOne,hs,ht,sideSelections (fun p => (kernel p c 1 i : ℤ))]
  exact Int.mul_ediv_cancel_left _ (by decide)

#print axioms sideOne_pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

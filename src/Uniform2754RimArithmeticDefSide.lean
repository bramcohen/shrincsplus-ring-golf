import Uniform2754RimArithmeticDefShutSideValues
import Uniform2754RimArithmeticDefShutTargetValues
import Uniform2754RimArithmeticDefHalf
import Uniform2754RimArithmeticEndCost
import Uniform2754RimArithmeticScaleQuadFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 2000000
section
private def selectedHalf (turn : Bool) : Pool.Hist Pattern :=
  Pool.massPatterns.map (fun z => (halfOpen turn (bits z.1), z.2))

private theorem halfSelections (turn : Bool) (g : Pattern → ℤ) :
    selections 4 (fun p => g (halfOpen turn p)) = Pool.eval (selectedHalf turn) g := by
  rw [mass_bits_eq]
  simp only [selectedHalf,Pool.eval,List.map_map,Function.comp_def]

private def twice : Pool.Hist Pattern :=
  Pool.sidePatterns.map (fun z => (z.1,2*z.2))

private theorem sidePermutation : (selectedHalf false ++ selectedHalf true).Perm twice := by
  decide +kernel

theorem sideSelections (g : Pattern → ℤ) :
    selections 4 (fun p => g (halfOpen false p)) +
    selections 4 (fun p => g (halfOpen true p)) = 2 * Pool.eval Pool.sidePatterns g := by
  have e : Pool.eval (selectedHalf false ++ selectedHalf true) g = Pool.eval twice g :=
    (sidePermutation.map (fun z : Pattern × ℤ => z.2 * g z.1)).sum_eq
  rw [halfSelections,halfSelections,← Pool.eval_append,e]
  unfold twice
  generalize Pool.sidePatterns = L
  induction L with
  | nil => simp [Pool.eval_nil]
  | cons z L ih =>
    simp only [List.map_cons,Pool.eval_cons,ih,mul_add,mul_assoc]

#print axioms sideSelections
end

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

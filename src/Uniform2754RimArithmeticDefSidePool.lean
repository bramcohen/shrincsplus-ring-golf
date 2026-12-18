import Uniform2754RimArithmeticDefHalf
import Uniform2754RimArithmeticEndCost
import Uniform2754RimArithmeticScaleQuadFront

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 2000000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

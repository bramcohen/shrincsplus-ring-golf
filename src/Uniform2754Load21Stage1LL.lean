import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LL : Tree.test a1 t1.left.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q1LL

end Alias29.Integer.Recover.Load21

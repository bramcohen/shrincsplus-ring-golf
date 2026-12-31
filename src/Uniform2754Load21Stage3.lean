import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q3LL : Tree.test a3 t3.left.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q3LL

theorem q3LR : Tree.test a3 t3.left.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q3LR

theorem q3RL : Tree.test a3 t3.right.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q3RL

theorem q3RR : Tree.test a3 t3.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q3RR

theorem q3 : Tree.test a3 t3 = true :=
  Tree.join _ t3 (Tree.join _ t3.left q3LL q3LR) (Tree.join _ t3.right q3RL q3RR)

#print axioms q3

end Alias29.Integer.Recover.Load21

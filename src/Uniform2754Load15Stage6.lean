import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q6LL : Tree.test a6 t6.left.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q6LL

theorem q6LR : Tree.test a6 t6.left.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q6LR

theorem q6RL : Tree.test a6 t6.right.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q6RL

theorem q6RR : Tree.test a6 t6.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q6RR

theorem q6 : Tree.test a6 t6 = true :=
  Tree.join _ t6 (Tree.join _ t6.left q6LL q6LR) (Tree.join _ t6.right q6RL q6RR)

#print axioms q6

end Alias29.Integer.Recover.Load15

import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q7LL : Tree.test a7 t7.left.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7LL

theorem q7LR : Tree.test a7 t7.left.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7LR

theorem q7RL : Tree.test a7 t7.right.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7RL

theorem q7RR : Tree.test a7 t7.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7RR

theorem q7 : Tree.test a7 t7 = true :=
  Tree.join _ t7 (Tree.join _ t7.left q7LL q7LR) (Tree.join _ t7.right q7RL q7RR)

#print axioms q7

end Alias29.Integer.Recover.Load17

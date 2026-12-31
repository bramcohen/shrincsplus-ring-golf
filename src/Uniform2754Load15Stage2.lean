import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q2LL : Tree.test a2 t2.left.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q2LL

theorem q2LR : Tree.test a2 t2.left.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q2LR

theorem q2RL : Tree.test a2 t2.right.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q2RL

theorem q2RR : Tree.test a2 t2.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q2RR

theorem q2 : Tree.test a2 t2 = true :=
  Tree.join _ t2 (Tree.join _ t2.left q2LL q2LR) (Tree.join _ t2.right q2RL q2RR)

#print axioms q2

end Alias29.Integer.Recover.Load15

import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q4LL : Tree.test a4 t4.left.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4LL

theorem q4LR : Tree.test a4 t4.left.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4LR

theorem q4RL : Tree.test a4 t4.right.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4RL

theorem q4RR : Tree.test a4 t4.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4RR

theorem q4 : Tree.test a4 t4 = true :=
  Tree.join _ t4 (Tree.join _ t4.left q4LL q4LR) (Tree.join _ t4.right q4RL q4RR)

#print axioms q4

end Alias29.Integer.Recover.Load20

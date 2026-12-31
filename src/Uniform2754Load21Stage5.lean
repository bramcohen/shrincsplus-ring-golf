import Uniform2754LoadComplement
import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem w5 : Tree.test b5 z5 = true := by decide +kernel
#print axioms w5

theorem rapid5 : accelerated 21 6 (memo v4) (memo c4) v5 = a5 :=
  accelerate_eq 21 6 (by decide) (memo v4) (memo c4) z5 w5
#print axioms rapid5

theorem q5LL : Tree.test a5 t5.left.left = true := by
  rw [← rapid5]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q5LL

theorem q5LR : Tree.test a5 t5.left.right = true := by
  rw [← rapid5]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q5LR

theorem q5RL : Tree.test a5 t5.right.left = true := by
  rw [← rapid5]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q5RL

theorem q5RR : Tree.test a5 t5.right.right = true := by
  rw [← rapid5]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q5RR

theorem q5 : Tree.test a5 t5 = true :=
  Tree.join _ t5 (Tree.join _ t5.left q5LL q5LR) (Tree.join _ t5.right q5RL q5RR)

#print axioms q5

end Alias29.Integer.Recover.Load21

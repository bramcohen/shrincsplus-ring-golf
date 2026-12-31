import Uniform2754LoadComplement
import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem w7 : Tree.test b7 z7 = true := by decide +kernel
#print axioms w7

theorem rapid7 : accelerated 21 4 (memo v6) (memo c6) v7 = a7 :=
  accelerate_eq 21 4 (by decide) (memo v6) (memo c6) z7 w7
#print axioms rapid7

theorem q7LL : Tree.test a7 t7.left.left = true := by
  rw [← rapid7]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7LL

theorem q7LR : Tree.test a7 t7.left.right = true := by
  rw [← rapid7]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7LR

theorem q7RL : Tree.test a7 t7.right.left = true := by
  rw [← rapid7]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7RL

theorem q7RR : Tree.test a7 t7.right.right = true := by
  rw [← rapid7]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q7RR

theorem q7 : Tree.test a7 t7 = true :=
  Tree.join _ t7 (Tree.join _ t7.left q7LL q7LR) (Tree.join _ t7.right q7RL q7RR)

#print axioms q7

end Alias29.Integer.Recover.Load21

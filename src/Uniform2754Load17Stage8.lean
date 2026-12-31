import Uniform2754LoadComplement
import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem w8 : Tree.test b8 z8 = true := by decide +kernel
#print axioms w8

theorem rapid8 : accelerated 17 3 (memo v7) (memo c7) v8 = a8 :=
  accelerate_eq 17 3 (by decide) (memo v7) (memo c7) z8 w8
#print axioms rapid8

theorem q8LL : Tree.test a8 t8.left.left = true := by
  rw [← rapid8]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q8LL

theorem q8LR : Tree.test a8 t8.left.right = true := by
  rw [← rapid8]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q8LR

theorem q8RL : Tree.test a8 t8.right.left = true := by
  rw [← rapid8]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q8RL

theorem q8RR : Tree.test a8 t8.right.right = true := by
  rw [← rapid8]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q8RR

theorem q8 : Tree.test a8 t8 = true :=
  Tree.join _ t8 (Tree.join _ t8.left q8LL q8LR) (Tree.join _ t8.right q8RL q8RR)

#print axioms q8

end Alias29.Integer.Recover.Load17

import Uniform2754LoadComplement
import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem w4 : Tree.test b4 z4 = true := by decide +kernel
#print axioms w4

theorem rapid4 : accelerated 18 7 (memo v3) (memo c3) v4 = a4 :=
  accelerate_eq 18 7 (by decide) (memo v3) (memo c3) z4 w4
#print axioms rapid4

theorem q4LL : Tree.test a4 t4.left.left = true := by
  rw [← rapid4]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4LL

theorem q4LR : Tree.test a4 t4.left.right = true := by
  rw [← rapid4]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4LR

theorem q4RL : Tree.test a4 t4.right.left = true := by
  rw [← rapid4]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4RL

theorem q4RR : Tree.test a4 t4.right.right = true := by
  rw [← rapid4]
  apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q4RR

theorem q4 : Tree.test a4 t4 = true :=
  Tree.join _ t4 (Tree.join _ t4.left q4LL q4LR) (Tree.join _ t4.right q4RL q4RR)

#print axioms q4

end Alias29.Integer.Recover.Load18

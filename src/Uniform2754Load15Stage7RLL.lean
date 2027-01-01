import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7RLLLLL : Tree.test a7 t7.right.left.left.left.left.left = true := by decide +kernel
theorem q7RLLLLR : Tree.test a7 t7.right.left.left.left.left.right = true := by decide +kernel
theorem q7RLLLL : Tree.test a7 t7.right.left.left.left.left = true :=
  Tree.join _ t7.right.left.left.left.left q7RLLLLL q7RLLLLR
theorem q7RLLLRL : Tree.test a7 t7.right.left.left.left.right.left = true := by decide +kernel
theorem q7RLLLRR : Tree.test a7 t7.right.left.left.left.right.right = true := by decide +kernel
theorem q7RLLLR : Tree.test a7 t7.right.left.left.left.right = true :=
  Tree.join _ t7.right.left.left.left.right q7RLLLRL q7RLLLRR
theorem q7RLLL : Tree.test a7 t7.right.left.left.left = true :=
  Tree.join _ t7.right.left.left.left q7RLLLL q7RLLLR
theorem q7RLLRLL : Tree.test a7 t7.right.left.left.right.left.left = true := by decide +kernel
theorem q7RLLRLR : Tree.test a7 t7.right.left.left.right.left.right = true := by decide +kernel
theorem q7RLLRL : Tree.test a7 t7.right.left.left.right.left = true :=
  Tree.join _ t7.right.left.left.right.left q7RLLRLL q7RLLRLR
theorem q7RLLRRL : Tree.test a7 t7.right.left.left.right.right.left = true := by decide +kernel
theorem q7RLLRRR : Tree.test a7 t7.right.left.left.right.right.right = true := by decide +kernel
theorem q7RLLRR : Tree.test a7 t7.right.left.left.right.right = true :=
  Tree.join _ t7.right.left.left.right.right q7RLLRRL q7RLLRRR
theorem q7RLLR : Tree.test a7 t7.right.left.left.right = true :=
  Tree.join _ t7.right.left.left.right q7RLLRL q7RLLRR
theorem q7RLL : Tree.test a7 t7.right.left.left = true :=
  Tree.join _ t7.right.left.left q7RLLL q7RLLR

#print axioms q7RLL

end Alias29.Integer.Recover.Load15

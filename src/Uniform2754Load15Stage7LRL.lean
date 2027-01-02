import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7LRLLLL : Tree.test a7 t7.left.right.left.left.left.left = true := by decide +kernel
theorem q7LRLLLR : Tree.test a7 t7.left.right.left.left.left.right = true := by decide +kernel
theorem q7LRLLL : Tree.test a7 t7.left.right.left.left.left = true :=
  Tree.join _ t7.left.right.left.left.left q7LRLLLL q7LRLLLR
theorem q7LRLLRL : Tree.test a7 t7.left.right.left.left.right.left = true := by decide +kernel
theorem q7LRLLRR : Tree.test a7 t7.left.right.left.left.right.right = true := by decide +kernel
theorem q7LRLLR : Tree.test a7 t7.left.right.left.left.right = true :=
  Tree.join _ t7.left.right.left.left.right q7LRLLRL q7LRLLRR
theorem q7LRLL : Tree.test a7 t7.left.right.left.left = true :=
  Tree.join _ t7.left.right.left.left q7LRLLL q7LRLLR
theorem q7LRLRLL : Tree.test a7 t7.left.right.left.right.left.left = true := by decide +kernel
theorem q7LRLRLR : Tree.test a7 t7.left.right.left.right.left.right = true := by decide +kernel
theorem q7LRLRL : Tree.test a7 t7.left.right.left.right.left = true :=
  Tree.join _ t7.left.right.left.right.left q7LRLRLL q7LRLRLR
theorem q7LRLRRL : Tree.test a7 t7.left.right.left.right.right.left = true := by decide +kernel
theorem q7LRLRRR : Tree.test a7 t7.left.right.left.right.right.right = true := by decide +kernel
theorem q7LRLRR : Tree.test a7 t7.left.right.left.right.right = true :=
  Tree.join _ t7.left.right.left.right.right q7LRLRRL q7LRLRRR
theorem q7LRLR : Tree.test a7 t7.left.right.left.right = true :=
  Tree.join _ t7.left.right.left.right q7LRLRL q7LRLRR
theorem q7LRL : Tree.test a7 t7.left.right.left = true :=
  Tree.join _ t7.left.right.left q7LRLL q7LRLR

#print axioms q7LRL

end Alias29.Integer.Recover.Load15

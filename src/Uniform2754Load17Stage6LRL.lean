import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6LRLLLL : Tree.test a6 t6.left.right.left.left.left.left = true := by decide +kernel
theorem q6LRLLLR : Tree.test a6 t6.left.right.left.left.left.right = true := by decide +kernel
theorem q6LRLLL : Tree.test a6 t6.left.right.left.left.left = true :=
  Tree.join _ t6.left.right.left.left.left q6LRLLLL q6LRLLLR
theorem q6LRLLRL : Tree.test a6 t6.left.right.left.left.right.left = true := by decide +kernel
theorem q6LRLLRR : Tree.test a6 t6.left.right.left.left.right.right = true := by decide +kernel
theorem q6LRLLR : Tree.test a6 t6.left.right.left.left.right = true :=
  Tree.join _ t6.left.right.left.left.right q6LRLLRL q6LRLLRR
theorem q6LRLL : Tree.test a6 t6.left.right.left.left = true :=
  Tree.join _ t6.left.right.left.left q6LRLLL q6LRLLR
theorem q6LRLRLL : Tree.test a6 t6.left.right.left.right.left.left = true := by decide +kernel
theorem q6LRLRLR : Tree.test a6 t6.left.right.left.right.left.right = true := by decide +kernel
theorem q6LRLRL : Tree.test a6 t6.left.right.left.right.left = true :=
  Tree.join _ t6.left.right.left.right.left q6LRLRLL q6LRLRLR
theorem q6LRLRRL : Tree.test a6 t6.left.right.left.right.right.left = true := by decide +kernel
theorem q6LRLRRR : Tree.test a6 t6.left.right.left.right.right.right = true := by decide +kernel
theorem q6LRLRR : Tree.test a6 t6.left.right.left.right.right = true :=
  Tree.join _ t6.left.right.left.right.right q6LRLRRL q6LRLRRR
theorem q6LRLR : Tree.test a6 t6.left.right.left.right = true :=
  Tree.join _ t6.left.right.left.right q6LRLRL q6LRLRR
theorem q6LRL : Tree.test a6 t6.left.right.left = true :=
  Tree.join _ t6.left.right.left q6LRLL q6LRLR

#print axioms q6LRL

end Alias29.Integer.Recover.Load17

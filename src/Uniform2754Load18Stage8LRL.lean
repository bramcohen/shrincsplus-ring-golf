import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q8LRLLLL : Tree.test a8 t8.left.right.left.left.left.left = true := by decide +kernel
theorem q8LRLLLR : Tree.test a8 t8.left.right.left.left.left.right = true := by decide +kernel
theorem q8LRLLL : Tree.test a8 t8.left.right.left.left.left = true :=
  Tree.join _ t8.left.right.left.left.left q8LRLLLL q8LRLLLR
theorem q8LRLLRL : Tree.test a8 t8.left.right.left.left.right.left = true := by decide +kernel
theorem q8LRLLRR : Tree.test a8 t8.left.right.left.left.right.right = true := by decide +kernel
theorem q8LRLLR : Tree.test a8 t8.left.right.left.left.right = true :=
  Tree.join _ t8.left.right.left.left.right q8LRLLRL q8LRLLRR
theorem q8LRLL : Tree.test a8 t8.left.right.left.left = true :=
  Tree.join _ t8.left.right.left.left q8LRLLL q8LRLLR
theorem q8LRLRLL : Tree.test a8 t8.left.right.left.right.left.left = true := by decide +kernel
theorem q8LRLRLR : Tree.test a8 t8.left.right.left.right.left.right = true := by decide +kernel
theorem q8LRLRL : Tree.test a8 t8.left.right.left.right.left = true :=
  Tree.join _ t8.left.right.left.right.left q8LRLRLL q8LRLRLR
theorem q8LRLRRL : Tree.test a8 t8.left.right.left.right.right.left = true := by decide +kernel
theorem q8LRLRRR : Tree.test a8 t8.left.right.left.right.right.right = true := by decide +kernel
theorem q8LRLRR : Tree.test a8 t8.left.right.left.right.right = true :=
  Tree.join _ t8.left.right.left.right.right q8LRLRRL q8LRLRRR
theorem q8LRLR : Tree.test a8 t8.left.right.left.right = true :=
  Tree.join _ t8.left.right.left.right q8LRLRL q8LRLRR
theorem q8LRL : Tree.test a8 t8.left.right.left = true :=
  Tree.join _ t8.left.right.left q8LRLL q8LRLR

#print axioms q8LRL

end Alias29.Integer.Recover.Load18

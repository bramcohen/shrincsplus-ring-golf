import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4LRLLLL : Tree.test a4 t4.left.right.left.left.left.left = true := by decide +kernel
theorem q4LRLLLR : Tree.test a4 t4.left.right.left.left.left.right = true := by decide +kernel
theorem q4LRLLL : Tree.test a4 t4.left.right.left.left.left = true :=
  Tree.join _ t4.left.right.left.left.left q4LRLLLL q4LRLLLR
theorem q4LRLLRL : Tree.test a4 t4.left.right.left.left.right.left = true := by decide +kernel
theorem q4LRLLRR : Tree.test a4 t4.left.right.left.left.right.right = true := by decide +kernel
theorem q4LRLLR : Tree.test a4 t4.left.right.left.left.right = true :=
  Tree.join _ t4.left.right.left.left.right q4LRLLRL q4LRLLRR
theorem q4LRLL : Tree.test a4 t4.left.right.left.left = true :=
  Tree.join _ t4.left.right.left.left q4LRLLL q4LRLLR
theorem q4LRLRLL : Tree.test a4 t4.left.right.left.right.left.left = true := by decide +kernel
theorem q4LRLRLR : Tree.test a4 t4.left.right.left.right.left.right = true := by decide +kernel
theorem q4LRLRL : Tree.test a4 t4.left.right.left.right.left = true :=
  Tree.join _ t4.left.right.left.right.left q4LRLRLL q4LRLRLR
theorem q4LRLRRL : Tree.test a4 t4.left.right.left.right.right.left = true := by decide +kernel
theorem q4LRLRRR : Tree.test a4 t4.left.right.left.right.right.right = true := by decide +kernel
theorem q4LRLRR : Tree.test a4 t4.left.right.left.right.right = true :=
  Tree.join _ t4.left.right.left.right.right q4LRLRRL q4LRLRRR
theorem q4LRLR : Tree.test a4 t4.left.right.left.right = true :=
  Tree.join _ t4.left.right.left.right q4LRLRL q4LRLRR
theorem q4LRL : Tree.test a4 t4.left.right.left = true :=
  Tree.join _ t4.left.right.left q4LRLL q4LRLR

#print axioms q4LRL

end Alias29.Integer.Recover.Load21

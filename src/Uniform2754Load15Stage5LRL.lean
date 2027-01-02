import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q5LRLLLL : Tree.test a5 t5.left.right.left.left.left.left = true := by decide +kernel
theorem q5LRLLLR : Tree.test a5 t5.left.right.left.left.left.right = true := by decide +kernel
theorem q5LRLLL : Tree.test a5 t5.left.right.left.left.left = true :=
  Tree.join _ t5.left.right.left.left.left q5LRLLLL q5LRLLLR
theorem q5LRLLRL : Tree.test a5 t5.left.right.left.left.right.left = true := by decide +kernel
theorem q5LRLLRR : Tree.test a5 t5.left.right.left.left.right.right = true := by decide +kernel
theorem q5LRLLR : Tree.test a5 t5.left.right.left.left.right = true :=
  Tree.join _ t5.left.right.left.left.right q5LRLLRL q5LRLLRR
theorem q5LRLL : Tree.test a5 t5.left.right.left.left = true :=
  Tree.join _ t5.left.right.left.left q5LRLLL q5LRLLR
theorem q5LRLRLL : Tree.test a5 t5.left.right.left.right.left.left = true := by decide +kernel
theorem q5LRLRLR : Tree.test a5 t5.left.right.left.right.left.right = true := by decide +kernel
theorem q5LRLRL : Tree.test a5 t5.left.right.left.right.left = true :=
  Tree.join _ t5.left.right.left.right.left q5LRLRLL q5LRLRLR
theorem q5LRLRRL : Tree.test a5 t5.left.right.left.right.right.left = true := by decide +kernel
theorem q5LRLRRR : Tree.test a5 t5.left.right.left.right.right.right = true := by decide +kernel
theorem q5LRLRR : Tree.test a5 t5.left.right.left.right.right = true :=
  Tree.join _ t5.left.right.left.right.right q5LRLRRL q5LRLRRR
theorem q5LRLR : Tree.test a5 t5.left.right.left.right = true :=
  Tree.join _ t5.left.right.left.right q5LRLRL q5LRLRR
theorem q5LRL : Tree.test a5 t5.left.right.left = true :=
  Tree.join _ t5.left.right.left q5LRLL q5LRLR

#print axioms q5LRL

end Alias29.Integer.Recover.Load15

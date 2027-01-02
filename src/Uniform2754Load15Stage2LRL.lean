import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q2LRLLLL : Tree.test a2 t2.left.right.left.left.left.left = true := by decide +kernel
theorem q2LRLLLR : Tree.test a2 t2.left.right.left.left.left.right = true := by decide +kernel
theorem q2LRLLL : Tree.test a2 t2.left.right.left.left.left = true :=
  Tree.join _ t2.left.right.left.left.left q2LRLLLL q2LRLLLR
theorem q2LRLLRL : Tree.test a2 t2.left.right.left.left.right.left = true := by decide +kernel
theorem q2LRLLRR : Tree.test a2 t2.left.right.left.left.right.right = true := by decide +kernel
theorem q2LRLLR : Tree.test a2 t2.left.right.left.left.right = true :=
  Tree.join _ t2.left.right.left.left.right q2LRLLRL q2LRLLRR
theorem q2LRLL : Tree.test a2 t2.left.right.left.left = true :=
  Tree.join _ t2.left.right.left.left q2LRLLL q2LRLLR
theorem q2LRLRLL : Tree.test a2 t2.left.right.left.right.left.left = true := by decide +kernel
theorem q2LRLRLR : Tree.test a2 t2.left.right.left.right.left.right = true := by decide +kernel
theorem q2LRLRL : Tree.test a2 t2.left.right.left.right.left = true :=
  Tree.join _ t2.left.right.left.right.left q2LRLRLL q2LRLRLR
theorem q2LRLRRL : Tree.test a2 t2.left.right.left.right.right.left = true := by decide +kernel
theorem q2LRLRRR : Tree.test a2 t2.left.right.left.right.right.right = true := by decide +kernel
theorem q2LRLRR : Tree.test a2 t2.left.right.left.right.right = true :=
  Tree.join _ t2.left.right.left.right.right q2LRLRRL q2LRLRRR
theorem q2LRLR : Tree.test a2 t2.left.right.left.right = true :=
  Tree.join _ t2.left.right.left.right q2LRLRL q2LRLRR
theorem q2LRL : Tree.test a2 t2.left.right.left = true :=
  Tree.join _ t2.left.right.left q2LRLL q2LRLR

#print axioms q2LRL

end Alias29.Integer.Recover.Load15

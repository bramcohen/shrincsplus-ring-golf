import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q1LRLLLL : Tree.test a1 t1.left.right.left.left.left.left = true := by decide +kernel
theorem q1LRLLLR : Tree.test a1 t1.left.right.left.left.left.right = true := by decide +kernel
theorem q1LRLLL : Tree.test a1 t1.left.right.left.left.left = true :=
  Tree.join _ t1.left.right.left.left.left q1LRLLLL q1LRLLLR
theorem q1LRLLRL : Tree.test a1 t1.left.right.left.left.right.left = true := by decide +kernel
theorem q1LRLLRR : Tree.test a1 t1.left.right.left.left.right.right = true := by decide +kernel
theorem q1LRLLR : Tree.test a1 t1.left.right.left.left.right = true :=
  Tree.join _ t1.left.right.left.left.right q1LRLLRL q1LRLLRR
theorem q1LRLL : Tree.test a1 t1.left.right.left.left = true :=
  Tree.join _ t1.left.right.left.left q1LRLLL q1LRLLR
theorem q1LRLRLL : Tree.test a1 t1.left.right.left.right.left.left = true := by decide +kernel
theorem q1LRLRLR : Tree.test a1 t1.left.right.left.right.left.right = true := by decide +kernel
theorem q1LRLRL : Tree.test a1 t1.left.right.left.right.left = true :=
  Tree.join _ t1.left.right.left.right.left q1LRLRLL q1LRLRLR
theorem q1LRLRRL : Tree.test a1 t1.left.right.left.right.right.left = true := by decide +kernel
theorem q1LRLRRR : Tree.test a1 t1.left.right.left.right.right.right = true := by decide +kernel
theorem q1LRLRR : Tree.test a1 t1.left.right.left.right.right = true :=
  Tree.join _ t1.left.right.left.right.right q1LRLRRL q1LRLRRR
theorem q1LRLR : Tree.test a1 t1.left.right.left.right = true :=
  Tree.join _ t1.left.right.left.right q1LRLRL q1LRLRR
theorem q1LRL : Tree.test a1 t1.left.right.left = true :=
  Tree.join _ t1.left.right.left q1LRLL q1LRLR

#print axioms q1LRL

end Alias29.Integer.Recover.Load17

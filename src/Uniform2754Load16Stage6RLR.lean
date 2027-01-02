import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6RLRLLL : Tree.test a6 t6.right.left.right.left.left.left = true := by decide +kernel
theorem q6RLRLLR : Tree.test a6 t6.right.left.right.left.left.right = true := by decide +kernel
theorem q6RLRLL : Tree.test a6 t6.right.left.right.left.left = true :=
  Tree.join _ t6.right.left.right.left.left q6RLRLLL q6RLRLLR
theorem q6RLRLRL : Tree.test a6 t6.right.left.right.left.right.left = true := by decide +kernel
theorem q6RLRLRR : Tree.test a6 t6.right.left.right.left.right.right = true := by decide +kernel
theorem q6RLRLR : Tree.test a6 t6.right.left.right.left.right = true :=
  Tree.join _ t6.right.left.right.left.right q6RLRLRL q6RLRLRR
theorem q6RLRL : Tree.test a6 t6.right.left.right.left = true :=
  Tree.join _ t6.right.left.right.left q6RLRLL q6RLRLR
theorem q6RLRRLL : Tree.test a6 t6.right.left.right.right.left.left = true := by decide +kernel
theorem q6RLRRLR : Tree.test a6 t6.right.left.right.right.left.right = true := by decide +kernel
theorem q6RLRRL : Tree.test a6 t6.right.left.right.right.left = true :=
  Tree.join _ t6.right.left.right.right.left q6RLRRLL q6RLRRLR
theorem q6RLRRRL : Tree.test a6 t6.right.left.right.right.right.left = true := by decide +kernel
theorem q6RLRRRR : Tree.test a6 t6.right.left.right.right.right.right = true := by decide +kernel
theorem q6RLRRR : Tree.test a6 t6.right.left.right.right.right = true :=
  Tree.join _ t6.right.left.right.right.right q6RLRRRL q6RLRRRR
theorem q6RLRR : Tree.test a6 t6.right.left.right.right = true :=
  Tree.join _ t6.right.left.right.right q6RLRRL q6RLRRR
theorem q6RLR : Tree.test a6 t6.right.left.right = true :=
  Tree.join _ t6.right.left.right q6RLRL q6RLRR

#print axioms q6RLR

end Alias29.Integer.Recover.Load16

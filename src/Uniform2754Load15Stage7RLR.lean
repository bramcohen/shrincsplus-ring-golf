import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7RLRLLL : Tree.test a7 t7.right.left.right.left.left.left = true := by decide +kernel
theorem q7RLRLLR : Tree.test a7 t7.right.left.right.left.left.right = true := by decide +kernel
theorem q7RLRLL : Tree.test a7 t7.right.left.right.left.left = true :=
  Tree.join _ t7.right.left.right.left.left q7RLRLLL q7RLRLLR
theorem q7RLRLRL : Tree.test a7 t7.right.left.right.left.right.left = true := by decide +kernel
theorem q7RLRLRR : Tree.test a7 t7.right.left.right.left.right.right = true := by decide +kernel
theorem q7RLRLR : Tree.test a7 t7.right.left.right.left.right = true :=
  Tree.join _ t7.right.left.right.left.right q7RLRLRL q7RLRLRR
theorem q7RLRL : Tree.test a7 t7.right.left.right.left = true :=
  Tree.join _ t7.right.left.right.left q7RLRLL q7RLRLR
theorem q7RLRRLL : Tree.test a7 t7.right.left.right.right.left.left = true := by decide +kernel
theorem q7RLRRLR : Tree.test a7 t7.right.left.right.right.left.right = true := by decide +kernel
theorem q7RLRRL : Tree.test a7 t7.right.left.right.right.left = true :=
  Tree.join _ t7.right.left.right.right.left q7RLRRLL q7RLRRLR
theorem q7RLRRRL : Tree.test a7 t7.right.left.right.right.right.left = true := by decide +kernel
theorem q7RLRRRR : Tree.test a7 t7.right.left.right.right.right.right = true := by decide +kernel
theorem q7RLRRR : Tree.test a7 t7.right.left.right.right.right = true :=
  Tree.join _ t7.right.left.right.right.right q7RLRRRL q7RLRRRR
theorem q7RLRR : Tree.test a7 t7.right.left.right.right = true :=
  Tree.join _ t7.right.left.right.right q7RLRRL q7RLRRR
theorem q7RLR : Tree.test a7 t7.right.left.right = true :=
  Tree.join _ t7.right.left.right q7RLRL q7RLRR

#print axioms q7RLR

end Alias29.Integer.Recover.Load15

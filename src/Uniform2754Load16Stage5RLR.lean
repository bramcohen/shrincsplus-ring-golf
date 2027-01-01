import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q5RLRLLL : Tree.test a5 t5.right.left.right.left.left.left = true := by decide +kernel
theorem q5RLRLLR : Tree.test a5 t5.right.left.right.left.left.right = true := by decide +kernel
theorem q5RLRLL : Tree.test a5 t5.right.left.right.left.left = true :=
  Tree.join _ t5.right.left.right.left.left q5RLRLLL q5RLRLLR
theorem q5RLRLRL : Tree.test a5 t5.right.left.right.left.right.left = true := by decide +kernel
theorem q5RLRLRR : Tree.test a5 t5.right.left.right.left.right.right = true := by decide +kernel
theorem q5RLRLR : Tree.test a5 t5.right.left.right.left.right = true :=
  Tree.join _ t5.right.left.right.left.right q5RLRLRL q5RLRLRR
theorem q5RLRL : Tree.test a5 t5.right.left.right.left = true :=
  Tree.join _ t5.right.left.right.left q5RLRLL q5RLRLR
theorem q5RLRRLL : Tree.test a5 t5.right.left.right.right.left.left = true := by decide +kernel
theorem q5RLRRLR : Tree.test a5 t5.right.left.right.right.left.right = true := by decide +kernel
theorem q5RLRRL : Tree.test a5 t5.right.left.right.right.left = true :=
  Tree.join _ t5.right.left.right.right.left q5RLRRLL q5RLRRLR
theorem q5RLRRRL : Tree.test a5 t5.right.left.right.right.right.left = true := by decide +kernel
theorem q5RLRRRR : Tree.test a5 t5.right.left.right.right.right.right = true := by decide +kernel
theorem q5RLRRR : Tree.test a5 t5.right.left.right.right.right = true :=
  Tree.join _ t5.right.left.right.right.right q5RLRRRL q5RLRRRR
theorem q5RLRR : Tree.test a5 t5.right.left.right.right = true :=
  Tree.join _ t5.right.left.right.right q5RLRRL q5RLRRR
theorem q5RLR : Tree.test a5 t5.right.left.right = true :=
  Tree.join _ t5.right.left.right q5RLRL q5RLRR

#print axioms q5RLR

end Alias29.Integer.Recover.Load16

import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q8RLRLLL : Tree.test a8 t8.right.left.right.left.left.left = true := by decide +kernel
theorem q8RLRLLR : Tree.test a8 t8.right.left.right.left.left.right = true := by decide +kernel
theorem q8RLRLL : Tree.test a8 t8.right.left.right.left.left = true :=
  Tree.join _ t8.right.left.right.left.left q8RLRLLL q8RLRLLR
theorem q8RLRLRL : Tree.test a8 t8.right.left.right.left.right.left = true := by decide +kernel
theorem q8RLRLRR : Tree.test a8 t8.right.left.right.left.right.right = true := by decide +kernel
theorem q8RLRLR : Tree.test a8 t8.right.left.right.left.right = true :=
  Tree.join _ t8.right.left.right.left.right q8RLRLRL q8RLRLRR
theorem q8RLRL : Tree.test a8 t8.right.left.right.left = true :=
  Tree.join _ t8.right.left.right.left q8RLRLL q8RLRLR
theorem q8RLRRLL : Tree.test a8 t8.right.left.right.right.left.left = true := by decide +kernel
theorem q8RLRRLR : Tree.test a8 t8.right.left.right.right.left.right = true := by decide +kernel
theorem q8RLRRL : Tree.test a8 t8.right.left.right.right.left = true :=
  Tree.join _ t8.right.left.right.right.left q8RLRRLL q8RLRRLR
theorem q8RLRRRL : Tree.test a8 t8.right.left.right.right.right.left = true := by decide +kernel
theorem q8RLRRRR : Tree.test a8 t8.right.left.right.right.right.right = true := by decide +kernel
theorem q8RLRRR : Tree.test a8 t8.right.left.right.right.right = true :=
  Tree.join _ t8.right.left.right.right.right q8RLRRRL q8RLRRRR
theorem q8RLRR : Tree.test a8 t8.right.left.right.right = true :=
  Tree.join _ t8.right.left.right.right q8RLRRL q8RLRRR
theorem q8RLR : Tree.test a8 t8.right.left.right = true :=
  Tree.join _ t8.right.left.right q8RLRL q8RLRR

#print axioms q8RLR

end Alias29.Integer.Recover.Load20

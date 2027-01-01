import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q1RLRLLL : Tree.test a1 t1.right.left.right.left.left.left = true := by decide +kernel
theorem q1RLRLLR : Tree.test a1 t1.right.left.right.left.left.right = true := by decide +kernel
theorem q1RLRLL : Tree.test a1 t1.right.left.right.left.left = true :=
  Tree.join _ t1.right.left.right.left.left q1RLRLLL q1RLRLLR
theorem q1RLRLRL : Tree.test a1 t1.right.left.right.left.right.left = true := by decide +kernel
theorem q1RLRLRR : Tree.test a1 t1.right.left.right.left.right.right = true := by decide +kernel
theorem q1RLRLR : Tree.test a1 t1.right.left.right.left.right = true :=
  Tree.join _ t1.right.left.right.left.right q1RLRLRL q1RLRLRR
theorem q1RLRL : Tree.test a1 t1.right.left.right.left = true :=
  Tree.join _ t1.right.left.right.left q1RLRLL q1RLRLR
theorem q1RLRRLL : Tree.test a1 t1.right.left.right.right.left.left = true := by decide +kernel
theorem q1RLRRLR : Tree.test a1 t1.right.left.right.right.left.right = true := by decide +kernel
theorem q1RLRRL : Tree.test a1 t1.right.left.right.right.left = true :=
  Tree.join _ t1.right.left.right.right.left q1RLRRLL q1RLRRLR
theorem q1RLRRRL : Tree.test a1 t1.right.left.right.right.right.left = true := by decide +kernel
theorem q1RLRRRR : Tree.test a1 t1.right.left.right.right.right.right = true := by decide +kernel
theorem q1RLRRR : Tree.test a1 t1.right.left.right.right.right = true :=
  Tree.join _ t1.right.left.right.right.right q1RLRRRL q1RLRRRR
theorem q1RLRR : Tree.test a1 t1.right.left.right.right = true :=
  Tree.join _ t1.right.left.right.right q1RLRRL q1RLRRR
theorem q1RLR : Tree.test a1 t1.right.left.right = true :=
  Tree.join _ t1.right.left.right q1RLRL q1RLRR

#print axioms q1RLR

end Alias29.Integer.Recover.Load20

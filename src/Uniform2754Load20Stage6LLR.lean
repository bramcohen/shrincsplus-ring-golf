import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6LLRLLL : Tree.test a6 t6.left.left.right.left.left.left = true := by decide +kernel
theorem q6LLRLLR : Tree.test a6 t6.left.left.right.left.left.right = true := by decide +kernel
theorem q6LLRLL : Tree.test a6 t6.left.left.right.left.left = true :=
  Tree.join _ t6.left.left.right.left.left q6LLRLLL q6LLRLLR
theorem q6LLRLRL : Tree.test a6 t6.left.left.right.left.right.left = true := by decide +kernel
theorem q6LLRLRR : Tree.test a6 t6.left.left.right.left.right.right = true := by decide +kernel
theorem q6LLRLR : Tree.test a6 t6.left.left.right.left.right = true :=
  Tree.join _ t6.left.left.right.left.right q6LLRLRL q6LLRLRR
theorem q6LLRL : Tree.test a6 t6.left.left.right.left = true :=
  Tree.join _ t6.left.left.right.left q6LLRLL q6LLRLR
theorem q6LLRRLL : Tree.test a6 t6.left.left.right.right.left.left = true := by decide +kernel
theorem q6LLRRLR : Tree.test a6 t6.left.left.right.right.left.right = true := by decide +kernel
theorem q6LLRRL : Tree.test a6 t6.left.left.right.right.left = true :=
  Tree.join _ t6.left.left.right.right.left q6LLRRLL q6LLRRLR
theorem q6LLRRRL : Tree.test a6 t6.left.left.right.right.right.left = true := by decide +kernel
theorem q6LLRRRR : Tree.test a6 t6.left.left.right.right.right.right = true := by decide +kernel
theorem q6LLRRR : Tree.test a6 t6.left.left.right.right.right = true :=
  Tree.join _ t6.left.left.right.right.right q6LLRRRL q6LLRRRR
theorem q6LLRR : Tree.test a6 t6.left.left.right.right = true :=
  Tree.join _ t6.left.left.right.right q6LLRRL q6LLRRR
theorem q6LLR : Tree.test a6 t6.left.left.right = true :=
  Tree.join _ t6.left.left.right q6LLRL q6LLRR

#print axioms q6LLR

end Alias29.Integer.Recover.Load20

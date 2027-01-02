import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7RRRLLL : Tree.test a7 t7.right.right.right.left.left.left = true := by decide +kernel
theorem q7RRRLLR : Tree.test a7 t7.right.right.right.left.left.right = true := by decide +kernel
theorem q7RRRLL : Tree.test a7 t7.right.right.right.left.left = true :=
  Tree.join _ t7.right.right.right.left.left q7RRRLLL q7RRRLLR
theorem q7RRRLRL : Tree.test a7 t7.right.right.right.left.right.left = true := by decide +kernel
theorem q7RRRLRR : Tree.test a7 t7.right.right.right.left.right.right = true := by decide +kernel
theorem q7RRRLR : Tree.test a7 t7.right.right.right.left.right = true :=
  Tree.join _ t7.right.right.right.left.right q7RRRLRL q7RRRLRR
theorem q7RRRL : Tree.test a7 t7.right.right.right.left = true :=
  Tree.join _ t7.right.right.right.left q7RRRLL q7RRRLR
theorem q7RRRRLL : Tree.test a7 t7.right.right.right.right.left.left = true := by decide +kernel
theorem q7RRRRLR : Tree.test a7 t7.right.right.right.right.left.right = true := by decide +kernel
theorem q7RRRRL : Tree.test a7 t7.right.right.right.right.left = true :=
  Tree.join _ t7.right.right.right.right.left q7RRRRLL q7RRRRLR
theorem q7RRRRRL : Tree.test a7 t7.right.right.right.right.right.left = true := by decide +kernel
theorem q7RRRRRR : Tree.test a7 t7.right.right.right.right.right.right = true := by decide +kernel
theorem q7RRRRR : Tree.test a7 t7.right.right.right.right.right = true :=
  Tree.join _ t7.right.right.right.right.right q7RRRRRL q7RRRRRR
theorem q7RRRR : Tree.test a7 t7.right.right.right.right = true :=
  Tree.join _ t7.right.right.right.right q7RRRRL q7RRRRR
theorem q7RRR : Tree.test a7 t7.right.right.right = true :=
  Tree.join _ t7.right.right.right q7RRRL q7RRRR

#print axioms q7RRR

end Alias29.Integer.Recover.Load20

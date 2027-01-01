import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6RRRLLL : Tree.test a6 t6.right.right.right.left.left.left = true := by decide +kernel
theorem q6RRRLLR : Tree.test a6 t6.right.right.right.left.left.right = true := by decide +kernel
theorem q6RRRLL : Tree.test a6 t6.right.right.right.left.left = true :=
  Tree.join _ t6.right.right.right.left.left q6RRRLLL q6RRRLLR
theorem q6RRRLRL : Tree.test a6 t6.right.right.right.left.right.left = true := by decide +kernel
theorem q6RRRLRR : Tree.test a6 t6.right.right.right.left.right.right = true := by decide +kernel
theorem q6RRRLR : Tree.test a6 t6.right.right.right.left.right = true :=
  Tree.join _ t6.right.right.right.left.right q6RRRLRL q6RRRLRR
theorem q6RRRL : Tree.test a6 t6.right.right.right.left = true :=
  Tree.join _ t6.right.right.right.left q6RRRLL q6RRRLR
theorem q6RRRRLL : Tree.test a6 t6.right.right.right.right.left.left = true := by decide +kernel
theorem q6RRRRLR : Tree.test a6 t6.right.right.right.right.left.right = true := by decide +kernel
theorem q6RRRRL : Tree.test a6 t6.right.right.right.right.left = true :=
  Tree.join _ t6.right.right.right.right.left q6RRRRLL q6RRRRLR
theorem q6RRRRRL : Tree.test a6 t6.right.right.right.right.right.left = true := by decide +kernel
theorem q6RRRRRR : Tree.test a6 t6.right.right.right.right.right.right = true := by decide +kernel
theorem q6RRRRR : Tree.test a6 t6.right.right.right.right.right = true :=
  Tree.join _ t6.right.right.right.right.right q6RRRRRL q6RRRRRR
theorem q6RRRR : Tree.test a6 t6.right.right.right.right = true :=
  Tree.join _ t6.right.right.right.right q6RRRRL q6RRRRR
theorem q6RRR : Tree.test a6 t6.right.right.right = true :=
  Tree.join _ t6.right.right.right q6RRRL q6RRRR

#print axioms q6RRR

end Alias29.Integer.Recover.Load16

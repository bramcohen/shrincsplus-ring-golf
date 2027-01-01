import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6LRRLLL : Tree.test a6 t6.left.right.right.left.left.left = true := by decide +kernel
theorem q6LRRLLR : Tree.test a6 t6.left.right.right.left.left.right = true := by decide +kernel
theorem q6LRRLL : Tree.test a6 t6.left.right.right.left.left = true :=
  Tree.join _ t6.left.right.right.left.left q6LRRLLL q6LRRLLR
theorem q6LRRLRL : Tree.test a6 t6.left.right.right.left.right.left = true := by decide +kernel
theorem q6LRRLRR : Tree.test a6 t6.left.right.right.left.right.right = true := by decide +kernel
theorem q6LRRLR : Tree.test a6 t6.left.right.right.left.right = true :=
  Tree.join _ t6.left.right.right.left.right q6LRRLRL q6LRRLRR
theorem q6LRRL : Tree.test a6 t6.left.right.right.left = true :=
  Tree.join _ t6.left.right.right.left q6LRRLL q6LRRLR
theorem q6LRRRLL : Tree.test a6 t6.left.right.right.right.left.left = true := by decide +kernel
theorem q6LRRRLR : Tree.test a6 t6.left.right.right.right.left.right = true := by decide +kernel
theorem q6LRRRL : Tree.test a6 t6.left.right.right.right.left = true :=
  Tree.join _ t6.left.right.right.right.left q6LRRRLL q6LRRRLR
theorem q6LRRRRL : Tree.test a6 t6.left.right.right.right.right.left = true := by decide +kernel
theorem q6LRRRRR : Tree.test a6 t6.left.right.right.right.right.right = true := by decide +kernel
theorem q6LRRRR : Tree.test a6 t6.left.right.right.right.right = true :=
  Tree.join _ t6.left.right.right.right.right q6LRRRRL q6LRRRRR
theorem q6LRRR : Tree.test a6 t6.left.right.right.right = true :=
  Tree.join _ t6.left.right.right.right q6LRRRL q6LRRRR
theorem q6LRR : Tree.test a6 t6.left.right.right = true :=
  Tree.join _ t6.left.right.right q6LRRL q6LRRR

#print axioms q6LRR

end Alias29.Integer.Recover.Load18

import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q8LRRLLL : Tree.test a8 t8.left.right.right.left.left.left = true := by decide +kernel
theorem q8LRRLLR : Tree.test a8 t8.left.right.right.left.left.right = true := by decide +kernel
theorem q8LRRLL : Tree.test a8 t8.left.right.right.left.left = true :=
  Tree.join _ t8.left.right.right.left.left q8LRRLLL q8LRRLLR
theorem q8LRRLRL : Tree.test a8 t8.left.right.right.left.right.left = true := by decide +kernel
theorem q8LRRLRR : Tree.test a8 t8.left.right.right.left.right.right = true := by decide +kernel
theorem q8LRRLR : Tree.test a8 t8.left.right.right.left.right = true :=
  Tree.join _ t8.left.right.right.left.right q8LRRLRL q8LRRLRR
theorem q8LRRL : Tree.test a8 t8.left.right.right.left = true :=
  Tree.join _ t8.left.right.right.left q8LRRLL q8LRRLR
theorem q8LRRRLL : Tree.test a8 t8.left.right.right.right.left.left = true := by decide +kernel
theorem q8LRRRLR : Tree.test a8 t8.left.right.right.right.left.right = true := by decide +kernel
theorem q8LRRRL : Tree.test a8 t8.left.right.right.right.left = true :=
  Tree.join _ t8.left.right.right.right.left q8LRRRLL q8LRRRLR
theorem q8LRRRRL : Tree.test a8 t8.left.right.right.right.right.left = true := by decide +kernel
theorem q8LRRRRR : Tree.test a8 t8.left.right.right.right.right.right = true := by decide +kernel
theorem q8LRRRR : Tree.test a8 t8.left.right.right.right.right = true :=
  Tree.join _ t8.left.right.right.right.right q8LRRRRL q8LRRRRR
theorem q8LRRR : Tree.test a8 t8.left.right.right.right = true :=
  Tree.join _ t8.left.right.right.right q8LRRRL q8LRRRR
theorem q8LRR : Tree.test a8 t8.left.right.right = true :=
  Tree.join _ t8.left.right.right q8LRRL q8LRRR

#print axioms q8LRR

end Alias29.Integer.Recover.Load16

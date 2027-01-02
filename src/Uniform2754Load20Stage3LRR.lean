import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q3LRRLLL : Tree.test a3 t3.left.right.right.left.left.left = true := by decide +kernel
theorem q3LRRLLR : Tree.test a3 t3.left.right.right.left.left.right = true := by decide +kernel
theorem q3LRRLL : Tree.test a3 t3.left.right.right.left.left = true :=
  Tree.join _ t3.left.right.right.left.left q3LRRLLL q3LRRLLR
theorem q3LRRLRL : Tree.test a3 t3.left.right.right.left.right.left = true := by decide +kernel
theorem q3LRRLRR : Tree.test a3 t3.left.right.right.left.right.right = true := by decide +kernel
theorem q3LRRLR : Tree.test a3 t3.left.right.right.left.right = true :=
  Tree.join _ t3.left.right.right.left.right q3LRRLRL q3LRRLRR
theorem q3LRRL : Tree.test a3 t3.left.right.right.left = true :=
  Tree.join _ t3.left.right.right.left q3LRRLL q3LRRLR
theorem q3LRRRLL : Tree.test a3 t3.left.right.right.right.left.left = true := by decide +kernel
theorem q3LRRRLR : Tree.test a3 t3.left.right.right.right.left.right = true := by decide +kernel
theorem q3LRRRL : Tree.test a3 t3.left.right.right.right.left = true :=
  Tree.join _ t3.left.right.right.right.left q3LRRRLL q3LRRRLR
theorem q3LRRRRL : Tree.test a3 t3.left.right.right.right.right.left = true := by decide +kernel
theorem q3LRRRRR : Tree.test a3 t3.left.right.right.right.right.right = true := by decide +kernel
theorem q3LRRRR : Tree.test a3 t3.left.right.right.right.right = true :=
  Tree.join _ t3.left.right.right.right.right q3LRRRRL q3LRRRRR
theorem q3LRRR : Tree.test a3 t3.left.right.right.right = true :=
  Tree.join _ t3.left.right.right.right q3LRRRL q3LRRRR
theorem q3LRR : Tree.test a3 t3.left.right.right = true :=
  Tree.join _ t3.left.right.right q3LRRL q3LRRR

#print axioms q3LRR

end Alias29.Integer.Recover.Load20

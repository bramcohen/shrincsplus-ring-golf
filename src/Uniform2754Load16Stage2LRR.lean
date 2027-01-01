import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q2LRRLLL : Tree.test a2 t2.left.right.right.left.left.left = true := by decide +kernel
theorem q2LRRLLR : Tree.test a2 t2.left.right.right.left.left.right = true := by decide +kernel
theorem q2LRRLL : Tree.test a2 t2.left.right.right.left.left = true :=
  Tree.join _ t2.left.right.right.left.left q2LRRLLL q2LRRLLR
theorem q2LRRLRL : Tree.test a2 t2.left.right.right.left.right.left = true := by decide +kernel
theorem q2LRRLRR : Tree.test a2 t2.left.right.right.left.right.right = true := by decide +kernel
theorem q2LRRLR : Tree.test a2 t2.left.right.right.left.right = true :=
  Tree.join _ t2.left.right.right.left.right q2LRRLRL q2LRRLRR
theorem q2LRRL : Tree.test a2 t2.left.right.right.left = true :=
  Tree.join _ t2.left.right.right.left q2LRRLL q2LRRLR
theorem q2LRRRLL : Tree.test a2 t2.left.right.right.right.left.left = true := by decide +kernel
theorem q2LRRRLR : Tree.test a2 t2.left.right.right.right.left.right = true := by decide +kernel
theorem q2LRRRL : Tree.test a2 t2.left.right.right.right.left = true :=
  Tree.join _ t2.left.right.right.right.left q2LRRRLL q2LRRRLR
theorem q2LRRRRL : Tree.test a2 t2.left.right.right.right.right.left = true := by decide +kernel
theorem q2LRRRRR : Tree.test a2 t2.left.right.right.right.right.right = true := by decide +kernel
theorem q2LRRRR : Tree.test a2 t2.left.right.right.right.right = true :=
  Tree.join _ t2.left.right.right.right.right q2LRRRRL q2LRRRRR
theorem q2LRRR : Tree.test a2 t2.left.right.right.right = true :=
  Tree.join _ t2.left.right.right.right q2LRRRL q2LRRRR
theorem q2LRR : Tree.test a2 t2.left.right.right = true :=
  Tree.join _ t2.left.right.right q2LRRL q2LRRR

#print axioms q2LRR

end Alias29.Integer.Recover.Load16

import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q1LRRLLL : Tree.test a1 t1.left.right.right.left.left.left = true := by decide +kernel
theorem q1LRRLLR : Tree.test a1 t1.left.right.right.left.left.right = true := by decide +kernel
theorem q1LRRLL : Tree.test a1 t1.left.right.right.left.left = true :=
  Tree.join _ t1.left.right.right.left.left q1LRRLLL q1LRRLLR
theorem q1LRRLRL : Tree.test a1 t1.left.right.right.left.right.left = true := by decide +kernel
theorem q1LRRLRR : Tree.test a1 t1.left.right.right.left.right.right = true := by decide +kernel
theorem q1LRRLR : Tree.test a1 t1.left.right.right.left.right = true :=
  Tree.join _ t1.left.right.right.left.right q1LRRLRL q1LRRLRR
theorem q1LRRL : Tree.test a1 t1.left.right.right.left = true :=
  Tree.join _ t1.left.right.right.left q1LRRLL q1LRRLR
theorem q1LRRRLL : Tree.test a1 t1.left.right.right.right.left.left = true := by decide +kernel
theorem q1LRRRLR : Tree.test a1 t1.left.right.right.right.left.right = true := by decide +kernel
theorem q1LRRRL : Tree.test a1 t1.left.right.right.right.left = true :=
  Tree.join _ t1.left.right.right.right.left q1LRRRLL q1LRRRLR
theorem q1LRRRRL : Tree.test a1 t1.left.right.right.right.right.left = true := by decide +kernel
theorem q1LRRRRR : Tree.test a1 t1.left.right.right.right.right.right = true := by decide +kernel
theorem q1LRRRR : Tree.test a1 t1.left.right.right.right.right = true :=
  Tree.join _ t1.left.right.right.right.right q1LRRRRL q1LRRRRR
theorem q1LRRR : Tree.test a1 t1.left.right.right.right = true :=
  Tree.join _ t1.left.right.right.right q1LRRRL q1LRRRR
theorem q1LRR : Tree.test a1 t1.left.right.right = true :=
  Tree.join _ t1.left.right.right q1LRRL q1LRRR

#print axioms q1LRR

end Alias29.Integer.Recover.Load21

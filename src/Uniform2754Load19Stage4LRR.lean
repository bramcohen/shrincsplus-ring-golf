import Uniform2754Load19Defs
noncomputable section
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4LRRLLL : Tree.test a4 t4.left.right.right.left.left.left = true := by decide +kernel
theorem q4LRRLLR : Tree.test a4 t4.left.right.right.left.left.right = true := by decide +kernel
theorem q4LRRLL : Tree.test a4 t4.left.right.right.left.left = true :=
  Tree.join _ t4.left.right.right.left.left q4LRRLLL q4LRRLLR
theorem q4LRRLRL : Tree.test a4 t4.left.right.right.left.right.left = true := by decide +kernel
theorem q4LRRLRR : Tree.test a4 t4.left.right.right.left.right.right = true := by decide +kernel
theorem q4LRRLR : Tree.test a4 t4.left.right.right.left.right = true :=
  Tree.join _ t4.left.right.right.left.right q4LRRLRL q4LRRLRR
theorem q4LRRL : Tree.test a4 t4.left.right.right.left = true :=
  Tree.join _ t4.left.right.right.left q4LRRLL q4LRRLR
theorem q4LRRRLL : Tree.test a4 t4.left.right.right.right.left.left = true := by decide +kernel
theorem q4LRRRLR : Tree.test a4 t4.left.right.right.right.left.right = true := by decide +kernel
theorem q4LRRRL : Tree.test a4 t4.left.right.right.right.left = true :=
  Tree.join _ t4.left.right.right.right.left q4LRRRLL q4LRRRLR
theorem q4LRRRRL : Tree.test a4 t4.left.right.right.right.right.left = true := by decide +kernel
theorem q4LRRRRR : Tree.test a4 t4.left.right.right.right.right.right = true := by decide +kernel
theorem q4LRRRR : Tree.test a4 t4.left.right.right.right.right = true :=
  Tree.join _ t4.left.right.right.right.right q4LRRRRL q4LRRRRR
theorem q4LRRR : Tree.test a4 t4.left.right.right.right = true :=
  Tree.join _ t4.left.right.right.right q4LRRRL q4LRRRR
theorem q4LRR : Tree.test a4 t4.left.right.right = true :=
  Tree.join _ t4.left.right.right q4LRRL q4LRRR

#print axioms q4LRR

end Alias29.Integer.Recover.Load19

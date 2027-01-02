import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q5LRRLLL : Tree.test a5 t5.left.right.right.left.left.left = true := by decide +kernel
theorem q5LRRLLR : Tree.test a5 t5.left.right.right.left.left.right = true := by decide +kernel
theorem q5LRRLL : Tree.test a5 t5.left.right.right.left.left = true :=
  Tree.join _ t5.left.right.right.left.left q5LRRLLL q5LRRLLR
theorem q5LRRLRL : Tree.test a5 t5.left.right.right.left.right.left = true := by decide +kernel
theorem q5LRRLRR : Tree.test a5 t5.left.right.right.left.right.right = true := by decide +kernel
theorem q5LRRLR : Tree.test a5 t5.left.right.right.left.right = true :=
  Tree.join _ t5.left.right.right.left.right q5LRRLRL q5LRRLRR
theorem q5LRRL : Tree.test a5 t5.left.right.right.left = true :=
  Tree.join _ t5.left.right.right.left q5LRRLL q5LRRLR
theorem q5LRRRLL : Tree.test a5 t5.left.right.right.right.left.left = true := by decide +kernel
theorem q5LRRRLR : Tree.test a5 t5.left.right.right.right.left.right = true := by decide +kernel
theorem q5LRRRL : Tree.test a5 t5.left.right.right.right.left = true :=
  Tree.join _ t5.left.right.right.right.left q5LRRRLL q5LRRRLR
theorem q5LRRRRL : Tree.test a5 t5.left.right.right.right.right.left = true := by decide +kernel
theorem q5LRRRRR : Tree.test a5 t5.left.right.right.right.right.right = true := by decide +kernel
theorem q5LRRRR : Tree.test a5 t5.left.right.right.right.right = true :=
  Tree.join _ t5.left.right.right.right.right q5LRRRRL q5LRRRRR
theorem q5LRRR : Tree.test a5 t5.left.right.right.right = true :=
  Tree.join _ t5.left.right.right.right q5LRRRL q5LRRRR
theorem q5LRR : Tree.test a5 t5.left.right.right = true :=
  Tree.join _ t5.left.right.right q5LRRL q5LRRR

#print axioms q5LRR

end Alias29.Integer.Recover.Load15

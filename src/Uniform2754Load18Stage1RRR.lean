import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q1RRRLLL : Tree.test a1 t1.right.right.right.left.left.left = true := by decide +kernel
theorem q1RRRLLR : Tree.test a1 t1.right.right.right.left.left.right = true := by decide +kernel
theorem q1RRRLL : Tree.test a1 t1.right.right.right.left.left = true :=
  Tree.join _ t1.right.right.right.left.left q1RRRLLL q1RRRLLR
theorem q1RRRLRL : Tree.test a1 t1.right.right.right.left.right.left = true := by decide +kernel
theorem q1RRRLRR : Tree.test a1 t1.right.right.right.left.right.right = true := by decide +kernel
theorem q1RRRLR : Tree.test a1 t1.right.right.right.left.right = true :=
  Tree.join _ t1.right.right.right.left.right q1RRRLRL q1RRRLRR
theorem q1RRRL : Tree.test a1 t1.right.right.right.left = true :=
  Tree.join _ t1.right.right.right.left q1RRRLL q1RRRLR
theorem q1RRRRLL : Tree.test a1 t1.right.right.right.right.left.left = true := by decide +kernel
theorem q1RRRRLR : Tree.test a1 t1.right.right.right.right.left.right = true := by decide +kernel
theorem q1RRRRL : Tree.test a1 t1.right.right.right.right.left = true :=
  Tree.join _ t1.right.right.right.right.left q1RRRRLL q1RRRRLR
theorem q1RRRRRL : Tree.test a1 t1.right.right.right.right.right.left = true := by decide +kernel
theorem q1RRRRRR : Tree.test a1 t1.right.right.right.right.right.right = true := by decide +kernel
theorem q1RRRRR : Tree.test a1 t1.right.right.right.right.right = true :=
  Tree.join _ t1.right.right.right.right.right q1RRRRRL q1RRRRRR
theorem q1RRRR : Tree.test a1 t1.right.right.right.right = true :=
  Tree.join _ t1.right.right.right.right q1RRRRL q1RRRRR
theorem q1RRR : Tree.test a1 t1.right.right.right = true :=
  Tree.join _ t1.right.right.right q1RRRL q1RRRR

#print axioms q1RRR

end Alias29.Integer.Recover.Load18

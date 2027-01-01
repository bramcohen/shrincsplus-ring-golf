import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4RRRLLL : Tree.test a4 t4.right.right.right.left.left.left = true := by decide +kernel
theorem q4RRRLLR : Tree.test a4 t4.right.right.right.left.left.right = true := by decide +kernel
theorem q4RRRLL : Tree.test a4 t4.right.right.right.left.left = true :=
  Tree.join _ t4.right.right.right.left.left q4RRRLLL q4RRRLLR
theorem q4RRRLRL : Tree.test a4 t4.right.right.right.left.right.left = true := by decide +kernel
theorem q4RRRLRR : Tree.test a4 t4.right.right.right.left.right.right = true := by decide +kernel
theorem q4RRRLR : Tree.test a4 t4.right.right.right.left.right = true :=
  Tree.join _ t4.right.right.right.left.right q4RRRLRL q4RRRLRR
theorem q4RRRL : Tree.test a4 t4.right.right.right.left = true :=
  Tree.join _ t4.right.right.right.left q4RRRLL q4RRRLR
theorem q4RRRRLL : Tree.test a4 t4.right.right.right.right.left.left = true := by decide +kernel
theorem q4RRRRLR : Tree.test a4 t4.right.right.right.right.left.right = true := by decide +kernel
theorem q4RRRRL : Tree.test a4 t4.right.right.right.right.left = true :=
  Tree.join _ t4.right.right.right.right.left q4RRRRLL q4RRRRLR
theorem q4RRRRRL : Tree.test a4 t4.right.right.right.right.right.left = true := by decide +kernel
theorem q4RRRRRR : Tree.test a4 t4.right.right.right.right.right.right = true := by decide +kernel
theorem q4RRRRR : Tree.test a4 t4.right.right.right.right.right = true :=
  Tree.join _ t4.right.right.right.right.right q4RRRRRL q4RRRRRR
theorem q4RRRR : Tree.test a4 t4.right.right.right.right = true :=
  Tree.join _ t4.right.right.right.right q4RRRRL q4RRRRR
theorem q4RRR : Tree.test a4 t4.right.right.right = true :=
  Tree.join _ t4.right.right.right q4RRRL q4RRRR

#print axioms q4RRR

end Alias29.Integer.Recover.Load16

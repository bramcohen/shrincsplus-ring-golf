import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q1RRLLLL : Tree.test a1 t1.right.right.left.left.left.left = true := by decide +kernel
theorem q1RRLLLR : Tree.test a1 t1.right.right.left.left.left.right = true := by decide +kernel
theorem q1RRLLL : Tree.test a1 t1.right.right.left.left.left = true :=
  Tree.join _ t1.right.right.left.left.left q1RRLLLL q1RRLLLR
theorem q1RRLLRL : Tree.test a1 t1.right.right.left.left.right.left = true := by decide +kernel
theorem q1RRLLRR : Tree.test a1 t1.right.right.left.left.right.right = true := by decide +kernel
theorem q1RRLLR : Tree.test a1 t1.right.right.left.left.right = true :=
  Tree.join _ t1.right.right.left.left.right q1RRLLRL q1RRLLRR
theorem q1RRLL : Tree.test a1 t1.right.right.left.left = true :=
  Tree.join _ t1.right.right.left.left q1RRLLL q1RRLLR
theorem q1RRLRLL : Tree.test a1 t1.right.right.left.right.left.left = true := by decide +kernel
theorem q1RRLRLR : Tree.test a1 t1.right.right.left.right.left.right = true := by decide +kernel
theorem q1RRLRL : Tree.test a1 t1.right.right.left.right.left = true :=
  Tree.join _ t1.right.right.left.right.left q1RRLRLL q1RRLRLR
theorem q1RRLRRL : Tree.test a1 t1.right.right.left.right.right.left = true := by decide +kernel
theorem q1RRLRRR : Tree.test a1 t1.right.right.left.right.right.right = true := by decide +kernel
theorem q1RRLRR : Tree.test a1 t1.right.right.left.right.right = true :=
  Tree.join _ t1.right.right.left.right.right q1RRLRRL q1RRLRRR
theorem q1RRLR : Tree.test a1 t1.right.right.left.right = true :=
  Tree.join _ t1.right.right.left.right q1RRLRL q1RRLRR
theorem q1RRL : Tree.test a1 t1.right.right.left = true :=
  Tree.join _ t1.right.right.left q1RRLL q1RRLR

#print axioms q1RRL

end Alias29.Integer.Recover.Load21

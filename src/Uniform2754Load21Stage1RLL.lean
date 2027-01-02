import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q1RLLLLL : Tree.test a1 t1.right.left.left.left.left.left = true := by decide +kernel
theorem q1RLLLLR : Tree.test a1 t1.right.left.left.left.left.right = true := by decide +kernel
theorem q1RLLLL : Tree.test a1 t1.right.left.left.left.left = true :=
  Tree.join _ t1.right.left.left.left.left q1RLLLLL q1RLLLLR
theorem q1RLLLRL : Tree.test a1 t1.right.left.left.left.right.left = true := by decide +kernel
theorem q1RLLLRR : Tree.test a1 t1.right.left.left.left.right.right = true := by decide +kernel
theorem q1RLLLR : Tree.test a1 t1.right.left.left.left.right = true :=
  Tree.join _ t1.right.left.left.left.right q1RLLLRL q1RLLLRR
theorem q1RLLL : Tree.test a1 t1.right.left.left.left = true :=
  Tree.join _ t1.right.left.left.left q1RLLLL q1RLLLR
theorem q1RLLRLL : Tree.test a1 t1.right.left.left.right.left.left = true := by decide +kernel
theorem q1RLLRLR : Tree.test a1 t1.right.left.left.right.left.right = true := by decide +kernel
theorem q1RLLRL : Tree.test a1 t1.right.left.left.right.left = true :=
  Tree.join _ t1.right.left.left.right.left q1RLLRLL q1RLLRLR
theorem q1RLLRRL : Tree.test a1 t1.right.left.left.right.right.left = true := by decide +kernel
theorem q1RLLRRR : Tree.test a1 t1.right.left.left.right.right.right = true := by decide +kernel
theorem q1RLLRR : Tree.test a1 t1.right.left.left.right.right = true :=
  Tree.join _ t1.right.left.left.right.right q1RLLRRL q1RLLRRR
theorem q1RLLR : Tree.test a1 t1.right.left.left.right = true :=
  Tree.join _ t1.right.left.left.right q1RLLRL q1RLLRR
theorem q1RLL : Tree.test a1 t1.right.left.left = true :=
  Tree.join _ t1.right.left.left q1RLLL q1RLLR

#print axioms q1RLL

end Alias29.Integer.Recover.Load21

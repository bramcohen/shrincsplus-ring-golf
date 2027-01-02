import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q2RLLLLL : Tree.test a2 t2.right.left.left.left.left.left = true := by decide +kernel
theorem q2RLLLLR : Tree.test a2 t2.right.left.left.left.left.right = true := by decide +kernel
theorem q2RLLLL : Tree.test a2 t2.right.left.left.left.left = true :=
  Tree.join _ t2.right.left.left.left.left q2RLLLLL q2RLLLLR
theorem q2RLLLRL : Tree.test a2 t2.right.left.left.left.right.left = true := by decide +kernel
theorem q2RLLLRR : Tree.test a2 t2.right.left.left.left.right.right = true := by decide +kernel
theorem q2RLLLR : Tree.test a2 t2.right.left.left.left.right = true :=
  Tree.join _ t2.right.left.left.left.right q2RLLLRL q2RLLLRR
theorem q2RLLL : Tree.test a2 t2.right.left.left.left = true :=
  Tree.join _ t2.right.left.left.left q2RLLLL q2RLLLR
theorem q2RLLRLL : Tree.test a2 t2.right.left.left.right.left.left = true := by decide +kernel
theorem q2RLLRLR : Tree.test a2 t2.right.left.left.right.left.right = true := by decide +kernel
theorem q2RLLRL : Tree.test a2 t2.right.left.left.right.left = true :=
  Tree.join _ t2.right.left.left.right.left q2RLLRLL q2RLLRLR
theorem q2RLLRRL : Tree.test a2 t2.right.left.left.right.right.left = true := by decide +kernel
theorem q2RLLRRR : Tree.test a2 t2.right.left.left.right.right.right = true := by decide +kernel
theorem q2RLLRR : Tree.test a2 t2.right.left.left.right.right = true :=
  Tree.join _ t2.right.left.left.right.right q2RLLRRL q2RLLRRR
theorem q2RLLR : Tree.test a2 t2.right.left.left.right = true :=
  Tree.join _ t2.right.left.left.right q2RLLRL q2RLLRR
theorem q2RLL : Tree.test a2 t2.right.left.left = true :=
  Tree.join _ t2.right.left.left q2RLLL q2RLLR

#print axioms q2RLL

end Alias29.Integer.Recover.Load21

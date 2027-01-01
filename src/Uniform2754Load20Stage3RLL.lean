import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q3RLLLLL : Tree.test a3 t3.right.left.left.left.left.left = true := by decide +kernel
theorem q3RLLLLR : Tree.test a3 t3.right.left.left.left.left.right = true := by decide +kernel
theorem q3RLLLL : Tree.test a3 t3.right.left.left.left.left = true :=
  Tree.join _ t3.right.left.left.left.left q3RLLLLL q3RLLLLR
theorem q3RLLLRL : Tree.test a3 t3.right.left.left.left.right.left = true := by decide +kernel
theorem q3RLLLRR : Tree.test a3 t3.right.left.left.left.right.right = true := by decide +kernel
theorem q3RLLLR : Tree.test a3 t3.right.left.left.left.right = true :=
  Tree.join _ t3.right.left.left.left.right q3RLLLRL q3RLLLRR
theorem q3RLLL : Tree.test a3 t3.right.left.left.left = true :=
  Tree.join _ t3.right.left.left.left q3RLLLL q3RLLLR
theorem q3RLLRLL : Tree.test a3 t3.right.left.left.right.left.left = true := by decide +kernel
theorem q3RLLRLR : Tree.test a3 t3.right.left.left.right.left.right = true := by decide +kernel
theorem q3RLLRL : Tree.test a3 t3.right.left.left.right.left = true :=
  Tree.join _ t3.right.left.left.right.left q3RLLRLL q3RLLRLR
theorem q3RLLRRL : Tree.test a3 t3.right.left.left.right.right.left = true := by decide +kernel
theorem q3RLLRRR : Tree.test a3 t3.right.left.left.right.right.right = true := by decide +kernel
theorem q3RLLRR : Tree.test a3 t3.right.left.left.right.right = true :=
  Tree.join _ t3.right.left.left.right.right q3RLLRRL q3RLLRRR
theorem q3RLLR : Tree.test a3 t3.right.left.left.right = true :=
  Tree.join _ t3.right.left.left.right q3RLLRL q3RLLRR
theorem q3RLL : Tree.test a3 t3.right.left.left = true :=
  Tree.join _ t3.right.left.left q3RLLL q3RLLR

#print axioms q3RLL

end Alias29.Integer.Recover.Load20

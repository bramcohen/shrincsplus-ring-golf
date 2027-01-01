import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q5RRLLLL : Tree.test a5 t5.right.right.left.left.left.left = true := by decide +kernel
theorem q5RRLLLR : Tree.test a5 t5.right.right.left.left.left.right = true := by decide +kernel
theorem q5RRLLL : Tree.test a5 t5.right.right.left.left.left = true :=
  Tree.join _ t5.right.right.left.left.left q5RRLLLL q5RRLLLR
theorem q5RRLLRL : Tree.test a5 t5.right.right.left.left.right.left = true := by decide +kernel
theorem q5RRLLRR : Tree.test a5 t5.right.right.left.left.right.right = true := by decide +kernel
theorem q5RRLLR : Tree.test a5 t5.right.right.left.left.right = true :=
  Tree.join _ t5.right.right.left.left.right q5RRLLRL q5RRLLRR
theorem q5RRLL : Tree.test a5 t5.right.right.left.left = true :=
  Tree.join _ t5.right.right.left.left q5RRLLL q5RRLLR
theorem q5RRLRLL : Tree.test a5 t5.right.right.left.right.left.left = true := by decide +kernel
theorem q5RRLRLR : Tree.test a5 t5.right.right.left.right.left.right = true := by decide +kernel
theorem q5RRLRL : Tree.test a5 t5.right.right.left.right.left = true :=
  Tree.join _ t5.right.right.left.right.left q5RRLRLL q5RRLRLR
theorem q5RRLRRL : Tree.test a5 t5.right.right.left.right.right.left = true := by decide +kernel
theorem q5RRLRRR : Tree.test a5 t5.right.right.left.right.right.right = true := by decide +kernel
theorem q5RRLRR : Tree.test a5 t5.right.right.left.right.right = true :=
  Tree.join _ t5.right.right.left.right.right q5RRLRRL q5RRLRRR
theorem q5RRLR : Tree.test a5 t5.right.right.left.right = true :=
  Tree.join _ t5.right.right.left.right q5RRLRL q5RRLRR
theorem q5RRL : Tree.test a5 t5.right.right.left = true :=
  Tree.join _ t5.right.right.left q5RRLL q5RRLR

#print axioms q5RRL

end Alias29.Integer.Recover.Load20

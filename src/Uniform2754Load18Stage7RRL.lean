import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7RRLLLL : Tree.test a7 t7.right.right.left.left.left.left = true := by decide +kernel
theorem q7RRLLLR : Tree.test a7 t7.right.right.left.left.left.right = true := by decide +kernel
theorem q7RRLLL : Tree.test a7 t7.right.right.left.left.left = true :=
  Tree.join _ t7.right.right.left.left.left q7RRLLLL q7RRLLLR
theorem q7RRLLRL : Tree.test a7 t7.right.right.left.left.right.left = true := by decide +kernel
theorem q7RRLLRR : Tree.test a7 t7.right.right.left.left.right.right = true := by decide +kernel
theorem q7RRLLR : Tree.test a7 t7.right.right.left.left.right = true :=
  Tree.join _ t7.right.right.left.left.right q7RRLLRL q7RRLLRR
theorem q7RRLL : Tree.test a7 t7.right.right.left.left = true :=
  Tree.join _ t7.right.right.left.left q7RRLLL q7RRLLR
theorem q7RRLRLL : Tree.test a7 t7.right.right.left.right.left.left = true := by decide +kernel
theorem q7RRLRLR : Tree.test a7 t7.right.right.left.right.left.right = true := by decide +kernel
theorem q7RRLRL : Tree.test a7 t7.right.right.left.right.left = true :=
  Tree.join _ t7.right.right.left.right.left q7RRLRLL q7RRLRLR
theorem q7RRLRRL : Tree.test a7 t7.right.right.left.right.right.left = true := by decide +kernel
theorem q7RRLRRR : Tree.test a7 t7.right.right.left.right.right.right = true := by decide +kernel
theorem q7RRLRR : Tree.test a7 t7.right.right.left.right.right = true :=
  Tree.join _ t7.right.right.left.right.right q7RRLRRL q7RRLRRR
theorem q7RRLR : Tree.test a7 t7.right.right.left.right = true :=
  Tree.join _ t7.right.right.left.right q7RRLRL q7RRLRR
theorem q7RRL : Tree.test a7 t7.right.right.left = true :=
  Tree.join _ t7.right.right.left q7RRLL q7RRLR

#print axioms q7RRL

end Alias29.Integer.Recover.Load18

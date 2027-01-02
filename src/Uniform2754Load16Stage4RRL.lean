import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4RRLLLL : Tree.test a4 t4.right.right.left.left.left.left = true := by decide +kernel
theorem q4RRLLLR : Tree.test a4 t4.right.right.left.left.left.right = true := by decide +kernel
theorem q4RRLLL : Tree.test a4 t4.right.right.left.left.left = true :=
  Tree.join _ t4.right.right.left.left.left q4RRLLLL q4RRLLLR
theorem q4RRLLRL : Tree.test a4 t4.right.right.left.left.right.left = true := by decide +kernel
theorem q4RRLLRR : Tree.test a4 t4.right.right.left.left.right.right = true := by decide +kernel
theorem q4RRLLR : Tree.test a4 t4.right.right.left.left.right = true :=
  Tree.join _ t4.right.right.left.left.right q4RRLLRL q4RRLLRR
theorem q4RRLL : Tree.test a4 t4.right.right.left.left = true :=
  Tree.join _ t4.right.right.left.left q4RRLLL q4RRLLR
theorem q4RRLRLL : Tree.test a4 t4.right.right.left.right.left.left = true := by decide +kernel
theorem q4RRLRLR : Tree.test a4 t4.right.right.left.right.left.right = true := by decide +kernel
theorem q4RRLRL : Tree.test a4 t4.right.right.left.right.left = true :=
  Tree.join _ t4.right.right.left.right.left q4RRLRLL q4RRLRLR
theorem q4RRLRRL : Tree.test a4 t4.right.right.left.right.right.left = true := by decide +kernel
theorem q4RRLRRR : Tree.test a4 t4.right.right.left.right.right.right = true := by decide +kernel
theorem q4RRLRR : Tree.test a4 t4.right.right.left.right.right = true :=
  Tree.join _ t4.right.right.left.right.right q4RRLRRL q4RRLRRR
theorem q4RRLR : Tree.test a4 t4.right.right.left.right = true :=
  Tree.join _ t4.right.right.left.right q4RRLRL q4RRLRR
theorem q4RRL : Tree.test a4 t4.right.right.left = true :=
  Tree.join _ t4.right.right.left q4RRLL q4RRLR

#print axioms q4RRL

end Alias29.Integer.Recover.Load16

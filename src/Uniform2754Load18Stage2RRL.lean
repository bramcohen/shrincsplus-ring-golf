import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q2RRLLLL : Tree.test a2 t2.right.right.left.left.left.left = true := by decide +kernel
theorem q2RRLLLR : Tree.test a2 t2.right.right.left.left.left.right = true := by decide +kernel
theorem q2RRLLL : Tree.test a2 t2.right.right.left.left.left = true :=
  Tree.join _ t2.right.right.left.left.left q2RRLLLL q2RRLLLR
theorem q2RRLLRL : Tree.test a2 t2.right.right.left.left.right.left = true := by decide +kernel
theorem q2RRLLRR : Tree.test a2 t2.right.right.left.left.right.right = true := by decide +kernel
theorem q2RRLLR : Tree.test a2 t2.right.right.left.left.right = true :=
  Tree.join _ t2.right.right.left.left.right q2RRLLRL q2RRLLRR
theorem q2RRLL : Tree.test a2 t2.right.right.left.left = true :=
  Tree.join _ t2.right.right.left.left q2RRLLL q2RRLLR
theorem q2RRLRLL : Tree.test a2 t2.right.right.left.right.left.left = true := by decide +kernel
theorem q2RRLRLR : Tree.test a2 t2.right.right.left.right.left.right = true := by decide +kernel
theorem q2RRLRL : Tree.test a2 t2.right.right.left.right.left = true :=
  Tree.join _ t2.right.right.left.right.left q2RRLRLL q2RRLRLR
theorem q2RRLRRL : Tree.test a2 t2.right.right.left.right.right.left = true := by decide +kernel
theorem q2RRLRRR : Tree.test a2 t2.right.right.left.right.right.right = true := by decide +kernel
theorem q2RRLRR : Tree.test a2 t2.right.right.left.right.right = true :=
  Tree.join _ t2.right.right.left.right.right q2RRLRRL q2RRLRRR
theorem q2RRLR : Tree.test a2 t2.right.right.left.right = true :=
  Tree.join _ t2.right.right.left.right q2RRLRL q2RRLRR
theorem q2RRL : Tree.test a2 t2.right.right.left = true :=
  Tree.join _ t2.right.right.left q2RRLL q2RRLR

#print axioms q2RRL

end Alias29.Integer.Recover.Load18

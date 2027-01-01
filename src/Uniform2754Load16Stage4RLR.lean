import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4RLRLLL : Tree.test a4 t4.right.left.right.left.left.left = true := by decide +kernel
theorem q4RLRLLR : Tree.test a4 t4.right.left.right.left.left.right = true := by decide +kernel
theorem q4RLRLL : Tree.test a4 t4.right.left.right.left.left = true :=
  Tree.join _ t4.right.left.right.left.left q4RLRLLL q4RLRLLR
theorem q4RLRLRL : Tree.test a4 t4.right.left.right.left.right.left = true := by decide +kernel
theorem q4RLRLRR : Tree.test a4 t4.right.left.right.left.right.right = true := by decide +kernel
theorem q4RLRLR : Tree.test a4 t4.right.left.right.left.right = true :=
  Tree.join _ t4.right.left.right.left.right q4RLRLRL q4RLRLRR
theorem q4RLRL : Tree.test a4 t4.right.left.right.left = true :=
  Tree.join _ t4.right.left.right.left q4RLRLL q4RLRLR
theorem q4RLRRLL : Tree.test a4 t4.right.left.right.right.left.left = true := by decide +kernel
theorem q4RLRRLR : Tree.test a4 t4.right.left.right.right.left.right = true := by decide +kernel
theorem q4RLRRL : Tree.test a4 t4.right.left.right.right.left = true :=
  Tree.join _ t4.right.left.right.right.left q4RLRRLL q4RLRRLR
theorem q4RLRRRL : Tree.test a4 t4.right.left.right.right.right.left = true := by decide +kernel
theorem q4RLRRRR : Tree.test a4 t4.right.left.right.right.right.right = true := by decide +kernel
theorem q4RLRRR : Tree.test a4 t4.right.left.right.right.right = true :=
  Tree.join _ t4.right.left.right.right.right q4RLRRRL q4RLRRRR
theorem q4RLRR : Tree.test a4 t4.right.left.right.right = true :=
  Tree.join _ t4.right.left.right.right q4RLRRL q4RLRRR
theorem q4RLR : Tree.test a4 t4.right.left.right = true :=
  Tree.join _ t4.right.left.right q4RLRL q4RLRR

#print axioms q4RLR

end Alias29.Integer.Recover.Load16

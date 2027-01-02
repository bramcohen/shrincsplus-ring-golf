import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q2RLRLLL : Tree.test a2 t2.right.left.right.left.left.left = true := by decide +kernel
theorem q2RLRLLR : Tree.test a2 t2.right.left.right.left.left.right = true := by decide +kernel
theorem q2RLRLL : Tree.test a2 t2.right.left.right.left.left = true :=
  Tree.join _ t2.right.left.right.left.left q2RLRLLL q2RLRLLR
theorem q2RLRLRL : Tree.test a2 t2.right.left.right.left.right.left = true := by decide +kernel
theorem q2RLRLRR : Tree.test a2 t2.right.left.right.left.right.right = true := by decide +kernel
theorem q2RLRLR : Tree.test a2 t2.right.left.right.left.right = true :=
  Tree.join _ t2.right.left.right.left.right q2RLRLRL q2RLRLRR
theorem q2RLRL : Tree.test a2 t2.right.left.right.left = true :=
  Tree.join _ t2.right.left.right.left q2RLRLL q2RLRLR
theorem q2RLRRLL : Tree.test a2 t2.right.left.right.right.left.left = true := by decide +kernel
theorem q2RLRRLR : Tree.test a2 t2.right.left.right.right.left.right = true := by decide +kernel
theorem q2RLRRL : Tree.test a2 t2.right.left.right.right.left = true :=
  Tree.join _ t2.right.left.right.right.left q2RLRRLL q2RLRRLR
theorem q2RLRRRL : Tree.test a2 t2.right.left.right.right.right.left = true := by decide +kernel
theorem q2RLRRRR : Tree.test a2 t2.right.left.right.right.right.right = true := by decide +kernel
theorem q2RLRRR : Tree.test a2 t2.right.left.right.right.right = true :=
  Tree.join _ t2.right.left.right.right.right q2RLRRRL q2RLRRRR
theorem q2RLRR : Tree.test a2 t2.right.left.right.right = true :=
  Tree.join _ t2.right.left.right.right q2RLRRL q2RLRRR
theorem q2RLR : Tree.test a2 t2.right.left.right = true :=
  Tree.join _ t2.right.left.right q2RLRL q2RLRR

#print axioms q2RLR

end Alias29.Integer.Recover.Load18

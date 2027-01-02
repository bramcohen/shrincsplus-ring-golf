import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q2LLRLLL : Tree.test a2 t2.left.left.right.left.left.left = true := by decide +kernel
theorem q2LLRLLR : Tree.test a2 t2.left.left.right.left.left.right = true := by decide +kernel
theorem q2LLRLL : Tree.test a2 t2.left.left.right.left.left = true :=
  Tree.join _ t2.left.left.right.left.left q2LLRLLL q2LLRLLR
theorem q2LLRLRL : Tree.test a2 t2.left.left.right.left.right.left = true := by decide +kernel
theorem q2LLRLRR : Tree.test a2 t2.left.left.right.left.right.right = true := by decide +kernel
theorem q2LLRLR : Tree.test a2 t2.left.left.right.left.right = true :=
  Tree.join _ t2.left.left.right.left.right q2LLRLRL q2LLRLRR
theorem q2LLRL : Tree.test a2 t2.left.left.right.left = true :=
  Tree.join _ t2.left.left.right.left q2LLRLL q2LLRLR
theorem q2LLRRLL : Tree.test a2 t2.left.left.right.right.left.left = true := by decide +kernel
theorem q2LLRRLR : Tree.test a2 t2.left.left.right.right.left.right = true := by decide +kernel
theorem q2LLRRL : Tree.test a2 t2.left.left.right.right.left = true :=
  Tree.join _ t2.left.left.right.right.left q2LLRRLL q2LLRRLR
theorem q2LLRRRL : Tree.test a2 t2.left.left.right.right.right.left = true := by decide +kernel
theorem q2LLRRRR : Tree.test a2 t2.left.left.right.right.right.right = true := by decide +kernel
theorem q2LLRRR : Tree.test a2 t2.left.left.right.right.right = true :=
  Tree.join _ t2.left.left.right.right.right q2LLRRRL q2LLRRRR
theorem q2LLRR : Tree.test a2 t2.left.left.right.right = true :=
  Tree.join _ t2.left.left.right.right q2LLRRL q2LLRRR
theorem q2LLR : Tree.test a2 t2.left.left.right = true :=
  Tree.join _ t2.left.left.right q2LLRL q2LLRR

#print axioms q2LLR

end Alias29.Integer.Recover.Load17

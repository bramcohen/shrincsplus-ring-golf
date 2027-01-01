import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7LLRLLL : Tree.test a7 t7.left.left.right.left.left.left = true := by decide +kernel
theorem q7LLRLLR : Tree.test a7 t7.left.left.right.left.left.right = true := by decide +kernel
theorem q7LLRLL : Tree.test a7 t7.left.left.right.left.left = true :=
  Tree.join _ t7.left.left.right.left.left q7LLRLLL q7LLRLLR
theorem q7LLRLRL : Tree.test a7 t7.left.left.right.left.right.left = true := by decide +kernel
theorem q7LLRLRR : Tree.test a7 t7.left.left.right.left.right.right = true := by decide +kernel
theorem q7LLRLR : Tree.test a7 t7.left.left.right.left.right = true :=
  Tree.join _ t7.left.left.right.left.right q7LLRLRL q7LLRLRR
theorem q7LLRL : Tree.test a7 t7.left.left.right.left = true :=
  Tree.join _ t7.left.left.right.left q7LLRLL q7LLRLR
theorem q7LLRRLL : Tree.test a7 t7.left.left.right.right.left.left = true := by decide +kernel
theorem q7LLRRLR : Tree.test a7 t7.left.left.right.right.left.right = true := by decide +kernel
theorem q7LLRRL : Tree.test a7 t7.left.left.right.right.left = true :=
  Tree.join _ t7.left.left.right.right.left q7LLRRLL q7LLRRLR
theorem q7LLRRRL : Tree.test a7 t7.left.left.right.right.right.left = true := by decide +kernel
theorem q7LLRRRR : Tree.test a7 t7.left.left.right.right.right.right = true := by decide +kernel
theorem q7LLRRR : Tree.test a7 t7.left.left.right.right.right = true :=
  Tree.join _ t7.left.left.right.right.right q7LLRRRL q7LLRRRR
theorem q7LLRR : Tree.test a7 t7.left.left.right.right = true :=
  Tree.join _ t7.left.left.right.right q7LLRRL q7LLRRR
theorem q7LLR : Tree.test a7 t7.left.left.right = true :=
  Tree.join _ t7.left.left.right q7LLRL q7LLRR

#print axioms q7LLR

end Alias29.Integer.Recover.Load17

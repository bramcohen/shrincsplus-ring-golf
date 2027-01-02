import Uniform2754Load19Defs
noncomputable section
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q8LLRLLL : Tree.test a8 t8.left.left.right.left.left.left = true := by decide +kernel
theorem q8LLRLLR : Tree.test a8 t8.left.left.right.left.left.right = true := by decide +kernel
theorem q8LLRLL : Tree.test a8 t8.left.left.right.left.left = true :=
  Tree.join _ t8.left.left.right.left.left q8LLRLLL q8LLRLLR
theorem q8LLRLRL : Tree.test a8 t8.left.left.right.left.right.left = true := by decide +kernel
theorem q8LLRLRR : Tree.test a8 t8.left.left.right.left.right.right = true := by decide +kernel
theorem q8LLRLR : Tree.test a8 t8.left.left.right.left.right = true :=
  Tree.join _ t8.left.left.right.left.right q8LLRLRL q8LLRLRR
theorem q8LLRL : Tree.test a8 t8.left.left.right.left = true :=
  Tree.join _ t8.left.left.right.left q8LLRLL q8LLRLR
theorem q8LLRRLL : Tree.test a8 t8.left.left.right.right.left.left = true := by decide +kernel
theorem q8LLRRLR : Tree.test a8 t8.left.left.right.right.left.right = true := by decide +kernel
theorem q8LLRRL : Tree.test a8 t8.left.left.right.right.left = true :=
  Tree.join _ t8.left.left.right.right.left q8LLRRLL q8LLRRLR
theorem q8LLRRRL : Tree.test a8 t8.left.left.right.right.right.left = true := by decide +kernel
theorem q8LLRRRR : Tree.test a8 t8.left.left.right.right.right.right = true := by decide +kernel
theorem q8LLRRR : Tree.test a8 t8.left.left.right.right.right = true :=
  Tree.join _ t8.left.left.right.right.right q8LLRRRL q8LLRRRR
theorem q8LLRR : Tree.test a8 t8.left.left.right.right = true :=
  Tree.join _ t8.left.left.right.right q8LLRRL q8LLRRR
theorem q8LLR : Tree.test a8 t8.left.left.right = true :=
  Tree.join _ t8.left.left.right q8LLRL q8LLRR

#print axioms q8LLR

end Alias29.Integer.Recover.Load19

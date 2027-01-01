import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7LLLLLL : Tree.test a7 t7.left.left.left.left.left.left = true := by decide +kernel
theorem q7LLLLLR : Tree.test a7 t7.left.left.left.left.left.right = true := by decide +kernel
theorem q7LLLLL : Tree.test a7 t7.left.left.left.left.left = true :=
  Tree.join _ t7.left.left.left.left.left q7LLLLLL q7LLLLLR
theorem q7LLLLRL : Tree.test a7 t7.left.left.left.left.right.left = true := by decide +kernel
theorem q7LLLLRR : Tree.test a7 t7.left.left.left.left.right.right = true := by decide +kernel
theorem q7LLLLR : Tree.test a7 t7.left.left.left.left.right = true :=
  Tree.join _ t7.left.left.left.left.right q7LLLLRL q7LLLLRR
theorem q7LLLL : Tree.test a7 t7.left.left.left.left = true :=
  Tree.join _ t7.left.left.left.left q7LLLLL q7LLLLR
theorem q7LLLRLL : Tree.test a7 t7.left.left.left.right.left.left = true := by decide +kernel
theorem q7LLLRLR : Tree.test a7 t7.left.left.left.right.left.right = true := by decide +kernel
theorem q7LLLRL : Tree.test a7 t7.left.left.left.right.left = true :=
  Tree.join _ t7.left.left.left.right.left q7LLLRLL q7LLLRLR
theorem q7LLLRRL : Tree.test a7 t7.left.left.left.right.right.left = true := by decide +kernel
theorem q7LLLRRR : Tree.test a7 t7.left.left.left.right.right.right = true := by decide +kernel
theorem q7LLLRR : Tree.test a7 t7.left.left.left.right.right = true :=
  Tree.join _ t7.left.left.left.right.right q7LLLRRL q7LLLRRR
theorem q7LLLR : Tree.test a7 t7.left.left.left.right = true :=
  Tree.join _ t7.left.left.left.right q7LLLRL q7LLLRR
theorem q7LLL : Tree.test a7 t7.left.left.left = true :=
  Tree.join _ t7.left.left.left q7LLLL q7LLLR

#print axioms q7LLL

end Alias29.Integer.Recover.Load16

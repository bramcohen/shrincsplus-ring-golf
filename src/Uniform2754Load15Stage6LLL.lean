import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6LLLLLL : Tree.test a6 t6.left.left.left.left.left.left = true := by decide +kernel
theorem q6LLLLLR : Tree.test a6 t6.left.left.left.left.left.right = true := by decide +kernel
theorem q6LLLLL : Tree.test a6 t6.left.left.left.left.left = true :=
  Tree.join _ t6.left.left.left.left.left q6LLLLLL q6LLLLLR
theorem q6LLLLRL : Tree.test a6 t6.left.left.left.left.right.left = true := by decide +kernel
theorem q6LLLLRR : Tree.test a6 t6.left.left.left.left.right.right = true := by decide +kernel
theorem q6LLLLR : Tree.test a6 t6.left.left.left.left.right = true :=
  Tree.join _ t6.left.left.left.left.right q6LLLLRL q6LLLLRR
theorem q6LLLL : Tree.test a6 t6.left.left.left.left = true :=
  Tree.join _ t6.left.left.left.left q6LLLLL q6LLLLR
theorem q6LLLRLL : Tree.test a6 t6.left.left.left.right.left.left = true := by decide +kernel
theorem q6LLLRLR : Tree.test a6 t6.left.left.left.right.left.right = true := by decide +kernel
theorem q6LLLRL : Tree.test a6 t6.left.left.left.right.left = true :=
  Tree.join _ t6.left.left.left.right.left q6LLLRLL q6LLLRLR
theorem q6LLLRRL : Tree.test a6 t6.left.left.left.right.right.left = true := by decide +kernel
theorem q6LLLRRR : Tree.test a6 t6.left.left.left.right.right.right = true := by decide +kernel
theorem q6LLLRR : Tree.test a6 t6.left.left.left.right.right = true :=
  Tree.join _ t6.left.left.left.right.right q6LLLRRL q6LLLRRR
theorem q6LLLR : Tree.test a6 t6.left.left.left.right = true :=
  Tree.join _ t6.left.left.left.right q6LLLRL q6LLLRR
theorem q6LLL : Tree.test a6 t6.left.left.left = true :=
  Tree.join _ t6.left.left.left q6LLLL q6LLLR

#print axioms q6LLL

end Alias29.Integer.Recover.Load15

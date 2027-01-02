import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q3LLLLLL : Tree.test a3 t3.left.left.left.left.left.left = true := by decide +kernel
theorem q3LLLLLR : Tree.test a3 t3.left.left.left.left.left.right = true := by decide +kernel
theorem q3LLLLL : Tree.test a3 t3.left.left.left.left.left = true :=
  Tree.join _ t3.left.left.left.left.left q3LLLLLL q3LLLLLR
theorem q3LLLLRL : Tree.test a3 t3.left.left.left.left.right.left = true := by decide +kernel
theorem q3LLLLRR : Tree.test a3 t3.left.left.left.left.right.right = true := by decide +kernel
theorem q3LLLLR : Tree.test a3 t3.left.left.left.left.right = true :=
  Tree.join _ t3.left.left.left.left.right q3LLLLRL q3LLLLRR
theorem q3LLLL : Tree.test a3 t3.left.left.left.left = true :=
  Tree.join _ t3.left.left.left.left q3LLLLL q3LLLLR
theorem q3LLLRLL : Tree.test a3 t3.left.left.left.right.left.left = true := by decide +kernel
theorem q3LLLRLR : Tree.test a3 t3.left.left.left.right.left.right = true := by decide +kernel
theorem q3LLLRL : Tree.test a3 t3.left.left.left.right.left = true :=
  Tree.join _ t3.left.left.left.right.left q3LLLRLL q3LLLRLR
theorem q3LLLRRL : Tree.test a3 t3.left.left.left.right.right.left = true := by decide +kernel
theorem q3LLLRRR : Tree.test a3 t3.left.left.left.right.right.right = true := by decide +kernel
theorem q3LLLRR : Tree.test a3 t3.left.left.left.right.right = true :=
  Tree.join _ t3.left.left.left.right.right q3LLLRRL q3LLLRRR
theorem q3LLLR : Tree.test a3 t3.left.left.left.right = true :=
  Tree.join _ t3.left.left.left.right q3LLLRL q3LLLRR
theorem q3LLL : Tree.test a3 t3.left.left.left = true :=
  Tree.join _ t3.left.left.left q3LLLL q3LLLR

#print axioms q3LLL

end Alias29.Integer.Recover.Load16

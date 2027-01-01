import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q2LLLLLL : Tree.test a2 t2.left.left.left.left.left.left = true := by decide +kernel
theorem q2LLLLLR : Tree.test a2 t2.left.left.left.left.left.right = true := by decide +kernel
theorem q2LLLLL : Tree.test a2 t2.left.left.left.left.left = true :=
  Tree.join _ t2.left.left.left.left.left q2LLLLLL q2LLLLLR
theorem q2LLLLRL : Tree.test a2 t2.left.left.left.left.right.left = true := by decide +kernel
theorem q2LLLLRR : Tree.test a2 t2.left.left.left.left.right.right = true := by decide +kernel
theorem q2LLLLR : Tree.test a2 t2.left.left.left.left.right = true :=
  Tree.join _ t2.left.left.left.left.right q2LLLLRL q2LLLLRR
theorem q2LLLL : Tree.test a2 t2.left.left.left.left = true :=
  Tree.join _ t2.left.left.left.left q2LLLLL q2LLLLR
theorem q2LLLRLL : Tree.test a2 t2.left.left.left.right.left.left = true := by decide +kernel
theorem q2LLLRLR : Tree.test a2 t2.left.left.left.right.left.right = true := by decide +kernel
theorem q2LLLRL : Tree.test a2 t2.left.left.left.right.left = true :=
  Tree.join _ t2.left.left.left.right.left q2LLLRLL q2LLLRLR
theorem q2LLLRRL : Tree.test a2 t2.left.left.left.right.right.left = true := by decide +kernel
theorem q2LLLRRR : Tree.test a2 t2.left.left.left.right.right.right = true := by decide +kernel
theorem q2LLLRR : Tree.test a2 t2.left.left.left.right.right = true :=
  Tree.join _ t2.left.left.left.right.right q2LLLRRL q2LLLRRR
theorem q2LLLR : Tree.test a2 t2.left.left.left.right = true :=
  Tree.join _ t2.left.left.left.right q2LLLRL q2LLLRR
theorem q2LLL : Tree.test a2 t2.left.left.left = true :=
  Tree.join _ t2.left.left.left q2LLLL q2LLLR

#print axioms q2LLL

end Alias29.Integer.Recover.Load15

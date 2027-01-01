import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q5LLLLLL : Tree.test a5 t5.left.left.left.left.left.left = true := by decide +kernel
theorem q5LLLLLR : Tree.test a5 t5.left.left.left.left.left.right = true := by decide +kernel
theorem q5LLLLL : Tree.test a5 t5.left.left.left.left.left = true :=
  Tree.join _ t5.left.left.left.left.left q5LLLLLL q5LLLLLR
theorem q5LLLLRL : Tree.test a5 t5.left.left.left.left.right.left = true := by decide +kernel
theorem q5LLLLRR : Tree.test a5 t5.left.left.left.left.right.right = true := by decide +kernel
theorem q5LLLLR : Tree.test a5 t5.left.left.left.left.right = true :=
  Tree.join _ t5.left.left.left.left.right q5LLLLRL q5LLLLRR
theorem q5LLLL : Tree.test a5 t5.left.left.left.left = true :=
  Tree.join _ t5.left.left.left.left q5LLLLL q5LLLLR
theorem q5LLLRLL : Tree.test a5 t5.left.left.left.right.left.left = true := by decide +kernel
theorem q5LLLRLR : Tree.test a5 t5.left.left.left.right.left.right = true := by decide +kernel
theorem q5LLLRL : Tree.test a5 t5.left.left.left.right.left = true :=
  Tree.join _ t5.left.left.left.right.left q5LLLRLL q5LLLRLR
theorem q5LLLRRL : Tree.test a5 t5.left.left.left.right.right.left = true := by decide +kernel
theorem q5LLLRRR : Tree.test a5 t5.left.left.left.right.right.right = true := by decide +kernel
theorem q5LLLRR : Tree.test a5 t5.left.left.left.right.right = true :=
  Tree.join _ t5.left.left.left.right.right q5LLLRRL q5LLLRRR
theorem q5LLLR : Tree.test a5 t5.left.left.left.right = true :=
  Tree.join _ t5.left.left.left.right q5LLLRL q5LLLRR
theorem q5LLL : Tree.test a5 t5.left.left.left = true :=
  Tree.join _ t5.left.left.left q5LLLL q5LLLR

#print axioms q5LLL

end Alias29.Integer.Recover.Load20

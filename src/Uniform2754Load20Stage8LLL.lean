import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q8LLLLLL : Tree.test a8 t8.left.left.left.left.left.left = true := by decide +kernel
theorem q8LLLLLR : Tree.test a8 t8.left.left.left.left.left.right = true := by decide +kernel
theorem q8LLLLL : Tree.test a8 t8.left.left.left.left.left = true :=
  Tree.join _ t8.left.left.left.left.left q8LLLLLL q8LLLLLR
theorem q8LLLLRL : Tree.test a8 t8.left.left.left.left.right.left = true := by decide +kernel
theorem q8LLLLRR : Tree.test a8 t8.left.left.left.left.right.right = true := by decide +kernel
theorem q8LLLLR : Tree.test a8 t8.left.left.left.left.right = true :=
  Tree.join _ t8.left.left.left.left.right q8LLLLRL q8LLLLRR
theorem q8LLLL : Tree.test a8 t8.left.left.left.left = true :=
  Tree.join _ t8.left.left.left.left q8LLLLL q8LLLLR
theorem q8LLLRLL : Tree.test a8 t8.left.left.left.right.left.left = true := by decide +kernel
theorem q8LLLRLR : Tree.test a8 t8.left.left.left.right.left.right = true := by decide +kernel
theorem q8LLLRL : Tree.test a8 t8.left.left.left.right.left = true :=
  Tree.join _ t8.left.left.left.right.left q8LLLRLL q8LLLRLR
theorem q8LLLRRL : Tree.test a8 t8.left.left.left.right.right.left = true := by decide +kernel
theorem q8LLLRRR : Tree.test a8 t8.left.left.left.right.right.right = true := by decide +kernel
theorem q8LLLRR : Tree.test a8 t8.left.left.left.right.right = true :=
  Tree.join _ t8.left.left.left.right.right q8LLLRRL q8LLLRRR
theorem q8LLLR : Tree.test a8 t8.left.left.left.right = true :=
  Tree.join _ t8.left.left.left.right q8LLLRL q8LLLRR
theorem q8LLL : Tree.test a8 t8.left.left.left = true :=
  Tree.join _ t8.left.left.left q8LLLL q8LLLR

#print axioms q8LLL

end Alias29.Integer.Recover.Load20

import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7LLLLLL : Tree.test a7 t7.left.left.left.left.left.left = true := by decide +kernel
theorem q7LLLLLR : Tree.test a7 t7.left.left.left.left.left.right = true := by decide +kernel
theorem q7LLLLL : Tree.test a7 t7.left.left.left.left.left = true := Tree.join _ t7.left.left.left.left.left q7LLLLLL q7LLLLLR
theorem q7LLLLRL : Tree.test a7 t7.left.left.left.left.right.left = true := by decide +kernel
theorem q7LLLLRR : Tree.test a7 t7.left.left.left.left.right.right = true := by decide +kernel
theorem q7LLLLR : Tree.test a7 t7.left.left.left.left.right = true := Tree.join _ t7.left.left.left.left.right q7LLLLRL q7LLLLRR
theorem q7LLLL : Tree.test a7 t7.left.left.left.left = true := Tree.join _ t7.left.left.left.left q7LLLLL q7LLLLR
theorem q7LLLRLL : Tree.test a7 t7.left.left.left.right.left.left = true := by decide +kernel
theorem q7LLLRLR : Tree.test a7 t7.left.left.left.right.left.right = true := by decide +kernel
theorem q7LLLRL : Tree.test a7 t7.left.left.left.right.left = true := Tree.join _ t7.left.left.left.right.left q7LLLRLL q7LLLRLR
theorem q7LLLRRL : Tree.test a7 t7.left.left.left.right.right.left = true := by decide +kernel
theorem q7LLLRRR : Tree.test a7 t7.left.left.left.right.right.right = true := by decide +kernel
theorem q7LLLRR : Tree.test a7 t7.left.left.left.right.right = true := Tree.join _ t7.left.left.left.right.right q7LLLRRL q7LLLRRR
theorem q7LLLR : Tree.test a7 t7.left.left.left.right = true := Tree.join _ t7.left.left.left.right q7LLLRL q7LLLRR
theorem q7LLL : Tree.test a7 t7.left.left.left = true := Tree.join _ t7.left.left.left q7LLLL q7LLLR
theorem q7LLRLLL : Tree.test a7 t7.left.left.right.left.left.left = true := by decide +kernel
theorem q7LLRLLR : Tree.test a7 t7.left.left.right.left.left.right = true := by decide +kernel
theorem q7LLRLL : Tree.test a7 t7.left.left.right.left.left = true := Tree.join _ t7.left.left.right.left.left q7LLRLLL q7LLRLLR
theorem q7LLRLRL : Tree.test a7 t7.left.left.right.left.right.left = true := by decide +kernel
theorem q7LLRLRR : Tree.test a7 t7.left.left.right.left.right.right = true := by decide +kernel
theorem q7LLRLR : Tree.test a7 t7.left.left.right.left.right = true := Tree.join _ t7.left.left.right.left.right q7LLRLRL q7LLRLRR
theorem q7LLRL : Tree.test a7 t7.left.left.right.left = true := Tree.join _ t7.left.left.right.left q7LLRLL q7LLRLR
theorem q7LLRRLL : Tree.test a7 t7.left.left.right.right.left.left = true := by decide +kernel
theorem q7LLRRLR : Tree.test a7 t7.left.left.right.right.left.right = true := by decide +kernel
theorem q7LLRRL : Tree.test a7 t7.left.left.right.right.left = true := Tree.join _ t7.left.left.right.right.left q7LLRRLL q7LLRRLR
theorem q7LLRRRL : Tree.test a7 t7.left.left.right.right.right.left = true := by decide +kernel
theorem q7LLRRRR : Tree.test a7 t7.left.left.right.right.right.right = true := by decide +kernel
theorem q7LLRRR : Tree.test a7 t7.left.left.right.right.right = true := Tree.join _ t7.left.left.right.right.right q7LLRRRL q7LLRRRR
theorem q7LLRR : Tree.test a7 t7.left.left.right.right = true := Tree.join _ t7.left.left.right.right q7LLRRL q7LLRRR
theorem q7LLR : Tree.test a7 t7.left.left.right = true := Tree.join _ t7.left.left.right q7LLRL q7LLRR
theorem q7LL : Tree.test a7 t7.left.left = true := Tree.join _ t7.left.left q7LLL q7LLR

end Alias29.Integer.Recover.Load20

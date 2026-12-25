import Uniform2754Load23Defs
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4LLLLLL : Tree.test a4 t4.left.left.left.left.left.left = true := by decide +kernel
theorem q4LLLLLR : Tree.test a4 t4.left.left.left.left.left.right = true := by decide +kernel
theorem q4LLLLL : Tree.test a4 t4.left.left.left.left.left = true := Tree.join _ t4.left.left.left.left.left q4LLLLLL q4LLLLLR
theorem q4LLLLRL : Tree.test a4 t4.left.left.left.left.right.left = true := by decide +kernel
theorem q4LLLLRR : Tree.test a4 t4.left.left.left.left.right.right = true := by decide +kernel
theorem q4LLLLR : Tree.test a4 t4.left.left.left.left.right = true := Tree.join _ t4.left.left.left.left.right q4LLLLRL q4LLLLRR
theorem q4LLLL : Tree.test a4 t4.left.left.left.left = true := Tree.join _ t4.left.left.left.left q4LLLLL q4LLLLR
theorem q4LLLRLL : Tree.test a4 t4.left.left.left.right.left.left = true := by decide +kernel
theorem q4LLLRLR : Tree.test a4 t4.left.left.left.right.left.right = true := by decide +kernel
theorem q4LLLRL : Tree.test a4 t4.left.left.left.right.left = true := Tree.join _ t4.left.left.left.right.left q4LLLRLL q4LLLRLR
theorem q4LLLRRL : Tree.test a4 t4.left.left.left.right.right.left = true := by decide +kernel
theorem q4LLLRRR : Tree.test a4 t4.left.left.left.right.right.right = true := by decide +kernel
theorem q4LLLRR : Tree.test a4 t4.left.left.left.right.right = true := Tree.join _ t4.left.left.left.right.right q4LLLRRL q4LLLRRR
theorem q4LLLR : Tree.test a4 t4.left.left.left.right = true := Tree.join _ t4.left.left.left.right q4LLLRL q4LLLRR
theorem q4LLL : Tree.test a4 t4.left.left.left = true := Tree.join _ t4.left.left.left q4LLLL q4LLLR
theorem q4LLRLLL : Tree.test a4 t4.left.left.right.left.left.left = true := by decide +kernel
theorem q4LLRLLR : Tree.test a4 t4.left.left.right.left.left.right = true := by decide +kernel
theorem q4LLRLL : Tree.test a4 t4.left.left.right.left.left = true := Tree.join _ t4.left.left.right.left.left q4LLRLLL q4LLRLLR
theorem q4LLRLRL : Tree.test a4 t4.left.left.right.left.right.left = true := by decide +kernel
theorem q4LLRLRR : Tree.test a4 t4.left.left.right.left.right.right = true := by decide +kernel
theorem q4LLRLR : Tree.test a4 t4.left.left.right.left.right = true := Tree.join _ t4.left.left.right.left.right q4LLRLRL q4LLRLRR
theorem q4LLRL : Tree.test a4 t4.left.left.right.left = true := Tree.join _ t4.left.left.right.left q4LLRLL q4LLRLR
theorem q4LLRRLL : Tree.test a4 t4.left.left.right.right.left.left = true := by decide +kernel
theorem q4LLRRLR : Tree.test a4 t4.left.left.right.right.left.right = true := by decide +kernel
theorem q4LLRRL : Tree.test a4 t4.left.left.right.right.left = true := Tree.join _ t4.left.left.right.right.left q4LLRRLL q4LLRRLR
theorem q4LLRRRL : Tree.test a4 t4.left.left.right.right.right.left = true := by decide +kernel
theorem q4LLRRRR : Tree.test a4 t4.left.left.right.right.right.right = true := by decide +kernel
theorem q4LLRRR : Tree.test a4 t4.left.left.right.right.right = true := Tree.join _ t4.left.left.right.right.right q4LLRRRL q4LLRRRR
theorem q4LLRR : Tree.test a4 t4.left.left.right.right = true := Tree.join _ t4.left.left.right.right q4LLRRL q4LLRRR
theorem q4LLR : Tree.test a4 t4.left.left.right = true := Tree.join _ t4.left.left.right q4LLRL q4LLRR
theorem q4LL : Tree.test a4 t4.left.left = true := Tree.join _ t4.left.left q4LLL q4LLR

end Alias29.Integer.Recover.Load23

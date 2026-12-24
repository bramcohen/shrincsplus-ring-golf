import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q3LLLLLL : Tree.test a3 t3.left.left.left.left.left.left = true := by decide +kernel
theorem q3LLLLLR : Tree.test a3 t3.left.left.left.left.left.right = true := by decide +kernel
theorem q3LLLLL : Tree.test a3 t3.left.left.left.left.left = true := Tree.join _ t3.left.left.left.left.left q3LLLLLL q3LLLLLR
theorem q3LLLLRL : Tree.test a3 t3.left.left.left.left.right.left = true := by decide +kernel
theorem q3LLLLRR : Tree.test a3 t3.left.left.left.left.right.right = true := by decide +kernel
theorem q3LLLLR : Tree.test a3 t3.left.left.left.left.right = true := Tree.join _ t3.left.left.left.left.right q3LLLLRL q3LLLLRR
theorem q3LLLL : Tree.test a3 t3.left.left.left.left = true := Tree.join _ t3.left.left.left.left q3LLLLL q3LLLLR
theorem q3LLLRLL : Tree.test a3 t3.left.left.left.right.left.left = true := by decide +kernel
theorem q3LLLRLR : Tree.test a3 t3.left.left.left.right.left.right = true := by decide +kernel
theorem q3LLLRL : Tree.test a3 t3.left.left.left.right.left = true := Tree.join _ t3.left.left.left.right.left q3LLLRLL q3LLLRLR
theorem q3LLLRRL : Tree.test a3 t3.left.left.left.right.right.left = true := by decide +kernel
theorem q3LLLRRR : Tree.test a3 t3.left.left.left.right.right.right = true := by decide +kernel
theorem q3LLLRR : Tree.test a3 t3.left.left.left.right.right = true := Tree.join _ t3.left.left.left.right.right q3LLLRRL q3LLLRRR
theorem q3LLLR : Tree.test a3 t3.left.left.left.right = true := Tree.join _ t3.left.left.left.right q3LLLRL q3LLLRR
theorem q3LLL : Tree.test a3 t3.left.left.left = true := Tree.join _ t3.left.left.left q3LLLL q3LLLR
theorem q3LLRLLL : Tree.test a3 t3.left.left.right.left.left.left = true := by decide +kernel
theorem q3LLRLLR : Tree.test a3 t3.left.left.right.left.left.right = true := by decide +kernel
theorem q3LLRLL : Tree.test a3 t3.left.left.right.left.left = true := Tree.join _ t3.left.left.right.left.left q3LLRLLL q3LLRLLR
theorem q3LLRLRL : Tree.test a3 t3.left.left.right.left.right.left = true := by decide +kernel
theorem q3LLRLRR : Tree.test a3 t3.left.left.right.left.right.right = true := by decide +kernel
theorem q3LLRLR : Tree.test a3 t3.left.left.right.left.right = true := Tree.join _ t3.left.left.right.left.right q3LLRLRL q3LLRLRR
theorem q3LLRL : Tree.test a3 t3.left.left.right.left = true := Tree.join _ t3.left.left.right.left q3LLRLL q3LLRLR
theorem q3LLRRLL : Tree.test a3 t3.left.left.right.right.left.left = true := by decide +kernel
theorem q3LLRRLR : Tree.test a3 t3.left.left.right.right.left.right = true := by decide +kernel
theorem q3LLRRL : Tree.test a3 t3.left.left.right.right.left = true := Tree.join _ t3.left.left.right.right.left q3LLRRLL q3LLRRLR
theorem q3LLRRRL : Tree.test a3 t3.left.left.right.right.right.left = true := by decide +kernel
theorem q3LLRRRR : Tree.test a3 t3.left.left.right.right.right.right = true := by decide +kernel
theorem q3LLRRR : Tree.test a3 t3.left.left.right.right.right = true := Tree.join _ t3.left.left.right.right.right q3LLRRRL q3LLRRRR
theorem q3LLRR : Tree.test a3 t3.left.left.right.right = true := Tree.join _ t3.left.left.right.right q3LLRRL q3LLRRR
theorem q3LLR : Tree.test a3 t3.left.left.right = true := Tree.join _ t3.left.left.right q3LLRL q3LLRR
theorem q3LL : Tree.test a3 t3.left.left = true := Tree.join _ t3.left.left q3LLL q3LLR

end Alias29.Integer.Recover.Load17

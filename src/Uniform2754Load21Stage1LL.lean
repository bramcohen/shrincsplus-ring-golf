import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LLLLLL : Tree.test a1 t1.left.left.left.left.left.left = true := by decide +kernel
theorem q1LLLLLR : Tree.test a1 t1.left.left.left.left.left.right = true := by decide +kernel
theorem q1LLLLL : Tree.test a1 t1.left.left.left.left.left = true := Tree.join _ t1.left.left.left.left.left q1LLLLLL q1LLLLLR
theorem q1LLLLRL : Tree.test a1 t1.left.left.left.left.right.left = true := by decide +kernel
theorem q1LLLLRR : Tree.test a1 t1.left.left.left.left.right.right = true := by decide +kernel
theorem q1LLLLR : Tree.test a1 t1.left.left.left.left.right = true := Tree.join _ t1.left.left.left.left.right q1LLLLRL q1LLLLRR
theorem q1LLLL : Tree.test a1 t1.left.left.left.left = true := Tree.join _ t1.left.left.left.left q1LLLLL q1LLLLR
theorem q1LLLRLL : Tree.test a1 t1.left.left.left.right.left.left = true := by decide +kernel
theorem q1LLLRLR : Tree.test a1 t1.left.left.left.right.left.right = true := by decide +kernel
theorem q1LLLRL : Tree.test a1 t1.left.left.left.right.left = true := Tree.join _ t1.left.left.left.right.left q1LLLRLL q1LLLRLR
theorem q1LLLRRL : Tree.test a1 t1.left.left.left.right.right.left = true := by decide +kernel
theorem q1LLLRRR : Tree.test a1 t1.left.left.left.right.right.right = true := by decide +kernel
theorem q1LLLRR : Tree.test a1 t1.left.left.left.right.right = true := Tree.join _ t1.left.left.left.right.right q1LLLRRL q1LLLRRR
theorem q1LLLR : Tree.test a1 t1.left.left.left.right = true := Tree.join _ t1.left.left.left.right q1LLLRL q1LLLRR
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.join _ t1.left.left.left q1LLLL q1LLLR
theorem q1LLRLLL : Tree.test a1 t1.left.left.right.left.left.left = true := by decide +kernel
theorem q1LLRLLR : Tree.test a1 t1.left.left.right.left.left.right = true := by decide +kernel
theorem q1LLRLL : Tree.test a1 t1.left.left.right.left.left = true := Tree.join _ t1.left.left.right.left.left q1LLRLLL q1LLRLLR
theorem q1LLRLRL : Tree.test a1 t1.left.left.right.left.right.left = true := by decide +kernel
theorem q1LLRLRR : Tree.test a1 t1.left.left.right.left.right.right = true := by decide +kernel
theorem q1LLRLR : Tree.test a1 t1.left.left.right.left.right = true := Tree.join _ t1.left.left.right.left.right q1LLRLRL q1LLRLRR
theorem q1LLRL : Tree.test a1 t1.left.left.right.left = true := Tree.join _ t1.left.left.right.left q1LLRLL q1LLRLR
theorem q1LLRRLL : Tree.test a1 t1.left.left.right.right.left.left = true := by decide +kernel
theorem q1LLRRLR : Tree.test a1 t1.left.left.right.right.left.right = true := by decide +kernel
theorem q1LLRRL : Tree.test a1 t1.left.left.right.right.left = true := Tree.join _ t1.left.left.right.right.left q1LLRRLL q1LLRRLR
theorem q1LLRRRL : Tree.test a1 t1.left.left.right.right.right.left = true := by decide +kernel
theorem q1LLRRRR : Tree.test a1 t1.left.left.right.right.right.right = true := by decide +kernel
theorem q1LLRRR : Tree.test a1 t1.left.left.right.right.right = true := Tree.join _ t1.left.left.right.right.right q1LLRRRL q1LLRRRR
theorem q1LLRR : Tree.test a1 t1.left.left.right.right = true := Tree.join _ t1.left.left.right.right q1LLRRL q1LLRRR
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.join _ t1.left.left.right q1LLRL q1LLRR
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR

end Alias29.Integer.Recover.Load21

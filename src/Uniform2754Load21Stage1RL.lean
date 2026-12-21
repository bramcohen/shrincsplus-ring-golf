import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1RLLLLL : Tree.test a1 t1.right.left.left.left.left.left = true := by decide +kernel
theorem q1RLLLLR : Tree.test a1 t1.right.left.left.left.left.right = true := by decide +kernel
theorem q1RLLLL : Tree.test a1 t1.right.left.left.left.left = true := Tree.join _ t1.right.left.left.left.left q1RLLLLL q1RLLLLR
theorem q1RLLLRL : Tree.test a1 t1.right.left.left.left.right.left = true := by decide +kernel
theorem q1RLLLRR : Tree.test a1 t1.right.left.left.left.right.right = true := by decide +kernel
theorem q1RLLLR : Tree.test a1 t1.right.left.left.left.right = true := Tree.join _ t1.right.left.left.left.right q1RLLLRL q1RLLLRR
theorem q1RLLL : Tree.test a1 t1.right.left.left.left = true := Tree.join _ t1.right.left.left.left q1RLLLL q1RLLLR
theorem q1RLLRLL : Tree.test a1 t1.right.left.left.right.left.left = true := by decide +kernel
theorem q1RLLRLR : Tree.test a1 t1.right.left.left.right.left.right = true := by decide +kernel
theorem q1RLLRL : Tree.test a1 t1.right.left.left.right.left = true := Tree.join _ t1.right.left.left.right.left q1RLLRLL q1RLLRLR
theorem q1RLLRRL : Tree.test a1 t1.right.left.left.right.right.left = true := by decide +kernel
theorem q1RLLRRR : Tree.test a1 t1.right.left.left.right.right.right = true := by decide +kernel
theorem q1RLLRR : Tree.test a1 t1.right.left.left.right.right = true := Tree.join _ t1.right.left.left.right.right q1RLLRRL q1RLLRRR
theorem q1RLLR : Tree.test a1 t1.right.left.left.right = true := Tree.join _ t1.right.left.left.right q1RLLRL q1RLLRR
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.join _ t1.right.left.left q1RLLL q1RLLR
theorem q1RLRLLL : Tree.test a1 t1.right.left.right.left.left.left = true := by decide +kernel
theorem q1RLRLLR : Tree.test a1 t1.right.left.right.left.left.right = true := by decide +kernel
theorem q1RLRLL : Tree.test a1 t1.right.left.right.left.left = true := Tree.join _ t1.right.left.right.left.left q1RLRLLL q1RLRLLR
theorem q1RLRLRL : Tree.test a1 t1.right.left.right.left.right.left = true := by decide +kernel
theorem q1RLRLRR : Tree.test a1 t1.right.left.right.left.right.right = true := by decide +kernel
theorem q1RLRLR : Tree.test a1 t1.right.left.right.left.right = true := Tree.join _ t1.right.left.right.left.right q1RLRLRL q1RLRLRR
theorem q1RLRL : Tree.test a1 t1.right.left.right.left = true := Tree.join _ t1.right.left.right.left q1RLRLL q1RLRLR
theorem q1RLRRLL : Tree.test a1 t1.right.left.right.right.left.left = true := by decide +kernel
theorem q1RLRRLR : Tree.test a1 t1.right.left.right.right.left.right = true := by decide +kernel
theorem q1RLRRL : Tree.test a1 t1.right.left.right.right.left = true := Tree.join _ t1.right.left.right.right.left q1RLRRLL q1RLRRLR
theorem q1RLRRRL : Tree.test a1 t1.right.left.right.right.right.left = true := by decide +kernel
theorem q1RLRRRR : Tree.test a1 t1.right.left.right.right.right.right = true := by decide +kernel
theorem q1RLRRR : Tree.test a1 t1.right.left.right.right.right = true := Tree.join _ t1.right.left.right.right.right q1RLRRRL q1RLRRRR
theorem q1RLRR : Tree.test a1 t1.right.left.right.right = true := Tree.join _ t1.right.left.right.right q1RLRRL q1RLRRR
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.join _ t1.right.left.right q1RLRL q1RLRR
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR

end Alias29.Integer.Recover.Load21

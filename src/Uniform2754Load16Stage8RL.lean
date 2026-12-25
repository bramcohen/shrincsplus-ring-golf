import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q8RLLLLL : Tree.test a8 t8.right.left.left.left.left.left = true := by decide +kernel
theorem q8RLLLLR : Tree.test a8 t8.right.left.left.left.left.right = true := by decide +kernel
theorem q8RLLLL : Tree.test a8 t8.right.left.left.left.left = true := Tree.join _ t8.right.left.left.left.left q8RLLLLL q8RLLLLR
theorem q8RLLLRL : Tree.test a8 t8.right.left.left.left.right.left = true := by decide +kernel
theorem q8RLLLRR : Tree.test a8 t8.right.left.left.left.right.right = true := by decide +kernel
theorem q8RLLLR : Tree.test a8 t8.right.left.left.left.right = true := Tree.join _ t8.right.left.left.left.right q8RLLLRL q8RLLLRR
theorem q8RLLL : Tree.test a8 t8.right.left.left.left = true := Tree.join _ t8.right.left.left.left q8RLLLL q8RLLLR
theorem q8RLLRLL : Tree.test a8 t8.right.left.left.right.left.left = true := by decide +kernel
theorem q8RLLRLR : Tree.test a8 t8.right.left.left.right.left.right = true := by decide +kernel
theorem q8RLLRL : Tree.test a8 t8.right.left.left.right.left = true := Tree.join _ t8.right.left.left.right.left q8RLLRLL q8RLLRLR
theorem q8RLLRRL : Tree.test a8 t8.right.left.left.right.right.left = true := by decide +kernel
theorem q8RLLRRR : Tree.test a8 t8.right.left.left.right.right.right = true := by decide +kernel
theorem q8RLLRR : Tree.test a8 t8.right.left.left.right.right = true := Tree.join _ t8.right.left.left.right.right q8RLLRRL q8RLLRRR
theorem q8RLLR : Tree.test a8 t8.right.left.left.right = true := Tree.join _ t8.right.left.left.right q8RLLRL q8RLLRR
theorem q8RLL : Tree.test a8 t8.right.left.left = true := Tree.join _ t8.right.left.left q8RLLL q8RLLR
theorem q8RLRLLL : Tree.test a8 t8.right.left.right.left.left.left = true := by decide +kernel
theorem q8RLRLLR : Tree.test a8 t8.right.left.right.left.left.right = true := by decide +kernel
theorem q8RLRLL : Tree.test a8 t8.right.left.right.left.left = true := Tree.join _ t8.right.left.right.left.left q8RLRLLL q8RLRLLR
theorem q8RLRLRL : Tree.test a8 t8.right.left.right.left.right.left = true := by decide +kernel
theorem q8RLRLRR : Tree.test a8 t8.right.left.right.left.right.right = true := by decide +kernel
theorem q8RLRLR : Tree.test a8 t8.right.left.right.left.right = true := Tree.join _ t8.right.left.right.left.right q8RLRLRL q8RLRLRR
theorem q8RLRL : Tree.test a8 t8.right.left.right.left = true := Tree.join _ t8.right.left.right.left q8RLRLL q8RLRLR
theorem q8RLRRLL : Tree.test a8 t8.right.left.right.right.left.left = true := by decide +kernel
theorem q8RLRRLR : Tree.test a8 t8.right.left.right.right.left.right = true := by decide +kernel
theorem q8RLRRL : Tree.test a8 t8.right.left.right.right.left = true := Tree.join _ t8.right.left.right.right.left q8RLRRLL q8RLRRLR
theorem q8RLRRRL : Tree.test a8 t8.right.left.right.right.right.left = true := by decide +kernel
theorem q8RLRRRR : Tree.test a8 t8.right.left.right.right.right.right = true := by decide +kernel
theorem q8RLRRR : Tree.test a8 t8.right.left.right.right.right = true := Tree.join _ t8.right.left.right.right.right q8RLRRRL q8RLRRRR
theorem q8RLRR : Tree.test a8 t8.right.left.right.right = true := Tree.join _ t8.right.left.right.right q8RLRRL q8RLRRR
theorem q8RLR : Tree.test a8 t8.right.left.right = true := Tree.join _ t8.right.left.right q8RLRL q8RLRR
theorem q8RL : Tree.test a8 t8.right.left = true := Tree.join _ t8.right.left q8RLL q8RLR

end Alias29.Integer.Recover.Load16

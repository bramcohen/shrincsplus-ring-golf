import Uniform2754Load23Defs
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q5RLLLLL : Tree.test a5 t5.right.left.left.left.left.left = true := by decide +kernel
theorem q5RLLLLR : Tree.test a5 t5.right.left.left.left.left.right = true := by decide +kernel
theorem q5RLLLL : Tree.test a5 t5.right.left.left.left.left = true := Tree.join _ t5.right.left.left.left.left q5RLLLLL q5RLLLLR
theorem q5RLLLRL : Tree.test a5 t5.right.left.left.left.right.left = true := by decide +kernel
theorem q5RLLLRR : Tree.test a5 t5.right.left.left.left.right.right = true := by decide +kernel
theorem q5RLLLR : Tree.test a5 t5.right.left.left.left.right = true := Tree.join _ t5.right.left.left.left.right q5RLLLRL q5RLLLRR
theorem q5RLLL : Tree.test a5 t5.right.left.left.left = true := Tree.join _ t5.right.left.left.left q5RLLLL q5RLLLR
theorem q5RLLRLL : Tree.test a5 t5.right.left.left.right.left.left = true := by decide +kernel
theorem q5RLLRLR : Tree.test a5 t5.right.left.left.right.left.right = true := by decide +kernel
theorem q5RLLRL : Tree.test a5 t5.right.left.left.right.left = true := Tree.join _ t5.right.left.left.right.left q5RLLRLL q5RLLRLR
theorem q5RLLRRL : Tree.test a5 t5.right.left.left.right.right.left = true := by decide +kernel
theorem q5RLLRRR : Tree.test a5 t5.right.left.left.right.right.right = true := by decide +kernel
theorem q5RLLRR : Tree.test a5 t5.right.left.left.right.right = true := Tree.join _ t5.right.left.left.right.right q5RLLRRL q5RLLRRR
theorem q5RLLR : Tree.test a5 t5.right.left.left.right = true := Tree.join _ t5.right.left.left.right q5RLLRL q5RLLRR
theorem q5RLL : Tree.test a5 t5.right.left.left = true := Tree.join _ t5.right.left.left q5RLLL q5RLLR
theorem q5RLRLLL : Tree.test a5 t5.right.left.right.left.left.left = true := by decide +kernel
theorem q5RLRLLR : Tree.test a5 t5.right.left.right.left.left.right = true := by decide +kernel
theorem q5RLRLL : Tree.test a5 t5.right.left.right.left.left = true := Tree.join _ t5.right.left.right.left.left q5RLRLLL q5RLRLLR
theorem q5RLRLRL : Tree.test a5 t5.right.left.right.left.right.left = true := by decide +kernel
theorem q5RLRLRR : Tree.test a5 t5.right.left.right.left.right.right = true := by decide +kernel
theorem q5RLRLR : Tree.test a5 t5.right.left.right.left.right = true := Tree.join _ t5.right.left.right.left.right q5RLRLRL q5RLRLRR
theorem q5RLRL : Tree.test a5 t5.right.left.right.left = true := Tree.join _ t5.right.left.right.left q5RLRLL q5RLRLR
theorem q5RLRRLL : Tree.test a5 t5.right.left.right.right.left.left = true := by decide +kernel
theorem q5RLRRLR : Tree.test a5 t5.right.left.right.right.left.right = true := by decide +kernel
theorem q5RLRRL : Tree.test a5 t5.right.left.right.right.left = true := Tree.join _ t5.right.left.right.right.left q5RLRRLL q5RLRRLR
theorem q5RLRRRL : Tree.test a5 t5.right.left.right.right.right.left = true := by decide +kernel
theorem q5RLRRRR : Tree.test a5 t5.right.left.right.right.right.right = true := by decide +kernel
theorem q5RLRRR : Tree.test a5 t5.right.left.right.right.right = true := Tree.join _ t5.right.left.right.right.right q5RLRRRL q5RLRRRR
theorem q5RLRR : Tree.test a5 t5.right.left.right.right = true := Tree.join _ t5.right.left.right.right q5RLRRL q5RLRRR
theorem q5RLR : Tree.test a5 t5.right.left.right = true := Tree.join _ t5.right.left.right q5RLRL q5RLRR
theorem q5RL : Tree.test a5 t5.right.left = true := Tree.join _ t5.right.left q5RLL q5RLR

end Alias29.Integer.Recover.Load23

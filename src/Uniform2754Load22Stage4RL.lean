import Uniform2754Load22Defs
noncomputable section
namespace Alias29.Integer.Recover.Load22
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4RLLLLL : Tree.test a4 t4.right.left.left.left.left.left = true := by decide +kernel
theorem q4RLLLLR : Tree.test a4 t4.right.left.left.left.left.right = true := by decide +kernel
theorem q4RLLLL : Tree.test a4 t4.right.left.left.left.left = true := Tree.join _ t4.right.left.left.left.left q4RLLLLL q4RLLLLR
theorem q4RLLLRL : Tree.test a4 t4.right.left.left.left.right.left = true := by decide +kernel
theorem q4RLLLRR : Tree.test a4 t4.right.left.left.left.right.right = true := by decide +kernel
theorem q4RLLLR : Tree.test a4 t4.right.left.left.left.right = true := Tree.join _ t4.right.left.left.left.right q4RLLLRL q4RLLLRR
theorem q4RLLL : Tree.test a4 t4.right.left.left.left = true := Tree.join _ t4.right.left.left.left q4RLLLL q4RLLLR
theorem q4RLLRLL : Tree.test a4 t4.right.left.left.right.left.left = true := by decide +kernel
theorem q4RLLRLR : Tree.test a4 t4.right.left.left.right.left.right = true := by decide +kernel
theorem q4RLLRL : Tree.test a4 t4.right.left.left.right.left = true := Tree.join _ t4.right.left.left.right.left q4RLLRLL q4RLLRLR
theorem q4RLLRRL : Tree.test a4 t4.right.left.left.right.right.left = true := by decide +kernel
theorem q4RLLRRR : Tree.test a4 t4.right.left.left.right.right.right = true := by decide +kernel
theorem q4RLLRR : Tree.test a4 t4.right.left.left.right.right = true := Tree.join _ t4.right.left.left.right.right q4RLLRRL q4RLLRRR
theorem q4RLLR : Tree.test a4 t4.right.left.left.right = true := Tree.join _ t4.right.left.left.right q4RLLRL q4RLLRR
theorem q4RLL : Tree.test a4 t4.right.left.left = true := Tree.join _ t4.right.left.left q4RLLL q4RLLR
theorem q4RLRLLL : Tree.test a4 t4.right.left.right.left.left.left = true := by decide +kernel
theorem q4RLRLLR : Tree.test a4 t4.right.left.right.left.left.right = true := by decide +kernel
theorem q4RLRLL : Tree.test a4 t4.right.left.right.left.left = true := Tree.join _ t4.right.left.right.left.left q4RLRLLL q4RLRLLR
theorem q4RLRLRL : Tree.test a4 t4.right.left.right.left.right.left = true := by decide +kernel
theorem q4RLRLRR : Tree.test a4 t4.right.left.right.left.right.right = true := by decide +kernel
theorem q4RLRLR : Tree.test a4 t4.right.left.right.left.right = true := Tree.join _ t4.right.left.right.left.right q4RLRLRL q4RLRLRR
theorem q4RLRL : Tree.test a4 t4.right.left.right.left = true := Tree.join _ t4.right.left.right.left q4RLRLL q4RLRLR
theorem q4RLRRLL : Tree.test a4 t4.right.left.right.right.left.left = true := by decide +kernel
theorem q4RLRRLR : Tree.test a4 t4.right.left.right.right.left.right = true := by decide +kernel
theorem q4RLRRL : Tree.test a4 t4.right.left.right.right.left = true := Tree.join _ t4.right.left.right.right.left q4RLRRLL q4RLRRLR
theorem q4RLRRRL : Tree.test a4 t4.right.left.right.right.right.left = true := by decide +kernel
theorem q4RLRRRR : Tree.test a4 t4.right.left.right.right.right.right = true := by decide +kernel
theorem q4RLRRR : Tree.test a4 t4.right.left.right.right.right = true := Tree.join _ t4.right.left.right.right.right q4RLRRRL q4RLRRRR
theorem q4RLRR : Tree.test a4 t4.right.left.right.right = true := Tree.join _ t4.right.left.right.right q4RLRRL q4RLRRR
theorem q4RLR : Tree.test a4 t4.right.left.right = true := Tree.join _ t4.right.left.right q4RLRL q4RLRR
theorem q4RL : Tree.test a4 t4.right.left = true := Tree.join _ t4.right.left q4RLL q4RLR

end Alias29.Integer.Recover.Load22

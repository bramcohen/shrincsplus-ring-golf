import Uniform2754Load23Defs
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7RRLLLL : Tree.test a7 t7.right.right.left.left.left.left = true := by decide +kernel
theorem q7RRLLLR : Tree.test a7 t7.right.right.left.left.left.right = true := by decide +kernel
theorem q7RRLLL : Tree.test a7 t7.right.right.left.left.left = true := Tree.join _ t7.right.right.left.left.left q7RRLLLL q7RRLLLR
theorem q7RRLLRL : Tree.test a7 t7.right.right.left.left.right.left = true := by decide +kernel
theorem q7RRLLRR : Tree.test a7 t7.right.right.left.left.right.right = true := by decide +kernel
theorem q7RRLLR : Tree.test a7 t7.right.right.left.left.right = true := Tree.join _ t7.right.right.left.left.right q7RRLLRL q7RRLLRR
theorem q7RRLL : Tree.test a7 t7.right.right.left.left = true := Tree.join _ t7.right.right.left.left q7RRLLL q7RRLLR
theorem q7RRLRLL : Tree.test a7 t7.right.right.left.right.left.left = true := by decide +kernel
theorem q7RRLRLR : Tree.test a7 t7.right.right.left.right.left.right = true := by decide +kernel
theorem q7RRLRL : Tree.test a7 t7.right.right.left.right.left = true := Tree.join _ t7.right.right.left.right.left q7RRLRLL q7RRLRLR
theorem q7RRLRRL : Tree.test a7 t7.right.right.left.right.right.left = true := by decide +kernel
theorem q7RRLRRR : Tree.test a7 t7.right.right.left.right.right.right = true := by decide +kernel
theorem q7RRLRR : Tree.test a7 t7.right.right.left.right.right = true := Tree.join _ t7.right.right.left.right.right q7RRLRRL q7RRLRRR
theorem q7RRLR : Tree.test a7 t7.right.right.left.right = true := Tree.join _ t7.right.right.left.right q7RRLRL q7RRLRR
theorem q7RRL : Tree.test a7 t7.right.right.left = true := Tree.join _ t7.right.right.left q7RRLL q7RRLR
theorem q7RRRLLL : Tree.test a7 t7.right.right.right.left.left.left = true := by decide +kernel
theorem q7RRRLLR : Tree.test a7 t7.right.right.right.left.left.right = true := by decide +kernel
theorem q7RRRLL : Tree.test a7 t7.right.right.right.left.left = true := Tree.join _ t7.right.right.right.left.left q7RRRLLL q7RRRLLR
theorem q7RRRLRL : Tree.test a7 t7.right.right.right.left.right.left = true := by decide +kernel
theorem q7RRRLRR : Tree.test a7 t7.right.right.right.left.right.right = true := by decide +kernel
theorem q7RRRLR : Tree.test a7 t7.right.right.right.left.right = true := Tree.join _ t7.right.right.right.left.right q7RRRLRL q7RRRLRR
theorem q7RRRL : Tree.test a7 t7.right.right.right.left = true := Tree.join _ t7.right.right.right.left q7RRRLL q7RRRLR
theorem q7RRRRLL : Tree.test a7 t7.right.right.right.right.left.left = true := by decide +kernel
theorem q7RRRRLR : Tree.test a7 t7.right.right.right.right.left.right = true := by decide +kernel
theorem q7RRRRL : Tree.test a7 t7.right.right.right.right.left = true := Tree.join _ t7.right.right.right.right.left q7RRRRLL q7RRRRLR
theorem q7RRRRRL : Tree.test a7 t7.right.right.right.right.right.left = true := by decide +kernel
theorem q7RRRRRR : Tree.test a7 t7.right.right.right.right.right.right = true := by decide +kernel
theorem q7RRRRR : Tree.test a7 t7.right.right.right.right.right = true := Tree.join _ t7.right.right.right.right.right q7RRRRRL q7RRRRRR
theorem q7RRRR : Tree.test a7 t7.right.right.right.right = true := Tree.join _ t7.right.right.right.right q7RRRRL q7RRRRR
theorem q7RRR : Tree.test a7 t7.right.right.right = true := Tree.join _ t7.right.right.right q7RRRL q7RRRR
theorem q7RR : Tree.test a7 t7.right.right = true := Tree.join _ t7.right.right q7RRL q7RRR

end Alias29.Integer.Recover.Load23

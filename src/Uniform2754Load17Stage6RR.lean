import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6RRLLLL : Tree.test a6 t6.right.right.left.left.left.left = true := by decide +kernel
theorem q6RRLLLR : Tree.test a6 t6.right.right.left.left.left.right = true := by decide +kernel
theorem q6RRLLL : Tree.test a6 t6.right.right.left.left.left = true := Tree.join _ t6.right.right.left.left.left q6RRLLLL q6RRLLLR
theorem q6RRLLRL : Tree.test a6 t6.right.right.left.left.right.left = true := by decide +kernel
theorem q6RRLLRR : Tree.test a6 t6.right.right.left.left.right.right = true := by decide +kernel
theorem q6RRLLR : Tree.test a6 t6.right.right.left.left.right = true := Tree.join _ t6.right.right.left.left.right q6RRLLRL q6RRLLRR
theorem q6RRLL : Tree.test a6 t6.right.right.left.left = true := Tree.join _ t6.right.right.left.left q6RRLLL q6RRLLR
theorem q6RRLRLL : Tree.test a6 t6.right.right.left.right.left.left = true := by decide +kernel
theorem q6RRLRLR : Tree.test a6 t6.right.right.left.right.left.right = true := by decide +kernel
theorem q6RRLRL : Tree.test a6 t6.right.right.left.right.left = true := Tree.join _ t6.right.right.left.right.left q6RRLRLL q6RRLRLR
theorem q6RRLRRL : Tree.test a6 t6.right.right.left.right.right.left = true := by decide +kernel
theorem q6RRLRRR : Tree.test a6 t6.right.right.left.right.right.right = true := by decide +kernel
theorem q6RRLRR : Tree.test a6 t6.right.right.left.right.right = true := Tree.join _ t6.right.right.left.right.right q6RRLRRL q6RRLRRR
theorem q6RRLR : Tree.test a6 t6.right.right.left.right = true := Tree.join _ t6.right.right.left.right q6RRLRL q6RRLRR
theorem q6RRL : Tree.test a6 t6.right.right.left = true := Tree.join _ t6.right.right.left q6RRLL q6RRLR
theorem q6RRRLLL : Tree.test a6 t6.right.right.right.left.left.left = true := by decide +kernel
theorem q6RRRLLR : Tree.test a6 t6.right.right.right.left.left.right = true := by decide +kernel
theorem q6RRRLL : Tree.test a6 t6.right.right.right.left.left = true := Tree.join _ t6.right.right.right.left.left q6RRRLLL q6RRRLLR
theorem q6RRRLRL : Tree.test a6 t6.right.right.right.left.right.left = true := by decide +kernel
theorem q6RRRLRR : Tree.test a6 t6.right.right.right.left.right.right = true := by decide +kernel
theorem q6RRRLR : Tree.test a6 t6.right.right.right.left.right = true := Tree.join _ t6.right.right.right.left.right q6RRRLRL q6RRRLRR
theorem q6RRRL : Tree.test a6 t6.right.right.right.left = true := Tree.join _ t6.right.right.right.left q6RRRLL q6RRRLR
theorem q6RRRRLL : Tree.test a6 t6.right.right.right.right.left.left = true := by decide +kernel
theorem q6RRRRLR : Tree.test a6 t6.right.right.right.right.left.right = true := by decide +kernel
theorem q6RRRRL : Tree.test a6 t6.right.right.right.right.left = true := Tree.join _ t6.right.right.right.right.left q6RRRRLL q6RRRRLR
theorem q6RRRRRL : Tree.test a6 t6.right.right.right.right.right.left = true := by decide +kernel
theorem q6RRRRRR : Tree.test a6 t6.right.right.right.right.right.right = true := by decide +kernel
theorem q6RRRRR : Tree.test a6 t6.right.right.right.right.right = true := Tree.join _ t6.right.right.right.right.right q6RRRRRL q6RRRRRR
theorem q6RRRR : Tree.test a6 t6.right.right.right.right = true := Tree.join _ t6.right.right.right.right q6RRRRL q6RRRRR
theorem q6RRR : Tree.test a6 t6.right.right.right = true := Tree.join _ t6.right.right.right q6RRRL q6RRRR
theorem q6RR : Tree.test a6 t6.right.right = true := Tree.join _ t6.right.right q6RRL q6RRR

end Alias29.Integer.Recover.Load17

import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q8RRLLLL : Tree.test a8 t8.right.right.left.left.left.left = true := by decide +kernel
theorem q8RRLLLR : Tree.test a8 t8.right.right.left.left.left.right = true := by decide +kernel
theorem q8RRLLL : Tree.test a8 t8.right.right.left.left.left = true := Tree.join _ t8.right.right.left.left.left q8RRLLLL q8RRLLLR
theorem q8RRLLRL : Tree.test a8 t8.right.right.left.left.right.left = true := by decide +kernel
theorem q8RRLLRR : Tree.test a8 t8.right.right.left.left.right.right = true := by decide +kernel
theorem q8RRLLR : Tree.test a8 t8.right.right.left.left.right = true := Tree.join _ t8.right.right.left.left.right q8RRLLRL q8RRLLRR
theorem q8RRLL : Tree.test a8 t8.right.right.left.left = true := Tree.join _ t8.right.right.left.left q8RRLLL q8RRLLR
theorem q8RRLRLL : Tree.test a8 t8.right.right.left.right.left.left = true := by decide +kernel
theorem q8RRLRLR : Tree.test a8 t8.right.right.left.right.left.right = true := by decide +kernel
theorem q8RRLRL : Tree.test a8 t8.right.right.left.right.left = true := Tree.join _ t8.right.right.left.right.left q8RRLRLL q8RRLRLR
theorem q8RRLRRL : Tree.test a8 t8.right.right.left.right.right.left = true := by decide +kernel
theorem q8RRLRRR : Tree.test a8 t8.right.right.left.right.right.right = true := by decide +kernel
theorem q8RRLRR : Tree.test a8 t8.right.right.left.right.right = true := Tree.join _ t8.right.right.left.right.right q8RRLRRL q8RRLRRR
theorem q8RRLR : Tree.test a8 t8.right.right.left.right = true := Tree.join _ t8.right.right.left.right q8RRLRL q8RRLRR
theorem q8RRL : Tree.test a8 t8.right.right.left = true := Tree.join _ t8.right.right.left q8RRLL q8RRLR
theorem q8RRRLLL : Tree.test a8 t8.right.right.right.left.left.left = true := by decide +kernel
theorem q8RRRLLR : Tree.test a8 t8.right.right.right.left.left.right = true := by decide +kernel
theorem q8RRRLL : Tree.test a8 t8.right.right.right.left.left = true := Tree.join _ t8.right.right.right.left.left q8RRRLLL q8RRRLLR
theorem q8RRRLRL : Tree.test a8 t8.right.right.right.left.right.left = true := by decide +kernel
theorem q8RRRLRR : Tree.test a8 t8.right.right.right.left.right.right = true := by decide +kernel
theorem q8RRRLR : Tree.test a8 t8.right.right.right.left.right = true := Tree.join _ t8.right.right.right.left.right q8RRRLRL q8RRRLRR
theorem q8RRRL : Tree.test a8 t8.right.right.right.left = true := Tree.join _ t8.right.right.right.left q8RRRLL q8RRRLR
theorem q8RRRRLL : Tree.test a8 t8.right.right.right.right.left.left = true := by decide +kernel
theorem q8RRRRLR : Tree.test a8 t8.right.right.right.right.left.right = true := by decide +kernel
theorem q8RRRRL : Tree.test a8 t8.right.right.right.right.left = true := Tree.join _ t8.right.right.right.right.left q8RRRRLL q8RRRRLR
theorem q8RRRRRL : Tree.test a8 t8.right.right.right.right.right.left = true := by decide +kernel
theorem q8RRRRRR : Tree.test a8 t8.right.right.right.right.right.right = true := by decide +kernel
theorem q8RRRRR : Tree.test a8 t8.right.right.right.right.right = true := Tree.join _ t8.right.right.right.right.right q8RRRRRL q8RRRRRR
theorem q8RRRR : Tree.test a8 t8.right.right.right.right = true := Tree.join _ t8.right.right.right.right q8RRRRL q8RRRRR
theorem q8RRR : Tree.test a8 t8.right.right.right = true := Tree.join _ t8.right.right.right q8RRRL q8RRRR
theorem q8RR : Tree.test a8 t8.right.right = true := Tree.join _ t8.right.right q8RRL q8RRR

end Alias29.Integer.Recover.Load16

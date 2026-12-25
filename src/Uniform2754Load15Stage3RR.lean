import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q3RRLLLL : Tree.test a3 t3.right.right.left.left.left.left = true := by decide +kernel
theorem q3RRLLLR : Tree.test a3 t3.right.right.left.left.left.right = true := by decide +kernel
theorem q3RRLLL : Tree.test a3 t3.right.right.left.left.left = true := Tree.join _ t3.right.right.left.left.left q3RRLLLL q3RRLLLR
theorem q3RRLLRL : Tree.test a3 t3.right.right.left.left.right.left = true := by decide +kernel
theorem q3RRLLRR : Tree.test a3 t3.right.right.left.left.right.right = true := by decide +kernel
theorem q3RRLLR : Tree.test a3 t3.right.right.left.left.right = true := Tree.join _ t3.right.right.left.left.right q3RRLLRL q3RRLLRR
theorem q3RRLL : Tree.test a3 t3.right.right.left.left = true := Tree.join _ t3.right.right.left.left q3RRLLL q3RRLLR
theorem q3RRLRLL : Tree.test a3 t3.right.right.left.right.left.left = true := by decide +kernel
theorem q3RRLRLR : Tree.test a3 t3.right.right.left.right.left.right = true := by decide +kernel
theorem q3RRLRL : Tree.test a3 t3.right.right.left.right.left = true := Tree.join _ t3.right.right.left.right.left q3RRLRLL q3RRLRLR
theorem q3RRLRRL : Tree.test a3 t3.right.right.left.right.right.left = true := by decide +kernel
theorem q3RRLRRR : Tree.test a3 t3.right.right.left.right.right.right = true := by decide +kernel
theorem q3RRLRR : Tree.test a3 t3.right.right.left.right.right = true := Tree.join _ t3.right.right.left.right.right q3RRLRRL q3RRLRRR
theorem q3RRLR : Tree.test a3 t3.right.right.left.right = true := Tree.join _ t3.right.right.left.right q3RRLRL q3RRLRR
theorem q3RRL : Tree.test a3 t3.right.right.left = true := Tree.join _ t3.right.right.left q3RRLL q3RRLR
theorem q3RRRLLL : Tree.test a3 t3.right.right.right.left.left.left = true := by decide +kernel
theorem q3RRRLLR : Tree.test a3 t3.right.right.right.left.left.right = true := by decide +kernel
theorem q3RRRLL : Tree.test a3 t3.right.right.right.left.left = true := Tree.join _ t3.right.right.right.left.left q3RRRLLL q3RRRLLR
theorem q3RRRLRL : Tree.test a3 t3.right.right.right.left.right.left = true := by decide +kernel
theorem q3RRRLRR : Tree.test a3 t3.right.right.right.left.right.right = true := by decide +kernel
theorem q3RRRLR : Tree.test a3 t3.right.right.right.left.right = true := Tree.join _ t3.right.right.right.left.right q3RRRLRL q3RRRLRR
theorem q3RRRL : Tree.test a3 t3.right.right.right.left = true := Tree.join _ t3.right.right.right.left q3RRRLL q3RRRLR
theorem q3RRRRLL : Tree.test a3 t3.right.right.right.right.left.left = true := by decide +kernel
theorem q3RRRRLR : Tree.test a3 t3.right.right.right.right.left.right = true := by decide +kernel
theorem q3RRRRL : Tree.test a3 t3.right.right.right.right.left = true := Tree.join _ t3.right.right.right.right.left q3RRRRLL q3RRRRLR
theorem q3RRRRRL : Tree.test a3 t3.right.right.right.right.right.left = true := by decide +kernel
theorem q3RRRRRR : Tree.test a3 t3.right.right.right.right.right.right = true := by decide +kernel
theorem q3RRRRR : Tree.test a3 t3.right.right.right.right.right = true := Tree.join _ t3.right.right.right.right.right q3RRRRRL q3RRRRRR
theorem q3RRRR : Tree.test a3 t3.right.right.right.right = true := Tree.join _ t3.right.right.right.right q3RRRRL q3RRRRR
theorem q3RRR : Tree.test a3 t3.right.right.right = true := Tree.join _ t3.right.right.right q3RRRL q3RRRR
theorem q3RR : Tree.test a3 t3.right.right = true := Tree.join _ t3.right.right q3RRL q3RRR

end Alias29.Integer.Recover.Load15

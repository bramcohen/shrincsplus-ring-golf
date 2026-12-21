import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1RRLLLL : Tree.test a1 t1.right.right.left.left.left.left = true := by decide +kernel
theorem q1RRLLLR : Tree.test a1 t1.right.right.left.left.left.right = true := by decide +kernel
theorem q1RRLLL : Tree.test a1 t1.right.right.left.left.left = true := Tree.join _ t1.right.right.left.left.left q1RRLLLL q1RRLLLR
theorem q1RRLLRL : Tree.test a1 t1.right.right.left.left.right.left = true := by decide +kernel
theorem q1RRLLRR : Tree.test a1 t1.right.right.left.left.right.right = true := by decide +kernel
theorem q1RRLLR : Tree.test a1 t1.right.right.left.left.right = true := Tree.join _ t1.right.right.left.left.right q1RRLLRL q1RRLLRR
theorem q1RRLL : Tree.test a1 t1.right.right.left.left = true := Tree.join _ t1.right.right.left.left q1RRLLL q1RRLLR
theorem q1RRLRLL : Tree.test a1 t1.right.right.left.right.left.left = true := by decide +kernel
theorem q1RRLRLR : Tree.test a1 t1.right.right.left.right.left.right = true := by decide +kernel
theorem q1RRLRL : Tree.test a1 t1.right.right.left.right.left = true := Tree.join _ t1.right.right.left.right.left q1RRLRLL q1RRLRLR
theorem q1RRLRRL : Tree.test a1 t1.right.right.left.right.right.left = true := by decide +kernel
theorem q1RRLRRR : Tree.test a1 t1.right.right.left.right.right.right = true := by decide +kernel
theorem q1RRLRR : Tree.test a1 t1.right.right.left.right.right = true := Tree.join _ t1.right.right.left.right.right q1RRLRRL q1RRLRRR
theorem q1RRLR : Tree.test a1 t1.right.right.left.right = true := Tree.join _ t1.right.right.left.right q1RRLRL q1RRLRR
theorem q1RRL : Tree.test a1 t1.right.right.left = true := Tree.join _ t1.right.right.left q1RRLL q1RRLR
theorem q1RRRLLL : Tree.test a1 t1.right.right.right.left.left.left = true := by decide +kernel
theorem q1RRRLLR : Tree.test a1 t1.right.right.right.left.left.right = true := by decide +kernel
theorem q1RRRLL : Tree.test a1 t1.right.right.right.left.left = true := Tree.join _ t1.right.right.right.left.left q1RRRLLL q1RRRLLR
theorem q1RRRLRL : Tree.test a1 t1.right.right.right.left.right.left = true := by decide +kernel
theorem q1RRRLRR : Tree.test a1 t1.right.right.right.left.right.right = true := by decide +kernel
theorem q1RRRLR : Tree.test a1 t1.right.right.right.left.right = true := Tree.join _ t1.right.right.right.left.right q1RRRLRL q1RRRLRR
theorem q1RRRL : Tree.test a1 t1.right.right.right.left = true := Tree.join _ t1.right.right.right.left q1RRRLL q1RRRLR
theorem q1RRRRLL : Tree.test a1 t1.right.right.right.right.left.left = true := by decide +kernel
theorem q1RRRRLR : Tree.test a1 t1.right.right.right.right.left.right = true := by decide +kernel
theorem q1RRRRL : Tree.test a1 t1.right.right.right.right.left = true := Tree.join _ t1.right.right.right.right.left q1RRRRLL q1RRRRLR
theorem q1RRRRRL : Tree.test a1 t1.right.right.right.right.right.left = true := by decide +kernel
theorem q1RRRRRR : Tree.test a1 t1.right.right.right.right.right.right = true := by decide +kernel
theorem q1RRRRR : Tree.test a1 t1.right.right.right.right.right = true := Tree.join _ t1.right.right.right.right.right q1RRRRRL q1RRRRRR
theorem q1RRRR : Tree.test a1 t1.right.right.right.right = true := Tree.join _ t1.right.right.right.right q1RRRRL q1RRRRR
theorem q1RRR : Tree.test a1 t1.right.right.right = true := Tree.join _ t1.right.right.right q1RRRL q1RRRR
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR

end Alias29.Integer.Recover.Load15

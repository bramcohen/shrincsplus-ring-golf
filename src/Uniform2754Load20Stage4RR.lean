import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4RRLLLL : Tree.test a4 t4.right.right.left.left.left.left = true := by decide +kernel
theorem q4RRLLLR : Tree.test a4 t4.right.right.left.left.left.right = true := by decide +kernel
theorem q4RRLLL : Tree.test a4 t4.right.right.left.left.left = true := Tree.join _ t4.right.right.left.left.left q4RRLLLL q4RRLLLR
theorem q4RRLLRL : Tree.test a4 t4.right.right.left.left.right.left = true := by decide +kernel
theorem q4RRLLRR : Tree.test a4 t4.right.right.left.left.right.right = true := by decide +kernel
theorem q4RRLLR : Tree.test a4 t4.right.right.left.left.right = true := Tree.join _ t4.right.right.left.left.right q4RRLLRL q4RRLLRR
theorem q4RRLL : Tree.test a4 t4.right.right.left.left = true := Tree.join _ t4.right.right.left.left q4RRLLL q4RRLLR
theorem q4RRLRLL : Tree.test a4 t4.right.right.left.right.left.left = true := by decide +kernel
theorem q4RRLRLR : Tree.test a4 t4.right.right.left.right.left.right = true := by decide +kernel
theorem q4RRLRL : Tree.test a4 t4.right.right.left.right.left = true := Tree.join _ t4.right.right.left.right.left q4RRLRLL q4RRLRLR
theorem q4RRLRRL : Tree.test a4 t4.right.right.left.right.right.left = true := by decide +kernel
theorem q4RRLRRR : Tree.test a4 t4.right.right.left.right.right.right = true := by decide +kernel
theorem q4RRLRR : Tree.test a4 t4.right.right.left.right.right = true := Tree.join _ t4.right.right.left.right.right q4RRLRRL q4RRLRRR
theorem q4RRLR : Tree.test a4 t4.right.right.left.right = true := Tree.join _ t4.right.right.left.right q4RRLRL q4RRLRR
theorem q4RRL : Tree.test a4 t4.right.right.left = true := Tree.join _ t4.right.right.left q4RRLL q4RRLR
theorem q4RRRLLL : Tree.test a4 t4.right.right.right.left.left.left = true := by decide +kernel
theorem q4RRRLLR : Tree.test a4 t4.right.right.right.left.left.right = true := by decide +kernel
theorem q4RRRLL : Tree.test a4 t4.right.right.right.left.left = true := Tree.join _ t4.right.right.right.left.left q4RRRLLL q4RRRLLR
theorem q4RRRLRL : Tree.test a4 t4.right.right.right.left.right.left = true := by decide +kernel
theorem q4RRRLRR : Tree.test a4 t4.right.right.right.left.right.right = true := by decide +kernel
theorem q4RRRLR : Tree.test a4 t4.right.right.right.left.right = true := Tree.join _ t4.right.right.right.left.right q4RRRLRL q4RRRLRR
theorem q4RRRL : Tree.test a4 t4.right.right.right.left = true := Tree.join _ t4.right.right.right.left q4RRRLL q4RRRLR
theorem q4RRRRLL : Tree.test a4 t4.right.right.right.right.left.left = true := by decide +kernel
theorem q4RRRRLR : Tree.test a4 t4.right.right.right.right.left.right = true := by decide +kernel
theorem q4RRRRL : Tree.test a4 t4.right.right.right.right.left = true := Tree.join _ t4.right.right.right.right.left q4RRRRLL q4RRRRLR
theorem q4RRRRRL : Tree.test a4 t4.right.right.right.right.right.left = true := by decide +kernel
theorem q4RRRRRR : Tree.test a4 t4.right.right.right.right.right.right = true := by decide +kernel
theorem q4RRRRR : Tree.test a4 t4.right.right.right.right.right = true := Tree.join _ t4.right.right.right.right.right q4RRRRRL q4RRRRRR
theorem q4RRRR : Tree.test a4 t4.right.right.right.right = true := Tree.join _ t4.right.right.right.right q4RRRRL q4RRRRR
theorem q4RRR : Tree.test a4 t4.right.right.right = true := Tree.join _ t4.right.right.right q4RRRL q4RRRR
theorem q4RR : Tree.test a4 t4.right.right = true := Tree.join _ t4.right.right q4RRL q4RRR

end Alias29.Integer.Recover.Load20

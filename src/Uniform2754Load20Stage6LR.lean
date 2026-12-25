import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q6LRLLLL : Tree.test a6 t6.left.right.left.left.left.left = true := by decide +kernel
theorem q6LRLLLR : Tree.test a6 t6.left.right.left.left.left.right = true := by decide +kernel
theorem q6LRLLL : Tree.test a6 t6.left.right.left.left.left = true := Tree.join _ t6.left.right.left.left.left q6LRLLLL q6LRLLLR
theorem q6LRLLRL : Tree.test a6 t6.left.right.left.left.right.left = true := by decide +kernel
theorem q6LRLLRR : Tree.test a6 t6.left.right.left.left.right.right = true := by decide +kernel
theorem q6LRLLR : Tree.test a6 t6.left.right.left.left.right = true := Tree.join _ t6.left.right.left.left.right q6LRLLRL q6LRLLRR
theorem q6LRLL : Tree.test a6 t6.left.right.left.left = true := Tree.join _ t6.left.right.left.left q6LRLLL q6LRLLR
theorem q6LRLRLL : Tree.test a6 t6.left.right.left.right.left.left = true := by decide +kernel
theorem q6LRLRLR : Tree.test a6 t6.left.right.left.right.left.right = true := by decide +kernel
theorem q6LRLRL : Tree.test a6 t6.left.right.left.right.left = true := Tree.join _ t6.left.right.left.right.left q6LRLRLL q6LRLRLR
theorem q6LRLRRL : Tree.test a6 t6.left.right.left.right.right.left = true := by decide +kernel
theorem q6LRLRRR : Tree.test a6 t6.left.right.left.right.right.right = true := by decide +kernel
theorem q6LRLRR : Tree.test a6 t6.left.right.left.right.right = true := Tree.join _ t6.left.right.left.right.right q6LRLRRL q6LRLRRR
theorem q6LRLR : Tree.test a6 t6.left.right.left.right = true := Tree.join _ t6.left.right.left.right q6LRLRL q6LRLRR
theorem q6LRL : Tree.test a6 t6.left.right.left = true := Tree.join _ t6.left.right.left q6LRLL q6LRLR
theorem q6LRRLLL : Tree.test a6 t6.left.right.right.left.left.left = true := by decide +kernel
theorem q6LRRLLR : Tree.test a6 t6.left.right.right.left.left.right = true := by decide +kernel
theorem q6LRRLL : Tree.test a6 t6.left.right.right.left.left = true := Tree.join _ t6.left.right.right.left.left q6LRRLLL q6LRRLLR
theorem q6LRRLRL : Tree.test a6 t6.left.right.right.left.right.left = true := by decide +kernel
theorem q6LRRLRR : Tree.test a6 t6.left.right.right.left.right.right = true := by decide +kernel
theorem q6LRRLR : Tree.test a6 t6.left.right.right.left.right = true := Tree.join _ t6.left.right.right.left.right q6LRRLRL q6LRRLRR
theorem q6LRRL : Tree.test a6 t6.left.right.right.left = true := Tree.join _ t6.left.right.right.left q6LRRLL q6LRRLR
theorem q6LRRRLL : Tree.test a6 t6.left.right.right.right.left.left = true := by decide +kernel
theorem q6LRRRLR : Tree.test a6 t6.left.right.right.right.left.right = true := by decide +kernel
theorem q6LRRRL : Tree.test a6 t6.left.right.right.right.left = true := Tree.join _ t6.left.right.right.right.left q6LRRRLL q6LRRRLR
theorem q6LRRRRL : Tree.test a6 t6.left.right.right.right.right.left = true := by decide +kernel
theorem q6LRRRRR : Tree.test a6 t6.left.right.right.right.right.right = true := by decide +kernel
theorem q6LRRRR : Tree.test a6 t6.left.right.right.right.right = true := Tree.join _ t6.left.right.right.right.right q6LRRRRL q6LRRRRR
theorem q6LRRR : Tree.test a6 t6.left.right.right.right = true := Tree.join _ t6.left.right.right.right q6LRRRL q6LRRRR
theorem q6LRR : Tree.test a6 t6.left.right.right = true := Tree.join _ t6.left.right.right q6LRRL q6LRRR
theorem q6LR : Tree.test a6 t6.left.right = true := Tree.join _ t6.left.right q6LRL q6LRR

end Alias29.Integer.Recover.Load20

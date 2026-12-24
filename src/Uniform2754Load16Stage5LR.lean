import Uniform2754Load16Defs
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q5LRLLLL : Tree.test a5 t5.left.right.left.left.left.left = true := by decide +kernel
theorem q5LRLLLR : Tree.test a5 t5.left.right.left.left.left.right = true := by decide +kernel
theorem q5LRLLL : Tree.test a5 t5.left.right.left.left.left = true := Tree.join _ t5.left.right.left.left.left q5LRLLLL q5LRLLLR
theorem q5LRLLRL : Tree.test a5 t5.left.right.left.left.right.left = true := by decide +kernel
theorem q5LRLLRR : Tree.test a5 t5.left.right.left.left.right.right = true := by decide +kernel
theorem q5LRLLR : Tree.test a5 t5.left.right.left.left.right = true := Tree.join _ t5.left.right.left.left.right q5LRLLRL q5LRLLRR
theorem q5LRLL : Tree.test a5 t5.left.right.left.left = true := Tree.join _ t5.left.right.left.left q5LRLLL q5LRLLR
theorem q5LRLRLL : Tree.test a5 t5.left.right.left.right.left.left = true := by decide +kernel
theorem q5LRLRLR : Tree.test a5 t5.left.right.left.right.left.right = true := by decide +kernel
theorem q5LRLRL : Tree.test a5 t5.left.right.left.right.left = true := Tree.join _ t5.left.right.left.right.left q5LRLRLL q5LRLRLR
theorem q5LRLRRL : Tree.test a5 t5.left.right.left.right.right.left = true := by decide +kernel
theorem q5LRLRRR : Tree.test a5 t5.left.right.left.right.right.right = true := by decide +kernel
theorem q5LRLRR : Tree.test a5 t5.left.right.left.right.right = true := Tree.join _ t5.left.right.left.right.right q5LRLRRL q5LRLRRR
theorem q5LRLR : Tree.test a5 t5.left.right.left.right = true := Tree.join _ t5.left.right.left.right q5LRLRL q5LRLRR
theorem q5LRL : Tree.test a5 t5.left.right.left = true := Tree.join _ t5.left.right.left q5LRLL q5LRLR
theorem q5LRRLLL : Tree.test a5 t5.left.right.right.left.left.left = true := by decide +kernel
theorem q5LRRLLR : Tree.test a5 t5.left.right.right.left.left.right = true := by decide +kernel
theorem q5LRRLL : Tree.test a5 t5.left.right.right.left.left = true := Tree.join _ t5.left.right.right.left.left q5LRRLLL q5LRRLLR
theorem q5LRRLRL : Tree.test a5 t5.left.right.right.left.right.left = true := by decide +kernel
theorem q5LRRLRR : Tree.test a5 t5.left.right.right.left.right.right = true := by decide +kernel
theorem q5LRRLR : Tree.test a5 t5.left.right.right.left.right = true := Tree.join _ t5.left.right.right.left.right q5LRRLRL q5LRRLRR
theorem q5LRRL : Tree.test a5 t5.left.right.right.left = true := Tree.join _ t5.left.right.right.left q5LRRLL q5LRRLR
theorem q5LRRRLL : Tree.test a5 t5.left.right.right.right.left.left = true := by decide +kernel
theorem q5LRRRLR : Tree.test a5 t5.left.right.right.right.left.right = true := by decide +kernel
theorem q5LRRRL : Tree.test a5 t5.left.right.right.right.left = true := Tree.join _ t5.left.right.right.right.left q5LRRRLL q5LRRRLR
theorem q5LRRRRL : Tree.test a5 t5.left.right.right.right.right.left = true := by decide +kernel
theorem q5LRRRRR : Tree.test a5 t5.left.right.right.right.right.right = true := by decide +kernel
theorem q5LRRRR : Tree.test a5 t5.left.right.right.right.right = true := Tree.join _ t5.left.right.right.right.right q5LRRRRL q5LRRRRR
theorem q5LRRR : Tree.test a5 t5.left.right.right.right = true := Tree.join _ t5.left.right.right.right q5LRRRL q5LRRRR
theorem q5LRR : Tree.test a5 t5.left.right.right = true := Tree.join _ t5.left.right.right q5LRRL q5LRRR
theorem q5LR : Tree.test a5 t5.left.right = true := Tree.join _ t5.left.right q5LRL q5LRR

end Alias29.Integer.Recover.Load16

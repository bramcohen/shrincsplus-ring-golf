import Uniform2754Load19Defs
noncomputable section
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q7LRLLLL : Tree.test a7 t7.left.right.left.left.left.left = true := by decide +kernel
theorem q7LRLLLR : Tree.test a7 t7.left.right.left.left.left.right = true := by decide +kernel
theorem q7LRLLL : Tree.test a7 t7.left.right.left.left.left = true := Tree.join _ t7.left.right.left.left.left q7LRLLLL q7LRLLLR
theorem q7LRLLRL : Tree.test a7 t7.left.right.left.left.right.left = true := by decide +kernel
theorem q7LRLLRR : Tree.test a7 t7.left.right.left.left.right.right = true := by decide +kernel
theorem q7LRLLR : Tree.test a7 t7.left.right.left.left.right = true := Tree.join _ t7.left.right.left.left.right q7LRLLRL q7LRLLRR
theorem q7LRLL : Tree.test a7 t7.left.right.left.left = true := Tree.join _ t7.left.right.left.left q7LRLLL q7LRLLR
theorem q7LRLRLL : Tree.test a7 t7.left.right.left.right.left.left = true := by decide +kernel
theorem q7LRLRLR : Tree.test a7 t7.left.right.left.right.left.right = true := by decide +kernel
theorem q7LRLRL : Tree.test a7 t7.left.right.left.right.left = true := Tree.join _ t7.left.right.left.right.left q7LRLRLL q7LRLRLR
theorem q7LRLRRL : Tree.test a7 t7.left.right.left.right.right.left = true := by decide +kernel
theorem q7LRLRRR : Tree.test a7 t7.left.right.left.right.right.right = true := by decide +kernel
theorem q7LRLRR : Tree.test a7 t7.left.right.left.right.right = true := Tree.join _ t7.left.right.left.right.right q7LRLRRL q7LRLRRR
theorem q7LRLR : Tree.test a7 t7.left.right.left.right = true := Tree.join _ t7.left.right.left.right q7LRLRL q7LRLRR
theorem q7LRL : Tree.test a7 t7.left.right.left = true := Tree.join _ t7.left.right.left q7LRLL q7LRLR
theorem q7LRRLLL : Tree.test a7 t7.left.right.right.left.left.left = true := by decide +kernel
theorem q7LRRLLR : Tree.test a7 t7.left.right.right.left.left.right = true := by decide +kernel
theorem q7LRRLL : Tree.test a7 t7.left.right.right.left.left = true := Tree.join _ t7.left.right.right.left.left q7LRRLLL q7LRRLLR
theorem q7LRRLRL : Tree.test a7 t7.left.right.right.left.right.left = true := by decide +kernel
theorem q7LRRLRR : Tree.test a7 t7.left.right.right.left.right.right = true := by decide +kernel
theorem q7LRRLR : Tree.test a7 t7.left.right.right.left.right = true := Tree.join _ t7.left.right.right.left.right q7LRRLRL q7LRRLRR
theorem q7LRRL : Tree.test a7 t7.left.right.right.left = true := Tree.join _ t7.left.right.right.left q7LRRLL q7LRRLR
theorem q7LRRRLL : Tree.test a7 t7.left.right.right.right.left.left = true := by decide +kernel
theorem q7LRRRLR : Tree.test a7 t7.left.right.right.right.left.right = true := by decide +kernel
theorem q7LRRRL : Tree.test a7 t7.left.right.right.right.left = true := Tree.join _ t7.left.right.right.right.left q7LRRRLL q7LRRRLR
theorem q7LRRRRL : Tree.test a7 t7.left.right.right.right.right.left = true := by decide +kernel
theorem q7LRRRRR : Tree.test a7 t7.left.right.right.right.right.right = true := by decide +kernel
theorem q7LRRRR : Tree.test a7 t7.left.right.right.right.right = true := Tree.join _ t7.left.right.right.right.right q7LRRRRL q7LRRRRR
theorem q7LRRR : Tree.test a7 t7.left.right.right.right = true := Tree.join _ t7.left.right.right.right q7LRRRL q7LRRRR
theorem q7LRR : Tree.test a7 t7.left.right.right = true := Tree.join _ t7.left.right.right q7LRRL q7LRRR
theorem q7LR : Tree.test a7 t7.left.right = true := Tree.join _ t7.left.right q7LRL q7LRR

end Alias29.Integer.Recover.Load19

import Uniform2754Load23Defs
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q3LRLLLL : Tree.test a3 t3.left.right.left.left.left.left = true := by decide +kernel
theorem q3LRLLLR : Tree.test a3 t3.left.right.left.left.left.right = true := by decide +kernel
theorem q3LRLLL : Tree.test a3 t3.left.right.left.left.left = true := Tree.join _ t3.left.right.left.left.left q3LRLLLL q3LRLLLR
theorem q3LRLLRL : Tree.test a3 t3.left.right.left.left.right.left = true := by decide +kernel
theorem q3LRLLRR : Tree.test a3 t3.left.right.left.left.right.right = true := by decide +kernel
theorem q3LRLLR : Tree.test a3 t3.left.right.left.left.right = true := Tree.join _ t3.left.right.left.left.right q3LRLLRL q3LRLLRR
theorem q3LRLL : Tree.test a3 t3.left.right.left.left = true := Tree.join _ t3.left.right.left.left q3LRLLL q3LRLLR
theorem q3LRLRLL : Tree.test a3 t3.left.right.left.right.left.left = true := by decide +kernel
theorem q3LRLRLR : Tree.test a3 t3.left.right.left.right.left.right = true := by decide +kernel
theorem q3LRLRL : Tree.test a3 t3.left.right.left.right.left = true := Tree.join _ t3.left.right.left.right.left q3LRLRLL q3LRLRLR
theorem q3LRLRRL : Tree.test a3 t3.left.right.left.right.right.left = true := by decide +kernel
theorem q3LRLRRR : Tree.test a3 t3.left.right.left.right.right.right = true := by decide +kernel
theorem q3LRLRR : Tree.test a3 t3.left.right.left.right.right = true := Tree.join _ t3.left.right.left.right.right q3LRLRRL q3LRLRRR
theorem q3LRLR : Tree.test a3 t3.left.right.left.right = true := Tree.join _ t3.left.right.left.right q3LRLRL q3LRLRR
theorem q3LRL : Tree.test a3 t3.left.right.left = true := Tree.join _ t3.left.right.left q3LRLL q3LRLR
theorem q3LRRLLL : Tree.test a3 t3.left.right.right.left.left.left = true := by decide +kernel
theorem q3LRRLLR : Tree.test a3 t3.left.right.right.left.left.right = true := by decide +kernel
theorem q3LRRLL : Tree.test a3 t3.left.right.right.left.left = true := Tree.join _ t3.left.right.right.left.left q3LRRLLL q3LRRLLR
theorem q3LRRLRL : Tree.test a3 t3.left.right.right.left.right.left = true := by decide +kernel
theorem q3LRRLRR : Tree.test a3 t3.left.right.right.left.right.right = true := by decide +kernel
theorem q3LRRLR : Tree.test a3 t3.left.right.right.left.right = true := Tree.join _ t3.left.right.right.left.right q3LRRLRL q3LRRLRR
theorem q3LRRL : Tree.test a3 t3.left.right.right.left = true := Tree.join _ t3.left.right.right.left q3LRRLL q3LRRLR
theorem q3LRRRLL : Tree.test a3 t3.left.right.right.right.left.left = true := by decide +kernel
theorem q3LRRRLR : Tree.test a3 t3.left.right.right.right.left.right = true := by decide +kernel
theorem q3LRRRL : Tree.test a3 t3.left.right.right.right.left = true := Tree.join _ t3.left.right.right.right.left q3LRRRLL q3LRRRLR
theorem q3LRRRRL : Tree.test a3 t3.left.right.right.right.right.left = true := by decide +kernel
theorem q3LRRRRR : Tree.test a3 t3.left.right.right.right.right.right = true := by decide +kernel
theorem q3LRRRR : Tree.test a3 t3.left.right.right.right.right = true := Tree.join _ t3.left.right.right.right.right q3LRRRRL q3LRRRRR
theorem q3LRRR : Tree.test a3 t3.left.right.right.right = true := Tree.join _ t3.left.right.right.right q3LRRRL q3LRRRR
theorem q3LRR : Tree.test a3 t3.left.right.right = true := Tree.join _ t3.left.right.right q3LRRL q3LRRR
theorem q3LR : Tree.test a3 t3.left.right = true := Tree.join _ t3.left.right q3LRL q3LRR

end Alias29.Integer.Recover.Load23

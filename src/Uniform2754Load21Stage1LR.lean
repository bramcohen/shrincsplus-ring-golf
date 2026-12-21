import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LRLLLL : Tree.test a1 t1.left.right.left.left.left.left = true := by decide +kernel
theorem q1LRLLLR : Tree.test a1 t1.left.right.left.left.left.right = true := by decide +kernel
theorem q1LRLLL : Tree.test a1 t1.left.right.left.left.left = true := Tree.join _ t1.left.right.left.left.left q1LRLLLL q1LRLLLR
theorem q1LRLLRL : Tree.test a1 t1.left.right.left.left.right.left = true := by decide +kernel
theorem q1LRLLRR : Tree.test a1 t1.left.right.left.left.right.right = true := by decide +kernel
theorem q1LRLLR : Tree.test a1 t1.left.right.left.left.right = true := Tree.join _ t1.left.right.left.left.right q1LRLLRL q1LRLLRR
theorem q1LRLL : Tree.test a1 t1.left.right.left.left = true := Tree.join _ t1.left.right.left.left q1LRLLL q1LRLLR
theorem q1LRLRLL : Tree.test a1 t1.left.right.left.right.left.left = true := by decide +kernel
theorem q1LRLRLR : Tree.test a1 t1.left.right.left.right.left.right = true := by decide +kernel
theorem q1LRLRL : Tree.test a1 t1.left.right.left.right.left = true := Tree.join _ t1.left.right.left.right.left q1LRLRLL q1LRLRLR
theorem q1LRLRRL : Tree.test a1 t1.left.right.left.right.right.left = true := by decide +kernel
theorem q1LRLRRR : Tree.test a1 t1.left.right.left.right.right.right = true := by decide +kernel
theorem q1LRLRR : Tree.test a1 t1.left.right.left.right.right = true := Tree.join _ t1.left.right.left.right.right q1LRLRRL q1LRLRRR
theorem q1LRLR : Tree.test a1 t1.left.right.left.right = true := Tree.join _ t1.left.right.left.right q1LRLRL q1LRLRR
theorem q1LRL : Tree.test a1 t1.left.right.left = true := Tree.join _ t1.left.right.left q1LRLL q1LRLR
theorem q1LRRLLL : Tree.test a1 t1.left.right.right.left.left.left = true := by decide +kernel
theorem q1LRRLLR : Tree.test a1 t1.left.right.right.left.left.right = true := by decide +kernel
theorem q1LRRLL : Tree.test a1 t1.left.right.right.left.left = true := Tree.join _ t1.left.right.right.left.left q1LRRLLL q1LRRLLR
theorem q1LRRLRL : Tree.test a1 t1.left.right.right.left.right.left = true := by decide +kernel
theorem q1LRRLRR : Tree.test a1 t1.left.right.right.left.right.right = true := by decide +kernel
theorem q1LRRLR : Tree.test a1 t1.left.right.right.left.right = true := Tree.join _ t1.left.right.right.left.right q1LRRLRL q1LRRLRR
theorem q1LRRL : Tree.test a1 t1.left.right.right.left = true := Tree.join _ t1.left.right.right.left q1LRRLL q1LRRLR
theorem q1LRRRLL : Tree.test a1 t1.left.right.right.right.left.left = true := by decide +kernel
theorem q1LRRRLR : Tree.test a1 t1.left.right.right.right.left.right = true := by decide +kernel
theorem q1LRRRL : Tree.test a1 t1.left.right.right.right.left = true := Tree.join _ t1.left.right.right.right.left q1LRRRLL q1LRRRLR
theorem q1LRRRRL : Tree.test a1 t1.left.right.right.right.right.left = true := by decide +kernel
theorem q1LRRRRR : Tree.test a1 t1.left.right.right.right.right.right = true := by decide +kernel
theorem q1LRRRR : Tree.test a1 t1.left.right.right.right.right = true := Tree.join _ t1.left.right.right.right.right q1LRRRRL q1LRRRRR
theorem q1LRRR : Tree.test a1 t1.left.right.right.right = true := Tree.join _ t1.left.right.right.right q1LRRRL q1LRRRR
theorem q1LRR : Tree.test a1 t1.left.right.right = true := Tree.join _ t1.left.right.right q1LRRL q1LRRR
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR

end Alias29.Integer.Recover.Load21

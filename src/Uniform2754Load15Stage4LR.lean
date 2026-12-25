import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q4LRLLLL : Tree.test a4 t4.left.right.left.left.left.left = true := by decide +kernel
theorem q4LRLLLR : Tree.test a4 t4.left.right.left.left.left.right = true := by decide +kernel
theorem q4LRLLL : Tree.test a4 t4.left.right.left.left.left = true := Tree.join _ t4.left.right.left.left.left q4LRLLLL q4LRLLLR
theorem q4LRLLRL : Tree.test a4 t4.left.right.left.left.right.left = true := by decide +kernel
theorem q4LRLLRR : Tree.test a4 t4.left.right.left.left.right.right = true := by decide +kernel
theorem q4LRLLR : Tree.test a4 t4.left.right.left.left.right = true := Tree.join _ t4.left.right.left.left.right q4LRLLRL q4LRLLRR
theorem q4LRLL : Tree.test a4 t4.left.right.left.left = true := Tree.join _ t4.left.right.left.left q4LRLLL q4LRLLR
theorem q4LRLRLL : Tree.test a4 t4.left.right.left.right.left.left = true := by decide +kernel
theorem q4LRLRLR : Tree.test a4 t4.left.right.left.right.left.right = true := by decide +kernel
theorem q4LRLRL : Tree.test a4 t4.left.right.left.right.left = true := Tree.join _ t4.left.right.left.right.left q4LRLRLL q4LRLRLR
theorem q4LRLRRL : Tree.test a4 t4.left.right.left.right.right.left = true := by decide +kernel
theorem q4LRLRRR : Tree.test a4 t4.left.right.left.right.right.right = true := by decide +kernel
theorem q4LRLRR : Tree.test a4 t4.left.right.left.right.right = true := Tree.join _ t4.left.right.left.right.right q4LRLRRL q4LRLRRR
theorem q4LRLR : Tree.test a4 t4.left.right.left.right = true := Tree.join _ t4.left.right.left.right q4LRLRL q4LRLRR
theorem q4LRL : Tree.test a4 t4.left.right.left = true := Tree.join _ t4.left.right.left q4LRLL q4LRLR
theorem q4LRRLLL : Tree.test a4 t4.left.right.right.left.left.left = true := by decide +kernel
theorem q4LRRLLR : Tree.test a4 t4.left.right.right.left.left.right = true := by decide +kernel
theorem q4LRRLL : Tree.test a4 t4.left.right.right.left.left = true := Tree.join _ t4.left.right.right.left.left q4LRRLLL q4LRRLLR
theorem q4LRRLRL : Tree.test a4 t4.left.right.right.left.right.left = true := by decide +kernel
theorem q4LRRLRR : Tree.test a4 t4.left.right.right.left.right.right = true := by decide +kernel
theorem q4LRRLR : Tree.test a4 t4.left.right.right.left.right = true := Tree.join _ t4.left.right.right.left.right q4LRRLRL q4LRRLRR
theorem q4LRRL : Tree.test a4 t4.left.right.right.left = true := Tree.join _ t4.left.right.right.left q4LRRLL q4LRRLR
theorem q4LRRRLL : Tree.test a4 t4.left.right.right.right.left.left = true := by decide +kernel
theorem q4LRRRLR : Tree.test a4 t4.left.right.right.right.left.right = true := by decide +kernel
theorem q4LRRRL : Tree.test a4 t4.left.right.right.right.left = true := Tree.join _ t4.left.right.right.right.left q4LRRRLL q4LRRRLR
theorem q4LRRRRL : Tree.test a4 t4.left.right.right.right.right.left = true := by decide +kernel
theorem q4LRRRRR : Tree.test a4 t4.left.right.right.right.right.right = true := by decide +kernel
theorem q4LRRRR : Tree.test a4 t4.left.right.right.right.right = true := Tree.join _ t4.left.right.right.right.right q4LRRRRL q4LRRRRR
theorem q4LRRR : Tree.test a4 t4.left.right.right.right = true := Tree.join _ t4.left.right.right.right q4LRRRL q4LRRRR
theorem q4LRR : Tree.test a4 t4.left.right.right = true := Tree.join _ t4.left.right.right q4LRRL q4LRRR
theorem q4LR : Tree.test a4 t4.left.right = true := Tree.join _ t4.left.right q4LRL q4LRR

end Alias29.Integer.Recover.Load15

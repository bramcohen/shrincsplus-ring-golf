import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q6LLLLLL : Tree.test a6 t6.left.left.left.left.left.left = true := by decide +kernel
theorem q6LLLLLR : Tree.test a6 t6.left.left.left.left.left.right = true := by decide +kernel
theorem q6LLLLL : Tree.test a6 t6.left.left.left.left.left = true := Tree.join _ t6.left.left.left.left.left q6LLLLLL q6LLLLLR
theorem q6LLLLRL : Tree.test a6 t6.left.left.left.left.right.left = true := by decide +kernel
theorem q6LLLLRR : Tree.test a6 t6.left.left.left.left.right.right = true := by decide +kernel
theorem q6LLLLR : Tree.test a6 t6.left.left.left.left.right = true := Tree.join _ t6.left.left.left.left.right q6LLLLRL q6LLLLRR
theorem q6LLLL : Tree.test a6 t6.left.left.left.left = true := Tree.join _ t6.left.left.left.left q6LLLLL q6LLLLR
theorem q6LLLRLL : Tree.test a6 t6.left.left.left.right.left.left = true := by decide +kernel
theorem q6LLLRLR : Tree.test a6 t6.left.left.left.right.left.right = true := by decide +kernel
theorem q6LLLRL : Tree.test a6 t6.left.left.left.right.left = true := Tree.join _ t6.left.left.left.right.left q6LLLRLL q6LLLRLR
theorem q6LLLRRL : Tree.test a6 t6.left.left.left.right.right.left = true := by decide +kernel
theorem q6LLLRRR : Tree.test a6 t6.left.left.left.right.right.right = true := by decide +kernel
theorem q6LLLRR : Tree.test a6 t6.left.left.left.right.right = true := Tree.join _ t6.left.left.left.right.right q6LLLRRL q6LLLRRR
theorem q6LLLR : Tree.test a6 t6.left.left.left.right = true := Tree.join _ t6.left.left.left.right q6LLLRL q6LLLRR
theorem q6LLL : Tree.test a6 t6.left.left.left = true := Tree.join _ t6.left.left.left q6LLLL q6LLLR
theorem q6LLRLLL : Tree.test a6 t6.left.left.right.left.left.left = true := by decide +kernel
theorem q6LLRLLR : Tree.test a6 t6.left.left.right.left.left.right = true := by decide +kernel
theorem q6LLRLL : Tree.test a6 t6.left.left.right.left.left = true := Tree.join _ t6.left.left.right.left.left q6LLRLLL q6LLRLLR
theorem q6LLRLRL : Tree.test a6 t6.left.left.right.left.right.left = true := by decide +kernel
theorem q6LLRLRR : Tree.test a6 t6.left.left.right.left.right.right = true := by decide +kernel
theorem q6LLRLR : Tree.test a6 t6.left.left.right.left.right = true := Tree.join _ t6.left.left.right.left.right q6LLRLRL q6LLRLRR
theorem q6LLRL : Tree.test a6 t6.left.left.right.left = true := Tree.join _ t6.left.left.right.left q6LLRLL q6LLRLR
theorem q6LLRRLL : Tree.test a6 t6.left.left.right.right.left.left = true := by decide +kernel
theorem q6LLRRLR : Tree.test a6 t6.left.left.right.right.left.right = true := by decide +kernel
theorem q6LLRRL : Tree.test a6 t6.left.left.right.right.left = true := Tree.join _ t6.left.left.right.right.left q6LLRRLL q6LLRRLR
theorem q6LLRRRL : Tree.test a6 t6.left.left.right.right.right.left = true := by decide +kernel
theorem q6LLRRRR : Tree.test a6 t6.left.left.right.right.right.right = true := by decide +kernel
theorem q6LLRRR : Tree.test a6 t6.left.left.right.right.right = true := Tree.join _ t6.left.left.right.right.right q6LLRRRL q6LLRRRR
theorem q6LLRR : Tree.test a6 t6.left.left.right.right = true := Tree.join _ t6.left.left.right.right q6LLRRL q6LLRRR
theorem q6LLR : Tree.test a6 t6.left.left.right = true := Tree.join _ t6.left.left.right q6LLRL q6LLRR
theorem q6LL : Tree.test a6 t6.left.left = true := Tree.join _ t6.left.left q6LLL q6LLR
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
theorem q6L : Tree.test a6 t6.left = true := Tree.join _ t6.left q6LL q6LR
theorem q6RLLLLL : Tree.test a6 t6.right.left.left.left.left.left = true := by decide +kernel
theorem q6RLLLLR : Tree.test a6 t6.right.left.left.left.left.right = true := by decide +kernel
theorem q6RLLLL : Tree.test a6 t6.right.left.left.left.left = true := Tree.join _ t6.right.left.left.left.left q6RLLLLL q6RLLLLR
theorem q6RLLLRL : Tree.test a6 t6.right.left.left.left.right.left = true := by decide +kernel
theorem q6RLLLRR : Tree.test a6 t6.right.left.left.left.right.right = true := by decide +kernel
theorem q6RLLLR : Tree.test a6 t6.right.left.left.left.right = true := Tree.join _ t6.right.left.left.left.right q6RLLLRL q6RLLLRR
theorem q6RLLL : Tree.test a6 t6.right.left.left.left = true := Tree.join _ t6.right.left.left.left q6RLLLL q6RLLLR
theorem q6RLLRLL : Tree.test a6 t6.right.left.left.right.left.left = true := by decide +kernel
theorem q6RLLRLR : Tree.test a6 t6.right.left.left.right.left.right = true := by decide +kernel
theorem q6RLLRL : Tree.test a6 t6.right.left.left.right.left = true := Tree.join _ t6.right.left.left.right.left q6RLLRLL q6RLLRLR
theorem q6RLLRRL : Tree.test a6 t6.right.left.left.right.right.left = true := by decide +kernel
theorem q6RLLRRR : Tree.test a6 t6.right.left.left.right.right.right = true := by decide +kernel
theorem q6RLLRR : Tree.test a6 t6.right.left.left.right.right = true := Tree.join _ t6.right.left.left.right.right q6RLLRRL q6RLLRRR
theorem q6RLLR : Tree.test a6 t6.right.left.left.right = true := Tree.join _ t6.right.left.left.right q6RLLRL q6RLLRR
theorem q6RLL : Tree.test a6 t6.right.left.left = true := Tree.join _ t6.right.left.left q6RLLL q6RLLR
theorem q6RLRLLL : Tree.test a6 t6.right.left.right.left.left.left = true := by decide +kernel
theorem q6RLRLLR : Tree.test a6 t6.right.left.right.left.left.right = true := by decide +kernel
theorem q6RLRLL : Tree.test a6 t6.right.left.right.left.left = true := Tree.join _ t6.right.left.right.left.left q6RLRLLL q6RLRLLR
theorem q6RLRLRL : Tree.test a6 t6.right.left.right.left.right.left = true := by decide +kernel
theorem q6RLRLRR : Tree.test a6 t6.right.left.right.left.right.right = true := by decide +kernel
theorem q6RLRLR : Tree.test a6 t6.right.left.right.left.right = true := Tree.join _ t6.right.left.right.left.right q6RLRLRL q6RLRLRR
theorem q6RLRL : Tree.test a6 t6.right.left.right.left = true := Tree.join _ t6.right.left.right.left q6RLRLL q6RLRLR
theorem q6RLRRLL : Tree.test a6 t6.right.left.right.right.left.left = true := by decide +kernel
theorem q6RLRRLR : Tree.test a6 t6.right.left.right.right.left.right = true := by decide +kernel
theorem q6RLRRL : Tree.test a6 t6.right.left.right.right.left = true := Tree.join _ t6.right.left.right.right.left q6RLRRLL q6RLRRLR
theorem q6RLRRRL : Tree.test a6 t6.right.left.right.right.right.left = true := by decide +kernel
theorem q6RLRRRR : Tree.test a6 t6.right.left.right.right.right.right = true := by decide +kernel
theorem q6RLRRR : Tree.test a6 t6.right.left.right.right.right = true := Tree.join _ t6.right.left.right.right.right q6RLRRRL q6RLRRRR
theorem q6RLRR : Tree.test a6 t6.right.left.right.right = true := Tree.join _ t6.right.left.right.right q6RLRRL q6RLRRR
theorem q6RLR : Tree.test a6 t6.right.left.right = true := Tree.join _ t6.right.left.right q6RLRL q6RLRR
theorem q6RL : Tree.test a6 t6.right.left = true := Tree.join _ t6.right.left q6RLL q6RLR
theorem q6RRLLLL : Tree.test a6 t6.right.right.left.left.left.left = true := by decide +kernel
theorem q6RRLLLR : Tree.test a6 t6.right.right.left.left.left.right = true := by decide +kernel
theorem q6RRLLL : Tree.test a6 t6.right.right.left.left.left = true := Tree.join _ t6.right.right.left.left.left q6RRLLLL q6RRLLLR
theorem q6RRLLRL : Tree.test a6 t6.right.right.left.left.right.left = true := by decide +kernel
theorem q6RRLLRR : Tree.test a6 t6.right.right.left.left.right.right = true := by decide +kernel
theorem q6RRLLR : Tree.test a6 t6.right.right.left.left.right = true := Tree.join _ t6.right.right.left.left.right q6RRLLRL q6RRLLRR
theorem q6RRLL : Tree.test a6 t6.right.right.left.left = true := Tree.join _ t6.right.right.left.left q6RRLLL q6RRLLR
theorem q6RRLRLL : Tree.test a6 t6.right.right.left.right.left.left = true := by decide +kernel
theorem q6RRLRLR : Tree.test a6 t6.right.right.left.right.left.right = true := by decide +kernel
theorem q6RRLRL : Tree.test a6 t6.right.right.left.right.left = true := Tree.join _ t6.right.right.left.right.left q6RRLRLL q6RRLRLR
theorem q6RRLRRL : Tree.test a6 t6.right.right.left.right.right.left = true := by decide +kernel
theorem q6RRLRRR : Tree.test a6 t6.right.right.left.right.right.right = true := by decide +kernel
theorem q6RRLRR : Tree.test a6 t6.right.right.left.right.right = true := Tree.join _ t6.right.right.left.right.right q6RRLRRL q6RRLRRR
theorem q6RRLR : Tree.test a6 t6.right.right.left.right = true := Tree.join _ t6.right.right.left.right q6RRLRL q6RRLRR
theorem q6RRL : Tree.test a6 t6.right.right.left = true := Tree.join _ t6.right.right.left q6RRLL q6RRLR
theorem q6RRRLLL : Tree.test a6 t6.right.right.right.left.left.left = true := by decide +kernel
theorem q6RRRLLR : Tree.test a6 t6.right.right.right.left.left.right = true := by decide +kernel
theorem q6RRRLL : Tree.test a6 t6.right.right.right.left.left = true := Tree.join _ t6.right.right.right.left.left q6RRRLLL q6RRRLLR
theorem q6RRRLRL : Tree.test a6 t6.right.right.right.left.right.left = true := by decide +kernel
theorem q6RRRLRR : Tree.test a6 t6.right.right.right.left.right.right = true := by decide +kernel
theorem q6RRRLR : Tree.test a6 t6.right.right.right.left.right = true := Tree.join _ t6.right.right.right.left.right q6RRRLRL q6RRRLRR
theorem q6RRRL : Tree.test a6 t6.right.right.right.left = true := Tree.join _ t6.right.right.right.left q6RRRLL q6RRRLR
theorem q6RRRRLL : Tree.test a6 t6.right.right.right.right.left.left = true := by decide +kernel
theorem q6RRRRLR : Tree.test a6 t6.right.right.right.right.left.right = true := by decide +kernel
theorem q6RRRRL : Tree.test a6 t6.right.right.right.right.left = true := Tree.join _ t6.right.right.right.right.left q6RRRRLL q6RRRRLR
theorem q6RRRRRL : Tree.test a6 t6.right.right.right.right.right.left = true := by decide +kernel
theorem q6RRRRRR : Tree.test a6 t6.right.right.right.right.right.right = true := by decide +kernel
theorem q6RRRRR : Tree.test a6 t6.right.right.right.right.right = true := Tree.join _ t6.right.right.right.right.right q6RRRRRL q6RRRRRR
theorem q6RRRR : Tree.test a6 t6.right.right.right.right = true := Tree.join _ t6.right.right.right.right q6RRRRL q6RRRRR
theorem q6RRR : Tree.test a6 t6.right.right.right = true := Tree.join _ t6.right.right.right q6RRRL q6RRRR
theorem q6RR : Tree.test a6 t6.right.right = true := Tree.join _ t6.right.right q6RRL q6RRR
theorem q6R : Tree.test a6 t6.right = true := Tree.join _ t6.right q6RL q6RR
theorem q6 : Tree.test a6 t6 = true := Tree.join _ t6 q6L q6R

end Alias29.Integer.Recover.Load18

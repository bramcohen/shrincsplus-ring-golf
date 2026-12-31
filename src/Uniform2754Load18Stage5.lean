import Uniform2754Load18Defs
set_option debug.skipKernelTC false
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q5LLLLLL : Tree.test a5 t5.left.left.left.left.left.left = true := by decide +kernel
theorem q5LLLLLR : Tree.test a5 t5.left.left.left.left.left.right = true := by decide +kernel
theorem q5LLLLL : Tree.test a5 t5.left.left.left.left.left = true := Tree.join _ t5.left.left.left.left.left q5LLLLLL q5LLLLLR
theorem q5LLLLRL : Tree.test a5 t5.left.left.left.left.right.left = true := by decide +kernel
theorem q5LLLLRR : Tree.test a5 t5.left.left.left.left.right.right = true := by decide +kernel
theorem q5LLLLR : Tree.test a5 t5.left.left.left.left.right = true := Tree.join _ t5.left.left.left.left.right q5LLLLRL q5LLLLRR
theorem q5LLLL : Tree.test a5 t5.left.left.left.left = true := Tree.join _ t5.left.left.left.left q5LLLLL q5LLLLR
theorem q5LLLRLL : Tree.test a5 t5.left.left.left.right.left.left = true := by decide +kernel
theorem q5LLLRLR : Tree.test a5 t5.left.left.left.right.left.right = true := by decide +kernel
theorem q5LLLRL : Tree.test a5 t5.left.left.left.right.left = true := Tree.join _ t5.left.left.left.right.left q5LLLRLL q5LLLRLR
theorem q5LLLRRL : Tree.test a5 t5.left.left.left.right.right.left = true := by decide +kernel
theorem q5LLLRRR : Tree.test a5 t5.left.left.left.right.right.right = true := by decide +kernel
theorem q5LLLRR : Tree.test a5 t5.left.left.left.right.right = true := Tree.join _ t5.left.left.left.right.right q5LLLRRL q5LLLRRR
theorem q5LLLR : Tree.test a5 t5.left.left.left.right = true := Tree.join _ t5.left.left.left.right q5LLLRL q5LLLRR
theorem q5LLL : Tree.test a5 t5.left.left.left = true := Tree.join _ t5.left.left.left q5LLLL q5LLLR
theorem q5LLRLLL : Tree.test a5 t5.left.left.right.left.left.left = true := by decide +kernel
theorem q5LLRLLR : Tree.test a5 t5.left.left.right.left.left.right = true := by decide +kernel
theorem q5LLRLL : Tree.test a5 t5.left.left.right.left.left = true := Tree.join _ t5.left.left.right.left.left q5LLRLLL q5LLRLLR
theorem q5LLRLRL : Tree.test a5 t5.left.left.right.left.right.left = true := by decide +kernel
theorem q5LLRLRR : Tree.test a5 t5.left.left.right.left.right.right = true := by decide +kernel
theorem q5LLRLR : Tree.test a5 t5.left.left.right.left.right = true := Tree.join _ t5.left.left.right.left.right q5LLRLRL q5LLRLRR
theorem q5LLRL : Tree.test a5 t5.left.left.right.left = true := Tree.join _ t5.left.left.right.left q5LLRLL q5LLRLR
theorem q5LLRRLL : Tree.test a5 t5.left.left.right.right.left.left = true := by decide +kernel
theorem q5LLRRLR : Tree.test a5 t5.left.left.right.right.left.right = true := by decide +kernel
theorem q5LLRRL : Tree.test a5 t5.left.left.right.right.left = true := Tree.join _ t5.left.left.right.right.left q5LLRRLL q5LLRRLR
theorem q5LLRRRL : Tree.test a5 t5.left.left.right.right.right.left = true := by decide +kernel
theorem q5LLRRRR : Tree.test a5 t5.left.left.right.right.right.right = true := by decide +kernel
theorem q5LLRRR : Tree.test a5 t5.left.left.right.right.right = true := Tree.join _ t5.left.left.right.right.right q5LLRRRL q5LLRRRR
theorem q5LLRR : Tree.test a5 t5.left.left.right.right = true := Tree.join _ t5.left.left.right.right q5LLRRL q5LLRRR
theorem q5LLR : Tree.test a5 t5.left.left.right = true := Tree.join _ t5.left.left.right q5LLRL q5LLRR
theorem q5LL : Tree.test a5 t5.left.left = true := Tree.join _ t5.left.left q5LLL q5LLR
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
theorem q5L : Tree.test a5 t5.left = true := Tree.join _ t5.left q5LL q5LR
theorem q5RLLLLL : Tree.test a5 t5.right.left.left.left.left.left = true := by decide +kernel
theorem q5RLLLLR : Tree.test a5 t5.right.left.left.left.left.right = true := by decide +kernel
theorem q5RLLLL : Tree.test a5 t5.right.left.left.left.left = true := Tree.join _ t5.right.left.left.left.left q5RLLLLL q5RLLLLR
theorem q5RLLLRL : Tree.test a5 t5.right.left.left.left.right.left = true := by decide +kernel
theorem q5RLLLRR : Tree.test a5 t5.right.left.left.left.right.right = true := by decide +kernel
theorem q5RLLLR : Tree.test a5 t5.right.left.left.left.right = true := Tree.join _ t5.right.left.left.left.right q5RLLLRL q5RLLLRR
theorem q5RLLL : Tree.test a5 t5.right.left.left.left = true := Tree.join _ t5.right.left.left.left q5RLLLL q5RLLLR
theorem q5RLLRLL : Tree.test a5 t5.right.left.left.right.left.left = true := by decide +kernel
theorem q5RLLRLR : Tree.test a5 t5.right.left.left.right.left.right = true := by decide +kernel
theorem q5RLLRL : Tree.test a5 t5.right.left.left.right.left = true := Tree.join _ t5.right.left.left.right.left q5RLLRLL q5RLLRLR
theorem q5RLLRRL : Tree.test a5 t5.right.left.left.right.right.left = true := by decide +kernel
theorem q5RLLRRR : Tree.test a5 t5.right.left.left.right.right.right = true := by decide +kernel
theorem q5RLLRR : Tree.test a5 t5.right.left.left.right.right = true := Tree.join _ t5.right.left.left.right.right q5RLLRRL q5RLLRRR
theorem q5RLLR : Tree.test a5 t5.right.left.left.right = true := Tree.join _ t5.right.left.left.right q5RLLRL q5RLLRR
theorem q5RLL : Tree.test a5 t5.right.left.left = true := Tree.join _ t5.right.left.left q5RLLL q5RLLR
theorem q5RLRLLL : Tree.test a5 t5.right.left.right.left.left.left = true := by decide +kernel
theorem q5RLRLLR : Tree.test a5 t5.right.left.right.left.left.right = true := by decide +kernel
theorem q5RLRLL : Tree.test a5 t5.right.left.right.left.left = true := Tree.join _ t5.right.left.right.left.left q5RLRLLL q5RLRLLR
theorem q5RLRLRL : Tree.test a5 t5.right.left.right.left.right.left = true := by decide +kernel
theorem q5RLRLRR : Tree.test a5 t5.right.left.right.left.right.right = true := by decide +kernel
theorem q5RLRLR : Tree.test a5 t5.right.left.right.left.right = true := Tree.join _ t5.right.left.right.left.right q5RLRLRL q5RLRLRR
theorem q5RLRL : Tree.test a5 t5.right.left.right.left = true := Tree.join _ t5.right.left.right.left q5RLRLL q5RLRLR
theorem q5RLRRLL : Tree.test a5 t5.right.left.right.right.left.left = true := by decide +kernel
theorem q5RLRRLR : Tree.test a5 t5.right.left.right.right.left.right = true := by decide +kernel
theorem q5RLRRL : Tree.test a5 t5.right.left.right.right.left = true := Tree.join _ t5.right.left.right.right.left q5RLRRLL q5RLRRLR
theorem q5RLRRRL : Tree.test a5 t5.right.left.right.right.right.left = true := by decide +kernel
theorem q5RLRRRR : Tree.test a5 t5.right.left.right.right.right.right = true := by decide +kernel
theorem q5RLRRR : Tree.test a5 t5.right.left.right.right.right = true := Tree.join _ t5.right.left.right.right.right q5RLRRRL q5RLRRRR
theorem q5RLRR : Tree.test a5 t5.right.left.right.right = true := Tree.join _ t5.right.left.right.right q5RLRRL q5RLRRR
theorem q5RLR : Tree.test a5 t5.right.left.right = true := Tree.join _ t5.right.left.right q5RLRL q5RLRR
theorem q5RL : Tree.test a5 t5.right.left = true := Tree.join _ t5.right.left q5RLL q5RLR
theorem q5RRLLLL : Tree.test a5 t5.right.right.left.left.left.left = true := by decide +kernel
theorem q5RRLLLR : Tree.test a5 t5.right.right.left.left.left.right = true := by decide +kernel
theorem q5RRLLL : Tree.test a5 t5.right.right.left.left.left = true := Tree.join _ t5.right.right.left.left.left q5RRLLLL q5RRLLLR
theorem q5RRLLRL : Tree.test a5 t5.right.right.left.left.right.left = true := by decide +kernel
theorem q5RRLLRR : Tree.test a5 t5.right.right.left.left.right.right = true := by decide +kernel
theorem q5RRLLR : Tree.test a5 t5.right.right.left.left.right = true := Tree.join _ t5.right.right.left.left.right q5RRLLRL q5RRLLRR
theorem q5RRLL : Tree.test a5 t5.right.right.left.left = true := Tree.join _ t5.right.right.left.left q5RRLLL q5RRLLR
theorem q5RRLRLL : Tree.test a5 t5.right.right.left.right.left.left = true := by decide +kernel
theorem q5RRLRLR : Tree.test a5 t5.right.right.left.right.left.right = true := by decide +kernel
theorem q5RRLRL : Tree.test a5 t5.right.right.left.right.left = true := Tree.join _ t5.right.right.left.right.left q5RRLRLL q5RRLRLR
theorem q5RRLRRL : Tree.test a5 t5.right.right.left.right.right.left = true := by decide +kernel
theorem q5RRLRRR : Tree.test a5 t5.right.right.left.right.right.right = true := by decide +kernel
theorem q5RRLRR : Tree.test a5 t5.right.right.left.right.right = true := Tree.join _ t5.right.right.left.right.right q5RRLRRL q5RRLRRR
theorem q5RRLR : Tree.test a5 t5.right.right.left.right = true := Tree.join _ t5.right.right.left.right q5RRLRL q5RRLRR
theorem q5RRL : Tree.test a5 t5.right.right.left = true := Tree.join _ t5.right.right.left q5RRLL q5RRLR
theorem q5RRRLLL : Tree.test a5 t5.right.right.right.left.left.left = true := by decide +kernel
theorem q5RRRLLR : Tree.test a5 t5.right.right.right.left.left.right = true := by decide +kernel
theorem q5RRRLL : Tree.test a5 t5.right.right.right.left.left = true := Tree.join _ t5.right.right.right.left.left q5RRRLLL q5RRRLLR
theorem q5RRRLRL : Tree.test a5 t5.right.right.right.left.right.left = true := by decide +kernel
theorem q5RRRLRR : Tree.test a5 t5.right.right.right.left.right.right = true := by decide +kernel
theorem q5RRRLR : Tree.test a5 t5.right.right.right.left.right = true := Tree.join _ t5.right.right.right.left.right q5RRRLRL q5RRRLRR
theorem q5RRRL : Tree.test a5 t5.right.right.right.left = true := Tree.join _ t5.right.right.right.left q5RRRLL q5RRRLR
theorem q5RRRRLL : Tree.test a5 t5.right.right.right.right.left.left = true := by decide +kernel
theorem q5RRRRLR : Tree.test a5 t5.right.right.right.right.left.right = true := by decide +kernel
theorem q5RRRRL : Tree.test a5 t5.right.right.right.right.left = true := Tree.join _ t5.right.right.right.right.left q5RRRRLL q5RRRRLR
theorem q5RRRRRL : Tree.test a5 t5.right.right.right.right.right.left = true := by decide +kernel
theorem q5RRRRRR : Tree.test a5 t5.right.right.right.right.right.right = true := by decide +kernel
theorem q5RRRRR : Tree.test a5 t5.right.right.right.right.right = true := Tree.join _ t5.right.right.right.right.right q5RRRRRL q5RRRRRR
theorem q5RRRR : Tree.test a5 t5.right.right.right.right = true := Tree.join _ t5.right.right.right.right q5RRRRL q5RRRRR
theorem q5RRR : Tree.test a5 t5.right.right.right = true := Tree.join _ t5.right.right.right q5RRRL q5RRRR
theorem q5RR : Tree.test a5 t5.right.right = true := Tree.join _ t5.right.right q5RRL q5RRR
theorem q5R : Tree.test a5 t5.right = true := Tree.join _ t5.right q5RL q5RR
theorem q5 : Tree.test a5 t5 = true := Tree.join _ t5 q5L q5R

end Alias29.Integer.Recover.Load18

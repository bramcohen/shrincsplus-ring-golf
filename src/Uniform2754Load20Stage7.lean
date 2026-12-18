import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q7LLLLLL : Tree.test a7 t7.left.left.left.left.left.left = true := by decide +kernel
theorem q7LLLLLR : Tree.test a7 t7.left.left.left.left.left.right = true := by decide +kernel
theorem q7LLLLL : Tree.test a7 t7.left.left.left.left.left = true := Tree.join _ t7.left.left.left.left.left q7LLLLLL q7LLLLLR
theorem q7LLLLRL : Tree.test a7 t7.left.left.left.left.right.left = true := by decide +kernel
theorem q7LLLLRR : Tree.test a7 t7.left.left.left.left.right.right = true := by decide +kernel
theorem q7LLLLR : Tree.test a7 t7.left.left.left.left.right = true := Tree.join _ t7.left.left.left.left.right q7LLLLRL q7LLLLRR
theorem q7LLLL : Tree.test a7 t7.left.left.left.left = true := Tree.join _ t7.left.left.left.left q7LLLLL q7LLLLR
theorem q7LLLRLL : Tree.test a7 t7.left.left.left.right.left.left = true := by decide +kernel
theorem q7LLLRLR : Tree.test a7 t7.left.left.left.right.left.right = true := by decide +kernel
theorem q7LLLRL : Tree.test a7 t7.left.left.left.right.left = true := Tree.join _ t7.left.left.left.right.left q7LLLRLL q7LLLRLR
theorem q7LLLRRL : Tree.test a7 t7.left.left.left.right.right.left = true := by decide +kernel
theorem q7LLLRRR : Tree.test a7 t7.left.left.left.right.right.right = true := by decide +kernel
theorem q7LLLRR : Tree.test a7 t7.left.left.left.right.right = true := Tree.join _ t7.left.left.left.right.right q7LLLRRL q7LLLRRR
theorem q7LLLR : Tree.test a7 t7.left.left.left.right = true := Tree.join _ t7.left.left.left.right q7LLLRL q7LLLRR
theorem q7LLL : Tree.test a7 t7.left.left.left = true := Tree.join _ t7.left.left.left q7LLLL q7LLLR
theorem q7LLRLLL : Tree.test a7 t7.left.left.right.left.left.left = true := by decide +kernel
theorem q7LLRLLR : Tree.test a7 t7.left.left.right.left.left.right = true := by decide +kernel
theorem q7LLRLL : Tree.test a7 t7.left.left.right.left.left = true := Tree.join _ t7.left.left.right.left.left q7LLRLLL q7LLRLLR
theorem q7LLRLRL : Tree.test a7 t7.left.left.right.left.right.left = true := by decide +kernel
theorem q7LLRLRR : Tree.test a7 t7.left.left.right.left.right.right = true := by decide +kernel
theorem q7LLRLR : Tree.test a7 t7.left.left.right.left.right = true := Tree.join _ t7.left.left.right.left.right q7LLRLRL q7LLRLRR
theorem q7LLRL : Tree.test a7 t7.left.left.right.left = true := Tree.join _ t7.left.left.right.left q7LLRLL q7LLRLR
theorem q7LLRRLL : Tree.test a7 t7.left.left.right.right.left.left = true := by decide +kernel
theorem q7LLRRLR : Tree.test a7 t7.left.left.right.right.left.right = true := by decide +kernel
theorem q7LLRRL : Tree.test a7 t7.left.left.right.right.left = true := Tree.join _ t7.left.left.right.right.left q7LLRRLL q7LLRRLR
theorem q7LLRRRL : Tree.test a7 t7.left.left.right.right.right.left = true := by decide +kernel
theorem q7LLRRRR : Tree.test a7 t7.left.left.right.right.right.right = true := by decide +kernel
theorem q7LLRRR : Tree.test a7 t7.left.left.right.right.right = true := Tree.join _ t7.left.left.right.right.right q7LLRRRL q7LLRRRR
theorem q7LLRR : Tree.test a7 t7.left.left.right.right = true := Tree.join _ t7.left.left.right.right q7LLRRL q7LLRRR
theorem q7LLR : Tree.test a7 t7.left.left.right = true := Tree.join _ t7.left.left.right q7LLRL q7LLRR
theorem q7LL : Tree.test a7 t7.left.left = true := Tree.join _ t7.left.left q7LLL q7LLR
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
theorem q7L : Tree.test a7 t7.left = true := Tree.join _ t7.left q7LL q7LR
theorem q7RLLLLL : Tree.test a7 t7.right.left.left.left.left.left = true := by decide +kernel
theorem q7RLLLLR : Tree.test a7 t7.right.left.left.left.left.right = true := by decide +kernel
theorem q7RLLLL : Tree.test a7 t7.right.left.left.left.left = true := Tree.join _ t7.right.left.left.left.left q7RLLLLL q7RLLLLR
theorem q7RLLLRL : Tree.test a7 t7.right.left.left.left.right.left = true := by decide +kernel
theorem q7RLLLRR : Tree.test a7 t7.right.left.left.left.right.right = true := by decide +kernel
theorem q7RLLLR : Tree.test a7 t7.right.left.left.left.right = true := Tree.join _ t7.right.left.left.left.right q7RLLLRL q7RLLLRR
theorem q7RLLL : Tree.test a7 t7.right.left.left.left = true := Tree.join _ t7.right.left.left.left q7RLLLL q7RLLLR
theorem q7RLLRLL : Tree.test a7 t7.right.left.left.right.left.left = true := by decide +kernel
theorem q7RLLRLR : Tree.test a7 t7.right.left.left.right.left.right = true := by decide +kernel
theorem q7RLLRL : Tree.test a7 t7.right.left.left.right.left = true := Tree.join _ t7.right.left.left.right.left q7RLLRLL q7RLLRLR
theorem q7RLLRRL : Tree.test a7 t7.right.left.left.right.right.left = true := by decide +kernel
theorem q7RLLRRR : Tree.test a7 t7.right.left.left.right.right.right = true := by decide +kernel
theorem q7RLLRR : Tree.test a7 t7.right.left.left.right.right = true := Tree.join _ t7.right.left.left.right.right q7RLLRRL q7RLLRRR
theorem q7RLLR : Tree.test a7 t7.right.left.left.right = true := Tree.join _ t7.right.left.left.right q7RLLRL q7RLLRR
theorem q7RLL : Tree.test a7 t7.right.left.left = true := Tree.join _ t7.right.left.left q7RLLL q7RLLR
theorem q7RLRLLL : Tree.test a7 t7.right.left.right.left.left.left = true := by decide +kernel
theorem q7RLRLLR : Tree.test a7 t7.right.left.right.left.left.right = true := by decide +kernel
theorem q7RLRLL : Tree.test a7 t7.right.left.right.left.left = true := Tree.join _ t7.right.left.right.left.left q7RLRLLL q7RLRLLR
theorem q7RLRLRL : Tree.test a7 t7.right.left.right.left.right.left = true := by decide +kernel
theorem q7RLRLRR : Tree.test a7 t7.right.left.right.left.right.right = true := by decide +kernel
theorem q7RLRLR : Tree.test a7 t7.right.left.right.left.right = true := Tree.join _ t7.right.left.right.left.right q7RLRLRL q7RLRLRR
theorem q7RLRL : Tree.test a7 t7.right.left.right.left = true := Tree.join _ t7.right.left.right.left q7RLRLL q7RLRLR
theorem q7RLRRLL : Tree.test a7 t7.right.left.right.right.left.left = true := by decide +kernel
theorem q7RLRRLR : Tree.test a7 t7.right.left.right.right.left.right = true := by decide +kernel
theorem q7RLRRL : Tree.test a7 t7.right.left.right.right.left = true := Tree.join _ t7.right.left.right.right.left q7RLRRLL q7RLRRLR
theorem q7RLRRRL : Tree.test a7 t7.right.left.right.right.right.left = true := by decide +kernel
theorem q7RLRRRR : Tree.test a7 t7.right.left.right.right.right.right = true := by decide +kernel
theorem q7RLRRR : Tree.test a7 t7.right.left.right.right.right = true := Tree.join _ t7.right.left.right.right.right q7RLRRRL q7RLRRRR
theorem q7RLRR : Tree.test a7 t7.right.left.right.right = true := Tree.join _ t7.right.left.right.right q7RLRRL q7RLRRR
theorem q7RLR : Tree.test a7 t7.right.left.right = true := Tree.join _ t7.right.left.right q7RLRL q7RLRR
theorem q7RL : Tree.test a7 t7.right.left = true := Tree.join _ t7.right.left q7RLL q7RLR
theorem q7RRLLLL : Tree.test a7 t7.right.right.left.left.left.left = true := by decide +kernel
theorem q7RRLLLR : Tree.test a7 t7.right.right.left.left.left.right = true := by decide +kernel
theorem q7RRLLL : Tree.test a7 t7.right.right.left.left.left = true := Tree.join _ t7.right.right.left.left.left q7RRLLLL q7RRLLLR
theorem q7RRLLRL : Tree.test a7 t7.right.right.left.left.right.left = true := by decide +kernel
theorem q7RRLLRR : Tree.test a7 t7.right.right.left.left.right.right = true := by decide +kernel
theorem q7RRLLR : Tree.test a7 t7.right.right.left.left.right = true := Tree.join _ t7.right.right.left.left.right q7RRLLRL q7RRLLRR
theorem q7RRLL : Tree.test a7 t7.right.right.left.left = true := Tree.join _ t7.right.right.left.left q7RRLLL q7RRLLR
theorem q7RRLRLL : Tree.test a7 t7.right.right.left.right.left.left = true := by decide +kernel
theorem q7RRLRLR : Tree.test a7 t7.right.right.left.right.left.right = true := by decide +kernel
theorem q7RRLRL : Tree.test a7 t7.right.right.left.right.left = true := Tree.join _ t7.right.right.left.right.left q7RRLRLL q7RRLRLR
theorem q7RRLRRL : Tree.test a7 t7.right.right.left.right.right.left = true := by decide +kernel
theorem q7RRLRRR : Tree.test a7 t7.right.right.left.right.right.right = true := by decide +kernel
theorem q7RRLRR : Tree.test a7 t7.right.right.left.right.right = true := Tree.join _ t7.right.right.left.right.right q7RRLRRL q7RRLRRR
theorem q7RRLR : Tree.test a7 t7.right.right.left.right = true := Tree.join _ t7.right.right.left.right q7RRLRL q7RRLRR
theorem q7RRL : Tree.test a7 t7.right.right.left = true := Tree.join _ t7.right.right.left q7RRLL q7RRLR
theorem q7RRRLLL : Tree.test a7 t7.right.right.right.left.left.left = true := by decide +kernel
theorem q7RRRLLR : Tree.test a7 t7.right.right.right.left.left.right = true := by decide +kernel
theorem q7RRRLL : Tree.test a7 t7.right.right.right.left.left = true := Tree.join _ t7.right.right.right.left.left q7RRRLLL q7RRRLLR
theorem q7RRRLRL : Tree.test a7 t7.right.right.right.left.right.left = true := by decide +kernel
theorem q7RRRLRR : Tree.test a7 t7.right.right.right.left.right.right = true := by decide +kernel
theorem q7RRRLR : Tree.test a7 t7.right.right.right.left.right = true := Tree.join _ t7.right.right.right.left.right q7RRRLRL q7RRRLRR
theorem q7RRRL : Tree.test a7 t7.right.right.right.left = true := Tree.join _ t7.right.right.right.left q7RRRLL q7RRRLR
theorem q7RRRRLL : Tree.test a7 t7.right.right.right.right.left.left = true := by decide +kernel
theorem q7RRRRLR : Tree.test a7 t7.right.right.right.right.left.right = true := by decide +kernel
theorem q7RRRRL : Tree.test a7 t7.right.right.right.right.left = true := Tree.join _ t7.right.right.right.right.left q7RRRRLL q7RRRRLR
theorem q7RRRRRL : Tree.test a7 t7.right.right.right.right.right.left = true := by decide +kernel
theorem q7RRRRRR : Tree.test a7 t7.right.right.right.right.right.right = true := by decide +kernel
theorem q7RRRRR : Tree.test a7 t7.right.right.right.right.right = true := Tree.join _ t7.right.right.right.right.right q7RRRRRL q7RRRRRR
theorem q7RRRR : Tree.test a7 t7.right.right.right.right = true := Tree.join _ t7.right.right.right.right q7RRRRL q7RRRRR
theorem q7RRR : Tree.test a7 t7.right.right.right = true := Tree.join _ t7.right.right.right q7RRRL q7RRRR
theorem q7RR : Tree.test a7 t7.right.right = true := Tree.join _ t7.right.right q7RRL q7RRR
theorem q7R : Tree.test a7 t7.right = true := Tree.join _ t7.right q7RL q7RR
theorem q7 : Tree.test a7 t7 = true := Tree.join _ t7 q7L q7R

end Alias29.Integer.Recover.Load20

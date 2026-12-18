import Uniform2754Load20Defs
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q8LLLLLL : Tree.test a8 t8.left.left.left.left.left.left = true := by decide +kernel
theorem q8LLLLLR : Tree.test a8 t8.left.left.left.left.left.right = true := by decide +kernel
theorem q8LLLLL : Tree.test a8 t8.left.left.left.left.left = true := Tree.join _ t8.left.left.left.left.left q8LLLLLL q8LLLLLR
theorem q8LLLLRL : Tree.test a8 t8.left.left.left.left.right.left = true := by decide +kernel
theorem q8LLLLRR : Tree.test a8 t8.left.left.left.left.right.right = true := by decide +kernel
theorem q8LLLLR : Tree.test a8 t8.left.left.left.left.right = true := Tree.join _ t8.left.left.left.left.right q8LLLLRL q8LLLLRR
theorem q8LLLL : Tree.test a8 t8.left.left.left.left = true := Tree.join _ t8.left.left.left.left q8LLLLL q8LLLLR
theorem q8LLLRLL : Tree.test a8 t8.left.left.left.right.left.left = true := by decide +kernel
theorem q8LLLRLR : Tree.test a8 t8.left.left.left.right.left.right = true := by decide +kernel
theorem q8LLLRL : Tree.test a8 t8.left.left.left.right.left = true := Tree.join _ t8.left.left.left.right.left q8LLLRLL q8LLLRLR
theorem q8LLLRRL : Tree.test a8 t8.left.left.left.right.right.left = true := by decide +kernel
theorem q8LLLRRR : Tree.test a8 t8.left.left.left.right.right.right = true := by decide +kernel
theorem q8LLLRR : Tree.test a8 t8.left.left.left.right.right = true := Tree.join _ t8.left.left.left.right.right q8LLLRRL q8LLLRRR
theorem q8LLLR : Tree.test a8 t8.left.left.left.right = true := Tree.join _ t8.left.left.left.right q8LLLRL q8LLLRR
theorem q8LLL : Tree.test a8 t8.left.left.left = true := Tree.join _ t8.left.left.left q8LLLL q8LLLR
theorem q8LLRLLL : Tree.test a8 t8.left.left.right.left.left.left = true := by decide +kernel
theorem q8LLRLLR : Tree.test a8 t8.left.left.right.left.left.right = true := by decide +kernel
theorem q8LLRLL : Tree.test a8 t8.left.left.right.left.left = true := Tree.join _ t8.left.left.right.left.left q8LLRLLL q8LLRLLR
theorem q8LLRLRL : Tree.test a8 t8.left.left.right.left.right.left = true := by decide +kernel
theorem q8LLRLRR : Tree.test a8 t8.left.left.right.left.right.right = true := by decide +kernel
theorem q8LLRLR : Tree.test a8 t8.left.left.right.left.right = true := Tree.join _ t8.left.left.right.left.right q8LLRLRL q8LLRLRR
theorem q8LLRL : Tree.test a8 t8.left.left.right.left = true := Tree.join _ t8.left.left.right.left q8LLRLL q8LLRLR
theorem q8LLRRLL : Tree.test a8 t8.left.left.right.right.left.left = true := by decide +kernel
theorem q8LLRRLR : Tree.test a8 t8.left.left.right.right.left.right = true := by decide +kernel
theorem q8LLRRL : Tree.test a8 t8.left.left.right.right.left = true := Tree.join _ t8.left.left.right.right.left q8LLRRLL q8LLRRLR
theorem q8LLRRRL : Tree.test a8 t8.left.left.right.right.right.left = true := by decide +kernel
theorem q8LLRRRR : Tree.test a8 t8.left.left.right.right.right.right = true := by decide +kernel
theorem q8LLRRR : Tree.test a8 t8.left.left.right.right.right = true := Tree.join _ t8.left.left.right.right.right q8LLRRRL q8LLRRRR
theorem q8LLRR : Tree.test a8 t8.left.left.right.right = true := Tree.join _ t8.left.left.right.right q8LLRRL q8LLRRR
theorem q8LLR : Tree.test a8 t8.left.left.right = true := Tree.join _ t8.left.left.right q8LLRL q8LLRR
theorem q8LL : Tree.test a8 t8.left.left = true := Tree.join _ t8.left.left q8LLL q8LLR
theorem q8LRLLLL : Tree.test a8 t8.left.right.left.left.left.left = true := by decide +kernel
theorem q8LRLLLR : Tree.test a8 t8.left.right.left.left.left.right = true := by decide +kernel
theorem q8LRLLL : Tree.test a8 t8.left.right.left.left.left = true := Tree.join _ t8.left.right.left.left.left q8LRLLLL q8LRLLLR
theorem q8LRLLRL : Tree.test a8 t8.left.right.left.left.right.left = true := by decide +kernel
theorem q8LRLLRR : Tree.test a8 t8.left.right.left.left.right.right = true := by decide +kernel
theorem q8LRLLR : Tree.test a8 t8.left.right.left.left.right = true := Tree.join _ t8.left.right.left.left.right q8LRLLRL q8LRLLRR
theorem q8LRLL : Tree.test a8 t8.left.right.left.left = true := Tree.join _ t8.left.right.left.left q8LRLLL q8LRLLR
theorem q8LRLRLL : Tree.test a8 t8.left.right.left.right.left.left = true := by decide +kernel
theorem q8LRLRLR : Tree.test a8 t8.left.right.left.right.left.right = true := by decide +kernel
theorem q8LRLRL : Tree.test a8 t8.left.right.left.right.left = true := Tree.join _ t8.left.right.left.right.left q8LRLRLL q8LRLRLR
theorem q8LRLRRL : Tree.test a8 t8.left.right.left.right.right.left = true := by decide +kernel
theorem q8LRLRRR : Tree.test a8 t8.left.right.left.right.right.right = true := by decide +kernel
theorem q8LRLRR : Tree.test a8 t8.left.right.left.right.right = true := Tree.join _ t8.left.right.left.right.right q8LRLRRL q8LRLRRR
theorem q8LRLR : Tree.test a8 t8.left.right.left.right = true := Tree.join _ t8.left.right.left.right q8LRLRL q8LRLRR
theorem q8LRL : Tree.test a8 t8.left.right.left = true := Tree.join _ t8.left.right.left q8LRLL q8LRLR
theorem q8LRRLLL : Tree.test a8 t8.left.right.right.left.left.left = true := by decide +kernel
theorem q8LRRLLR : Tree.test a8 t8.left.right.right.left.left.right = true := by decide +kernel
theorem q8LRRLL : Tree.test a8 t8.left.right.right.left.left = true := Tree.join _ t8.left.right.right.left.left q8LRRLLL q8LRRLLR
theorem q8LRRLRL : Tree.test a8 t8.left.right.right.left.right.left = true := by decide +kernel
theorem q8LRRLRR : Tree.test a8 t8.left.right.right.left.right.right = true := by decide +kernel
theorem q8LRRLR : Tree.test a8 t8.left.right.right.left.right = true := Tree.join _ t8.left.right.right.left.right q8LRRLRL q8LRRLRR
theorem q8LRRL : Tree.test a8 t8.left.right.right.left = true := Tree.join _ t8.left.right.right.left q8LRRLL q8LRRLR
theorem q8LRRRLL : Tree.test a8 t8.left.right.right.right.left.left = true := by decide +kernel
theorem q8LRRRLR : Tree.test a8 t8.left.right.right.right.left.right = true := by decide +kernel
theorem q8LRRRL : Tree.test a8 t8.left.right.right.right.left = true := Tree.join _ t8.left.right.right.right.left q8LRRRLL q8LRRRLR
theorem q8LRRRRL : Tree.test a8 t8.left.right.right.right.right.left = true := by decide +kernel
theorem q8LRRRRR : Tree.test a8 t8.left.right.right.right.right.right = true := by decide +kernel
theorem q8LRRRR : Tree.test a8 t8.left.right.right.right.right = true := Tree.join _ t8.left.right.right.right.right q8LRRRRL q8LRRRRR
theorem q8LRRR : Tree.test a8 t8.left.right.right.right = true := Tree.join _ t8.left.right.right.right q8LRRRL q8LRRRR
theorem q8LRR : Tree.test a8 t8.left.right.right = true := Tree.join _ t8.left.right.right q8LRRL q8LRRR
theorem q8LR : Tree.test a8 t8.left.right = true := Tree.join _ t8.left.right q8LRL q8LRR
theorem q8L : Tree.test a8 t8.left = true := Tree.join _ t8.left q8LL q8LR
theorem q8RLLLLL : Tree.test a8 t8.right.left.left.left.left.left = true := by decide +kernel
theorem q8RLLLLR : Tree.test a8 t8.right.left.left.left.left.right = true := by decide +kernel
theorem q8RLLLL : Tree.test a8 t8.right.left.left.left.left = true := Tree.join _ t8.right.left.left.left.left q8RLLLLL q8RLLLLR
theorem q8RLLLRL : Tree.test a8 t8.right.left.left.left.right.left = true := by decide +kernel
theorem q8RLLLRR : Tree.test a8 t8.right.left.left.left.right.right = true := by decide +kernel
theorem q8RLLLR : Tree.test a8 t8.right.left.left.left.right = true := Tree.join _ t8.right.left.left.left.right q8RLLLRL q8RLLLRR
theorem q8RLLL : Tree.test a8 t8.right.left.left.left = true := Tree.join _ t8.right.left.left.left q8RLLLL q8RLLLR
theorem q8RLLRLL : Tree.test a8 t8.right.left.left.right.left.left = true := by decide +kernel
theorem q8RLLRLR : Tree.test a8 t8.right.left.left.right.left.right = true := by decide +kernel
theorem q8RLLRL : Tree.test a8 t8.right.left.left.right.left = true := Tree.join _ t8.right.left.left.right.left q8RLLRLL q8RLLRLR
theorem q8RLLRRL : Tree.test a8 t8.right.left.left.right.right.left = true := by decide +kernel
theorem q8RLLRRR : Tree.test a8 t8.right.left.left.right.right.right = true := by decide +kernel
theorem q8RLLRR : Tree.test a8 t8.right.left.left.right.right = true := Tree.join _ t8.right.left.left.right.right q8RLLRRL q8RLLRRR
theorem q8RLLR : Tree.test a8 t8.right.left.left.right = true := Tree.join _ t8.right.left.left.right q8RLLRL q8RLLRR
theorem q8RLL : Tree.test a8 t8.right.left.left = true := Tree.join _ t8.right.left.left q8RLLL q8RLLR
theorem q8RLRLLL : Tree.test a8 t8.right.left.right.left.left.left = true := by decide +kernel
theorem q8RLRLLR : Tree.test a8 t8.right.left.right.left.left.right = true := by decide +kernel
theorem q8RLRLL : Tree.test a8 t8.right.left.right.left.left = true := Tree.join _ t8.right.left.right.left.left q8RLRLLL q8RLRLLR
theorem q8RLRLRL : Tree.test a8 t8.right.left.right.left.right.left = true := by decide +kernel
theorem q8RLRLRR : Tree.test a8 t8.right.left.right.left.right.right = true := by decide +kernel
theorem q8RLRLR : Tree.test a8 t8.right.left.right.left.right = true := Tree.join _ t8.right.left.right.left.right q8RLRLRL q8RLRLRR
theorem q8RLRL : Tree.test a8 t8.right.left.right.left = true := Tree.join _ t8.right.left.right.left q8RLRLL q8RLRLR
theorem q8RLRRLL : Tree.test a8 t8.right.left.right.right.left.left = true := by decide +kernel
theorem q8RLRRLR : Tree.test a8 t8.right.left.right.right.left.right = true := by decide +kernel
theorem q8RLRRL : Tree.test a8 t8.right.left.right.right.left = true := Tree.join _ t8.right.left.right.right.left q8RLRRLL q8RLRRLR
theorem q8RLRRRL : Tree.test a8 t8.right.left.right.right.right.left = true := by decide +kernel
theorem q8RLRRRR : Tree.test a8 t8.right.left.right.right.right.right = true := by decide +kernel
theorem q8RLRRR : Tree.test a8 t8.right.left.right.right.right = true := Tree.join _ t8.right.left.right.right.right q8RLRRRL q8RLRRRR
theorem q8RLRR : Tree.test a8 t8.right.left.right.right = true := Tree.join _ t8.right.left.right.right q8RLRRL q8RLRRR
theorem q8RLR : Tree.test a8 t8.right.left.right = true := Tree.join _ t8.right.left.right q8RLRL q8RLRR
theorem q8RL : Tree.test a8 t8.right.left = true := Tree.join _ t8.right.left q8RLL q8RLR
theorem q8RRLLLL : Tree.test a8 t8.right.right.left.left.left.left = true := by decide +kernel
theorem q8RRLLLR : Tree.test a8 t8.right.right.left.left.left.right = true := by decide +kernel
theorem q8RRLLL : Tree.test a8 t8.right.right.left.left.left = true := Tree.join _ t8.right.right.left.left.left q8RRLLLL q8RRLLLR
theorem q8RRLLRL : Tree.test a8 t8.right.right.left.left.right.left = true := by decide +kernel
theorem q8RRLLRR : Tree.test a8 t8.right.right.left.left.right.right = true := by decide +kernel
theorem q8RRLLR : Tree.test a8 t8.right.right.left.left.right = true := Tree.join _ t8.right.right.left.left.right q8RRLLRL q8RRLLRR
theorem q8RRLL : Tree.test a8 t8.right.right.left.left = true := Tree.join _ t8.right.right.left.left q8RRLLL q8RRLLR
theorem q8RRLRLL : Tree.test a8 t8.right.right.left.right.left.left = true := by decide +kernel
theorem q8RRLRLR : Tree.test a8 t8.right.right.left.right.left.right = true := by decide +kernel
theorem q8RRLRL : Tree.test a8 t8.right.right.left.right.left = true := Tree.join _ t8.right.right.left.right.left q8RRLRLL q8RRLRLR
theorem q8RRLRRL : Tree.test a8 t8.right.right.left.right.right.left = true := by decide +kernel
theorem q8RRLRRR : Tree.test a8 t8.right.right.left.right.right.right = true := by decide +kernel
theorem q8RRLRR : Tree.test a8 t8.right.right.left.right.right = true := Tree.join _ t8.right.right.left.right.right q8RRLRRL q8RRLRRR
theorem q8RRLR : Tree.test a8 t8.right.right.left.right = true := Tree.join _ t8.right.right.left.right q8RRLRL q8RRLRR
theorem q8RRL : Tree.test a8 t8.right.right.left = true := Tree.join _ t8.right.right.left q8RRLL q8RRLR
theorem q8RRRLLL : Tree.test a8 t8.right.right.right.left.left.left = true := by decide +kernel
theorem q8RRRLLR : Tree.test a8 t8.right.right.right.left.left.right = true := by decide +kernel
theorem q8RRRLL : Tree.test a8 t8.right.right.right.left.left = true := Tree.join _ t8.right.right.right.left.left q8RRRLLL q8RRRLLR
theorem q8RRRLRL : Tree.test a8 t8.right.right.right.left.right.left = true := by decide +kernel
theorem q8RRRLRR : Tree.test a8 t8.right.right.right.left.right.right = true := by decide +kernel
theorem q8RRRLR : Tree.test a8 t8.right.right.right.left.right = true := Tree.join _ t8.right.right.right.left.right q8RRRLRL q8RRRLRR
theorem q8RRRL : Tree.test a8 t8.right.right.right.left = true := Tree.join _ t8.right.right.right.left q8RRRLL q8RRRLR
theorem q8RRRRLL : Tree.test a8 t8.right.right.right.right.left.left = true := by decide +kernel
theorem q8RRRRLR : Tree.test a8 t8.right.right.right.right.left.right = true := by decide +kernel
theorem q8RRRRL : Tree.test a8 t8.right.right.right.right.left = true := Tree.join _ t8.right.right.right.right.left q8RRRRLL q8RRRRLR
theorem q8RRRRRL : Tree.test a8 t8.right.right.right.right.right.left = true := by decide +kernel
theorem q8RRRRRR : Tree.test a8 t8.right.right.right.right.right.right = true := by decide +kernel
theorem q8RRRRR : Tree.test a8 t8.right.right.right.right.right = true := Tree.join _ t8.right.right.right.right.right q8RRRRRL q8RRRRRR
theorem q8RRRR : Tree.test a8 t8.right.right.right.right = true := Tree.join _ t8.right.right.right.right q8RRRRL q8RRRRR
theorem q8RRR : Tree.test a8 t8.right.right.right = true := Tree.join _ t8.right.right.right q8RRRL q8RRRR
theorem q8RR : Tree.test a8 t8.right.right = true := Tree.join _ t8.right.right q8RRL q8RRR
theorem q8R : Tree.test a8 t8.right = true := Tree.join _ t8.right q8RL q8RR
theorem q8 : Tree.test a8 t8 = true := Tree.join _ t8 q8L q8R

end Alias29.Integer.Recover.Load20

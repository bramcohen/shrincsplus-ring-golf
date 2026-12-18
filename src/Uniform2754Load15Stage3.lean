import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q3LLLLLL : Tree.test a3 t3.left.left.left.left.left.left = true := by decide +kernel
theorem q3LLLLLR : Tree.test a3 t3.left.left.left.left.left.right = true := by decide +kernel
theorem q3LLLLL : Tree.test a3 t3.left.left.left.left.left = true := Tree.join _ t3.left.left.left.left.left q3LLLLLL q3LLLLLR
theorem q3LLLLRL : Tree.test a3 t3.left.left.left.left.right.left = true := by decide +kernel
theorem q3LLLLRR : Tree.test a3 t3.left.left.left.left.right.right = true := by decide +kernel
theorem q3LLLLR : Tree.test a3 t3.left.left.left.left.right = true := Tree.join _ t3.left.left.left.left.right q3LLLLRL q3LLLLRR
theorem q3LLLL : Tree.test a3 t3.left.left.left.left = true := Tree.join _ t3.left.left.left.left q3LLLLL q3LLLLR
theorem q3LLLRLL : Tree.test a3 t3.left.left.left.right.left.left = true := by decide +kernel
theorem q3LLLRLR : Tree.test a3 t3.left.left.left.right.left.right = true := by decide +kernel
theorem q3LLLRL : Tree.test a3 t3.left.left.left.right.left = true := Tree.join _ t3.left.left.left.right.left q3LLLRLL q3LLLRLR
theorem q3LLLRRL : Tree.test a3 t3.left.left.left.right.right.left = true := by decide +kernel
theorem q3LLLRRR : Tree.test a3 t3.left.left.left.right.right.right = true := by decide +kernel
theorem q3LLLRR : Tree.test a3 t3.left.left.left.right.right = true := Tree.join _ t3.left.left.left.right.right q3LLLRRL q3LLLRRR
theorem q3LLLR : Tree.test a3 t3.left.left.left.right = true := Tree.join _ t3.left.left.left.right q3LLLRL q3LLLRR
theorem q3LLL : Tree.test a3 t3.left.left.left = true := Tree.join _ t3.left.left.left q3LLLL q3LLLR
theorem q3LLRLLL : Tree.test a3 t3.left.left.right.left.left.left = true := by decide +kernel
theorem q3LLRLLR : Tree.test a3 t3.left.left.right.left.left.right = true := by decide +kernel
theorem q3LLRLL : Tree.test a3 t3.left.left.right.left.left = true := Tree.join _ t3.left.left.right.left.left q3LLRLLL q3LLRLLR
theorem q3LLRLRL : Tree.test a3 t3.left.left.right.left.right.left = true := by decide +kernel
theorem q3LLRLRR : Tree.test a3 t3.left.left.right.left.right.right = true := by decide +kernel
theorem q3LLRLR : Tree.test a3 t3.left.left.right.left.right = true := Tree.join _ t3.left.left.right.left.right q3LLRLRL q3LLRLRR
theorem q3LLRL : Tree.test a3 t3.left.left.right.left = true := Tree.join _ t3.left.left.right.left q3LLRLL q3LLRLR
theorem q3LLRRLL : Tree.test a3 t3.left.left.right.right.left.left = true := by decide +kernel
theorem q3LLRRLR : Tree.test a3 t3.left.left.right.right.left.right = true := by decide +kernel
theorem q3LLRRL : Tree.test a3 t3.left.left.right.right.left = true := Tree.join _ t3.left.left.right.right.left q3LLRRLL q3LLRRLR
theorem q3LLRRRL : Tree.test a3 t3.left.left.right.right.right.left = true := by decide +kernel
theorem q3LLRRRR : Tree.test a3 t3.left.left.right.right.right.right = true := by decide +kernel
theorem q3LLRRR : Tree.test a3 t3.left.left.right.right.right = true := Tree.join _ t3.left.left.right.right.right q3LLRRRL q3LLRRRR
theorem q3LLRR : Tree.test a3 t3.left.left.right.right = true := Tree.join _ t3.left.left.right.right q3LLRRL q3LLRRR
theorem q3LLR : Tree.test a3 t3.left.left.right = true := Tree.join _ t3.left.left.right q3LLRL q3LLRR
theorem q3LL : Tree.test a3 t3.left.left = true := Tree.join _ t3.left.left q3LLL q3LLR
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
theorem q3L : Tree.test a3 t3.left = true := Tree.join _ t3.left q3LL q3LR
theorem q3RLLLLL : Tree.test a3 t3.right.left.left.left.left.left = true := by decide +kernel
theorem q3RLLLLR : Tree.test a3 t3.right.left.left.left.left.right = true := by decide +kernel
theorem q3RLLLL : Tree.test a3 t3.right.left.left.left.left = true := Tree.join _ t3.right.left.left.left.left q3RLLLLL q3RLLLLR
theorem q3RLLLRL : Tree.test a3 t3.right.left.left.left.right.left = true := by decide +kernel
theorem q3RLLLRR : Tree.test a3 t3.right.left.left.left.right.right = true := by decide +kernel
theorem q3RLLLR : Tree.test a3 t3.right.left.left.left.right = true := Tree.join _ t3.right.left.left.left.right q3RLLLRL q3RLLLRR
theorem q3RLLL : Tree.test a3 t3.right.left.left.left = true := Tree.join _ t3.right.left.left.left q3RLLLL q3RLLLR
theorem q3RLLRLL : Tree.test a3 t3.right.left.left.right.left.left = true := by decide +kernel
theorem q3RLLRLR : Tree.test a3 t3.right.left.left.right.left.right = true := by decide +kernel
theorem q3RLLRL : Tree.test a3 t3.right.left.left.right.left = true := Tree.join _ t3.right.left.left.right.left q3RLLRLL q3RLLRLR
theorem q3RLLRRL : Tree.test a3 t3.right.left.left.right.right.left = true := by decide +kernel
theorem q3RLLRRR : Tree.test a3 t3.right.left.left.right.right.right = true := by decide +kernel
theorem q3RLLRR : Tree.test a3 t3.right.left.left.right.right = true := Tree.join _ t3.right.left.left.right.right q3RLLRRL q3RLLRRR
theorem q3RLLR : Tree.test a3 t3.right.left.left.right = true := Tree.join _ t3.right.left.left.right q3RLLRL q3RLLRR
theorem q3RLL : Tree.test a3 t3.right.left.left = true := Tree.join _ t3.right.left.left q3RLLL q3RLLR
theorem q3RLRLLL : Tree.test a3 t3.right.left.right.left.left.left = true := by decide +kernel
theorem q3RLRLLR : Tree.test a3 t3.right.left.right.left.left.right = true := by decide +kernel
theorem q3RLRLL : Tree.test a3 t3.right.left.right.left.left = true := Tree.join _ t3.right.left.right.left.left q3RLRLLL q3RLRLLR
theorem q3RLRLRL : Tree.test a3 t3.right.left.right.left.right.left = true := by decide +kernel
theorem q3RLRLRR : Tree.test a3 t3.right.left.right.left.right.right = true := by decide +kernel
theorem q3RLRLR : Tree.test a3 t3.right.left.right.left.right = true := Tree.join _ t3.right.left.right.left.right q3RLRLRL q3RLRLRR
theorem q3RLRL : Tree.test a3 t3.right.left.right.left = true := Tree.join _ t3.right.left.right.left q3RLRLL q3RLRLR
theorem q3RLRRLL : Tree.test a3 t3.right.left.right.right.left.left = true := by decide +kernel
theorem q3RLRRLR : Tree.test a3 t3.right.left.right.right.left.right = true := by decide +kernel
theorem q3RLRRL : Tree.test a3 t3.right.left.right.right.left = true := Tree.join _ t3.right.left.right.right.left q3RLRRLL q3RLRRLR
theorem q3RLRRRL : Tree.test a3 t3.right.left.right.right.right.left = true := by decide +kernel
theorem q3RLRRRR : Tree.test a3 t3.right.left.right.right.right.right = true := by decide +kernel
theorem q3RLRRR : Tree.test a3 t3.right.left.right.right.right = true := Tree.join _ t3.right.left.right.right.right q3RLRRRL q3RLRRRR
theorem q3RLRR : Tree.test a3 t3.right.left.right.right = true := Tree.join _ t3.right.left.right.right q3RLRRL q3RLRRR
theorem q3RLR : Tree.test a3 t3.right.left.right = true := Tree.join _ t3.right.left.right q3RLRL q3RLRR
theorem q3RL : Tree.test a3 t3.right.left = true := Tree.join _ t3.right.left q3RLL q3RLR
theorem q3RRLLLL : Tree.test a3 t3.right.right.left.left.left.left = true := by decide +kernel
theorem q3RRLLLR : Tree.test a3 t3.right.right.left.left.left.right = true := by decide +kernel
theorem q3RRLLL : Tree.test a3 t3.right.right.left.left.left = true := Tree.join _ t3.right.right.left.left.left q3RRLLLL q3RRLLLR
theorem q3RRLLRL : Tree.test a3 t3.right.right.left.left.right.left = true := by decide +kernel
theorem q3RRLLRR : Tree.test a3 t3.right.right.left.left.right.right = true := by decide +kernel
theorem q3RRLLR : Tree.test a3 t3.right.right.left.left.right = true := Tree.join _ t3.right.right.left.left.right q3RRLLRL q3RRLLRR
theorem q3RRLL : Tree.test a3 t3.right.right.left.left = true := Tree.join _ t3.right.right.left.left q3RRLLL q3RRLLR
theorem q3RRLRLL : Tree.test a3 t3.right.right.left.right.left.left = true := by decide +kernel
theorem q3RRLRLR : Tree.test a3 t3.right.right.left.right.left.right = true := by decide +kernel
theorem q3RRLRL : Tree.test a3 t3.right.right.left.right.left = true := Tree.join _ t3.right.right.left.right.left q3RRLRLL q3RRLRLR
theorem q3RRLRRL : Tree.test a3 t3.right.right.left.right.right.left = true := by decide +kernel
theorem q3RRLRRR : Tree.test a3 t3.right.right.left.right.right.right = true := by decide +kernel
theorem q3RRLRR : Tree.test a3 t3.right.right.left.right.right = true := Tree.join _ t3.right.right.left.right.right q3RRLRRL q3RRLRRR
theorem q3RRLR : Tree.test a3 t3.right.right.left.right = true := Tree.join _ t3.right.right.left.right q3RRLRL q3RRLRR
theorem q3RRL : Tree.test a3 t3.right.right.left = true := Tree.join _ t3.right.right.left q3RRLL q3RRLR
theorem q3RRRLLL : Tree.test a3 t3.right.right.right.left.left.left = true := by decide +kernel
theorem q3RRRLLR : Tree.test a3 t3.right.right.right.left.left.right = true := by decide +kernel
theorem q3RRRLL : Tree.test a3 t3.right.right.right.left.left = true := Tree.join _ t3.right.right.right.left.left q3RRRLLL q3RRRLLR
theorem q3RRRLRL : Tree.test a3 t3.right.right.right.left.right.left = true := by decide +kernel
theorem q3RRRLRR : Tree.test a3 t3.right.right.right.left.right.right = true := by decide +kernel
theorem q3RRRLR : Tree.test a3 t3.right.right.right.left.right = true := Tree.join _ t3.right.right.right.left.right q3RRRLRL q3RRRLRR
theorem q3RRRL : Tree.test a3 t3.right.right.right.left = true := Tree.join _ t3.right.right.right.left q3RRRLL q3RRRLR
theorem q3RRRRLL : Tree.test a3 t3.right.right.right.right.left.left = true := by decide +kernel
theorem q3RRRRLR : Tree.test a3 t3.right.right.right.right.left.right = true := by decide +kernel
theorem q3RRRRL : Tree.test a3 t3.right.right.right.right.left = true := Tree.join _ t3.right.right.right.right.left q3RRRRLL q3RRRRLR
theorem q3RRRRRL : Tree.test a3 t3.right.right.right.right.right.left = true := by decide +kernel
theorem q3RRRRRR : Tree.test a3 t3.right.right.right.right.right.right = true := by decide +kernel
theorem q3RRRRR : Tree.test a3 t3.right.right.right.right.right = true := Tree.join _ t3.right.right.right.right.right q3RRRRRL q3RRRRRR
theorem q3RRRR : Tree.test a3 t3.right.right.right.right = true := Tree.join _ t3.right.right.right.right q3RRRRL q3RRRRR
theorem q3RRR : Tree.test a3 t3.right.right.right = true := Tree.join _ t3.right.right.right q3RRRL q3RRRR
theorem q3RR : Tree.test a3 t3.right.right = true := Tree.join _ t3.right.right q3RRL q3RRR
theorem q3R : Tree.test a3 t3.right = true := Tree.join _ t3.right q3RL q3RR
theorem q3 : Tree.test a3 t3 = true := Tree.join _ t3 q3L q3R

end Alias29.Integer.Recover.Load15

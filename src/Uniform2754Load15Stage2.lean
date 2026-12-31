import Uniform2754Load15Defs
set_option debug.skipKernelTC false
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q2LLLLLL : Tree.test a2 t2.left.left.left.left.left.left = true := by decide +kernel
theorem q2LLLLLR : Tree.test a2 t2.left.left.left.left.left.right = true := by decide +kernel
theorem q2LLLLL : Tree.test a2 t2.left.left.left.left.left = true := Tree.join _ t2.left.left.left.left.left q2LLLLLL q2LLLLLR
theorem q2LLLLRL : Tree.test a2 t2.left.left.left.left.right.left = true := by decide +kernel
theorem q2LLLLRR : Tree.test a2 t2.left.left.left.left.right.right = true := by decide +kernel
theorem q2LLLLR : Tree.test a2 t2.left.left.left.left.right = true := Tree.join _ t2.left.left.left.left.right q2LLLLRL q2LLLLRR
theorem q2LLLL : Tree.test a2 t2.left.left.left.left = true := Tree.join _ t2.left.left.left.left q2LLLLL q2LLLLR
theorem q2LLLRLL : Tree.test a2 t2.left.left.left.right.left.left = true := by decide +kernel
theorem q2LLLRLR : Tree.test a2 t2.left.left.left.right.left.right = true := by decide +kernel
theorem q2LLLRL : Tree.test a2 t2.left.left.left.right.left = true := Tree.join _ t2.left.left.left.right.left q2LLLRLL q2LLLRLR
theorem q2LLLRRL : Tree.test a2 t2.left.left.left.right.right.left = true := by decide +kernel
theorem q2LLLRRR : Tree.test a2 t2.left.left.left.right.right.right = true := by decide +kernel
theorem q2LLLRR : Tree.test a2 t2.left.left.left.right.right = true := Tree.join _ t2.left.left.left.right.right q2LLLRRL q2LLLRRR
theorem q2LLLR : Tree.test a2 t2.left.left.left.right = true := Tree.join _ t2.left.left.left.right q2LLLRL q2LLLRR
theorem q2LLL : Tree.test a2 t2.left.left.left = true := Tree.join _ t2.left.left.left q2LLLL q2LLLR
theorem q2LLRLLL : Tree.test a2 t2.left.left.right.left.left.left = true := by decide +kernel
theorem q2LLRLLR : Tree.test a2 t2.left.left.right.left.left.right = true := by decide +kernel
theorem q2LLRLL : Tree.test a2 t2.left.left.right.left.left = true := Tree.join _ t2.left.left.right.left.left q2LLRLLL q2LLRLLR
theorem q2LLRLRL : Tree.test a2 t2.left.left.right.left.right.left = true := by decide +kernel
theorem q2LLRLRR : Tree.test a2 t2.left.left.right.left.right.right = true := by decide +kernel
theorem q2LLRLR : Tree.test a2 t2.left.left.right.left.right = true := Tree.join _ t2.left.left.right.left.right q2LLRLRL q2LLRLRR
theorem q2LLRL : Tree.test a2 t2.left.left.right.left = true := Tree.join _ t2.left.left.right.left q2LLRLL q2LLRLR
theorem q2LLRRLL : Tree.test a2 t2.left.left.right.right.left.left = true := by decide +kernel
theorem q2LLRRLR : Tree.test a2 t2.left.left.right.right.left.right = true := by decide +kernel
theorem q2LLRRL : Tree.test a2 t2.left.left.right.right.left = true := Tree.join _ t2.left.left.right.right.left q2LLRRLL q2LLRRLR
theorem q2LLRRRL : Tree.test a2 t2.left.left.right.right.right.left = true := by decide +kernel
theorem q2LLRRRR : Tree.test a2 t2.left.left.right.right.right.right = true := by decide +kernel
theorem q2LLRRR : Tree.test a2 t2.left.left.right.right.right = true := Tree.join _ t2.left.left.right.right.right q2LLRRRL q2LLRRRR
theorem q2LLRR : Tree.test a2 t2.left.left.right.right = true := Tree.join _ t2.left.left.right.right q2LLRRL q2LLRRR
theorem q2LLR : Tree.test a2 t2.left.left.right = true := Tree.join _ t2.left.left.right q2LLRL q2LLRR
theorem q2LL : Tree.test a2 t2.left.left = true := Tree.join _ t2.left.left q2LLL q2LLR
theorem q2LRLLLL : Tree.test a2 t2.left.right.left.left.left.left = true := by decide +kernel
theorem q2LRLLLR : Tree.test a2 t2.left.right.left.left.left.right = true := by decide +kernel
theorem q2LRLLL : Tree.test a2 t2.left.right.left.left.left = true := Tree.join _ t2.left.right.left.left.left q2LRLLLL q2LRLLLR
theorem q2LRLLRL : Tree.test a2 t2.left.right.left.left.right.left = true := by decide +kernel
theorem q2LRLLRR : Tree.test a2 t2.left.right.left.left.right.right = true := by decide +kernel
theorem q2LRLLR : Tree.test a2 t2.left.right.left.left.right = true := Tree.join _ t2.left.right.left.left.right q2LRLLRL q2LRLLRR
theorem q2LRLL : Tree.test a2 t2.left.right.left.left = true := Tree.join _ t2.left.right.left.left q2LRLLL q2LRLLR
theorem q2LRLRLL : Tree.test a2 t2.left.right.left.right.left.left = true := by decide +kernel
theorem q2LRLRLR : Tree.test a2 t2.left.right.left.right.left.right = true := by decide +kernel
theorem q2LRLRL : Tree.test a2 t2.left.right.left.right.left = true := Tree.join _ t2.left.right.left.right.left q2LRLRLL q2LRLRLR
theorem q2LRLRRL : Tree.test a2 t2.left.right.left.right.right.left = true := by decide +kernel
theorem q2LRLRRR : Tree.test a2 t2.left.right.left.right.right.right = true := by decide +kernel
theorem q2LRLRR : Tree.test a2 t2.left.right.left.right.right = true := Tree.join _ t2.left.right.left.right.right q2LRLRRL q2LRLRRR
theorem q2LRLR : Tree.test a2 t2.left.right.left.right = true := Tree.join _ t2.left.right.left.right q2LRLRL q2LRLRR
theorem q2LRL : Tree.test a2 t2.left.right.left = true := Tree.join _ t2.left.right.left q2LRLL q2LRLR
theorem q2LRRLLL : Tree.test a2 t2.left.right.right.left.left.left = true := by decide +kernel
theorem q2LRRLLR : Tree.test a2 t2.left.right.right.left.left.right = true := by decide +kernel
theorem q2LRRLL : Tree.test a2 t2.left.right.right.left.left = true := Tree.join _ t2.left.right.right.left.left q2LRRLLL q2LRRLLR
theorem q2LRRLRL : Tree.test a2 t2.left.right.right.left.right.left = true := by decide +kernel
theorem q2LRRLRR : Tree.test a2 t2.left.right.right.left.right.right = true := by decide +kernel
theorem q2LRRLR : Tree.test a2 t2.left.right.right.left.right = true := Tree.join _ t2.left.right.right.left.right q2LRRLRL q2LRRLRR
theorem q2LRRL : Tree.test a2 t2.left.right.right.left = true := Tree.join _ t2.left.right.right.left q2LRRLL q2LRRLR
theorem q2LRRRLL : Tree.test a2 t2.left.right.right.right.left.left = true := by decide +kernel
theorem q2LRRRLR : Tree.test a2 t2.left.right.right.right.left.right = true := by decide +kernel
theorem q2LRRRL : Tree.test a2 t2.left.right.right.right.left = true := Tree.join _ t2.left.right.right.right.left q2LRRRLL q2LRRRLR
theorem q2LRRRRL : Tree.test a2 t2.left.right.right.right.right.left = true := by decide +kernel
theorem q2LRRRRR : Tree.test a2 t2.left.right.right.right.right.right = true := by decide +kernel
theorem q2LRRRR : Tree.test a2 t2.left.right.right.right.right = true := Tree.join _ t2.left.right.right.right.right q2LRRRRL q2LRRRRR
theorem q2LRRR : Tree.test a2 t2.left.right.right.right = true := Tree.join _ t2.left.right.right.right q2LRRRL q2LRRRR
theorem q2LRR : Tree.test a2 t2.left.right.right = true := Tree.join _ t2.left.right.right q2LRRL q2LRRR
theorem q2LR : Tree.test a2 t2.left.right = true := Tree.join _ t2.left.right q2LRL q2LRR
theorem q2L : Tree.test a2 t2.left = true := Tree.join _ t2.left q2LL q2LR
theorem q2RLLLLL : Tree.test a2 t2.right.left.left.left.left.left = true := by decide +kernel
theorem q2RLLLLR : Tree.test a2 t2.right.left.left.left.left.right = true := by decide +kernel
theorem q2RLLLL : Tree.test a2 t2.right.left.left.left.left = true := Tree.join _ t2.right.left.left.left.left q2RLLLLL q2RLLLLR
theorem q2RLLLRL : Tree.test a2 t2.right.left.left.left.right.left = true := by decide +kernel
theorem q2RLLLRR : Tree.test a2 t2.right.left.left.left.right.right = true := by decide +kernel
theorem q2RLLLR : Tree.test a2 t2.right.left.left.left.right = true := Tree.join _ t2.right.left.left.left.right q2RLLLRL q2RLLLRR
theorem q2RLLL : Tree.test a2 t2.right.left.left.left = true := Tree.join _ t2.right.left.left.left q2RLLLL q2RLLLR
theorem q2RLLRLL : Tree.test a2 t2.right.left.left.right.left.left = true := by decide +kernel
theorem q2RLLRLR : Tree.test a2 t2.right.left.left.right.left.right = true := by decide +kernel
theorem q2RLLRL : Tree.test a2 t2.right.left.left.right.left = true := Tree.join _ t2.right.left.left.right.left q2RLLRLL q2RLLRLR
theorem q2RLLRRL : Tree.test a2 t2.right.left.left.right.right.left = true := by decide +kernel
theorem q2RLLRRR : Tree.test a2 t2.right.left.left.right.right.right = true := by decide +kernel
theorem q2RLLRR : Tree.test a2 t2.right.left.left.right.right = true := Tree.join _ t2.right.left.left.right.right q2RLLRRL q2RLLRRR
theorem q2RLLR : Tree.test a2 t2.right.left.left.right = true := Tree.join _ t2.right.left.left.right q2RLLRL q2RLLRR
theorem q2RLL : Tree.test a2 t2.right.left.left = true := Tree.join _ t2.right.left.left q2RLLL q2RLLR
theorem q2RLRLLL : Tree.test a2 t2.right.left.right.left.left.left = true := by decide +kernel
theorem q2RLRLLR : Tree.test a2 t2.right.left.right.left.left.right = true := by decide +kernel
theorem q2RLRLL : Tree.test a2 t2.right.left.right.left.left = true := Tree.join _ t2.right.left.right.left.left q2RLRLLL q2RLRLLR
theorem q2RLRLRL : Tree.test a2 t2.right.left.right.left.right.left = true := by decide +kernel
theorem q2RLRLRR : Tree.test a2 t2.right.left.right.left.right.right = true := by decide +kernel
theorem q2RLRLR : Tree.test a2 t2.right.left.right.left.right = true := Tree.join _ t2.right.left.right.left.right q2RLRLRL q2RLRLRR
theorem q2RLRL : Tree.test a2 t2.right.left.right.left = true := Tree.join _ t2.right.left.right.left q2RLRLL q2RLRLR
theorem q2RLRRLL : Tree.test a2 t2.right.left.right.right.left.left = true := by decide +kernel
theorem q2RLRRLR : Tree.test a2 t2.right.left.right.right.left.right = true := by decide +kernel
theorem q2RLRRL : Tree.test a2 t2.right.left.right.right.left = true := Tree.join _ t2.right.left.right.right.left q2RLRRLL q2RLRRLR
theorem q2RLRRRL : Tree.test a2 t2.right.left.right.right.right.left = true := by decide +kernel
theorem q2RLRRRR : Tree.test a2 t2.right.left.right.right.right.right = true := by decide +kernel
theorem q2RLRRR : Tree.test a2 t2.right.left.right.right.right = true := Tree.join _ t2.right.left.right.right.right q2RLRRRL q2RLRRRR
theorem q2RLRR : Tree.test a2 t2.right.left.right.right = true := Tree.join _ t2.right.left.right.right q2RLRRL q2RLRRR
theorem q2RLR : Tree.test a2 t2.right.left.right = true := Tree.join _ t2.right.left.right q2RLRL q2RLRR
theorem q2RL : Tree.test a2 t2.right.left = true := Tree.join _ t2.right.left q2RLL q2RLR
theorem q2RRLLLL : Tree.test a2 t2.right.right.left.left.left.left = true := by decide +kernel
theorem q2RRLLLR : Tree.test a2 t2.right.right.left.left.left.right = true := by decide +kernel
theorem q2RRLLL : Tree.test a2 t2.right.right.left.left.left = true := Tree.join _ t2.right.right.left.left.left q2RRLLLL q2RRLLLR
theorem q2RRLLRL : Tree.test a2 t2.right.right.left.left.right.left = true := by decide +kernel
theorem q2RRLLRR : Tree.test a2 t2.right.right.left.left.right.right = true := by decide +kernel
theorem q2RRLLR : Tree.test a2 t2.right.right.left.left.right = true := Tree.join _ t2.right.right.left.left.right q2RRLLRL q2RRLLRR
theorem q2RRLL : Tree.test a2 t2.right.right.left.left = true := Tree.join _ t2.right.right.left.left q2RRLLL q2RRLLR
theorem q2RRLRLL : Tree.test a2 t2.right.right.left.right.left.left = true := by decide +kernel
theorem q2RRLRLR : Tree.test a2 t2.right.right.left.right.left.right = true := by decide +kernel
theorem q2RRLRL : Tree.test a2 t2.right.right.left.right.left = true := Tree.join _ t2.right.right.left.right.left q2RRLRLL q2RRLRLR
theorem q2RRLRRL : Tree.test a2 t2.right.right.left.right.right.left = true := by decide +kernel
theorem q2RRLRRR : Tree.test a2 t2.right.right.left.right.right.right = true := by decide +kernel
theorem q2RRLRR : Tree.test a2 t2.right.right.left.right.right = true := Tree.join _ t2.right.right.left.right.right q2RRLRRL q2RRLRRR
theorem q2RRLR : Tree.test a2 t2.right.right.left.right = true := Tree.join _ t2.right.right.left.right q2RRLRL q2RRLRR
theorem q2RRL : Tree.test a2 t2.right.right.left = true := Tree.join _ t2.right.right.left q2RRLL q2RRLR
theorem q2RRRLLL : Tree.test a2 t2.right.right.right.left.left.left = true := by decide +kernel
theorem q2RRRLLR : Tree.test a2 t2.right.right.right.left.left.right = true := by decide +kernel
theorem q2RRRLL : Tree.test a2 t2.right.right.right.left.left = true := Tree.join _ t2.right.right.right.left.left q2RRRLLL q2RRRLLR
theorem q2RRRLRL : Tree.test a2 t2.right.right.right.left.right.left = true := by decide +kernel
theorem q2RRRLRR : Tree.test a2 t2.right.right.right.left.right.right = true := by decide +kernel
theorem q2RRRLR : Tree.test a2 t2.right.right.right.left.right = true := Tree.join _ t2.right.right.right.left.right q2RRRLRL q2RRRLRR
theorem q2RRRL : Tree.test a2 t2.right.right.right.left = true := Tree.join _ t2.right.right.right.left q2RRRLL q2RRRLR
theorem q2RRRRLL : Tree.test a2 t2.right.right.right.right.left.left = true := by decide +kernel
theorem q2RRRRLR : Tree.test a2 t2.right.right.right.right.left.right = true := by decide +kernel
theorem q2RRRRL : Tree.test a2 t2.right.right.right.right.left = true := Tree.join _ t2.right.right.right.right.left q2RRRRLL q2RRRRLR
theorem q2RRRRRL : Tree.test a2 t2.right.right.right.right.right.left = true := by decide +kernel
theorem q2RRRRRR : Tree.test a2 t2.right.right.right.right.right.right = true := by decide +kernel
theorem q2RRRRR : Tree.test a2 t2.right.right.right.right.right = true := Tree.join _ t2.right.right.right.right.right q2RRRRRL q2RRRRRR
theorem q2RRRR : Tree.test a2 t2.right.right.right.right = true := Tree.join _ t2.right.right.right.right q2RRRRL q2RRRRR
theorem q2RRR : Tree.test a2 t2.right.right.right = true := Tree.join _ t2.right.right.right q2RRRL q2RRRR
theorem q2RR : Tree.test a2 t2.right.right = true := Tree.join _ t2.right.right q2RRL q2RRR
theorem q2R : Tree.test a2 t2.right = true := Tree.join _ t2.right q2RL q2RR
theorem q2 : Tree.test a2 t2 = true := Tree.join _ t2 q2L q2R

end Alias29.Integer.Recover.Load15

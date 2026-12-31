import Uniform2754Load19Defs
set_option debug.skipKernelTC false
noncomputable section
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LLLLLL : Tree.test a1 t1.left.left.left.left.left.left = true := by decide +kernel
theorem q1LLLLLR : Tree.test a1 t1.left.left.left.left.left.right = true := by decide +kernel
theorem q1LLLLL : Tree.test a1 t1.left.left.left.left.left = true := Tree.join _ t1.left.left.left.left.left q1LLLLLL q1LLLLLR
theorem q1LLLLRL : Tree.test a1 t1.left.left.left.left.right.left = true := by decide +kernel
theorem q1LLLLRR : Tree.test a1 t1.left.left.left.left.right.right = true := by decide +kernel
theorem q1LLLLR : Tree.test a1 t1.left.left.left.left.right = true := Tree.join _ t1.left.left.left.left.right q1LLLLRL q1LLLLRR
theorem q1LLLL : Tree.test a1 t1.left.left.left.left = true := Tree.join _ t1.left.left.left.left q1LLLLL q1LLLLR
theorem q1LLLRLL : Tree.test a1 t1.left.left.left.right.left.left = true := by decide +kernel
theorem q1LLLRLR : Tree.test a1 t1.left.left.left.right.left.right = true := by decide +kernel
theorem q1LLLRL : Tree.test a1 t1.left.left.left.right.left = true := Tree.join _ t1.left.left.left.right.left q1LLLRLL q1LLLRLR
theorem q1LLLRRL : Tree.test a1 t1.left.left.left.right.right.left = true := by decide +kernel
theorem q1LLLRRR : Tree.test a1 t1.left.left.left.right.right.right = true := by decide +kernel
theorem q1LLLRR : Tree.test a1 t1.left.left.left.right.right = true := Tree.join _ t1.left.left.left.right.right q1LLLRRL q1LLLRRR
theorem q1LLLR : Tree.test a1 t1.left.left.left.right = true := Tree.join _ t1.left.left.left.right q1LLLRL q1LLLRR
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.join _ t1.left.left.left q1LLLL q1LLLR
theorem q1LLRLLL : Tree.test a1 t1.left.left.right.left.left.left = true := by decide +kernel
theorem q1LLRLLR : Tree.test a1 t1.left.left.right.left.left.right = true := by decide +kernel
theorem q1LLRLL : Tree.test a1 t1.left.left.right.left.left = true := Tree.join _ t1.left.left.right.left.left q1LLRLLL q1LLRLLR
theorem q1LLRLRL : Tree.test a1 t1.left.left.right.left.right.left = true := by decide +kernel
theorem q1LLRLRR : Tree.test a1 t1.left.left.right.left.right.right = true := by decide +kernel
theorem q1LLRLR : Tree.test a1 t1.left.left.right.left.right = true := Tree.join _ t1.left.left.right.left.right q1LLRLRL q1LLRLRR
theorem q1LLRL : Tree.test a1 t1.left.left.right.left = true := Tree.join _ t1.left.left.right.left q1LLRLL q1LLRLR
theorem q1LLRRLL : Tree.test a1 t1.left.left.right.right.left.left = true := by decide +kernel
theorem q1LLRRLR : Tree.test a1 t1.left.left.right.right.left.right = true := by decide +kernel
theorem q1LLRRL : Tree.test a1 t1.left.left.right.right.left = true := Tree.join _ t1.left.left.right.right.left q1LLRRLL q1LLRRLR
theorem q1LLRRRL : Tree.test a1 t1.left.left.right.right.right.left = true := by decide +kernel
theorem q1LLRRRR : Tree.test a1 t1.left.left.right.right.right.right = true := by decide +kernel
theorem q1LLRRR : Tree.test a1 t1.left.left.right.right.right = true := Tree.join _ t1.left.left.right.right.right q1LLRRRL q1LLRRRR
theorem q1LLRR : Tree.test a1 t1.left.left.right.right = true := Tree.join _ t1.left.left.right.right q1LLRRL q1LLRRR
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.join _ t1.left.left.right q1LLRL q1LLRR
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR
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
theorem q1L : Tree.test a1 t1.left = true := Tree.join _ t1.left q1LL q1LR
theorem q1RLLLLL : Tree.test a1 t1.right.left.left.left.left.left = true := by decide +kernel
theorem q1RLLLLR : Tree.test a1 t1.right.left.left.left.left.right = true := by decide +kernel
theorem q1RLLLL : Tree.test a1 t1.right.left.left.left.left = true := Tree.join _ t1.right.left.left.left.left q1RLLLLL q1RLLLLR
theorem q1RLLLRL : Tree.test a1 t1.right.left.left.left.right.left = true := by decide +kernel
theorem q1RLLLRR : Tree.test a1 t1.right.left.left.left.right.right = true := by decide +kernel
theorem q1RLLLR : Tree.test a1 t1.right.left.left.left.right = true := Tree.join _ t1.right.left.left.left.right q1RLLLRL q1RLLLRR
theorem q1RLLL : Tree.test a1 t1.right.left.left.left = true := Tree.join _ t1.right.left.left.left q1RLLLL q1RLLLR
theorem q1RLLRLL : Tree.test a1 t1.right.left.left.right.left.left = true := by decide +kernel
theorem q1RLLRLR : Tree.test a1 t1.right.left.left.right.left.right = true := by decide +kernel
theorem q1RLLRL : Tree.test a1 t1.right.left.left.right.left = true := Tree.join _ t1.right.left.left.right.left q1RLLRLL q1RLLRLR
theorem q1RLLRRL : Tree.test a1 t1.right.left.left.right.right.left = true := by decide +kernel
theorem q1RLLRRR : Tree.test a1 t1.right.left.left.right.right.right = true := by decide +kernel
theorem q1RLLRR : Tree.test a1 t1.right.left.left.right.right = true := Tree.join _ t1.right.left.left.right.right q1RLLRRL q1RLLRRR
theorem q1RLLR : Tree.test a1 t1.right.left.left.right = true := Tree.join _ t1.right.left.left.right q1RLLRL q1RLLRR
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.join _ t1.right.left.left q1RLLL q1RLLR
theorem q1RLRLLL : Tree.test a1 t1.right.left.right.left.left.left = true := by decide +kernel
theorem q1RLRLLR : Tree.test a1 t1.right.left.right.left.left.right = true := by decide +kernel
theorem q1RLRLL : Tree.test a1 t1.right.left.right.left.left = true := Tree.join _ t1.right.left.right.left.left q1RLRLLL q1RLRLLR
theorem q1RLRLRL : Tree.test a1 t1.right.left.right.left.right.left = true := by decide +kernel
theorem q1RLRLRR : Tree.test a1 t1.right.left.right.left.right.right = true := by decide +kernel
theorem q1RLRLR : Tree.test a1 t1.right.left.right.left.right = true := Tree.join _ t1.right.left.right.left.right q1RLRLRL q1RLRLRR
theorem q1RLRL : Tree.test a1 t1.right.left.right.left = true := Tree.join _ t1.right.left.right.left q1RLRLL q1RLRLR
theorem q1RLRRLL : Tree.test a1 t1.right.left.right.right.left.left = true := by decide +kernel
theorem q1RLRRLR : Tree.test a1 t1.right.left.right.right.left.right = true := by decide +kernel
theorem q1RLRRL : Tree.test a1 t1.right.left.right.right.left = true := Tree.join _ t1.right.left.right.right.left q1RLRRLL q1RLRRLR
theorem q1RLRRRL : Tree.test a1 t1.right.left.right.right.right.left = true := by decide +kernel
theorem q1RLRRRR : Tree.test a1 t1.right.left.right.right.right.right = true := by decide +kernel
theorem q1RLRRR : Tree.test a1 t1.right.left.right.right.right = true := Tree.join _ t1.right.left.right.right.right q1RLRRRL q1RLRRRR
theorem q1RLRR : Tree.test a1 t1.right.left.right.right = true := Tree.join _ t1.right.left.right.right q1RLRRL q1RLRRR
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.join _ t1.right.left.right q1RLRL q1RLRR
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
theorem q1RRLLLL : Tree.test a1 t1.right.right.left.left.left.left = true := by decide +kernel
theorem q1RRLLLR : Tree.test a1 t1.right.right.left.left.left.right = true := by decide +kernel
theorem q1RRLLL : Tree.test a1 t1.right.right.left.left.left = true := Tree.join _ t1.right.right.left.left.left q1RRLLLL q1RRLLLR
theorem q1RRLLRL : Tree.test a1 t1.right.right.left.left.right.left = true := by decide +kernel
theorem q1RRLLRR : Tree.test a1 t1.right.right.left.left.right.right = true := by decide +kernel
theorem q1RRLLR : Tree.test a1 t1.right.right.left.left.right = true := Tree.join _ t1.right.right.left.left.right q1RRLLRL q1RRLLRR
theorem q1RRLL : Tree.test a1 t1.right.right.left.left = true := Tree.join _ t1.right.right.left.left q1RRLLL q1RRLLR
theorem q1RRLRLL : Tree.test a1 t1.right.right.left.right.left.left = true := by decide +kernel
theorem q1RRLRLR : Tree.test a1 t1.right.right.left.right.left.right = true := by decide +kernel
theorem q1RRLRL : Tree.test a1 t1.right.right.left.right.left = true := Tree.join _ t1.right.right.left.right.left q1RRLRLL q1RRLRLR
theorem q1RRLRRL : Tree.test a1 t1.right.right.left.right.right.left = true := by decide +kernel
theorem q1RRLRRR : Tree.test a1 t1.right.right.left.right.right.right = true := by decide +kernel
theorem q1RRLRR : Tree.test a1 t1.right.right.left.right.right = true := Tree.join _ t1.right.right.left.right.right q1RRLRRL q1RRLRRR
theorem q1RRLR : Tree.test a1 t1.right.right.left.right = true := Tree.join _ t1.right.right.left.right q1RRLRL q1RRLRR
theorem q1RRL : Tree.test a1 t1.right.right.left = true := Tree.join _ t1.right.right.left q1RRLL q1RRLR
theorem q1RRRLLL : Tree.test a1 t1.right.right.right.left.left.left = true := by decide +kernel
theorem q1RRRLLR : Tree.test a1 t1.right.right.right.left.left.right = true := by decide +kernel
theorem q1RRRLL : Tree.test a1 t1.right.right.right.left.left = true := Tree.join _ t1.right.right.right.left.left q1RRRLLL q1RRRLLR
theorem q1RRRLRL : Tree.test a1 t1.right.right.right.left.right.left = true := by decide +kernel
theorem q1RRRLRR : Tree.test a1 t1.right.right.right.left.right.right = true := by decide +kernel
theorem q1RRRLR : Tree.test a1 t1.right.right.right.left.right = true := Tree.join _ t1.right.right.right.left.right q1RRRLRL q1RRRLRR
theorem q1RRRL : Tree.test a1 t1.right.right.right.left = true := Tree.join _ t1.right.right.right.left q1RRRLL q1RRRLR
theorem q1RRRRLL : Tree.test a1 t1.right.right.right.right.left.left = true := by decide +kernel
theorem q1RRRRLR : Tree.test a1 t1.right.right.right.right.left.right = true := by decide +kernel
theorem q1RRRRL : Tree.test a1 t1.right.right.right.right.left = true := Tree.join _ t1.right.right.right.right.left q1RRRRLL q1RRRRLR
theorem q1RRRRRL : Tree.test a1 t1.right.right.right.right.right.left = true := by decide +kernel
theorem q1RRRRRR : Tree.test a1 t1.right.right.right.right.right.right = true := by decide +kernel
theorem q1RRRRR : Tree.test a1 t1.right.right.right.right.right = true := Tree.join _ t1.right.right.right.right.right q1RRRRRL q1RRRRRR
theorem q1RRRR : Tree.test a1 t1.right.right.right.right = true := Tree.join _ t1.right.right.right.right q1RRRRL q1RRRRR
theorem q1RRR : Tree.test a1 t1.right.right.right = true := Tree.join _ t1.right.right.right q1RRRL q1RRRR
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR
theorem q1R : Tree.test a1 t1.right = true := Tree.join _ t1.right q1RL q1RR
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R

end Alias29.Integer.Recover.Load19

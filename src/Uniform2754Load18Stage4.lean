import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q4LLLLLL : Tree.test a4 t4.left.left.left.left.left.left = true := by decide +kernel
theorem q4LLLLLR : Tree.test a4 t4.left.left.left.left.left.right = true := by decide +kernel
theorem q4LLLLL : Tree.test a4 t4.left.left.left.left.left = true := Tree.join _ t4.left.left.left.left.left q4LLLLLL q4LLLLLR
theorem q4LLLLRL : Tree.test a4 t4.left.left.left.left.right.left = true := by decide +kernel
theorem q4LLLLRR : Tree.test a4 t4.left.left.left.left.right.right = true := by decide +kernel
theorem q4LLLLR : Tree.test a4 t4.left.left.left.left.right = true := Tree.join _ t4.left.left.left.left.right q4LLLLRL q4LLLLRR
theorem q4LLLL : Tree.test a4 t4.left.left.left.left = true := Tree.join _ t4.left.left.left.left q4LLLLL q4LLLLR
theorem q4LLLRLL : Tree.test a4 t4.left.left.left.right.left.left = true := by decide +kernel
theorem q4LLLRLR : Tree.test a4 t4.left.left.left.right.left.right = true := by decide +kernel
theorem q4LLLRL : Tree.test a4 t4.left.left.left.right.left = true := Tree.join _ t4.left.left.left.right.left q4LLLRLL q4LLLRLR
theorem q4LLLRRL : Tree.test a4 t4.left.left.left.right.right.left = true := by decide +kernel
theorem q4LLLRRR : Tree.test a4 t4.left.left.left.right.right.right = true := by decide +kernel
theorem q4LLLRR : Tree.test a4 t4.left.left.left.right.right = true := Tree.join _ t4.left.left.left.right.right q4LLLRRL q4LLLRRR
theorem q4LLLR : Tree.test a4 t4.left.left.left.right = true := Tree.join _ t4.left.left.left.right q4LLLRL q4LLLRR
theorem q4LLL : Tree.test a4 t4.left.left.left = true := Tree.join _ t4.left.left.left q4LLLL q4LLLR
theorem q4LLRLLL : Tree.test a4 t4.left.left.right.left.left.left = true := by decide +kernel
theorem q4LLRLLR : Tree.test a4 t4.left.left.right.left.left.right = true := by decide +kernel
theorem q4LLRLL : Tree.test a4 t4.left.left.right.left.left = true := Tree.join _ t4.left.left.right.left.left q4LLRLLL q4LLRLLR
theorem q4LLRLRL : Tree.test a4 t4.left.left.right.left.right.left = true := by decide +kernel
theorem q4LLRLRR : Tree.test a4 t4.left.left.right.left.right.right = true := by decide +kernel
theorem q4LLRLR : Tree.test a4 t4.left.left.right.left.right = true := Tree.join _ t4.left.left.right.left.right q4LLRLRL q4LLRLRR
theorem q4LLRL : Tree.test a4 t4.left.left.right.left = true := Tree.join _ t4.left.left.right.left q4LLRLL q4LLRLR
theorem q4LLRRLL : Tree.test a4 t4.left.left.right.right.left.left = true := by decide +kernel
theorem q4LLRRLR : Tree.test a4 t4.left.left.right.right.left.right = true := by decide +kernel
theorem q4LLRRL : Tree.test a4 t4.left.left.right.right.left = true := Tree.join _ t4.left.left.right.right.left q4LLRRLL q4LLRRLR
theorem q4LLRRRL : Tree.test a4 t4.left.left.right.right.right.left = true := by decide +kernel
theorem q4LLRRRR : Tree.test a4 t4.left.left.right.right.right.right = true := by decide +kernel
theorem q4LLRRR : Tree.test a4 t4.left.left.right.right.right = true := Tree.join _ t4.left.left.right.right.right q4LLRRRL q4LLRRRR
theorem q4LLRR : Tree.test a4 t4.left.left.right.right = true := Tree.join _ t4.left.left.right.right q4LLRRL q4LLRRR
theorem q4LLR : Tree.test a4 t4.left.left.right = true := Tree.join _ t4.left.left.right q4LLRL q4LLRR
theorem q4LL : Tree.test a4 t4.left.left = true := Tree.join _ t4.left.left q4LLL q4LLR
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
theorem q4L : Tree.test a4 t4.left = true := Tree.join _ t4.left q4LL q4LR
theorem q4RLLLLL : Tree.test a4 t4.right.left.left.left.left.left = true := by decide +kernel
theorem q4RLLLLR : Tree.test a4 t4.right.left.left.left.left.right = true := by decide +kernel
theorem q4RLLLL : Tree.test a4 t4.right.left.left.left.left = true := Tree.join _ t4.right.left.left.left.left q4RLLLLL q4RLLLLR
theorem q4RLLLRL : Tree.test a4 t4.right.left.left.left.right.left = true := by decide +kernel
theorem q4RLLLRR : Tree.test a4 t4.right.left.left.left.right.right = true := by decide +kernel
theorem q4RLLLR : Tree.test a4 t4.right.left.left.left.right = true := Tree.join _ t4.right.left.left.left.right q4RLLLRL q4RLLLRR
theorem q4RLLL : Tree.test a4 t4.right.left.left.left = true := Tree.join _ t4.right.left.left.left q4RLLLL q4RLLLR
theorem q4RLLRLL : Tree.test a4 t4.right.left.left.right.left.left = true := by decide +kernel
theorem q4RLLRLR : Tree.test a4 t4.right.left.left.right.left.right = true := by decide +kernel
theorem q4RLLRL : Tree.test a4 t4.right.left.left.right.left = true := Tree.join _ t4.right.left.left.right.left q4RLLRLL q4RLLRLR
theorem q4RLLRRL : Tree.test a4 t4.right.left.left.right.right.left = true := by decide +kernel
theorem q4RLLRRR : Tree.test a4 t4.right.left.left.right.right.right = true := by decide +kernel
theorem q4RLLRR : Tree.test a4 t4.right.left.left.right.right = true := Tree.join _ t4.right.left.left.right.right q4RLLRRL q4RLLRRR
theorem q4RLLR : Tree.test a4 t4.right.left.left.right = true := Tree.join _ t4.right.left.left.right q4RLLRL q4RLLRR
theorem q4RLL : Tree.test a4 t4.right.left.left = true := Tree.join _ t4.right.left.left q4RLLL q4RLLR
theorem q4RLRLLL : Tree.test a4 t4.right.left.right.left.left.left = true := by decide +kernel
theorem q4RLRLLR : Tree.test a4 t4.right.left.right.left.left.right = true := by decide +kernel
theorem q4RLRLL : Tree.test a4 t4.right.left.right.left.left = true := Tree.join _ t4.right.left.right.left.left q4RLRLLL q4RLRLLR
theorem q4RLRLRL : Tree.test a4 t4.right.left.right.left.right.left = true := by decide +kernel
theorem q4RLRLRR : Tree.test a4 t4.right.left.right.left.right.right = true := by decide +kernel
theorem q4RLRLR : Tree.test a4 t4.right.left.right.left.right = true := Tree.join _ t4.right.left.right.left.right q4RLRLRL q4RLRLRR
theorem q4RLRL : Tree.test a4 t4.right.left.right.left = true := Tree.join _ t4.right.left.right.left q4RLRLL q4RLRLR
theorem q4RLRRLL : Tree.test a4 t4.right.left.right.right.left.left = true := by decide +kernel
theorem q4RLRRLR : Tree.test a4 t4.right.left.right.right.left.right = true := by decide +kernel
theorem q4RLRRL : Tree.test a4 t4.right.left.right.right.left = true := Tree.join _ t4.right.left.right.right.left q4RLRRLL q4RLRRLR
theorem q4RLRRRL : Tree.test a4 t4.right.left.right.right.right.left = true := by decide +kernel
theorem q4RLRRRR : Tree.test a4 t4.right.left.right.right.right.right = true := by decide +kernel
theorem q4RLRRR : Tree.test a4 t4.right.left.right.right.right = true := Tree.join _ t4.right.left.right.right.right q4RLRRRL q4RLRRRR
theorem q4RLRR : Tree.test a4 t4.right.left.right.right = true := Tree.join _ t4.right.left.right.right q4RLRRL q4RLRRR
theorem q4RLR : Tree.test a4 t4.right.left.right = true := Tree.join _ t4.right.left.right q4RLRL q4RLRR
theorem q4RL : Tree.test a4 t4.right.left = true := Tree.join _ t4.right.left q4RLL q4RLR
theorem q4RRLLLL : Tree.test a4 t4.right.right.left.left.left.left = true := by decide +kernel
theorem q4RRLLLR : Tree.test a4 t4.right.right.left.left.left.right = true := by decide +kernel
theorem q4RRLLL : Tree.test a4 t4.right.right.left.left.left = true := Tree.join _ t4.right.right.left.left.left q4RRLLLL q4RRLLLR
theorem q4RRLLRL : Tree.test a4 t4.right.right.left.left.right.left = true := by decide +kernel
theorem q4RRLLRR : Tree.test a4 t4.right.right.left.left.right.right = true := by decide +kernel
theorem q4RRLLR : Tree.test a4 t4.right.right.left.left.right = true := Tree.join _ t4.right.right.left.left.right q4RRLLRL q4RRLLRR
theorem q4RRLL : Tree.test a4 t4.right.right.left.left = true := Tree.join _ t4.right.right.left.left q4RRLLL q4RRLLR
theorem q4RRLRLL : Tree.test a4 t4.right.right.left.right.left.left = true := by decide +kernel
theorem q4RRLRLR : Tree.test a4 t4.right.right.left.right.left.right = true := by decide +kernel
theorem q4RRLRL : Tree.test a4 t4.right.right.left.right.left = true := Tree.join _ t4.right.right.left.right.left q4RRLRLL q4RRLRLR
theorem q4RRLRRL : Tree.test a4 t4.right.right.left.right.right.left = true := by decide +kernel
theorem q4RRLRRR : Tree.test a4 t4.right.right.left.right.right.right = true := by decide +kernel
theorem q4RRLRR : Tree.test a4 t4.right.right.left.right.right = true := Tree.join _ t4.right.right.left.right.right q4RRLRRL q4RRLRRR
theorem q4RRLR : Tree.test a4 t4.right.right.left.right = true := Tree.join _ t4.right.right.left.right q4RRLRL q4RRLRR
theorem q4RRL : Tree.test a4 t4.right.right.left = true := Tree.join _ t4.right.right.left q4RRLL q4RRLR
theorem q4RRRLLL : Tree.test a4 t4.right.right.right.left.left.left = true := by decide +kernel
theorem q4RRRLLR : Tree.test a4 t4.right.right.right.left.left.right = true := by decide +kernel
theorem q4RRRLL : Tree.test a4 t4.right.right.right.left.left = true := Tree.join _ t4.right.right.right.left.left q4RRRLLL q4RRRLLR
theorem q4RRRLRL : Tree.test a4 t4.right.right.right.left.right.left = true := by decide +kernel
theorem q4RRRLRR : Tree.test a4 t4.right.right.right.left.right.right = true := by decide +kernel
theorem q4RRRLR : Tree.test a4 t4.right.right.right.left.right = true := Tree.join _ t4.right.right.right.left.right q4RRRLRL q4RRRLRR
theorem q4RRRL : Tree.test a4 t4.right.right.right.left = true := Tree.join _ t4.right.right.right.left q4RRRLL q4RRRLR
theorem q4RRRRLL : Tree.test a4 t4.right.right.right.right.left.left = true := by decide +kernel
theorem q4RRRRLR : Tree.test a4 t4.right.right.right.right.left.right = true := by decide +kernel
theorem q4RRRRL : Tree.test a4 t4.right.right.right.right.left = true := Tree.join _ t4.right.right.right.right.left q4RRRRLL q4RRRRLR
theorem q4RRRRRL : Tree.test a4 t4.right.right.right.right.right.left = true := by decide +kernel
theorem q4RRRRRR : Tree.test a4 t4.right.right.right.right.right.right = true := by decide +kernel
theorem q4RRRRR : Tree.test a4 t4.right.right.right.right.right = true := Tree.join _ t4.right.right.right.right.right q4RRRRRL q4RRRRRR
theorem q4RRRR : Tree.test a4 t4.right.right.right.right = true := Tree.join _ t4.right.right.right.right q4RRRRL q4RRRRR
theorem q4RRR : Tree.test a4 t4.right.right.right = true := Tree.join _ t4.right.right.right q4RRRL q4RRRR
theorem q4RR : Tree.test a4 t4.right.right = true := Tree.join _ t4.right.right q4RRL q4RRR
theorem q4R : Tree.test a4 t4.right = true := Tree.join _ t4.right q4RL q4RR
theorem q4 : Tree.test a4 t4 = true := Tree.join _ t4 q4L q4R

end Alias29.Integer.Recover.Load18

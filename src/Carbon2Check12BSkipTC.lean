import Alias29Check12A

set_option Elab.async false
set_option debug.skipKernelTC true
namespace Alias29.Integer.Alias29Check12.Carbon2Check12BSkip
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z1 := fetch data 1
theorem w1 : Tree.test b1 z1 = true := by decide +kernel
def v1 := Tree.read b1 z1
theorem V1 : v1 = uniform 16 12 1 := cached _ _ _ w1 B1
def t1 := fetch data 2
theorem q1LLLLL : Tree.test a1 t1.left.left.left.left.left = true := by decide +kernel
theorem q1LLLLR : Tree.test a1 t1.left.left.left.left.right = true := by decide +kernel
theorem q1LLLL : Tree.test a1 t1.left.left.left.left = true := Tree.join _ t1.left.left.left.left q1LLLLL q1LLLLR
theorem q1LLLRL : Tree.test a1 t1.left.left.left.right.left = true := by decide +kernel
theorem q1LLLRR : Tree.test a1 t1.left.left.left.right.right = true := by decide +kernel
theorem q1LLLR : Tree.test a1 t1.left.left.left.right = true := Tree.join _ t1.left.left.left.right q1LLLRL q1LLLRR
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.join _ t1.left.left.left q1LLLL q1LLLR
theorem q1LLRLL : Tree.test a1 t1.left.left.right.left.left = true := by decide +kernel
theorem q1LLRLR : Tree.test a1 t1.left.left.right.left.right = true := by decide +kernel
theorem q1LLRL : Tree.test a1 t1.left.left.right.left = true := Tree.join _ t1.left.left.right.left q1LLRLL q1LLRLR
theorem q1LLRRL : Tree.test a1 t1.left.left.right.right.left = true := by decide +kernel
theorem q1LLRRR : Tree.test a1 t1.left.left.right.right.right = true := by decide +kernel
theorem q1LLRR : Tree.test a1 t1.left.left.right.right = true := Tree.join _ t1.left.left.right.right q1LLRRL q1LLRRR
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.join _ t1.left.left.right q1LLRL q1LLRR
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR
theorem q1LRLLL : Tree.test a1 t1.left.right.left.left.left = true := by decide +kernel
theorem q1LRLLR : Tree.test a1 t1.left.right.left.left.right = true := by decide +kernel
theorem q1LRLL : Tree.test a1 t1.left.right.left.left = true := Tree.join _ t1.left.right.left.left q1LRLLL q1LRLLR
theorem q1LRLRL : Tree.test a1 t1.left.right.left.right.left = true := by decide +kernel
theorem q1LRLRR : Tree.test a1 t1.left.right.left.right.right = true := by decide +kernel
theorem q1LRLR : Tree.test a1 t1.left.right.left.right = true := Tree.join _ t1.left.right.left.right q1LRLRL q1LRLRR
theorem q1LRL : Tree.test a1 t1.left.right.left = true := Tree.join _ t1.left.right.left q1LRLL q1LRLR
theorem q1LRRLL : Tree.test a1 t1.left.right.right.left.left = true := by decide +kernel
theorem q1LRRLR : Tree.test a1 t1.left.right.right.left.right = true := by decide +kernel
theorem q1LRRL : Tree.test a1 t1.left.right.right.left = true := Tree.join _ t1.left.right.right.left q1LRRLL q1LRRLR
theorem q1LRRRL : Tree.test a1 t1.left.right.right.right.left = true := by decide +kernel
theorem q1LRRRR : Tree.test a1 t1.left.right.right.right.right = true := by decide +kernel
theorem q1LRRR : Tree.test a1 t1.left.right.right.right = true := Tree.join _ t1.left.right.right.right q1LRRRL q1LRRRR
theorem q1LRR : Tree.test a1 t1.left.right.right = true := Tree.join _ t1.left.right.right q1LRRL q1LRRR
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR
theorem q1L : Tree.test a1 t1.left = true := Tree.join _ t1.left q1LL q1LR
theorem q1RLLLL : Tree.test a1 t1.right.left.left.left.left = true := by decide +kernel
theorem q1RLLLR : Tree.test a1 t1.right.left.left.left.right = true := by decide +kernel
theorem q1RLLL : Tree.test a1 t1.right.left.left.left = true := Tree.join _ t1.right.left.left.left q1RLLLL q1RLLLR
theorem q1RLLRL : Tree.test a1 t1.right.left.left.right.left = true := by decide +kernel
theorem q1RLLRR : Tree.test a1 t1.right.left.left.right.right = true := by decide +kernel
theorem q1RLLR : Tree.test a1 t1.right.left.left.right = true := Tree.join _ t1.right.left.left.right q1RLLRL q1RLLRR
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.join _ t1.right.left.left q1RLLL q1RLLR
theorem q1RLRLL : Tree.test a1 t1.right.left.right.left.left = true := by decide +kernel
theorem q1RLRLR : Tree.test a1 t1.right.left.right.left.right = true := by decide +kernel
theorem q1RLRL : Tree.test a1 t1.right.left.right.left = true := Tree.join _ t1.right.left.right.left q1RLRLL q1RLRLR
theorem q1RLRRL : Tree.test a1 t1.right.left.right.right.left = true := by decide +kernel
theorem q1RLRRR : Tree.test a1 t1.right.left.right.right.right = true := by decide +kernel
theorem q1RLRR : Tree.test a1 t1.right.left.right.right = true := Tree.join _ t1.right.left.right.right q1RLRRL q1RLRRR
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.join _ t1.right.left.right q1RLRL q1RLRR
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
theorem q1RRLLL : Tree.test a1 t1.right.right.left.left.left = true := by decide +kernel
theorem q1RRLLR : Tree.test a1 t1.right.right.left.left.right = true := by decide +kernel
theorem q1RRLL : Tree.test a1 t1.right.right.left.left = true := Tree.join _ t1.right.right.left.left q1RRLLL q1RRLLR
theorem q1RRLRL : Tree.test a1 t1.right.right.left.right.left = true := by decide +kernel
theorem q1RRLRR : Tree.test a1 t1.right.right.left.right.right = true := by decide +kernel
theorem q1RRLR : Tree.test a1 t1.right.right.left.right = true := Tree.join _ t1.right.right.left.right q1RRLRL q1RRLRR
theorem q1RRL : Tree.test a1 t1.right.right.left = true := Tree.join _ t1.right.right.left q1RRLL q1RRLR
theorem q1RRRLL : Tree.test a1 t1.right.right.right.left.left = true := by decide +kernel
theorem q1RRRLR : Tree.test a1 t1.right.right.right.left.right = true := by decide +kernel
theorem q1RRRL : Tree.test a1 t1.right.right.right.left = true := Tree.join _ t1.right.right.right.left q1RRRLL q1RRRLR
theorem q1RRRRL : Tree.test a1 t1.right.right.right.right.left = true := by decide +kernel
theorem q1RRRRR : Tree.test a1 t1.right.right.right.right.right = true := by decide +kernel
theorem q1RRRR : Tree.test a1 t1.right.right.right.right = true := Tree.join _ t1.right.right.right.right q1RRRRL q1RRRRR
theorem q1RRR : Tree.test a1 t1.right.right.right = true := Tree.join _ t1.right.right.right q1RRRL q1RRRR
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR
theorem q1R : Tree.test a1 t1.right = true := Tree.join _ t1.right q1RL q1RR
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 12 1 := cached _ _ _ q1 A1
def a2 := uncached 16 12 1 v1 c1
theorem A2 : a2 = phase 16 12 2 := phaseNext 16 12 1 _ _ V1 C1
def b2 := fun k => broad 16 12 9 k (memo v1)
theorem B2 : b2 = uniform 16 12 2 := by unfold b2; rw [V1];rfl
end Alias29.Integer.Alias29Check12.Carbon2Check12BSkip

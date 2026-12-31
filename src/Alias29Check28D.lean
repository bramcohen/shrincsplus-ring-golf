import Alias29Check28C
namespace Alias29.Integer.Alias29Check28
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z4 := fetch data 7
theorem w4 : Tree.test b4 z4 = true := by decide +kernel
def v4 := Tree.read b4 z4
theorem V4 : v4 = uniform 16 28 4 := cached _ _ _ w4 B4
def t4 := fetch data 8
theorem q4LLLL : Tree.test a4 t4.left.left.left.left = true := by decide +kernel
theorem q4LLLR : Tree.test a4 t4.left.left.left.right = true := by decide +kernel
theorem q4LLL : Tree.test a4 t4.left.left.left = true := Tree.join _ t4.left.left.left q4LLLL q4LLLR
theorem q4LLRL : Tree.test a4 t4.left.left.right.left = true := by decide +kernel
theorem q4LLRR : Tree.test a4 t4.left.left.right.right = true := by decide +kernel
theorem q4LLR : Tree.test a4 t4.left.left.right = true := Tree.join _ t4.left.left.right q4LLRL q4LLRR
theorem q4LL : Tree.test a4 t4.left.left = true := Tree.join _ t4.left.left q4LLL q4LLR
theorem q4LRLL : Tree.test a4 t4.left.right.left.left = true := by decide +kernel
theorem q4LRLR : Tree.test a4 t4.left.right.left.right = true := by decide +kernel
theorem q4LRL : Tree.test a4 t4.left.right.left = true := Tree.join _ t4.left.right.left q4LRLL q4LRLR
theorem q4LRRL : Tree.test a4 t4.left.right.right.left = true := by decide +kernel
theorem q4LRRR : Tree.test a4 t4.left.right.right.right = true := by decide +kernel
theorem q4LRR : Tree.test a4 t4.left.right.right = true := Tree.join _ t4.left.right.right q4LRRL q4LRRR
theorem q4LR : Tree.test a4 t4.left.right = true := Tree.join _ t4.left.right q4LRL q4LRR
theorem q4L : Tree.test a4 t4.left = true := Tree.join _ t4.left q4LL q4LR
theorem q4RLLL : Tree.test a4 t4.right.left.left.left = true := by decide +kernel
theorem q4RLLR : Tree.test a4 t4.right.left.left.right = true := by decide +kernel
theorem q4RLL : Tree.test a4 t4.right.left.left = true := Tree.join _ t4.right.left.left q4RLLL q4RLLR
theorem q4RLRL : Tree.test a4 t4.right.left.right.left = true := by decide +kernel
theorem q4RLRR : Tree.test a4 t4.right.left.right.right = true := by decide +kernel
theorem q4RLR : Tree.test a4 t4.right.left.right = true := Tree.join _ t4.right.left.right q4RLRL q4RLRR
theorem q4RL : Tree.test a4 t4.right.left = true := Tree.join _ t4.right.left q4RLL q4RLR
theorem q4RRLL : Tree.test a4 t4.right.right.left.left = true := by decide +kernel
theorem q4RRLR : Tree.test a4 t4.right.right.left.right = true := by decide +kernel
theorem q4RRL : Tree.test a4 t4.right.right.left = true := Tree.join _ t4.right.right.left q4RRLL q4RRLR
theorem q4RRRL : Tree.test a4 t4.right.right.right.left = true := by decide +kernel
theorem q4RRRR : Tree.test a4 t4.right.right.right.right = true := by decide +kernel
theorem q4RRR : Tree.test a4 t4.right.right.right = true := Tree.join _ t4.right.right.right q4RRRL q4RRRR
theorem q4RR : Tree.test a4 t4.right.right = true := Tree.join _ t4.right.right q4RRL q4RRR
theorem q4R : Tree.test a4 t4.right = true := Tree.join _ t4.right q4RL q4RR
theorem q4 : Tree.test a4 t4 = true := Tree.join _ t4 q4L q4R
def c4 := Tree.read a4 t4
theorem C4 : c4 = phase 16 28 4 := cached _ _ _ q4 A4
def a5 := uncached 16 28 4 v4 c4
theorem A5 : a5 = phase 16 28 5 := phaseNext 16 28 4 _ _ V4 C4
def b5 := fun k => broad 16 28 6 k (memo v4)
theorem B5 : b5 = uniform 16 28 5 := by unfold b5; rw [V4];rfl
def z5 := fetch data 9
theorem w5 : Tree.test b5 z5 = true := by decide +kernel
def v5 := Tree.read b5 z5
theorem V5 : v5 = uniform 16 28 5 := cached _ _ _ w5 B5
def t5 := fetch data 10
theorem q5LLLL : Tree.test a5 t5.left.left.left.left = true := by decide +kernel
theorem q5LLLR : Tree.test a5 t5.left.left.left.right = true := by decide +kernel
theorem q5LLL : Tree.test a5 t5.left.left.left = true := Tree.join _ t5.left.left.left q5LLLL q5LLLR
theorem q5LLRL : Tree.test a5 t5.left.left.right.left = true := by decide +kernel
theorem q5LLRR : Tree.test a5 t5.left.left.right.right = true := by decide +kernel
theorem q5LLR : Tree.test a5 t5.left.left.right = true := Tree.join _ t5.left.left.right q5LLRL q5LLRR
theorem q5LL : Tree.test a5 t5.left.left = true := Tree.join _ t5.left.left q5LLL q5LLR
theorem q5LRLL : Tree.test a5 t5.left.right.left.left = true := by decide +kernel
theorem q5LRLR : Tree.test a5 t5.left.right.left.right = true := by decide +kernel
theorem q5LRL : Tree.test a5 t5.left.right.left = true := Tree.join _ t5.left.right.left q5LRLL q5LRLR
theorem q5LRRL : Tree.test a5 t5.left.right.right.left = true := by decide +kernel
theorem q5LRRR : Tree.test a5 t5.left.right.right.right = true := by decide +kernel
theorem q5LRR : Tree.test a5 t5.left.right.right = true := Tree.join _ t5.left.right.right q5LRRL q5LRRR
theorem q5LR : Tree.test a5 t5.left.right = true := Tree.join _ t5.left.right q5LRL q5LRR
theorem q5L : Tree.test a5 t5.left = true := Tree.join _ t5.left q5LL q5LR
theorem q5RLLL : Tree.test a5 t5.right.left.left.left = true := by decide +kernel
theorem q5RLLR : Tree.test a5 t5.right.left.left.right = true := by decide +kernel
theorem q5RLL : Tree.test a5 t5.right.left.left = true := Tree.join _ t5.right.left.left q5RLLL q5RLLR
theorem q5RLRL : Tree.test a5 t5.right.left.right.left = true := by decide +kernel
theorem q5RLRR : Tree.test a5 t5.right.left.right.right = true := by decide +kernel
theorem q5RLR : Tree.test a5 t5.right.left.right = true := Tree.join _ t5.right.left.right q5RLRL q5RLRR
theorem q5RL : Tree.test a5 t5.right.left = true := Tree.join _ t5.right.left q5RLL q5RLR
theorem q5RRLL : Tree.test a5 t5.right.right.left.left = true := by decide +kernel
theorem q5RRLR : Tree.test a5 t5.right.right.left.right = true := by decide +kernel
theorem q5RRL : Tree.test a5 t5.right.right.left = true := Tree.join _ t5.right.right.left q5RRLL q5RRLR
theorem q5RRRL : Tree.test a5 t5.right.right.right.left = true := by decide +kernel
theorem q5RRRR : Tree.test a5 t5.right.right.right.right = true := by decide +kernel
theorem q5RRR : Tree.test a5 t5.right.right.right = true := Tree.join _ t5.right.right.right q5RRRL q5RRRR
theorem q5RR : Tree.test a5 t5.right.right = true := Tree.join _ t5.right.right q5RRL q5RRR
theorem q5R : Tree.test a5 t5.right = true := Tree.join _ t5.right q5RL q5RR
theorem q5 : Tree.test a5 t5 = true := Tree.join _ t5 q5L q5R
def c5 := Tree.read a5 t5
theorem C5 : c5 = phase 16 28 5 := cached _ _ _ q5 A5
def a6 := uncached 16 28 5 v5 c5
theorem A6 : a6 = phase 16 28 6 := phaseNext 16 28 5 _ _ V5 C5
def b6 := fun k => broad 16 28 5 k (memo v5)
theorem B6 : b6 = uniform 16 28 6 := by unfold b6; rw [V5];rfl
end Alias29.Integer.Alias29Check28

-- probe untimed40 1231

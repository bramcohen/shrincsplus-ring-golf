import Alias29Check08A
namespace Alias29.Integer.Alias29Check08
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z1 := fetch data 1
theorem w1 : Tree.test b1 z1 = true := by decide +kernel
def v1 := Tree.read b1 z1
theorem V1 : v1 = uniform 16 8 1 := cached _ _ _ w1 B1
def t1 := fetch data 2
theorem q1LLLL : Tree.test a1 t1.left.left.left.left = true := by decide +kernel
theorem q1LLLR : Tree.test a1 t1.left.left.left.right = true := by decide +kernel
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.join _ t1.left.left.left q1LLLL q1LLLR
theorem q1LLRL : Tree.test a1 t1.left.left.right.left = true := by decide +kernel
theorem q1LLRR : Tree.test a1 t1.left.left.right.right = true := by decide +kernel
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.join _ t1.left.left.right q1LLRL q1LLRR
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR
theorem q1LRLL : Tree.test a1 t1.left.right.left.left = true := by decide +kernel
theorem q1LRLR : Tree.test a1 t1.left.right.left.right = true := by decide +kernel
theorem q1LRL : Tree.test a1 t1.left.right.left = true := Tree.join _ t1.left.right.left q1LRLL q1LRLR
theorem q1LRRL : Tree.test a1 t1.left.right.right.left = true := by decide +kernel
theorem q1LRRR : Tree.test a1 t1.left.right.right.right = true := by decide +kernel
theorem q1LRR : Tree.test a1 t1.left.right.right = true := Tree.join _ t1.left.right.right q1LRRL q1LRRR
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR
theorem q1L : Tree.test a1 t1.left = true := Tree.join _ t1.left q1LL q1LR
theorem q1RLLL : Tree.test a1 t1.right.left.left.left = true := by decide +kernel
theorem q1RLLR : Tree.test a1 t1.right.left.left.right = true := by decide +kernel
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.join _ t1.right.left.left q1RLLL q1RLLR
theorem q1RLRL : Tree.test a1 t1.right.left.right.left = true := by decide +kernel
theorem q1RLRR : Tree.test a1 t1.right.left.right.right = true := by decide +kernel
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.join _ t1.right.left.right q1RLRL q1RLRR
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
theorem q1RRLL : Tree.test a1 t1.right.right.left.left = true := by decide +kernel
theorem q1RRLR : Tree.test a1 t1.right.right.left.right = true := by decide +kernel
theorem q1RRL : Tree.test a1 t1.right.right.left = true := Tree.join _ t1.right.right.left q1RRLL q1RRLR
theorem q1RRRL : Tree.test a1 t1.right.right.right.left = true := by decide +kernel
theorem q1RRRR : Tree.test a1 t1.right.right.right.right = true := by decide +kernel
theorem q1RRR : Tree.test a1 t1.right.right.right = true := Tree.join _ t1.right.right.right q1RRRL q1RRRR
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR
theorem q1R : Tree.test a1 t1.right = true := Tree.join _ t1.right q1RL q1RR
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 8 1 := cached _ _ _ q1 A1
def a2 := uncached 16 8 1 v1 c1
theorem A2 : a2 = phase 16 8 2 := phaseNext 16 8 1 _ _ V1 C1
def b2 := fun k => broad 16 8 9 k (memo v1)
theorem B2 : b2 = uniform 16 8 2 := by unfold b2; rw [V1];rfl
end Alias29.Integer.Alias29Check08

-- probe untimed40 1231

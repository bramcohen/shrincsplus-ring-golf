import Alias29Check28B
namespace Alias29.Integer.Alias29Check28
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z2 := fetch data 3
theorem w2 : Tree.test b2 z2 = true := by decide +kernel
def v2 := Tree.read b2 z2
theorem V2 : v2 = uniform 16 28 2 := cached _ _ _ w2 B2
def t2 := fetch data 4
theorem q2LLLL : Tree.test a2 t2.left.left.left.left = true := by decide +kernel
theorem q2LLLR : Tree.test a2 t2.left.left.left.right = true := by decide +kernel
theorem q2LLL : Tree.test a2 t2.left.left.left = true := Tree.join _ t2.left.left.left q2LLLL q2LLLR
theorem q2LLRL : Tree.test a2 t2.left.left.right.left = true := by decide +kernel
theorem q2LLRR : Tree.test a2 t2.left.left.right.right = true := by decide +kernel
theorem q2LLR : Tree.test a2 t2.left.left.right = true := Tree.join _ t2.left.left.right q2LLRL q2LLRR
theorem q2LL : Tree.test a2 t2.left.left = true := Tree.join _ t2.left.left q2LLL q2LLR
theorem q2LRLL : Tree.test a2 t2.left.right.left.left = true := by decide +kernel
theorem q2LRLR : Tree.test a2 t2.left.right.left.right = true := by decide +kernel
theorem q2LRL : Tree.test a2 t2.left.right.left = true := Tree.join _ t2.left.right.left q2LRLL q2LRLR
theorem q2LRRL : Tree.test a2 t2.left.right.right.left = true := by decide +kernel
theorem q2LRRR : Tree.test a2 t2.left.right.right.right = true := by decide +kernel
theorem q2LRR : Tree.test a2 t2.left.right.right = true := Tree.join _ t2.left.right.right q2LRRL q2LRRR
theorem q2LR : Tree.test a2 t2.left.right = true := Tree.join _ t2.left.right q2LRL q2LRR
theorem q2L : Tree.test a2 t2.left = true := Tree.join _ t2.left q2LL q2LR
theorem q2RLLL : Tree.test a2 t2.right.left.left.left = true := by decide +kernel
theorem q2RLLR : Tree.test a2 t2.right.left.left.right = true := by decide +kernel
theorem q2RLL : Tree.test a2 t2.right.left.left = true := Tree.join _ t2.right.left.left q2RLLL q2RLLR
theorem q2RLRL : Tree.test a2 t2.right.left.right.left = true := by decide +kernel
theorem q2RLRR : Tree.test a2 t2.right.left.right.right = true := by decide +kernel
theorem q2RLR : Tree.test a2 t2.right.left.right = true := Tree.join _ t2.right.left.right q2RLRL q2RLRR
theorem q2RL : Tree.test a2 t2.right.left = true := Tree.join _ t2.right.left q2RLL q2RLR
theorem q2RRLL : Tree.test a2 t2.right.right.left.left = true := by decide +kernel
theorem q2RRLR : Tree.test a2 t2.right.right.left.right = true := by decide +kernel
theorem q2RRL : Tree.test a2 t2.right.right.left = true := Tree.join _ t2.right.right.left q2RRLL q2RRLR
theorem q2RRRL : Tree.test a2 t2.right.right.right.left = true := by decide +kernel
theorem q2RRRR : Tree.test a2 t2.right.right.right.right = true := by decide +kernel
theorem q2RRR : Tree.test a2 t2.right.right.right = true := Tree.join _ t2.right.right.right q2RRRL q2RRRR
theorem q2RR : Tree.test a2 t2.right.right = true := Tree.join _ t2.right.right q2RRL q2RRR
theorem q2R : Tree.test a2 t2.right = true := Tree.join _ t2.right q2RL q2RR
theorem q2 : Tree.test a2 t2 = true := Tree.join _ t2 q2L q2R
def c2 := Tree.read a2 t2
theorem C2 : c2 = phase 16 28 2 := cached _ _ _ q2 A2
def a3 := uncached 16 28 2 v2 c2
theorem A3 : a3 = phase 16 28 3 := phaseNext 16 28 2 _ _ V2 C2
def b3 := fun k => broad 16 28 8 k (memo v2)
theorem B3 : b3 = uniform 16 28 3 := by unfold b3; rw [V2];rfl
def z3 := fetch data 5
theorem w3 : Tree.test b3 z3 = true := by decide +kernel
def v3 := Tree.read b3 z3
theorem V3 : v3 = uniform 16 28 3 := cached _ _ _ w3 B3
def t3 := fetch data 6
theorem q3LLLL : Tree.test a3 t3.left.left.left.left = true := by decide +kernel
theorem q3LLLR : Tree.test a3 t3.left.left.left.right = true := by decide +kernel
theorem q3LLL : Tree.test a3 t3.left.left.left = true := Tree.join _ t3.left.left.left q3LLLL q3LLLR
theorem q3LLRL : Tree.test a3 t3.left.left.right.left = true := by decide +kernel
theorem q3LLRR : Tree.test a3 t3.left.left.right.right = true := by decide +kernel
theorem q3LLR : Tree.test a3 t3.left.left.right = true := Tree.join _ t3.left.left.right q3LLRL q3LLRR
theorem q3LL : Tree.test a3 t3.left.left = true := Tree.join _ t3.left.left q3LLL q3LLR
theorem q3LRLL : Tree.test a3 t3.left.right.left.left = true := by decide +kernel
theorem q3LRLR : Tree.test a3 t3.left.right.left.right = true := by decide +kernel
theorem q3LRL : Tree.test a3 t3.left.right.left = true := Tree.join _ t3.left.right.left q3LRLL q3LRLR
theorem q3LRRL : Tree.test a3 t3.left.right.right.left = true := by decide +kernel
theorem q3LRRR : Tree.test a3 t3.left.right.right.right = true := by decide +kernel
theorem q3LRR : Tree.test a3 t3.left.right.right = true := Tree.join _ t3.left.right.right q3LRRL q3LRRR
theorem q3LR : Tree.test a3 t3.left.right = true := Tree.join _ t3.left.right q3LRL q3LRR
theorem q3L : Tree.test a3 t3.left = true := Tree.join _ t3.left q3LL q3LR
theorem q3RLLL : Tree.test a3 t3.right.left.left.left = true := by decide +kernel
theorem q3RLLR : Tree.test a3 t3.right.left.left.right = true := by decide +kernel
theorem q3RLL : Tree.test a3 t3.right.left.left = true := Tree.join _ t3.right.left.left q3RLLL q3RLLR
theorem q3RLRL : Tree.test a3 t3.right.left.right.left = true := by decide +kernel
theorem q3RLRR : Tree.test a3 t3.right.left.right.right = true := by decide +kernel
theorem q3RLR : Tree.test a3 t3.right.left.right = true := Tree.join _ t3.right.left.right q3RLRL q3RLRR
theorem q3RL : Tree.test a3 t3.right.left = true := Tree.join _ t3.right.left q3RLL q3RLR
theorem q3RRLL : Tree.test a3 t3.right.right.left.left = true := by decide +kernel
theorem q3RRLR : Tree.test a3 t3.right.right.left.right = true := by decide +kernel
theorem q3RRL : Tree.test a3 t3.right.right.left = true := Tree.join _ t3.right.right.left q3RRLL q3RRLR
theorem q3RRRL : Tree.test a3 t3.right.right.right.left = true := by decide +kernel
theorem q3RRRR : Tree.test a3 t3.right.right.right.right = true := by decide +kernel
theorem q3RRR : Tree.test a3 t3.right.right.right = true := Tree.join _ t3.right.right.right q3RRRL q3RRRR
theorem q3RR : Tree.test a3 t3.right.right = true := Tree.join _ t3.right.right q3RRL q3RRR
theorem q3R : Tree.test a3 t3.right = true := Tree.join _ t3.right q3RL q3RR
theorem q3 : Tree.test a3 t3 = true := Tree.join _ t3 q3L q3R
def c3 := Tree.read a3 t3
theorem C3 : c3 = phase 16 28 3 := cached _ _ _ q3 A3
def a4 := uncached 16 28 3 v3 c3
theorem A4 : a4 = phase 16 28 4 := phaseNext 16 28 3 _ _ V3 C3
def b4 := fun k => broad 16 28 7 k (memo v3)
theorem B4 : b4 = uniform 16 28 4 := by unfold b4; rw [V3];rfl
end Alias29.Integer.Alias29Check28

-- probe untimed40 1231

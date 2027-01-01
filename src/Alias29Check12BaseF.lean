import Alias29Check12BaseE
namespace Alias29.Integer.Alias29Check12Base
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z8 := fetch data 15
theorem w8 : Tree.test b8 z8 = true := by decide +kernel
def v8 := Tree.read b8 z8
theorem V8 : v8 = uniform 16 12 8 := cached _ _ _ w8 B8
def t8 := fetch data 16
theorem q8LLLL : Tree.test a8 t8.left.left.left.left = true := by decide +kernel
theorem q8LLLR : Tree.test a8 t8.left.left.left.right = true := by decide +kernel
theorem q8LLL : Tree.test a8 t8.left.left.left = true := Tree.join _ t8.left.left.left q8LLLL q8LLLR
theorem q8LLRL : Tree.test a8 t8.left.left.right.left = true := by decide +kernel
theorem q8LLRR : Tree.test a8 t8.left.left.right.right = true := by decide +kernel
theorem q8LLR : Tree.test a8 t8.left.left.right = true := Tree.join _ t8.left.left.right q8LLRL q8LLRR
theorem q8LL : Tree.test a8 t8.left.left = true := Tree.join _ t8.left.left q8LLL q8LLR
theorem q8LRLL : Tree.test a8 t8.left.right.left.left = true := by decide +kernel
theorem q8LRLR : Tree.test a8 t8.left.right.left.right = true := by decide +kernel
theorem q8LRL : Tree.test a8 t8.left.right.left = true := Tree.join _ t8.left.right.left q8LRLL q8LRLR
theorem q8LRRL : Tree.test a8 t8.left.right.right.left = true := by decide +kernel
theorem q8LRRR : Tree.test a8 t8.left.right.right.right = true := by decide +kernel
theorem q8LRR : Tree.test a8 t8.left.right.right = true := Tree.join _ t8.left.right.right q8LRRL q8LRRR
theorem q8LR : Tree.test a8 t8.left.right = true := Tree.join _ t8.left.right q8LRL q8LRR
theorem q8L : Tree.test a8 t8.left = true := Tree.join _ t8.left q8LL q8LR
theorem q8RLLL : Tree.test a8 t8.right.left.left.left = true := by decide +kernel
theorem q8RLLR : Tree.test a8 t8.right.left.left.right = true := by decide +kernel
theorem q8RLL : Tree.test a8 t8.right.left.left = true := Tree.join _ t8.right.left.left q8RLLL q8RLLR
theorem q8RLRL : Tree.test a8 t8.right.left.right.left = true := by decide +kernel
theorem q8RLRR : Tree.test a8 t8.right.left.right.right = true := by decide +kernel
theorem q8RLR : Tree.test a8 t8.right.left.right = true := Tree.join _ t8.right.left.right q8RLRL q8RLRR
theorem q8RL : Tree.test a8 t8.right.left = true := Tree.join _ t8.right.left q8RLL q8RLR
theorem q8RRLL : Tree.test a8 t8.right.right.left.left = true := by decide +kernel
theorem q8RRLR : Tree.test a8 t8.right.right.left.right = true := by decide +kernel
theorem q8RRL : Tree.test a8 t8.right.right.left = true := Tree.join _ t8.right.right.left q8RRLL q8RRLR
theorem q8RRRL : Tree.test a8 t8.right.right.right.left = true := by decide +kernel
theorem q8RRRR : Tree.test a8 t8.right.right.right.right = true := by decide +kernel
theorem q8RRR : Tree.test a8 t8.right.right.right = true := Tree.join _ t8.right.right.right q8RRRL q8RRRR
theorem q8RR : Tree.test a8 t8.right.right = true := Tree.join _ t8.right.right q8RRL q8RRR
theorem q8R : Tree.test a8 t8.right = true := Tree.join _ t8.right q8RL q8RR
theorem q8 : Tree.test a8 t8 = true := Tree.join _ t8 q8L q8R
def c8 := Tree.read a8 t8
theorem C8 : c8 = phase 16 12 8 := cached _ _ _ q8 A8
def a9 := uncached 16 12 8 v8 c8
theorem A9 : a9 = phase 16 12 9 := phaseNext 16 12 8 _ _ V8 C8
def b9 := fun k => broad 16 12 2 k (memo v8)
theorem B9 : b9 = uniform 16 12 9 := by unfold b9; rw [V8];rfl
def z9 := fetch data 17
theorem w9 : Tree.test b9 z9 = true := by decide +kernel
def v9 := Tree.read b9 z9
theorem V9 : v9 = uniform 16 12 9 := cached _ _ _ w9 B9
def t9 := fetch data 18
theorem q9LL : Tree.test a9 t9.left.left = true := by decide +kernel
theorem q9LR : Tree.test a9 t9.left.right = true := by decide +kernel
theorem q9L : Tree.test a9 t9.left = true := Tree.join _ t9.left q9LL q9LR
theorem q9RL : Tree.test a9 t9.right.left = true := by decide +kernel
theorem q9RR : Tree.test a9 t9.right.right = true := by decide +kernel
theorem q9R : Tree.test a9 t9.right = true := Tree.join _ t9.right q9RL q9RR
theorem q9 : Tree.test a9 t9 = true := Tree.join _ t9 q9L q9R
def c9 := Tree.read a9 t9
theorem C9 : c9 = phase 16 12 9 := cached _ _ _ q9 A9
end Alias29.Integer.Alias29Check12Base

import Alias29Check08D
namespace Alias29.Integer.Alias29Check08
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z6 := fetch data 11
theorem w6 : Tree.test b6 z6 = true := by decide +kernel
def v6 := Tree.read b6 z6
theorem V6 : v6 = uniform 16 8 6 := cached _ _ _ w6 B6
def t6 := fetch data 12
theorem q6LLL : Tree.test a6 t6.left.left.left = true := by decide +kernel
theorem q6LLR : Tree.test a6 t6.left.left.right = true := by decide +kernel
theorem q6LL : Tree.test a6 t6.left.left = true := Tree.join _ t6.left.left q6LLL q6LLR
theorem q6LRL : Tree.test a6 t6.left.right.left = true := by decide +kernel
theorem q6LRR : Tree.test a6 t6.left.right.right = true := by decide +kernel
theorem q6LR : Tree.test a6 t6.left.right = true := Tree.join _ t6.left.right q6LRL q6LRR
theorem q6L : Tree.test a6 t6.left = true := Tree.join _ t6.left q6LL q6LR
theorem q6RLL : Tree.test a6 t6.right.left.left = true := by decide +kernel
theorem q6RLR : Tree.test a6 t6.right.left.right = true := by decide +kernel
theorem q6RL : Tree.test a6 t6.right.left = true := Tree.join _ t6.right.left q6RLL q6RLR
theorem q6RRL : Tree.test a6 t6.right.right.left = true := by decide +kernel
theorem q6RRR : Tree.test a6 t6.right.right.right = true := by decide +kernel
theorem q6RR : Tree.test a6 t6.right.right = true := Tree.join _ t6.right.right q6RRL q6RRR
theorem q6R : Tree.test a6 t6.right = true := Tree.join _ t6.right q6RL q6RR
theorem q6 : Tree.test a6 t6 = true := Tree.join _ t6 q6L q6R
def c6 := Tree.read a6 t6
theorem C6 : c6 = phase 16 8 6 := cached _ _ _ q6 A6
def a7 := uncached 16 8 6 v6 c6
theorem A7 : a7 = phase 16 8 7 := phaseNext 16 8 6 _ _ V6 C6
def b7 := fun k => broad 16 8 4 k (memo v6)
theorem B7 : b7 = uniform 16 8 7 := by unfold b7; rw [V6];rfl
def z7 := fetch data 13
theorem w7 : Tree.test b7 z7 = true := by decide +kernel
def v7 := Tree.read b7 z7
theorem V7 : v7 = uniform 16 8 7 := cached _ _ _ w7 B7
def t7 := fetch data 14
theorem q7LLL : Tree.test a7 t7.left.left.left = true := by decide +kernel
theorem q7LLR : Tree.test a7 t7.left.left.right = true := by decide +kernel
theorem q7LL : Tree.test a7 t7.left.left = true := Tree.join _ t7.left.left q7LLL q7LLR
theorem q7LRL : Tree.test a7 t7.left.right.left = true := by decide +kernel
theorem q7LRR : Tree.test a7 t7.left.right.right = true := by decide +kernel
theorem q7LR : Tree.test a7 t7.left.right = true := Tree.join _ t7.left.right q7LRL q7LRR
theorem q7L : Tree.test a7 t7.left = true := Tree.join _ t7.left q7LL q7LR
theorem q7RLL : Tree.test a7 t7.right.left.left = true := by decide +kernel
theorem q7RLR : Tree.test a7 t7.right.left.right = true := by decide +kernel
theorem q7RL : Tree.test a7 t7.right.left = true := Tree.join _ t7.right.left q7RLL q7RLR
theorem q7RRL : Tree.test a7 t7.right.right.left = true := by decide +kernel
theorem q7RRR : Tree.test a7 t7.right.right.right = true := by decide +kernel
theorem q7RR : Tree.test a7 t7.right.right = true := Tree.join _ t7.right.right q7RRL q7RRR
theorem q7R : Tree.test a7 t7.right = true := Tree.join _ t7.right q7RL q7RR
theorem q7 : Tree.test a7 t7 = true := Tree.join _ t7 q7L q7R
def c7 := Tree.read a7 t7
theorem C7 : c7 = phase 16 8 7 := cached _ _ _ q7 A7
def a8 := uncached 16 8 7 v7 c7
theorem A8 : a8 = phase 16 8 8 := phaseNext 16 8 7 _ _ V7 C7
def b8 := fun k => broad 16 8 3 k (memo v7)
theorem B8 : b8 = uniform 16 8 8 := by unfold b8; rw [V7];rfl
end Alias29.Integer.Alias29Check08

import Alias29CheckShare
import Alias29Check17D
namespace Alias29.Integer.Alias29Check17
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z6 := fetch data 11
def t6 := fetch data 12
theorem checks6 : Tree.test b6 z6 = true ∧ Tree.test a6 t6 = true :=
  Tree.stage (by decide +kernel)
theorem w6 : Tree.test b6 z6 = true := checks6.1
def v6 := Tree.read b6 z6
theorem V6 : v6 = uniform 16 17 6 := cached _ _ _ w6 B6
theorem q6 : Tree.test a6 t6 = true := checks6.2
theorem q6R : Tree.test a6 t6.right = true := Tree.passR q6
theorem q6RR : Tree.test a6 t6.right.right = true := Tree.passR q6R
theorem q6RRR : Tree.test a6 t6.right.right.right = true := Tree.passR q6RR
theorem q6RRRR : Tree.test a6 t6.right.right.right.right = true := Tree.passR q6RRR
theorem q6RRRL : Tree.test a6 t6.right.right.right.left = true := Tree.passL q6RRR
theorem q6RRL : Tree.test a6 t6.right.right.left = true := Tree.passL q6RR
theorem q6RRLR : Tree.test a6 t6.right.right.left.right = true := Tree.passR q6RRL
theorem q6RRLL : Tree.test a6 t6.right.right.left.left = true := Tree.passL q6RRL
theorem q6RL : Tree.test a6 t6.right.left = true := Tree.passL q6R
theorem q6RLR : Tree.test a6 t6.right.left.right = true := Tree.passR q6RL
theorem q6RLRR : Tree.test a6 t6.right.left.right.right = true := Tree.passR q6RLR
theorem q6RLRL : Tree.test a6 t6.right.left.right.left = true := Tree.passL q6RLR
theorem q6RLL : Tree.test a6 t6.right.left.left = true := Tree.passL q6RL
theorem q6RLLR : Tree.test a6 t6.right.left.left.right = true := Tree.passR q6RLL
theorem q6RLLL : Tree.test a6 t6.right.left.left.left = true := Tree.passL q6RLL
theorem q6L : Tree.test a6 t6.left = true := Tree.passL q6
theorem q6LR : Tree.test a6 t6.left.right = true := Tree.passR q6L
theorem q6LRR : Tree.test a6 t6.left.right.right = true := Tree.passR q6LR
theorem q6LRRR : Tree.test a6 t6.left.right.right.right = true := Tree.passR q6LRR
theorem q6LRRL : Tree.test a6 t6.left.right.right.left = true := Tree.passL q6LRR
theorem q6LRL : Tree.test a6 t6.left.right.left = true := Tree.passL q6LR
theorem q6LRLR : Tree.test a6 t6.left.right.left.right = true := Tree.passR q6LRL
theorem q6LRLL : Tree.test a6 t6.left.right.left.left = true := Tree.passL q6LRL
theorem q6LL : Tree.test a6 t6.left.left = true := Tree.passL q6L
theorem q6LLR : Tree.test a6 t6.left.left.right = true := Tree.passR q6LL
theorem q6LLRR : Tree.test a6 t6.left.left.right.right = true := Tree.passR q6LLR
theorem q6LLRL : Tree.test a6 t6.left.left.right.left = true := Tree.passL q6LLR
theorem q6LLL : Tree.test a6 t6.left.left.left = true := Tree.passL q6LL
theorem q6LLLR : Tree.test a6 t6.left.left.left.right = true := Tree.passR q6LLL
theorem q6LLLL : Tree.test a6 t6.left.left.left.left = true := Tree.passL q6LLL
def c6 := Tree.read a6 t6
theorem C6 : c6 = phase 16 17 6 := cached _ _ _ q6 A6
def a7 := uncached 16 17 6 v6 c6
theorem A7 : a7 = phase 16 17 7 := phaseNext 16 17 6 _ _ V6 C6
def b7 := fun k => broad 16 17 4 k (memo v6)
theorem B7 : b7 = uniform 16 17 7 := by unfold b7; rw [V6];rfl
def z7 := fetch data 13
def t7 := fetch data 14
theorem checks7 : Tree.test b7 z7 = true ∧ Tree.test a7 t7 = true :=
  Tree.stage (by decide +kernel)
theorem w7 : Tree.test b7 z7 = true := checks7.1
def v7 := Tree.read b7 z7
theorem V7 : v7 = uniform 16 17 7 := cached _ _ _ w7 B7
theorem q7 : Tree.test a7 t7 = true := checks7.2
theorem q7R : Tree.test a7 t7.right = true := Tree.passR q7
theorem q7RR : Tree.test a7 t7.right.right = true := Tree.passR q7R
theorem q7RRR : Tree.test a7 t7.right.right.right = true := Tree.passR q7RR
theorem q7RRRR : Tree.test a7 t7.right.right.right.right = true := Tree.passR q7RRR
theorem q7RRRL : Tree.test a7 t7.right.right.right.left = true := Tree.passL q7RRR
theorem q7RRL : Tree.test a7 t7.right.right.left = true := Tree.passL q7RR
theorem q7RRLR : Tree.test a7 t7.right.right.left.right = true := Tree.passR q7RRL
theorem q7RRLL : Tree.test a7 t7.right.right.left.left = true := Tree.passL q7RRL
theorem q7RL : Tree.test a7 t7.right.left = true := Tree.passL q7R
theorem q7RLR : Tree.test a7 t7.right.left.right = true := Tree.passR q7RL
theorem q7RLRR : Tree.test a7 t7.right.left.right.right = true := Tree.passR q7RLR
theorem q7RLRL : Tree.test a7 t7.right.left.right.left = true := Tree.passL q7RLR
theorem q7RLL : Tree.test a7 t7.right.left.left = true := Tree.passL q7RL
theorem q7RLLR : Tree.test a7 t7.right.left.left.right = true := Tree.passR q7RLL
theorem q7RLLL : Tree.test a7 t7.right.left.left.left = true := Tree.passL q7RLL
theorem q7L : Tree.test a7 t7.left = true := Tree.passL q7
theorem q7LR : Tree.test a7 t7.left.right = true := Tree.passR q7L
theorem q7LRR : Tree.test a7 t7.left.right.right = true := Tree.passR q7LR
theorem q7LRRR : Tree.test a7 t7.left.right.right.right = true := Tree.passR q7LRR
theorem q7LRRL : Tree.test a7 t7.left.right.right.left = true := Tree.passL q7LRR
theorem q7LRL : Tree.test a7 t7.left.right.left = true := Tree.passL q7LR
theorem q7LRLR : Tree.test a7 t7.left.right.left.right = true := Tree.passR q7LRL
theorem q7LRLL : Tree.test a7 t7.left.right.left.left = true := Tree.passL q7LRL
theorem q7LL : Tree.test a7 t7.left.left = true := Tree.passL q7L
theorem q7LLR : Tree.test a7 t7.left.left.right = true := Tree.passR q7LL
theorem q7LLRR : Tree.test a7 t7.left.left.right.right = true := Tree.passR q7LLR
theorem q7LLRL : Tree.test a7 t7.left.left.right.left = true := Tree.passL q7LLR
theorem q7LLL : Tree.test a7 t7.left.left.left = true := Tree.passL q7LL
theorem q7LLLR : Tree.test a7 t7.left.left.left.right = true := Tree.passR q7LLL
theorem q7LLLL : Tree.test a7 t7.left.left.left.left = true := Tree.passL q7LLL
def c7 := Tree.read a7 t7
theorem C7 : c7 = phase 16 17 7 := cached _ _ _ q7 A7
def a8 := uncached 16 17 7 v7 c7
theorem A8 : a8 = phase 16 17 8 := phaseNext 16 17 7 _ _ V7 C7
def b8 := fun k => broad 16 17 3 k (memo v7)
theorem B8 : b8 = uniform 16 17 8 := by unfold b8; rw [V7];rfl
#print axioms checks6
#print axioms w6
#print axioms q6
#print axioms q6R
#print axioms q6RR
#print axioms q6RRR
#print axioms q6RRRR
#print axioms q6RRRL
#print axioms q6RRL
#print axioms q6RRLR
#print axioms q6RRLL
#print axioms q6RL
#print axioms q6RLR
#print axioms q6RLRR
#print axioms q6RLRL
#print axioms q6RLL
#print axioms q6RLLR
#print axioms q6RLLL
#print axioms q6L
#print axioms q6LR
#print axioms q6LRR
#print axioms q6LRRR
#print axioms q6LRRL
#print axioms q6LRL
#print axioms q6LRLR
#print axioms q6LRLL
#print axioms q6LL
#print axioms q6LLR
#print axioms q6LLRR
#print axioms q6LLRL
#print axioms q6LLL
#print axioms q6LLLR
#print axioms q6LLLL
#print axioms checks7
#print axioms w7
#print axioms q7
#print axioms q7R
#print axioms q7RR
#print axioms q7RRR
#print axioms q7RRRR
#print axioms q7RRRL
#print axioms q7RRL
#print axioms q7RRLR
#print axioms q7RRLL
#print axioms q7RL
#print axioms q7RLR
#print axioms q7RLRR
#print axioms q7RLRL
#print axioms q7RLL
#print axioms q7RLLR
#print axioms q7RLLL
#print axioms q7L
#print axioms q7LR
#print axioms q7LRR
#print axioms q7LRRR
#print axioms q7LRRL
#print axioms q7LRL
#print axioms q7LRLR
#print axioms q7LRLL
#print axioms q7LL
#print axioms q7LLR
#print axioms q7LLRR
#print axioms q7LLRL
#print axioms q7LLL
#print axioms q7LLLR
#print axioms q7LLLL
end Alias29.Integer.Alias29Check17

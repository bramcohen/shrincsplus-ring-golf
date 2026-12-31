import Alias29CheckShare
import Alias29Check27C
namespace Alias29.Integer.Alias29Check27
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z4 := fetch data 7
def t4 := fetch data 8
theorem checks4 : Tree.test b4 z4 = true ∧ Tree.test a4 t4 = true :=
  Tree.stage (by decide +kernel)
theorem w4 : Tree.test b4 z4 = true := checks4.1
def v4 := Tree.read b4 z4
theorem V4 : v4 = uniform 16 27 4 := cached _ _ _ w4 B4
theorem q4 : Tree.test a4 t4 = true := checks4.2
theorem q4R : Tree.test a4 t4.right = true := Tree.passR q4
theorem q4RR : Tree.test a4 t4.right.right = true := Tree.passR q4R
theorem q4RRR : Tree.test a4 t4.right.right.right = true := Tree.passR q4RR
theorem q4RRRR : Tree.test a4 t4.right.right.right.right = true := Tree.passR q4RRR
theorem q4RRRL : Tree.test a4 t4.right.right.right.left = true := Tree.passL q4RRR
theorem q4RRL : Tree.test a4 t4.right.right.left = true := Tree.passL q4RR
theorem q4RRLR : Tree.test a4 t4.right.right.left.right = true := Tree.passR q4RRL
theorem q4RRLL : Tree.test a4 t4.right.right.left.left = true := Tree.passL q4RRL
theorem q4RL : Tree.test a4 t4.right.left = true := Tree.passL q4R
theorem q4RLR : Tree.test a4 t4.right.left.right = true := Tree.passR q4RL
theorem q4RLRR : Tree.test a4 t4.right.left.right.right = true := Tree.passR q4RLR
theorem q4RLRL : Tree.test a4 t4.right.left.right.left = true := Tree.passL q4RLR
theorem q4RLL : Tree.test a4 t4.right.left.left = true := Tree.passL q4RL
theorem q4RLLR : Tree.test a4 t4.right.left.left.right = true := Tree.passR q4RLL
theorem q4RLLL : Tree.test a4 t4.right.left.left.left = true := Tree.passL q4RLL
theorem q4L : Tree.test a4 t4.left = true := Tree.passL q4
theorem q4LR : Tree.test a4 t4.left.right = true := Tree.passR q4L
theorem q4LRR : Tree.test a4 t4.left.right.right = true := Tree.passR q4LR
theorem q4LRRR : Tree.test a4 t4.left.right.right.right = true := Tree.passR q4LRR
theorem q4LRRL : Tree.test a4 t4.left.right.right.left = true := Tree.passL q4LRR
theorem q4LRL : Tree.test a4 t4.left.right.left = true := Tree.passL q4LR
theorem q4LRLR : Tree.test a4 t4.left.right.left.right = true := Tree.passR q4LRL
theorem q4LRLL : Tree.test a4 t4.left.right.left.left = true := Tree.passL q4LRL
theorem q4LL : Tree.test a4 t4.left.left = true := Tree.passL q4L
theorem q4LLR : Tree.test a4 t4.left.left.right = true := Tree.passR q4LL
theorem q4LLRR : Tree.test a4 t4.left.left.right.right = true := Tree.passR q4LLR
theorem q4LLRL : Tree.test a4 t4.left.left.right.left = true := Tree.passL q4LLR
theorem q4LLL : Tree.test a4 t4.left.left.left = true := Tree.passL q4LL
theorem q4LLLR : Tree.test a4 t4.left.left.left.right = true := Tree.passR q4LLL
theorem q4LLLL : Tree.test a4 t4.left.left.left.left = true := Tree.passL q4LLL
def c4 := Tree.read a4 t4
theorem C4 : c4 = phase 16 27 4 := cached _ _ _ q4 A4
def a5 := uncached 16 27 4 v4 c4
theorem A5 : a5 = phase 16 27 5 := phaseNext 16 27 4 _ _ V4 C4
def b5 := fun k => broad 16 27 6 k (memo v4)
theorem B5 : b5 = uniform 16 27 5 := by unfold b5; rw [V4];rfl
def z5 := fetch data 9
def t5 := fetch data 10
theorem checks5 : Tree.test b5 z5 = true ∧ Tree.test a5 t5 = true :=
  Tree.stage (by decide +kernel)
theorem w5 : Tree.test b5 z5 = true := checks5.1
def v5 := Tree.read b5 z5
theorem V5 : v5 = uniform 16 27 5 := cached _ _ _ w5 B5
theorem q5 : Tree.test a5 t5 = true := checks5.2
theorem q5R : Tree.test a5 t5.right = true := Tree.passR q5
theorem q5RR : Tree.test a5 t5.right.right = true := Tree.passR q5R
theorem q5RRR : Tree.test a5 t5.right.right.right = true := Tree.passR q5RR
theorem q5RRRR : Tree.test a5 t5.right.right.right.right = true := Tree.passR q5RRR
theorem q5RRRL : Tree.test a5 t5.right.right.right.left = true := Tree.passL q5RRR
theorem q5RRL : Tree.test a5 t5.right.right.left = true := Tree.passL q5RR
theorem q5RRLR : Tree.test a5 t5.right.right.left.right = true := Tree.passR q5RRL
theorem q5RRLL : Tree.test a5 t5.right.right.left.left = true := Tree.passL q5RRL
theorem q5RL : Tree.test a5 t5.right.left = true := Tree.passL q5R
theorem q5RLR : Tree.test a5 t5.right.left.right = true := Tree.passR q5RL
theorem q5RLRR : Tree.test a5 t5.right.left.right.right = true := Tree.passR q5RLR
theorem q5RLRL : Tree.test a5 t5.right.left.right.left = true := Tree.passL q5RLR
theorem q5RLL : Tree.test a5 t5.right.left.left = true := Tree.passL q5RL
theorem q5RLLR : Tree.test a5 t5.right.left.left.right = true := Tree.passR q5RLL
theorem q5RLLL : Tree.test a5 t5.right.left.left.left = true := Tree.passL q5RLL
theorem q5L : Tree.test a5 t5.left = true := Tree.passL q5
theorem q5LR : Tree.test a5 t5.left.right = true := Tree.passR q5L
theorem q5LRR : Tree.test a5 t5.left.right.right = true := Tree.passR q5LR
theorem q5LRRR : Tree.test a5 t5.left.right.right.right = true := Tree.passR q5LRR
theorem q5LRRL : Tree.test a5 t5.left.right.right.left = true := Tree.passL q5LRR
theorem q5LRL : Tree.test a5 t5.left.right.left = true := Tree.passL q5LR
theorem q5LRLR : Tree.test a5 t5.left.right.left.right = true := Tree.passR q5LRL
theorem q5LRLL : Tree.test a5 t5.left.right.left.left = true := Tree.passL q5LRL
theorem q5LL : Tree.test a5 t5.left.left = true := Tree.passL q5L
theorem q5LLR : Tree.test a5 t5.left.left.right = true := Tree.passR q5LL
theorem q5LLRR : Tree.test a5 t5.left.left.right.right = true := Tree.passR q5LLR
theorem q5LLRL : Tree.test a5 t5.left.left.right.left = true := Tree.passL q5LLR
theorem q5LLL : Tree.test a5 t5.left.left.left = true := Tree.passL q5LL
theorem q5LLLR : Tree.test a5 t5.left.left.left.right = true := Tree.passR q5LLL
theorem q5LLLL : Tree.test a5 t5.left.left.left.left = true := Tree.passL q5LLL
def c5 := Tree.read a5 t5
theorem C5 : c5 = phase 16 27 5 := cached _ _ _ q5 A5
def a6 := uncached 16 27 5 v5 c5
theorem A6 : a6 = phase 16 27 6 := phaseNext 16 27 5 _ _ V5 C5
def b6 := fun k => broad 16 27 5 k (memo v5)
theorem B6 : b6 = uniform 16 27 6 := by unfold b6; rw [V5];rfl
#print axioms checks4
#print axioms w4
#print axioms q4
#print axioms q4R
#print axioms q4RR
#print axioms q4RRR
#print axioms q4RRRR
#print axioms q4RRRL
#print axioms q4RRL
#print axioms q4RRLR
#print axioms q4RRLL
#print axioms q4RL
#print axioms q4RLR
#print axioms q4RLRR
#print axioms q4RLRL
#print axioms q4RLL
#print axioms q4RLLR
#print axioms q4RLLL
#print axioms q4L
#print axioms q4LR
#print axioms q4LRR
#print axioms q4LRRR
#print axioms q4LRRL
#print axioms q4LRL
#print axioms q4LRLR
#print axioms q4LRLL
#print axioms q4LL
#print axioms q4LLR
#print axioms q4LLRR
#print axioms q4LLRL
#print axioms q4LLL
#print axioms q4LLLR
#print axioms q4LLLL
#print axioms checks5
#print axioms w5
#print axioms q5
#print axioms q5R
#print axioms q5RR
#print axioms q5RRR
#print axioms q5RRRR
#print axioms q5RRRL
#print axioms q5RRL
#print axioms q5RRLR
#print axioms q5RRLL
#print axioms q5RL
#print axioms q5RLR
#print axioms q5RLRR
#print axioms q5RLRL
#print axioms q5RLL
#print axioms q5RLLR
#print axioms q5RLLL
#print axioms q5L
#print axioms q5LR
#print axioms q5LRR
#print axioms q5LRRR
#print axioms q5LRRL
#print axioms q5LRL
#print axioms q5LRLR
#print axioms q5LRLL
#print axioms q5LL
#print axioms q5LLR
#print axioms q5LLRR
#print axioms q5LLRL
#print axioms q5LLL
#print axioms q5LLLR
#print axioms q5LLLL
end Alias29.Integer.Alias29Check27

import Alias29CheckShare
import Alias29Check08A
namespace Alias29.Integer.Alias29Check08
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z1 := fetch data 1
def t1 := fetch data 2
theorem checks1 : Tree.test b1 z1 = true ∧ Tree.test a1 t1 = true :=
  Tree.stage (by decide +kernel)
theorem w1 : Tree.test b1 z1 = true := checks1.1
def v1 := Tree.read b1 z1
theorem V1 : v1 = uniform 16 8 1 := cached _ _ _ w1 B1
theorem q1 : Tree.test a1 t1 = true := checks1.2
theorem q1R : Tree.test a1 t1.right = true := Tree.passR q1
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.passR q1R
theorem q1RRR : Tree.test a1 t1.right.right.right = true := Tree.passR q1RR
theorem q1RRRR : Tree.test a1 t1.right.right.right.right = true := Tree.passR q1RRR
theorem q1RRRL : Tree.test a1 t1.right.right.right.left = true := Tree.passL q1RRR
theorem q1RRL : Tree.test a1 t1.right.right.left = true := Tree.passL q1RR
theorem q1RRLR : Tree.test a1 t1.right.right.left.right = true := Tree.passR q1RRL
theorem q1RRLL : Tree.test a1 t1.right.right.left.left = true := Tree.passL q1RRL
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.passL q1R
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.passR q1RL
theorem q1RLRR : Tree.test a1 t1.right.left.right.right = true := Tree.passR q1RLR
theorem q1RLRL : Tree.test a1 t1.right.left.right.left = true := Tree.passL q1RLR
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.passL q1RL
theorem q1RLLR : Tree.test a1 t1.right.left.left.right = true := Tree.passR q1RLL
theorem q1RLLL : Tree.test a1 t1.right.left.left.left = true := Tree.passL q1RLL
theorem q1L : Tree.test a1 t1.left = true := Tree.passL q1
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.passR q1L
theorem q1LRR : Tree.test a1 t1.left.right.right = true := Tree.passR q1LR
theorem q1LRRR : Tree.test a1 t1.left.right.right.right = true := Tree.passR q1LRR
theorem q1LRRL : Tree.test a1 t1.left.right.right.left = true := Tree.passL q1LRR
theorem q1LRL : Tree.test a1 t1.left.right.left = true := Tree.passL q1LR
theorem q1LRLR : Tree.test a1 t1.left.right.left.right = true := Tree.passR q1LRL
theorem q1LRLL : Tree.test a1 t1.left.right.left.left = true := Tree.passL q1LRL
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.passL q1L
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.passR q1LL
theorem q1LLRR : Tree.test a1 t1.left.left.right.right = true := Tree.passR q1LLR
theorem q1LLRL : Tree.test a1 t1.left.left.right.left = true := Tree.passL q1LLR
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.passL q1LL
theorem q1LLLR : Tree.test a1 t1.left.left.left.right = true := Tree.passR q1LLL
theorem q1LLLL : Tree.test a1 t1.left.left.left.left = true := Tree.passL q1LLL
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 8 1 := cached _ _ _ q1 A1
def a2 := uncached 16 8 1 v1 c1
theorem A2 : a2 = phase 16 8 2 := phaseNext 16 8 1 _ _ V1 C1
def b2 := fun k => broad 16 8 9 k (memo v1)
theorem B2 : b2 = uniform 16 8 2 := by unfold b2; rw [V1];rfl
#print axioms checks1
#print axioms w1
#print axioms q1
#print axioms q1R
#print axioms q1RR
#print axioms q1RRR
#print axioms q1RRRR
#print axioms q1RRRL
#print axioms q1RRL
#print axioms q1RRLR
#print axioms q1RRLL
#print axioms q1RL
#print axioms q1RLR
#print axioms q1RLRR
#print axioms q1RLRL
#print axioms q1RLL
#print axioms q1RLLR
#print axioms q1RLLL
#print axioms q1L
#print axioms q1LR
#print axioms q1LRR
#print axioms q1LRRR
#print axioms q1LRRL
#print axioms q1LRL
#print axioms q1LRLR
#print axioms q1LRLL
#print axioms q1LL
#print axioms q1LLR
#print axioms q1LLRR
#print axioms q1LLRL
#print axioms q1LLL
#print axioms q1LLLR
#print axioms q1LLLL
end Alias29.Integer.Alias29Check08

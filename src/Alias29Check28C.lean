import Alias29CheckShare
import Alias29Check28B
namespace Alias29.Integer.Alias29Check28
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z2 := fetch data 3
def t2 := fetch data 4
theorem checks2 : Tree.test b2 z2 = true ∧ Tree.test a2 t2 = true :=
  Tree.stage (by decide +kernel)
theorem w2 : Tree.test b2 z2 = true := checks2.1
def v2 := Tree.read b2 z2
theorem V2 : v2 = uniform 16 28 2 := cached _ _ _ w2 B2
theorem q2 : Tree.test a2 t2 = true := checks2.2
theorem q2R : Tree.test a2 t2.right = true := Tree.passR q2
theorem q2RR : Tree.test a2 t2.right.right = true := Tree.passR q2R
theorem q2RRR : Tree.test a2 t2.right.right.right = true := Tree.passR q2RR
theorem q2RRRR : Tree.test a2 t2.right.right.right.right = true := Tree.passR q2RRR
theorem q2RRRL : Tree.test a2 t2.right.right.right.left = true := Tree.passL q2RRR
theorem q2RRL : Tree.test a2 t2.right.right.left = true := Tree.passL q2RR
theorem q2RRLR : Tree.test a2 t2.right.right.left.right = true := Tree.passR q2RRL
theorem q2RRLL : Tree.test a2 t2.right.right.left.left = true := Tree.passL q2RRL
theorem q2RL : Tree.test a2 t2.right.left = true := Tree.passL q2R
theorem q2RLR : Tree.test a2 t2.right.left.right = true := Tree.passR q2RL
theorem q2RLRR : Tree.test a2 t2.right.left.right.right = true := Tree.passR q2RLR
theorem q2RLRL : Tree.test a2 t2.right.left.right.left = true := Tree.passL q2RLR
theorem q2RLL : Tree.test a2 t2.right.left.left = true := Tree.passL q2RL
theorem q2RLLR : Tree.test a2 t2.right.left.left.right = true := Tree.passR q2RLL
theorem q2RLLL : Tree.test a2 t2.right.left.left.left = true := Tree.passL q2RLL
theorem q2L : Tree.test a2 t2.left = true := Tree.passL q2
theorem q2LR : Tree.test a2 t2.left.right = true := Tree.passR q2L
theorem q2LRR : Tree.test a2 t2.left.right.right = true := Tree.passR q2LR
theorem q2LRRR : Tree.test a2 t2.left.right.right.right = true := Tree.passR q2LRR
theorem q2LRRL : Tree.test a2 t2.left.right.right.left = true := Tree.passL q2LRR
theorem q2LRL : Tree.test a2 t2.left.right.left = true := Tree.passL q2LR
theorem q2LRLR : Tree.test a2 t2.left.right.left.right = true := Tree.passR q2LRL
theorem q2LRLL : Tree.test a2 t2.left.right.left.left = true := Tree.passL q2LRL
theorem q2LL : Tree.test a2 t2.left.left = true := Tree.passL q2L
theorem q2LLR : Tree.test a2 t2.left.left.right = true := Tree.passR q2LL
theorem q2LLRR : Tree.test a2 t2.left.left.right.right = true := Tree.passR q2LLR
theorem q2LLRL : Tree.test a2 t2.left.left.right.left = true := Tree.passL q2LLR
theorem q2LLL : Tree.test a2 t2.left.left.left = true := Tree.passL q2LL
theorem q2LLLR : Tree.test a2 t2.left.left.left.right = true := Tree.passR q2LLL
theorem q2LLLL : Tree.test a2 t2.left.left.left.left = true := Tree.passL q2LLL
def c2 := Tree.read a2 t2
theorem C2 : c2 = phase 16 28 2 := cached _ _ _ q2 A2
def a3 := uncached 16 28 2 v2 c2
theorem A3 : a3 = phase 16 28 3 := phaseNext 16 28 2 _ _ V2 C2
def b3 := fun k => broad 16 28 8 k (memo v2)
theorem B3 : b3 = uniform 16 28 3 := by unfold b3; rw [V2];rfl
def z3 := fetch data 5
def t3 := fetch data 6
theorem checks3 : Tree.test b3 z3 = true ∧ Tree.test a3 t3 = true :=
  Tree.stage (by decide +kernel)
theorem w3 : Tree.test b3 z3 = true := checks3.1
def v3 := Tree.read b3 z3
theorem V3 : v3 = uniform 16 28 3 := cached _ _ _ w3 B3
theorem q3 : Tree.test a3 t3 = true := checks3.2
theorem q3R : Tree.test a3 t3.right = true := Tree.passR q3
theorem q3RR : Tree.test a3 t3.right.right = true := Tree.passR q3R
theorem q3RRR : Tree.test a3 t3.right.right.right = true := Tree.passR q3RR
theorem q3RRRR : Tree.test a3 t3.right.right.right.right = true := Tree.passR q3RRR
theorem q3RRRL : Tree.test a3 t3.right.right.right.left = true := Tree.passL q3RRR
theorem q3RRL : Tree.test a3 t3.right.right.left = true := Tree.passL q3RR
theorem q3RRLR : Tree.test a3 t3.right.right.left.right = true := Tree.passR q3RRL
theorem q3RRLL : Tree.test a3 t3.right.right.left.left = true := Tree.passL q3RRL
theorem q3RL : Tree.test a3 t3.right.left = true := Tree.passL q3R
theorem q3RLR : Tree.test a3 t3.right.left.right = true := Tree.passR q3RL
theorem q3RLRR : Tree.test a3 t3.right.left.right.right = true := Tree.passR q3RLR
theorem q3RLRL : Tree.test a3 t3.right.left.right.left = true := Tree.passL q3RLR
theorem q3RLL : Tree.test a3 t3.right.left.left = true := Tree.passL q3RL
theorem q3RLLR : Tree.test a3 t3.right.left.left.right = true := Tree.passR q3RLL
theorem q3RLLL : Tree.test a3 t3.right.left.left.left = true := Tree.passL q3RLL
theorem q3L : Tree.test a3 t3.left = true := Tree.passL q3
theorem q3LR : Tree.test a3 t3.left.right = true := Tree.passR q3L
theorem q3LRR : Tree.test a3 t3.left.right.right = true := Tree.passR q3LR
theorem q3LRRR : Tree.test a3 t3.left.right.right.right = true := Tree.passR q3LRR
theorem q3LRRL : Tree.test a3 t3.left.right.right.left = true := Tree.passL q3LRR
theorem q3LRL : Tree.test a3 t3.left.right.left = true := Tree.passL q3LR
theorem q3LRLR : Tree.test a3 t3.left.right.left.right = true := Tree.passR q3LRL
theorem q3LRLL : Tree.test a3 t3.left.right.left.left = true := Tree.passL q3LRL
theorem q3LL : Tree.test a3 t3.left.left = true := Tree.passL q3L
theorem q3LLR : Tree.test a3 t3.left.left.right = true := Tree.passR q3LL
theorem q3LLRR : Tree.test a3 t3.left.left.right.right = true := Tree.passR q3LLR
theorem q3LLRL : Tree.test a3 t3.left.left.right.left = true := Tree.passL q3LLR
theorem q3LLL : Tree.test a3 t3.left.left.left = true := Tree.passL q3LL
theorem q3LLLR : Tree.test a3 t3.left.left.left.right = true := Tree.passR q3LLL
theorem q3LLLL : Tree.test a3 t3.left.left.left.left = true := Tree.passL q3LLL
def c3 := Tree.read a3 t3
theorem C3 : c3 = phase 16 28 3 := cached _ _ _ q3 A3
def a4 := uncached 16 28 3 v3 c3
theorem A4 : a4 = phase 16 28 4 := phaseNext 16 28 3 _ _ V3 C3
def b4 := fun k => broad 16 28 7 k (memo v3)
theorem B4 : b4 = uniform 16 28 4 := by unfold b4; rw [V3];rfl
#print axioms checks2
#print axioms w2
#print axioms q2
#print axioms q2R
#print axioms q2RR
#print axioms q2RRR
#print axioms q2RRRR
#print axioms q2RRRL
#print axioms q2RRL
#print axioms q2RRLR
#print axioms q2RRLL
#print axioms q2RL
#print axioms q2RLR
#print axioms q2RLRR
#print axioms q2RLRL
#print axioms q2RLL
#print axioms q2RLLR
#print axioms q2RLLL
#print axioms q2L
#print axioms q2LR
#print axioms q2LRR
#print axioms q2LRRR
#print axioms q2LRRL
#print axioms q2LRL
#print axioms q2LRLR
#print axioms q2LRLL
#print axioms q2LL
#print axioms q2LLR
#print axioms q2LLRR
#print axioms q2LLRL
#print axioms q2LLL
#print axioms q2LLLR
#print axioms q2LLLL
#print axioms checks3
#print axioms w3
#print axioms q3
#print axioms q3R
#print axioms q3RR
#print axioms q3RRR
#print axioms q3RRRR
#print axioms q3RRRL
#print axioms q3RRL
#print axioms q3RRLR
#print axioms q3RRLL
#print axioms q3RL
#print axioms q3RLR
#print axioms q3RLRR
#print axioms q3RLRL
#print axioms q3RLL
#print axioms q3RLLR
#print axioms q3RLLL
#print axioms q3L
#print axioms q3LR
#print axioms q3LRR
#print axioms q3LRRR
#print axioms q3LRRL
#print axioms q3LRL
#print axioms q3LRLR
#print axioms q3LRLL
#print axioms q3LL
#print axioms q3LLR
#print axioms q3LLRR
#print axioms q3LLRL
#print axioms q3LLL
#print axioms q3LLLR
#print axioms q3LLLL
end Alias29.Integer.Alias29Check28

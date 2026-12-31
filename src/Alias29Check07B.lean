import Alias29CheckShare
import Alias29Check07A
namespace Alias29.Integer.Alias29Check07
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
theorem V1 : v1 = uniform 16 7 1 := cached _ _ _ w1 B1
theorem q1 : Tree.test a1 t1 = true := checks1.2
theorem q1R : Tree.test a1 t1.right = true := Tree.passR q1
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.passR q1R
theorem q1RRR : Tree.test a1 t1.right.right.right = true := Tree.passR q1RR
theorem q1RRL : Tree.test a1 t1.right.right.left = true := Tree.passL q1RR
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.passL q1R
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.passR q1RL
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.passL q1RL
theorem q1L : Tree.test a1 t1.left = true := Tree.passL q1
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.passR q1L
theorem q1LRR : Tree.test a1 t1.left.right.right = true := Tree.passR q1LR
theorem q1LRL : Tree.test a1 t1.left.right.left = true := Tree.passL q1LR
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.passL q1L
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.passR q1LL
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.passL q1LL
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 7 1 := cached _ _ _ q1 A1
def a2 := uncached 16 7 1 v1 c1
theorem A2 : a2 = phase 16 7 2 := phaseNext 16 7 1 _ _ V1 C1
def b2 := fun k => broad 16 7 9 k (memo v1)
theorem B2 : b2 = uniform 16 7 2 := by unfold b2; rw [V1];rfl
#print axioms checks1
#print axioms w1
#print axioms q1
#print axioms q1R
#print axioms q1RR
#print axioms q1RRR
#print axioms q1RRL
#print axioms q1RL
#print axioms q1RLR
#print axioms q1RLL
#print axioms q1L
#print axioms q1LR
#print axioms q1LRR
#print axioms q1LRL
#print axioms q1LL
#print axioms q1LLR
#print axioms q1LLL
end Alias29.Integer.Alias29Check07

import Alias29CheckSparse
import Alias29Check07A
namespace Alias29.Integer.Alias29Check07
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z1 := fetch data 1
theorem w1 : Tree.test b1 z1 = true :=
  CheckSparse.uniform_test 16 7 10 (memo v0) z1 (by decide +kernel)
def v1 := Tree.read b1 z1
theorem V1 : v1 = uniform 16 7 1 := cached _ _ _ w1 B1
def t1 := fetch data 2
theorem q1LL : Tree.test a1 t1.left.left = true :=
  CheckSparse.certify 16 7 0 v0 a0 t1.left.left (by decide +kernel)
theorem q1LLL : Tree.test a1 t1.left.left.left = true := CheckSparse.takeLeft q1LL
theorem q1LLR : Tree.test a1 t1.left.left.right = true := CheckSparse.takeRight q1LL
theorem q1LR : Tree.test a1 t1.left.right = true :=
  CheckSparse.certify 16 7 0 v0 a0 t1.left.right (by decide +kernel)
theorem q1LRL : Tree.test a1 t1.left.right.left = true := CheckSparse.takeLeft q1LR
theorem q1LRR : Tree.test a1 t1.left.right.right = true := CheckSparse.takeRight q1LR
theorem q1L : Tree.test a1 t1.left = true := Tree.join _ t1.left q1LL q1LR
theorem q1RL : Tree.test a1 t1.right.left = true :=
  CheckSparse.certify 16 7 0 v0 a0 t1.right.left (by decide +kernel)
theorem q1RLL : Tree.test a1 t1.right.left.left = true := CheckSparse.takeLeft q1RL
theorem q1RLR : Tree.test a1 t1.right.left.right = true := CheckSparse.takeRight q1RL
theorem q1RR : Tree.test a1 t1.right.right = true :=
  CheckSparse.certify 16 7 0 v0 a0 t1.right.right (by decide +kernel)
theorem q1RRL : Tree.test a1 t1.right.right.left = true := CheckSparse.takeLeft q1RR
theorem q1RRR : Tree.test a1 t1.right.right.right = true := CheckSparse.takeRight q1RR
theorem q1R : Tree.test a1 t1.right = true := Tree.join _ t1.right q1RL q1RR
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 7 1 := cached _ _ _ q1 A1
def a2 := uncached 16 7 1 v1 c1
theorem A2 : a2 = phase 16 7 2 := phaseNext 16 7 1 _ _ V1 C1
def b2 := fun k => broad 16 7 9 k (memo v1)
theorem B2 : b2 = uniform 16 7 2 := by unfold b2; rw [V1];rfl
#print axioms w1
#print axioms q1LL
#print axioms q1LLL
#print axioms q1LLR
#print axioms q1LR
#print axioms q1LRL
#print axioms q1LRR
#print axioms q1RL
#print axioms q1RLL
#print axioms q1RLR
#print axioms q1RR
#print axioms q1RRL
#print axioms q1RRR
end Alias29.Integer.Alias29Check07

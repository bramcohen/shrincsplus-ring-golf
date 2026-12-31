import Alias29Check07A
namespace Alias29.Integer.Alias29Check07
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z1 := fetch data 1
theorem w1 : Tree.test b1 z1 = true := by decide +kernel
def v1 := Tree.read b1 z1
theorem V1 : v1 = uniform 16 7 1 := cached _ _ _ w1 B1
def t1 := fetch data 2
theorem q1LLL : Tree.test a1 t1.left.left.left = true := by decide +kernel
theorem q1LLR : Tree.test a1 t1.left.left.right = true := by decide +kernel
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR
theorem q1LRL : Tree.test a1 t1.left.right.left = true := by decide +kernel
theorem q1LRR : Tree.test a1 t1.left.right.right = true := by decide +kernel
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR
theorem q1L : Tree.test a1 t1.left = true := Tree.join _ t1.left q1LL q1LR
theorem q1RLL : Tree.test a1 t1.right.left.left = true := by decide +kernel
theorem q1RLR : Tree.test a1 t1.right.left.right = true := by decide +kernel
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
theorem q1RRL : Tree.test a1 t1.right.right.left = true := by decide +kernel
theorem q1RRR : Tree.test a1 t1.right.right.right = true := by decide +kernel
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR
theorem q1R : Tree.test a1 t1.right = true := Tree.join _ t1.right q1RL q1RR
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 7 1 := cached _ _ _ q1 A1
def a2 := uncached 16 7 1 v1 c1
theorem A2 : a2 = phase 16 7 2 := phaseNext 16 7 1 _ _ V1 C1
def b2 := fun k => broad 16 7 9 k (memo v1)
theorem B2 : b2 = uniform 16 7 2 := by unfold b2; rw [V1];rfl
end Alias29.Integer.Alias29Check07

-- probe untimed40 1231

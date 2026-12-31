import Alias29Check15A
namespace Alias29.Integer.Alias29Check15
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z1 := fetch data 1
theorem w1 : Tree.test b1 z1 = true := by decide +kernel
def v1 := Tree.read b1 z1
theorem V1 : v1 = uniform 16 15 1 := cached _ _ _ w1 B1
def t1 := fetch data 2
theorem q1L : Tree.test a1 t1.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q1L
theorem q1R : Tree.test a1 t1.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q1R
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 15 1 := cached _ _ _ q1 A1
def a2 := uncached 16 15 1 v1 c1
theorem A2 : a2 = phase 16 15 2 := phaseNext 16 15 1 _ _ V1 C1
def b2 := fun k => broad 16 15 9 k (memo v1)
theorem B2 : b2 = uniform 16 15 2 := by unfold b2; rw [V1];rfl
end Alias29.Integer.Alias29Check15

import Alias29Check25B
namespace Alias29.Integer.Alias29Check25
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z2 := fetch data 3
theorem w2 : Tree.test b2 z2 = true := by decide +kernel
def v2 := Tree.read b2 z2
theorem V2 : v2 = uniform 16 25 2 := cached _ _ _ w2 B2
def t2 := fetch data 4
theorem q2 : Tree.test a2 t2 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q2
def c2 := Tree.read a2 t2
theorem C2 : c2 = phase 16 25 2 := cached _ _ _ q2 A2
def a3 := uncached 16 25 2 v2 c2
theorem A3 : a3 = phase 16 25 3 := phaseNext 16 25 2 _ _ V2 C2
def b3 := fun k => broad 16 25 8 k (memo v2)
theorem B3 : b3 = uniform 16 25 3 := by unfold b3; rw [V2];rfl
def z3 := fetch data 5
theorem w3 : Tree.test b3 z3 = true := by decide +kernel
def v3 := Tree.read b3 z3
theorem V3 : v3 = uniform 16 25 3 := cached _ _ _ w3 B3
def t3 := fetch data 6
theorem q3 : Tree.test a3 t3 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q3
def c3 := Tree.read a3 t3
theorem C3 : c3 = phase 16 25 3 := cached _ _ _ q3 A3
def a4 := uncached 16 25 3 v3 c3
theorem A4 : a4 = phase 16 25 4 := phaseNext 16 25 3 _ _ V3 C3
def b4 := fun k => broad 16 25 7 k (memo v3)
theorem B4 : b4 = uniform 16 25 4 := by unfold b4; rw [V3];rfl
end Alias29.Integer.Alias29Check25

import Alias29Check21D
namespace Alias29.Integer.Alias29Check21
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z6 := fetch data 11
theorem w6 : Tree.test b6 z6 = true := by decide +kernel
def v6 := Tree.read b6 z6
theorem V6 : v6 = uniform 16 21 6 := cached _ _ _ w6 B6
def t6 := fetch data 12
theorem q6 : Tree.test a6 t6 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q6
def c6 := Tree.read a6 t6
theorem C6 : c6 = phase 16 21 6 := cached _ _ _ q6 A6
def a7 := uncached 16 21 6 v6 c6
theorem A7 : a7 = phase 16 21 7 := phaseNext 16 21 6 _ _ V6 C6
def b7 := fun k => broad 16 21 4 k (memo v6)
theorem B7 : b7 = uniform 16 21 7 := by unfold b7; rw [V6];rfl
def z7 := fetch data 13
theorem w7 : Tree.test b7 z7 = true := by decide +kernel
def v7 := Tree.read b7 z7
theorem V7 : v7 = uniform 16 21 7 := cached _ _ _ w7 B7
def t7 := fetch data 14
theorem q7 : Tree.test a7 t7 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q7
def c7 := Tree.read a7 t7
theorem C7 : c7 = phase 16 21 7 := cached _ _ _ q7 A7
def a8 := uncached 16 21 7 v7 c7
theorem A8 : a8 = phase 16 21 8 := phaseNext 16 21 7 _ _ V7 C7
def b8 := fun k => broad 16 21 3 k (memo v7)
theorem B8 : b8 = uniform 16 21 8 := by unfold b8; rw [V7];rfl
end Alias29.Integer.Alias29Check21

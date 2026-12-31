import Alias29Check12C
namespace Alias29.Integer.Alias29Check12
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z4 := fetch data 7
theorem w4 : Tree.test b4 z4 = true := by decide +kernel
def v4 := Tree.read b4 z4
theorem V4 : v4 = uniform 16 12 4 := cached _ _ _ w4 B4
def t4 := fetch data 8
theorem q4 : Tree.test a4 t4 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q4
def c4 := Tree.read a4 t4
theorem C4 : c4 = phase 16 12 4 := cached _ _ _ q4 A4
def a5 := uncached 16 12 4 v4 c4
theorem A5 : a5 = phase 16 12 5 := phaseNext 16 12 4 _ _ V4 C4
def b5 := fun k => broad 16 12 6 k (memo v4)
theorem B5 : b5 = uniform 16 12 5 := by unfold b5; rw [V4];rfl
def z5 := fetch data 9
theorem w5 : Tree.test b5 z5 = true := by decide +kernel
def v5 := Tree.read b5 z5
theorem V5 : v5 = uniform 16 12 5 := cached _ _ _ w5 B5
def t5 := fetch data 10
theorem q5 : Tree.test a5 t5 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q5
def c5 := Tree.read a5 t5
theorem C5 : c5 = phase 16 12 5 := cached _ _ _ q5 A5
def a6 := uncached 16 12 5 v5 c5
theorem A6 : a6 = phase 16 12 6 := phaseNext 16 12 5 _ _ V5 C5
def b6 := fun k => broad 16 12 5 k (memo v5)
theorem B6 : b6 = uniform 16 12 6 := by unfold b6; rw [V5];rfl
end Alias29.Integer.Alias29Check12

import Alias29Check27E
namespace Alias29.Integer.Alias29Check27
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z8 := fetch data 15
theorem w8 : Tree.test b8 z8 = true := by decide +kernel
def v8 := Tree.read b8 z8
theorem V8 : v8 = uniform 16 27 8 := cached _ _ _ w8 B8
def t8 := fetch data 16
theorem q8 : Tree.test a8 t8 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q8
def c8 := Tree.read a8 t8
theorem C8 : c8 = phase 16 27 8 := cached _ _ _ q8 A8
def a9 := uncached 16 27 8 v8 c8
theorem A9 : a9 = phase 16 27 9 := phaseNext 16 27 8 _ _ V8 C8
def b9 := fun k => broad 16 27 2 k (memo v8)
theorem B9 : b9 = uniform 16 27 9 := by unfold b9; rw [V8];rfl
def z9 := fetch data 17
theorem w9 : Tree.test b9 z9 = true := by decide +kernel
def v9 := Tree.read b9 z9
theorem V9 : v9 = uniform 16 27 9 := cached _ _ _ w9 B9
def t9 := fetch data 18
theorem q9 : Tree.test a9 t9 = true := by
  apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q9
def c9 := Tree.read a9 t9
theorem C9 : c9 = phase 16 27 9 := cached _ _ _ q9 A9
end Alias29.Integer.Alias29Check27

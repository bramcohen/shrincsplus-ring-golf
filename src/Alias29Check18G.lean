import Alias29Check18F
namespace Alias29.Integer.Alias29Check18
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 18 9 v9 c9
theorem A10 : a10 = phase 16 18 10 := phaseNext 16 18 9 _ _ V9 C9
def b10 := fun k => broad 16 18 1 k (memo v9)
theorem B10 : b10 = uniform 16 18 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 18 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 18 10 := cached _ _ _ q10 A10
def a11 := uncached 16 18 10 v10 c10
theorem A11 : a11 = phase 16 18 11 := phaseNext 16 18 10 _ _ V10 C10
def b11 := fun k => broad 16 18 0 k (memo v10)
theorem B11 : b11 = uniform 16 18 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 18 0 b11 a11 = 9060836053882722508134337593732574024749665949 ∧ runWith 16 18 16 b11 a11 = 4599811020788883085853695786118904800628572199 := by decide +kernel
theorem result : finishAt 16 18 0 = 9060836053882722508134337593732574024749665949 ∧ finishAt 16 18 16 = 4599811020788883085853695786118904800628572199 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 18 9 := V9
theorem CX : c9 = phase 32 18 9 := C9
def f10 := uncached 32 18 9 v9 c9
theorem FH : f10 = phase 32 18 10 := phaseNext 32 18 9 _ _ V9 C9
def g10 := fun k => broad 32 18 1 k (memo v9)
theorem GH : g10 = uniform 32 18 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 18 10 g10 f10
theorem FK : f11 = phase 32 18 11 := phaseNext 32 18 10 _ _ GH FH
def g11 := fun k => broad 32 18 0 k (memo g10)
theorem GK : g11 = uniform 32 18 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 18 0 g11 f11 = 523123201918714403951760283549507000919501735977369 ∧ runWith 32 18 16 g11 f11 = 245455177121734631396359085010615261896680102450000 := by decide +kernel
theorem result : finishAt 32 18 0 = 523123201918714403951760283549507000919501735977369 ∧ finishAt 32 18 16 = 245455177121734631396359085010615261896680102450000 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 18 9 := V9
theorem CX : c9 = phase 64 18 9 := C9
def f10 := uncached 64 18 9 v9 c9
theorem FH : f10 = phase 64 18 10 := phaseNext 64 18 9 _ _ V9 C9
def g10 := fun k => broad 64 18 1 k (memo v9)
theorem GH : g10 = uniform 64 18 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 18 10 g10 f10
theorem FK : f11 = phase 64 18 11 := phaseNext 64 18 10 _ _ GH FH
def g11 := fun k => broad 64 18 0 k (memo g10)
theorem GK : g11 = uniform 64 18 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 18 0 g11 f11 = 35278223584002045427694925162682262819730153215825871232 ∧ runWith 64 18 16 g11 f11 = 15597961555589681307531339662908557810901108539809640382 := by decide +kernel
theorem result : finishAt 64 18 0 = 35278223584002045427694925162682262819730153215825871232 ∧ finishAt 64 18 16 = 15597961555589681307531339662908557810901108539809640382 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check18

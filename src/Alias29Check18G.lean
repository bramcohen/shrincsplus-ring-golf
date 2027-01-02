import Alias29Check18F
namespace Alias29.Integer.Alias29Check18
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 18 9 v9 data 19
theorem V10 : v10 = uniform 16 18 10 := cv 16 18 9 v9 data 19 V9
def c10 := mkC 16 18 9 v9 c9 data 20
theorem C10 : c10 = phase 16 18 10 := cc 16 18 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 18 0 k (memo v10)
theorem B11 : b11 = uniform 16 18 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 18 0 = 9060836053882722508134337593732574024749665949 ∧
    finishAt 16 18 16 = 4599811020788883085853695786118904800628572199 := finish2 16 18 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 18 9 := V9
theorem CX : c9 = phase 32 18 9 := C9
def f10 := uncached 32 18 9 v9 c9
theorem FH : f10 = phase 32 18 10 := phaseNext 32 18 9 _ _ V9 C9
def g10 := fun k => broad 32 18 1 k (memo v9)
theorem GH : g10 = uniform 32 18 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 18 0 k (memo g10)
theorem GK : g11 = uniform 32 18 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 18 0 = 523123201918714403951760283549507000919501735977369 ∧
    finishAt 32 18 16 = 245455177121734631396359085010615261896680102450000 := finish2 32 18 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 18 9 := V9
theorem CX : c9 = phase 64 18 9 := C9
def f10 := uncached 64 18 9 v9 c9
theorem FH : f10 = phase 64 18 10 := phaseNext 64 18 9 _ _ V9 C9
def g10 := fun k => broad 64 18 1 k (memo v9)
theorem GH : g10 = uniform 64 18 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 18 0 k (memo g10)
theorem GK : g11 = uniform 64 18 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 18 0 = 35278223584002045427694925162682262819730153215825871232 ∧
    finishAt 64 18 16 = 15597961555589681307531339662908557810901108539809640382 := finish2 64 18 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check18

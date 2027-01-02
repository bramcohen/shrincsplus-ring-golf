import Alias29Check18F
namespace Alias29.Integer.Alias29Check18
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 18 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 18 10 := certifyBroadFast 16 18 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 18 9 v9 c9) t10
theorem C10 : c10 = phase 16 18 10 := certifyFast 16 18 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 18 0 k (memo v10)
theorem B11 : b11 = uniform 16 18 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 18 0 = 9060836053882722508134337593732574024749665949 ∧
    finishAt 16 18 16 = 4599811020788883085853695786118904800628572199 := by
  rw [← finishTwoStagesFast_eq 16 18 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 18 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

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
    finishAt 32 18 16 = 245455177121734631396359085010615261896680102450000 := by
  rw [← finishTwoStagesFast_eq 32 18 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 18 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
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
    finishAt 64 18 16 = 15597961555589681307531339662908557810901108539809640382 := by
  rw [← finishTwoStagesFast_eq 64 18 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 18 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check18

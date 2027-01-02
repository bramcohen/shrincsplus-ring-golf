import Alias29Check08F
namespace Alias29.Integer.Alias29Check08
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 8 9 v9 data 19
theorem V10 : v10 = uniform 16 8 10 := cv 16 8 9 v9 data 19 V9
def c10 := mkC 16 8 9 v9 c9 data 20
theorem C10 : c10 = phase 16 8 10 := cc 16 8 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 8 0 k (memo v10)
theorem B11 : b11 = uniform 16 8 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 8 0 = 19376279955343462648303955330831 ∧
    finishAt 16 8 16 = 3964157666990464266242214705281 := finish2 16 8 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 8 9 := V9
theorem CX : c9 = phase 32 8 9 := C9
def f10 := uncached 32 8 9 v9 c9
theorem FH : f10 = phase 32 8 10 := phaseNext 32 8 9 _ _ V9 C9
def g10 := fun k => broad 32 8 1 k (memo v9)
theorem GH : g10 = uniform 32 8 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 8 0 k (memo g10)
theorem GK : g11 = uniform 32 8 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 8 0 = 1152859091105356378742957481186257 ∧
    finishAt 32 8 16 = 209062242191438562274201296105663 := finish2 32 8 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 8 9 := V9
theorem CX : c9 = phase 64 8 9 := C9
def f10 := uncached 64 8 9 v9 c9
theorem FH : f10 = phase 64 8 10 := phaseNext 64 8 9 _ _ V9 C9
def g10 := fun k => broad 64 8 1 k (memo v9)
theorem GH : g10 = uniform 64 8 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 8 0 k (memo g10)
theorem GK : g11 = uniform 64 8 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 8 0 = 78703430942429903527085822399085970 ∧
    finishAt 64 8 16 = 12770787074949610687260848653193584 := finish2 64 8 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check08

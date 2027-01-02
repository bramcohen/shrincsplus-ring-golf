import Alias29Check11F
namespace Alias29.Integer.Alias29Check11
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 11 9 v9 data 19
theorem V10 : v10 = uniform 16 11 10 := cv 16 11 9 v9 data 19 V9
def c10 := mkC 16 11 9 v9 c9 data 20
theorem C10 : c10 = phase 16 11 10 := cc 16 11 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 11 0 k (memo v10)
theorem B11 : b11 = uniform 16 11 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 11 0 = 686890105412256140035187913036696480 ∧
    finishAt 16 11 16 = 208007277315086676299293715789421480 := finish2 16 11 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 11 9 := V9
theorem CX : c9 = phase 32 11 9 := C9
def f10 := uncached 32 11 9 v9 c9
theorem FH : f10 = phase 32 11 10 := phaseNext 32 11 9 _ _ V9 C9
def g10 := fun k => broad 32 11 1 k (memo v9)
theorem GH : g10 = uniform 32 11 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 11 0 k (memo g10)
theorem GK : g11 = uniform 32 11 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 11 0 = 318303146142615931446458008795604075726 ∧
    finishAt 32 11 16 = 86879353976150501343887485637657755993 := finish2 32 11 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 11 9 := V9
theorem CX : c9 = phase 64 11 9 := C9
def f10 := uncached 64 11 9 v9 c9
theorem FH : f10 = phase 64 11 10 := phaseNext 64 11 9 _ _ V9 C9
def g10 := fun k => broad 64 11 1 k (memo v9)
theorem GH : g10 = uniform 64 11 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 11 0 k (memo g10)
theorem GK : g11 = uniform 64 11 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 11 0 = 170714012727762003110979725449691354586624 ∧
    finishAt 64 11 16 = 42551967428783188680584053101751282673607 := finish2 64 11 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check11

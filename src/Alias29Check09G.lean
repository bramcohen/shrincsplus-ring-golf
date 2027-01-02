import Alias29Check09F
namespace Alias29.Integer.Alias29Check09
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 9 9 v9 data 19
theorem V10 : v10 = uniform 16 9 10 := cv 16 9 9 v9 data 19 V9
def c10 := mkC 16 9 9 v9 c9 data 20
theorem C10 : c10 = phase 16 9 10 := cc 16 9 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 9 0 k (memo v10)
theorem B11 : b11 = uniform 16 9 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 9 0 = 668608066019707989722953077337538 ∧
    finishAt 16 9 16 = 159047359948035143013734532873788 := finish2 16 9 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 9 9 := V9
theorem CX : c9 = phase 32 9 9 := C9
def f10 := uncached 32 9 9 v9 c9
theorem FH : f10 = phase 32 9 10 := phaseNext 32 9 9 _ _ V9 C9
def g10 := fun k => broad 32 9 1 k (memo v9)
theorem GH : g10 = uniform 32 9 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 9 0 k (memo g10)
theorem GK : g11 = uniform 32 9 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 9 0 = 78717461834024409047636506950385322 ∧
    finishAt 32 9 16 = 16693977463751424969910181077835996 := finish2 32 9 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 9 9 := V9
theorem CX : c9 = phase 64 9 9 := C9
def f10 := uncached 64 9 9 v9 c9
theorem FH : f10 = phase 64 9 10 := phaseNext 64 9 9 _ _ V9 C9
def g10 := fun k => broad 64 9 1 k (memo v9)
theorem GH : g10 = uniform 64 9 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 9 0 k (memo g10)
theorem GK : g11 = uniform 64 9 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 9 0 = 10671432224614790767255471871956915655 ∧
    finishAt 64 9 16 = 2040058485914825531728491857968691582 := finish2 64 9 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check09

import Alias29Check12F
namespace Alias29.Integer.Alias29Check12
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 12 9 v9 data 19
theorem V10 : v10 = uniform 16 12 10 := cv 16 12 9 v9 data 19 V9
def c10 := mkC 16 12 9 v9 c9 data 20
theorem C10 : c10 = phase 16 12 10 := cc 16 12 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 12 0 k (memo v10)
theorem B11 : b11 = uniform 16 12 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 12 0 = 20757251478701644214417940255558690304 ∧
    finishAt 16 12 16 = 6939790340727676896974607963148627804 := finish2 16 12 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 12 9 := V9
theorem CX : c9 = phase 32 12 9 := C9
def f10 := uncached 32 12 9 v9 c9
theorem FH : f10 = phase 32 12 10 := phaseNext 32 12 9 _ _ V9 C9
def g10 := fun k => broad 32 12 1 k (memo v9)
theorem GH : g10 = uniform 32 12 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 12 0 k (memo g10)
theorem GK : g11 = uniform 32 12 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 12 0 = 19121544123027662845005950130277212378066 ∧
    finishAt 32 12 16 = 5790680862404955222002791986709126207147 := finish2 32 12 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 12 9 := V9
theorem CX : c9 = phase 64 12 9 := C9
def f10 := uncached 64 12 9 v9 c9
theorem FH : f10 = phase 64 12 10 := phaseNext 64 12 9 _ _ V9 C9
def g10 := fun k => broad 64 12 1 k (memo v9)
theorem GH : g10 = uniform 64 12 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 12 0 k (memo g10)
theorem GK : g11 = uniform 64 12 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 12 0 = 20424341467581609604001430960256883273586217 ∧
    finishAt 64 12 16 = 5680740882348006701571136370455248462844204 := finish2 64 12 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check12

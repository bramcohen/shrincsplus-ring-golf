import Alias29Check23F
namespace Alias29.Integer.Alias29Check23
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 23 9 v9 data 19
theorem V10 : v10 = uniform 16 23 10 := cv 16 23 9 v9 data 19 V9
def c10 := mkC 16 23 9 v9 c9 data 20
theorem C10 : c10 = phase 16 23 10 := cc 16 23 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 23 0 k (memo v10)
theorem B11 : b11 = uniform 16 23 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 23 0 = 91137875062817925801159970788552123024670374213499802 ∧
    finishAt 16 23 16 = 58205650056355244838873446513343433799312555609984177 := finish2 16 23 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 23 9 := V9
theorem CX : c9 = phase 32 23 9 := C9
def f10 := uncached 32 23 9 v9 c9
theorem FH : f10 = phase 32 23 10 := phaseNext 32 23 9 _ _ V9 C9
def g10 := fun k => broad 32 23 1 k (memo v9)
theorem GH : g10 = uniform 32 23 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 23 0 k (memo g10)
theorem GK : g11 = uniform 32 23 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 23 0 = 162987062528604007879634033803795916052845419611889343417096 ∧
    finishAt 32 23 16 = 95769380207783237045375131712765780840248011360983325526629 := finish2 32 23 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 23 9 := V9
theorem CX : c9 = phase 64 23 9 := C9
def f10 := uncached 64 23 9 v9 c9
theorem FH : f10 = phase 64 23 10 := phaseNext 64 23 9 _ _ V9 C9
def g10 := fun k => broad 64 23 1 k (memo v9)
theorem GH : g10 = uniform 64 23 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 23 0 k (memo g10)
theorem GK : g11 = uniform 64 23 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 23 0 = 350860142727584527471607105397451725820627744700483144246913834243 ∧
    finishAt 64 23 16 = 196965097199190712982207918729762035450292527010599262040669498984 := finish2 64 23 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check23

import Alias29Check21F
namespace Alias29.Integer.Alias29Check21
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 21 9 v9 data 19
theorem V10 : v10 = uniform 16 21 10 := cv 16 21 9 v9 data 19 V9
def c10 := mkC 16 21 9 v9 c9 data 20
theorem C10 : c10 = phase 16 21 10 := cc 16 21 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 21 0 k (memo v10)
theorem B11 : b11 = uniform 16 21 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 21 0 = 148564678898129856685419104641014434724229907136718 ∧
    finishAt 16 21 16 = 87084774465759769300061070976232368667802905183593 := finish2 16 21 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 21 9 := V9
theorem CX : c9 = phase 32 21 9 := C9
def f10 := uncached 32 21 9 v9 c9
theorem FH : f10 = phase 32 21 10 := phaseNext 32 21 9 _ _ V9 C9
def g10 := fun k => broad 32 21 1 k (memo v9)
theorem GH : g10 = uniform 32 21 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 21 0 k (memo g10)
theorem GK : g11 = uniform 32 21 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 21 0 = 67792477957691356840608684792380553600218321729222164951 ∧
    finishAt 32 21 16 = 36776375503805538775479735000958689314766222180779746778 := finish2 32 21 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 21 9 := V9
theorem CX : c9 = phase 64 21 9 := C9
def f10 := uncached 64 21 9 v9 c9
theorem FH : f10 = phase 64 21 10 := phaseNext 64 21 9 _ _ V9 C9
def g10 := fun k => broad 64 21 1 k (memo v9)
theorem GH : g10 = uniform 64 21 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 21 0 k (memo g10)
theorem GK : g11 = uniform 64 21 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 21 0 = 36501814438555615350077879316686574961408014742429299492102785 ∧
    finishAt 64 21 16 = 18826875500217029572504929258854014615475265790914213298470815 := finish2 64 21 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check21

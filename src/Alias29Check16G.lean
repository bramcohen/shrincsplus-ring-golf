import Alias29Check16F
namespace Alias29.Integer.Alias29Check16
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 16 9 v9 data 19
theorem V10 : v10 = uniform 16 16 10 := cv 16 16 9 v9 data 19 V9
def c10 := mkC 16 16 9 v9 c9 data 20
theorem C10 : c10 = phase 16 16 10 := cc 16 16 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 16 0 k (memo v10)
theorem B11 : b11 = uniform 16 16 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 16 0 = 13020362782044796927109613928767423429541046 ∧
    finishAt 16 16 16 = 5898124532583647441741287580600662413916046 := finish2 16 16 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 16 9 := V9
theorem CX : c9 = phase 32 16 9 := C9
def f10 := uncached 32 16 9 v9 c9
theorem FH : f10 = phase 32 16 10 := phaseNext 32 16 9 _ _ V9 C9
def g10 := fun k => broad 32 16 1 k (memo v9)
theorem GH : g10 = uniform 32 16 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 16 0 k (memo g10)
theorem GK : g11 = uniform 32 16 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 16 0 = 188928020014091833959635068409070664433874692562 ∧
    finishAt 32 16 16 = 78726197831455232611284248121119780196444202058 := finish2 32 16 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 16 9 := V9
theorem CX : c9 = phase 64 16 9 := C9
def f10 := uncached 64 16 9 v9 c9
theorem FH : f10 = phase 64 16 10 := phaseNext 64 16 9 _ _ V9 C9
def g10 := fun k => broad 64 16 1 k (memo v9)
theorem GH : g10 = uniform 64 16 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 16 0 k (memo g10)
theorem GK : g11 = uniform 64 16 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 16 0 = 3194029418418702381496454814857384149513260791381670 ∧
    finishAt 64 16 16 = 1245173474201536139303559603966519261732063308327586 := finish2 64 16 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check16

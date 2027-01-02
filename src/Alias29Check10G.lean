import Alias29Check10F
namespace Alias29.Integer.Alias29Check10
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 10 9 v9 data 19
theorem V10 : v10 = uniform 16 10 10 := cv 16 10 9 v9 data 19 V9
def c10 := mkC 16 10 9 v9 c9 data 20
theorem C10 : c10 = phase 16 10 10 := cc 16 10 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 10 0 k (memo v10)
theorem B11 : b11 = uniform 16 10 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 10 0 = 21901943248662300451938968663181102 ∧
    finishAt 16 10 16 = 5927473554105495290119094152871727 := finish2 16 10 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 10 9 := V9
theorem CX : c9 = phase 32 10 9 := C9
def f10 := uncached 32 10 9 v9 c9
theorem FH : f10 = phase 32 10 10 := phaseNext 32 10 9 _ _ V9 C9
def g10 := fun k => broad 32 10 1 k (memo v9)
theorem GH : g10 = uniform 32 10 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 10 0 k (memo g10)
theorem GK : g11 = uniform 32 10 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 10 0 = 5111875020684946804519474809938787330 ∧
    finishAt 32 10 16 = 1240345214374323845952571831067457986 := finish2 32 10 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 10 9 := V9
theorem CX : c9 = phase 64 10 9 := C9
def f10 := uncached 64 10 9 v9 c9
theorem FH : f10 = phase 64 10 10 := phaseNext 64 10 9 _ _ V9 C9
def g10 := fun k => broad 64 10 1 k (memo v9)
theorem GH : g10 = uniform 64 10 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 10 0 k (memo g10)
theorem GK : g11 = uniform 64 10 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 10 0 = 1377725598227947210600929998011928189055 ∧
    finishAt 64 10 16 = 303389267291366352499220575896802737828 := finish2 64 10 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check10

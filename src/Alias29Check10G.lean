import Alias29Check10F
namespace Alias29.Integer.Alias29Check10
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 10 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 10 10 := certifyBroadFast 16 10 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 10 9 v9 c9) t10
theorem C10 : c10 = phase 16 10 10 := certifyFast 16 10 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 10 0 k (memo v10)
theorem B11 : b11 = uniform 16 10 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 10 0 = 21901943248662300451938968663181102 ∧
    finishAt 16 10 16 = 5927473554105495290119094152871727 := by
  rw [← finishTwoStagesFast_eq 16 10 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 10 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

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
    finishAt 32 10 16 = 1240345214374323845952571831067457986 := by
  rw [← finishTwoStagesFast_eq 32 10 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 10 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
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
    finishAt 64 10 16 = 303389267291366352499220575896802737828 := by
  rw [← finishTwoStagesFast_eq 64 10 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 10 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check10

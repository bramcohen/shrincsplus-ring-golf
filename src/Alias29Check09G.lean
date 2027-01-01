import Alias29Check09F
namespace Alias29.Integer.Alias29Check09
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 9 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 9 10 := certifyBroadFast 16 9 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 9 9 v9 c9) t10
theorem C10 : c10 = phase 16 9 10 := certifyFast 16 9 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 9 0 k (memo v10)
theorem B11 : b11 = uniform 16 9 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 9 0 = 668608066019707989722953077337538 ∧
    finishAt 16 9 16 = 159047359948035143013734532873788 := by
  rw [← finishTwoStagesFast_eq 16 9 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 9 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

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
    finishAt 32 9 16 = 16693977463751424969910181077835996 := by
  rw [← finishTwoStagesFast_eq 32 9 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 9 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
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
    finishAt 64 9 16 = 2040058485914825531728491857968691582 := by
  rw [← finishTwoStagesFast_eq 64 9 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 9 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check09

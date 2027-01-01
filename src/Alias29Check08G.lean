import Alias29Check08F
namespace Alias29.Integer.Alias29Check08
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 8 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 8 10 := certifyBroadFast 16 8 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 8 9 v9 c9) t10
theorem C10 : c10 = phase 16 8 10 := certifyFast 16 8 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 8 0 k (memo v10)
theorem B11 : b11 = uniform 16 8 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 8 0 = 19376279955343462648303955330831 ∧
    finishAt 16 8 16 = 3964157666990464266242214705281 := by
  rw [← finishTwoStagesFast_eq 16 8 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 8 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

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
    finishAt 32 8 16 = 209062242191438562274201296105663 := by
  rw [← finishTwoStagesFast_eq 32 8 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 8 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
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
    finishAt 64 8 16 = 12770787074949610687260848653193584 := by
  rw [← finishTwoStagesFast_eq 64 8 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 8 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check08

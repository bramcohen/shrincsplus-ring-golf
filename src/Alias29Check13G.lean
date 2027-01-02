import Alias29Check13F
namespace Alias29.Integer.Alias29Check13
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 13 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 13 10 := certifyBroadFast 16 13 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 13 9 v9 c9) t10
theorem C10 : c10 = phase 16 13 10 := certifyFast 16 13 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 13 0 k (memo v10)
theorem B11 : b11 = uniform 16 13 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 13 0 = 607435389309559593768751195192188109191 ∧
    finishAt 16 13 16 = 221861469378324679744739863639103968566 := by
  rw [← finishTwoStagesFast_eq 16 13 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 13 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 13 9 := V9
theorem CX : c9 = phase 32 13 9 := C9
def f10 := uncached 32 13 9 v9 c9
theorem FH : f10 = phase 32 13 10 := phaseNext 32 13 9 _ _ V9 C9
def g10 := fun k => broad 32 13 1 k (memo v9)
theorem GH : g10 = uniform 32 13 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 13 0 k (memo g10)
theorem GK : g11 = uniform 32 13 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 13 0 = 1113531061663954791050092626219442976059778 ∧
    finishAt 32 13 16 = 370071956890673449485169605503347933141449 := by
  rw [← finishTwoStagesFast_eq 32 13 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 13 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 13 9 := V9
theorem CX : c9 = phase 64 13 9 := C9
def f10 := uncached 64 13 9 v9 c9
theorem FH : f10 = phase 64 13 10 := phaseNext 64 13 9 _ _ V9 C9
def g10 := fun k => broad 64 13 1 k (memo v9)
theorem GH : g10 = uniform 64 13 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 13 0 k (memo g10)
theorem GK : g11 = uniform 64 13 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 13 0 = 2370417112779226841146124733362506575605809220 ∧
    finishAt 64 13 16 = 727330680759002012055516191026025599842615800 := by
  rw [← finishTwoStagesFast_eq 64 13 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 13 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check13

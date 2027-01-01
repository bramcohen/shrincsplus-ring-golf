import Alias29Check28FastF

namespace Alias29.Integer.Alias29Check28Fast
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 28 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 28 10 := certifyBroadFast 16 28 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 28 9 v9 c9) t10
theorem C10 : c10 = phase 16 28 10 := certifyFast 16 28 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 28 0 k (memo v10)
theorem B11 : b11 = uniform 16 28 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 28 0 = 854475826036398001092778457219207232249127022953988387602091 ∧
    finishAt 16 28 16 = 674898310642991344462467358915878228322650663586617782133341 := by
  rw [← finishTwoStagesFast_eq 16 28 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 28 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 28 9 := V9
theorem CX : c9 = phase 32 28 9 := C9
def f10 := uncached 32 28 9 v9 c9
theorem FH : f10 = phase 32 28 10 := phaseNext 32 28 9 _ _ V9 C9
def g10 := fun k => broad 32 28 1 k (memo v9)
theorem GH : g10 = uniform 32 28 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 28 0 k (memo g10)
theorem GK : g11 = uniform 32 28 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 28 0 = 39481963582612350283111827342784650321867023997967780395745765061808 ∧
    finishAt 32 28 16 = 27310337921367739134275888553672212655073595401011997050824359953737 := by
  rw [← finishTwoStagesFast_eq 32 28 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 28 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 28 9 := V9
theorem CX : c9 = phase 64 28 9 := C9
def f10 := uncached 64 28 9 v9 c9
theorem FH : f10 = phase 64 28 10 := phaseNext 64 28 9 _ _ V9 C9
def g10 := fun k => broad 64 28 1 k (memo v9)
theorem GH : g10 = uniform 64 28 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 28 0 k (memo g10)
theorem GK : g11 = uniform 64 28 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 28 0 = 2707431116231912691727607819114674862507572364519126033984551410039567053583 ∧
    finishAt 64 28 16 = 1803228549207853722126682581345630830140753302472391456214867594970000246131 := by
  rw [← finishTwoStagesFast_eq 64 28 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 28 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check28Fast

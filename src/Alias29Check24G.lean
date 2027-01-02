import Alias29Check24F
namespace Alias29.Integer.Alias29Check24
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 24 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 24 10 := certifyBroadFast 16 24 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 24 9 v9 c9) t10
theorem C10 : c10 = phase 16 24 10 := certifyFast 16 24 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 24 0 k (memo v10)
theorem B11 : b11 = uniform 16 24 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 24 0 = 2241038274040312335893256088748966515494650782135997179 ∧
    finishAt 16 24 16 = 1492690735491505077874301397062424430978987635163340929 := by
  rw [← finishTwoStagesFast_eq 16 24 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 24 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 24 9 := V9
theorem CX : c9 = phase 32 24 9 := C9
def f10 := uncached 32 24 9 v9 c9
theorem FH : f10 = phase 32 24 10 := phaseNext 32 24 9 _ _ V9 C9
def g10 := fun k => broad 32 24 1 k (memo v9)
theorem GH : g10 = uniform 32 24 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 24 0 k (memo g10)
theorem GK : g11 = uniform 32 24 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 24 0 = 7867739726009900388232335088547004215413328082856148184280087 ∧
    finishAt 32 24 16 = 4793066872118159137849943606921202328140651714911286648066375 := by
  rw [← finishTwoStagesFast_eq 32 24 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 24 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 24 9 := V9
theorem CX : c9 = phase 64 24 9 := C9
def f10 := uncached 64 24 9 v9 c9
theorem FH : f10 = phase 64 24 10 := phaseNext 64 24 9 _ _ V9 C9
def g10 := fun k => broad 64 24 1 k (memo v9)
theorem GH : g10 = uniform 64 24 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 24 0 k (memo g10)
theorem GK : g11 = uniform 64 24 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 24 0 = 33866075301164455100330754393412823844774068796979317755935159443424 ∧
    finishAt 64 24 16 = 19752313098533454081180080712321169787786006316931175935286153165788 := by
  rw [← finishTwoStagesFast_eq 64 24 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 24 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check24

import Alias29Check15F
namespace Alias29.Integer.Alias29Check15
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 15 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 15 10 := certifyBroadFast 16 15 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 15 9 v9 c9) t10
theorem C10 : c10 = phase 16 15 10 := certifyFast 16 15 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 15 0 k (memo v10)
theorem B11 : b11 = uniform 16 15 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 15 0 = 479648900164835015141677066786123844996766 ∧
    finishAt 16 15 16 = 203674223418130218964965275398420475856141 := by
  rw [← finishTwoStagesFast_eq 16 15 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 15 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 15 9 := V9
theorem CX : c9 = phase 32 15 9 := C9
def f10 := uncached 32 15 9 v9 c9
theorem FH : f10 = phase 32 15 10 := phaseNext 32 15 9 _ _ V9 C9
def g10 := fun k => broad 32 15 1 k (memo v9)
theorem GH : g10 = uniform 32 15 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 15 0 k (memo g10)
theorem GK : g11 = uniform 32 15 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 15 0 = 3490278273415017295052471037275924738261748252 ∧
    finishAt 32 15 16 = 1359040941537554818235476707118589338151214946 := by
  rw [← finishTwoStagesFast_eq 32 15 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 15 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 15 9 := V9
theorem CX : c9 = phase 64 15 9 := C9
def f10 := uncached 64 15 9 v9 c9
theorem FH : f10 = phase 64 15 10 := phaseNext 64 15 9 _ _ V9 C9
def g10 := fun k => broad 64 15 1 k (memo v9)
theorem GH : g10 = uniform 64 15 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 15 0 k (memo g10)
theorem GK : g11 = uniform 64 15 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 15 0 = 29561204086574807275064220363776752376724373154029 ∧
    finishAt 64 15 16 = 10725264279601272174716661929101103596000757767357 := by
  rw [← finishTwoStagesFast_eq 64 15 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 15 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check15

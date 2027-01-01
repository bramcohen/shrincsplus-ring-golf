import Alias29Check19F
namespace Alias29.Integer.Alias29Check19
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 19 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 19 10 := certifyBroadFast 16 19 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 19 9 v9 c9) t10
theorem C10 : c10 = phase 16 19 10 := certifyFast 16 19 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 19 0 k (memo v10)
theorem B11 : b11 = uniform 16 19 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 19 0 = 233226058017848441110955061667560555268058543964 ∧
    finishAt 16 19 16 = 124582516984907373798640455677642034972648387714 := by
  rw [← finishTwoStagesFast_eq 16 19 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 19 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 19 9 := V9
theorem CX : c9 = phase 32 19 9 := C9
def f10 := uncached 32 19 9 v9 c9
theorem FH : f10 = phase 32 19 10 := phaseNext 32 19 9 _ _ V9 C9
def g10 := fun k => broad 32 19 1 k (memo v9)
theorem GH : g10 = uniform 32 19 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 19 0 k (memo g10)
theorem GK : g11 = uniform 32 19 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 19 0 = 26851397454326450253214154426402653874526048898382588 ∧
    finishAt 32 19 16 = 13275499996566332579950680098991407313620666799019715 := by
  rw [← finishTwoStagesFast_eq 32 19 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 19 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 19 9 := V9
theorem CX : c9 = phase 64 19 9 := C9
def f10 := uncached 64 19 9 v9 c9
theorem FH : f10 = phase 64 19 10 := phaseNext 64 19 9 _ _ V9 C9
def g10 := fun k => broad 64 19 1 k (memo v9)
theorem GH : g10 = uniform 64 19 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 19 0 k (memo g10)
theorem GK : g11 = uniform 64 19 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 19 0 = 3618328015633393483045558257169920952585079316861831079770 ∧
    finishAt 64 19 16 = 1691141016804362796883531738326872625729635384630027336826 := by
  rw [← finishTwoStagesFast_eq 64 19 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 19 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check19

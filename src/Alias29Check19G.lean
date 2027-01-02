import Alias29Check19F
namespace Alias29.Integer.Alias29Check19
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 19 9 v9 data 19
theorem V10 : v10 = uniform 16 19 10 := cv 16 19 9 v9 data 19 V9
def c10 := mkC 16 19 9 v9 c9 data 20
theorem C10 : c10 = phase 16 19 10 := cc 16 19 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 19 0 k (memo v10)
theorem B11 : b11 = uniform 16 19 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 19 0 = 233226058017848441110955061667560555268058543964 ∧
    finishAt 16 19 16 = 124582516984907373798640455677642034972648387714 := finish2 16 19 v9 c9 V9 C9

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
    finishAt 32 19 16 = 13275499996566332579950680098991407313620666799019715 := finish2 32 19 v9 c9 VX CX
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
    finishAt 64 19 16 = 1691141016804362796883531738326872625729635384630027336826 := finish2 64 19 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check19

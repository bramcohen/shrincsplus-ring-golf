import Alias29Check14F
namespace Alias29.Integer.Alias29Check14
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 14 9 v9 data 19
theorem V10 : v10 = uniform 16 14 10 := cv 16 14 9 v9 data 19 V9
def c10 := mkC 16 14 9 v9 c9 data 20
theorem C10 : c10 = phase 16 14 10 := cc 16 14 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 14 0 k (memo v10)
theorem B11 : b11 = uniform 16 14 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 14 0 = 17282710325632291427204649009692051603281 ∧
    finishAt 16 14 16 = 6833411784620612124168154139363373868906 := finish2 16 14 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 14 9 := V9
theorem CX : c9 = phase 32 14 9 := C9
def f10 := uncached 32 14 9 v9 c9
theorem FH : f10 = phase 32 14 10 := phaseNext 32 14 9 _ _ V9 C9
def g10 := fun k => broad 32 14 1 k (memo v9)
theorem GH : g10 = uniform 32 14 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 14 0 k (memo g10)
theorem GK : g11 = uniform 32 14 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 14 0 = 63100538260082766726727447990046166968560576 ∧
    finishAt 32 14 16 = 22795028508238348844696229982986899146851958 := finish2 32 14 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 14 9 := V9
theorem CX : c9 = phase 64 14 9 := C9
def f10 := uncached 64 14 9 v9 c9
theorem FH : f10 = phase 64 14 10 := phaseNext 64 14 9 _ _ V9 C9
def g10 := fun k => broad 64 14 1 k (memo v9)
theorem GH : g10 = uniform 64 14 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 14 0 k (memo g10)
theorem GK : g11 = uniform 64 14 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 14 0 = 267862779925131183733576778074406611151760722274 ∧
    finishAt 64 14 16 = 89768630774738539009539225045679915501489108293 := finish2 64 14 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check14

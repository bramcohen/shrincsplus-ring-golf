import Alias29Check07F
namespace Alias29.Integer.Alias29Check07
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 7 9 v9 data 19
theorem V10 : v10 = uniform 16 7 10 := cv 16 7 9 v9 data 19 V9
def c10 := mkC 16 7 9 v9 c9 data 20
theorem C10 : c10 = phase 16 7 10 := cc 16 7 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 7 0 k (memo v10)
theorem B11 : b11 = uniform 16 7 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 7 0 = 526890889269437601405443330007 ∧
    finishAt 16 7 16 = 89945844555743558487451000047 := finish2 16 7 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 7 9 := V9
theorem CX : c9 = phase 32 7 9 := C9
def f10 := uncached 32 7 9 v9 c9
theorem FH : f10 = phase 32 7 10 := phaseNext 32 7 9 _ _ V9 C9
def g10 := fun k => broad 32 7 1 k (memo v9)
theorem GH : g10 = uniform 32 7 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 7 0 k (memo g10)
theorem GK : g11 = uniform 32 7 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 7 0 = 15879211142319785101455291262418 ∧
    finishAt 32 7 16 = 2389167426425391793790506067717 := finish2 32 7 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 7 9 := V9
theorem CX : c9 = phase 64 7 9 := C9
def f10 := uncached 64 7 9 v9 c9
theorem FH : f10 = phase 64 7 10 := phaseNext 64 7 9 _ _ V9 C9
def g10 := fun k => broad 64 7 1 k (memo v9)
theorem GH : g10 = uniform 64 7 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 7 0 k (memo g10)
theorem GK : g11 = uniform 64 7 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 7 0 = 546658578567769622090318752304768 ∧
    finishAt 64 7 16 = 73011729072960545517965546087225 := finish2 64 7 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check07

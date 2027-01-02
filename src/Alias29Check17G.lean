import Alias29Check17F
namespace Alias29.Integer.Alias29Check17
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 17 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 17 10 := certifyBroadFast 16 17 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 17 9 v9 c9) t10
theorem C10 : c10 = phase 16 17 10 := certifyFast 16 17 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 17 0 k (memo v10)
theorem B11 : b11 = uniform 16 17 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 17 0 = 346524484026062363517133136344498348301237890 ∧
    finishAt 16 17 16 = 166547965393091587385090419339061380869597265 := by
  rw [← finishTwoStagesFast_eq 16 17 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 17 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 17 9 := V9
theorem CX : c9 = phase 32 17 9 := C9
def f10 := uncached 32 17 9 v9 c9
theorem FH : f10 = phase 32 17 10 := phaseNext 32 17 9 _ _ V9 C9
def g10 := fun k => broad 32 17 1 k (memo v9)
theorem GH : g10 = uniform 32 17 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 17 0 k (memo g10)
theorem GK : g11 = uniform 32 17 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 17 0 = 10029470430861442085649982607028989425507472332950 ∧
    finishAt 32 17 16 = 4446012477995203565260628072908877974497174694626 := by
  rw [← finishTwoStagesFast_eq 32 17 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 17 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 17 9 := V9
theorem CX : c9 = phase 64 17 9 := C9
def f10 := uncached 64 17 9 v9 c9
theorem FH : f10 = phase 64 17 10 := phaseNext 64 17 9 _ _ V9 C9
def g10 := fun k => broad 64 17 1 k (memo v9)
theorem GH : g10 = uniform 64 17 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 17 0 k (memo g10)
theorem GK : g11 = uniform 64 17 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 17 0 = 338590345578997478318081452790291518857068326083205923 ∧
    finishAt 64 17 16 = 140947253717212357158033612387054130631148755346620091 := by
  rw [← finishTwoStagesFast_eq 64 17 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 17 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check17

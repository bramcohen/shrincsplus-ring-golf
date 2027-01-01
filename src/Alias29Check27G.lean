import Alias29Check27F
namespace Alias29.Integer.Alias29Check27
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 27 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 27 10 := certifyBroadFast 16 27 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 27 9 v9 c9) t10
theorem C10 : c10 = phase 16 27 10 := certifyFast 16 27 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 27 0 k (memo v10)
theorem B11 : b11 = uniform 16 27 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 27 0 = 33870993459301673940539810037071797310993048083852050972706 ∧
    finishAt 16 27 16 = 25639395078369500040092110287641683159359876048634765816456 := by
  rw [← finishTwoStagesFast_eq 16 27 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 27 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 27 9 := V9
theorem CX : c9 = phase 32 27 9 := C9
def f10 := uncached 32 27 9 v9 c9
theorem FH : f10 = phase 32 27 10 := phaseNext 32 27 9 _ _ V9 C9
def g10 := fun k => broad 32 27 1 k (memo v9)
theorem GH : g10 = uniform 32 27 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 27 0 k (memo g10)
theorem GK : g11 = uniform 32 27 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 27 0 = 842123041678296088768673949512564571327353536555739920728074467963 ∧
    finishAt 32 27 16 = 565471707890030998013537529973661954572524474037388867394269628529 := by
  rw [← finishTwoStagesFast_eq 32 27 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 27 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 27 9 := V9
theorem CX : c9 = phase 64 27 9 := C9
def f10 := uncached 64 27 9 v9 c9
theorem FH : f10 = phase 64 27 10 := phaseNext 64 27 9 _ _ V9 C9
def g10 := fun k => broad 64 27 1 k (memo v9)
theorem GH : g10 = uniform 64 27 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 27 0 k (memo g10)
theorem GK : g11 = uniform 64 27 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 27 0 = 28933346750422688749687992092182775725537195159526724944634651974655791442 ∧
    finishAt 64 27 16 = 18688773317801193788641248168027349334577283277971767860410573792142361732 := by
  rw [← finishTwoStagesFast_eq 64 27 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 27 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check27

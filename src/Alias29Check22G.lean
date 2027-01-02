import Alias29Check22F
namespace Alias29.Integer.Alias29Check22
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 22 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 22 10 := certifyBroadFast 16 22 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 22 9 v9 c9) t10
theorem C10 : c10 = phase 16 22 10 := certifyFast 16 22 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 22 0 k (memo v10)
theorem B11 : b11 = uniform 16 22 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 22 0 = 3692355338020358372763271851444198856707499112783357 ∧
    finishAt 16 22 16 = 2260353252879248151669980679257879874917032804189607 := by
  rw [← finishTwoStagesFast_eq 16 22 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 22 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 22 9 := V9
theorem CX : c9 = phase 32 22 9 := C9
def f10 := uncached 32 22 9 v9 c9
theorem FH : f10 = phase 32 22 10 := phaseNext 32 22 9 _ _ V9 C9
def g10 := fun k => broad 32 22 1 k (memo v9)
theorem GH : g10 = uniform 32 22 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 22 0 k (memo g10)
theorem GK : g11 = uniform 32 22 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 22 0 = 3342587837495672746963345621959855716337072874603388848372 ∧
    finishAt 32 22 16 = 1889838362079359796561015497438135609676966968173431468711 := by
  rw [← finishTwoStagesFast_eq 32 22 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 22 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 22 9 := V9
theorem CX : c9 = phase 64 22 9 := C9
def f10 := uncached 64 22 9 v9 c9
theorem FH : f10 = phase 64 22 10 := phaseNext 64 22 9 _ _ V9 C9
def g10 := fun k => broad 64 22 1 k (memo v9)
theorem GH : g10 = uniform 64 22 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 22 0 k (memo g10)
theorem GK : g11 = uniform 64 22 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 22 0 = 3598509857827031751355700680751504491972915358873791273970657140 ∧
    finishAt 64 22 16 = 1939282725997619560415449223431999250425879450098048624911171188 := by
  rw [← finishTwoStagesFast_eq 64 22 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 22 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check22

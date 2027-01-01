import Alias29Check26F
namespace Alias29.Integer.Alias29Check26
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 26 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 26 10 := certifyBroadFast 16 26 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 26 9 v9 c9) t10
theorem C10 : c10 = phase 16 26 10 := certifyFast 16 26 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 26 0 k (memo v10)
theorem B11 : b11 = uniform 16 26 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 26 0 = 1360246769386038066729113814103708573316116088971456987223 ∧
    finishAt 16 26 16 = 986373427407856229220644110307867849664855236157736284098 := by
  rw [← finishTwoStagesFast_eq 16 26 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 26 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 26 9 := V9
theorem CX : c9 = phase 32 26 9 := C9
def f10 := uncached 32 26 9 v9 c9
theorem FH : f10 = phase 32 26 10 := phaseNext 32 26 9 _ _ V9 C9
def g10 := fun k => broad 32 26 1 k (memo v9)
theorem GH : g10 = uniform 32 26 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 26 0 k (memo g10)
theorem GK : g11 = uniform 32 26 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 26 0 = 17863690908667292980833578559760191438494883132373839877354387917 ∧
    finishAt 32 26 16 = 11630369693227006593912956575335369708110670296815401980044403684 := by
  rw [← finishTwoStagesFast_eq 32 26 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 26 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 26 9 := V9
theorem CX : c9 = phase 64 26 9 := C9
def f10 := uncached 64 26 9 v9 c9
theorem FH : f10 = phase 64 26 10 := phaseNext 64 26 9 _ _ V9 C9
def g10 := fun k => broad 64 26 1 k (memo v9)
theorem GH : g10 = uniform 64 26 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 26 0 k (memo g10)
theorem GK : g11 = uniform 64 26 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 26 0 = 307251258198303901591365438823983117309395351970310853640244682645267038 ∧
    finishAt 64 26 16 = 192176689146960653973352153905930026569956375586343029159564847820777841 := by
  rw [← finishTwoStagesFast_eq 64 26 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 26 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check26

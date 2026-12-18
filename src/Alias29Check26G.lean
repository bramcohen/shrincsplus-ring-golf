import Alias29Check26F
namespace Alias29.Integer.Alias29Check26
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 26 9 v9 c9
theorem A10 : a10 = phase 16 26 10 := phaseNext 16 26 9 _ _ V9 C9
def b10 := fun k => broad 16 26 1 k (memo v9)
theorem B10 : b10 = uniform 16 26 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 26 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 26 10 := cached _ _ _ q10 A10
def a11 := uncached 16 26 10 v10 c10
theorem A11 : a11 = phase 16 26 11 := phaseNext 16 26 10 _ _ V10 C10
def b11 := fun k => broad 16 26 0 k (memo v10)
theorem B11 : b11 = uniform 16 26 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 26 0 b11 a11 = 1360246769386038066729113814103708573316116088971456987223 ∧ runWith 16 26 16 b11 a11 = 986373427407856229220644110307867849664855236157736284098 := by decide +kernel
theorem result : finishAt 16 26 0 = 1360246769386038066729113814103708573316116088971456987223 ∧ finishAt 16 26 16 = 986373427407856229220644110307867849664855236157736284098 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 26 9 := V9
theorem CX : c9 = phase 32 26 9 := C9
def f10 := uncached 32 26 9 v9 c9
theorem FH : f10 = phase 32 26 10 := phaseNext 32 26 9 _ _ V9 C9
def g10 := fun k => broad 32 26 1 k (memo v9)
theorem GH : g10 = uniform 32 26 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 26 10 g10 f10
theorem FK : f11 = phase 32 26 11 := phaseNext 32 26 10 _ _ GH FH
def g11 := fun k => broad 32 26 0 k (memo g10)
theorem GK : g11 = uniform 32 26 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 26 0 g11 f11 = 17863690908667292980833578559760191438494883132373839877354387917 ∧ runWith 32 26 16 g11 f11 = 11630369693227006593912956575335369708110670296815401980044403684 := by decide +kernel
theorem result : finishAt 32 26 0 = 17863690908667292980833578559760191438494883132373839877354387917 ∧ finishAt 32 26 16 = 11630369693227006593912956575335369708110670296815401980044403684 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 26 9 := V9
theorem CX : c9 = phase 64 26 9 := C9
def f10 := uncached 64 26 9 v9 c9
theorem FH : f10 = phase 64 26 10 := phaseNext 64 26 9 _ _ V9 C9
def g10 := fun k => broad 64 26 1 k (memo v9)
theorem GH : g10 = uniform 64 26 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 26 10 g10 f10
theorem FK : f11 = phase 64 26 11 := phaseNext 64 26 10 _ _ GH FH
def g11 := fun k => broad 64 26 0 k (memo g10)
theorem GK : g11 = uniform 64 26 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 26 0 g11 f11 = 307251258198303901591365438823983117309395351970310853640244682645267038 ∧ runWith 64 26 16 g11 f11 = 192176689146960653973352153905930026569956375586343029159564847820777841 := by decide +kernel
theorem result : finishAt 64 26 0 = 307251258198303901591365438823983117309395351970310853640244682645267038 ∧ finishAt 64 26 16 = 192176689146960653973352153905930026569956375586343029159564847820777841 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check26

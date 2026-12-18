import Alias29Check25F
namespace Alias29.Integer.Alias29Check25
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 25 9 v9 c9
theorem A10 : a10 = phase 16 25 10 := phaseNext 16 25 9 _ _ V9 C9
def b10 := fun k => broad 16 25 1 k (memo v9)
theorem B10 : b10 = uniform 16 25 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 25 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 25 10 := cached _ _ _ q10 A10
def a11 := uncached 16 25 10 v10 c10
theorem A11 : a11 = phase 16 25 11 := phaseNext 16 25 10 _ _ V10 C10
def b11 := fun k => broad 16 25 0 k (memo v10)
theorem B11 : b11 = uniform 16 25 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 25 0 b11 a11 = 55099448308047658078093584305431992645808594534239518452 ∧ runWith 16 25 16 b11 a11 = 38284418561810907363022004020614113076447384664854752827 := by decide +kernel
theorem result : finishAt 16 25 0 = 55099448308047658078093584305431992645808594534239518452 ∧ finishAt 16 25 16 = 38284418561810907363022004020614113076447384664854752827 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 25 9 := V9
theorem CX : c9 = phase 32 25 9 := C9
def f10 := uncached 32 25 9 v9 c9
theorem FH : f10 = phase 32 25 10 := phaseNext 32 25 9 _ _ V9 C9
def g10 := fun k => broad 32 25 1 k (memo v9)
theorem GH : g10 = uniform 32 25 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 25 10 g10 f10
theorem FK : f11 = phase 32 25 11 := phaseNext 32 25 10 _ _ GH FH
def g11 := fun k => broad 32 25 0 k (memo g10)
theorem GK : g11 = uniform 32 25 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 25 0 g11 f11 = 376384173724117167121705816072060818418096240100584387247532484 ∧ runWith 32 25 16 g11 f11 = 237248126565079127112642708535512616385746572275438289677636109 := by decide +kernel
theorem result : finishAt 32 25 0 = 376384173724117167121705816072060818418096240100584387247532484 ∧ finishAt 32 25 16 = 237248126565079127112642708535512616385746572275438289677636109 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 25 9 := V9
theorem CX : c9 = phase 64 25 9 := C9
def f10 := uncached 64 25 9 v9 c9
theorem FH : f10 = phase 64 25 10 := phaseNext 64 25 9 _ _ V9 C9
def g10 := fun k => broad 64 25 1 k (memo v9)
theorem GH : g10 = uniform 64 25 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 25 10 g10 f10
theorem FK : f11 = phase 64 25 11 := phaseNext 64 25 10 _ _ GH FH
def g11 := fun k => broad 64 25 0 k (memo g10)
theorem GK : g11 = uniform 64 25 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 25 0 g11 f11 = 3239053429774671667620463600103225523475427861745756521179273714207850 ∧ runWith 64 25 16 g11 f11 = 1958320519461918665050308235272924866640950917351156719454229945077685 := by decide +kernel
theorem result : finishAt 64 25 0 = 3239053429774671667620463600103225523475427861745756521179273714207850 ∧ finishAt 64 25 16 = 1958320519461918665050308235272924866640950917351156719454229945077685 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check25

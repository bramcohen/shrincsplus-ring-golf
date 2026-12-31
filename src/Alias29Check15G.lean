import Alias29Check15F
namespace Alias29.Integer.Alias29Check15
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 15 9 v9 c9
theorem A10 : a10 = phase 16 15 10 := phaseNext 16 15 9 _ _ V9 C9
def b10 := fun k => broad 16 15 1 k (memo v9)
theorem B10 : b10 = uniform 16 15 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 15 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 15 10 := cached _ _ _ q10 A10
def a11 := uncached 16 15 10 v10 c10
theorem A11 : a11 = phase 16 15 11 := phaseNext 16 15 10 _ _ V10 C10
def b11 := fun k => broad 16 15 0 k (memo v10)
theorem B11 : b11 = uniform 16 15 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 15 0 b11 a11 = 479648900164835015141677066786123844996766 ∧ runWith 16 15 16 b11 a11 = 203674223418130218964965275398420475856141 := by decide +kernel
theorem result : finishAt 16 15 0 = 479648900164835015141677066786123844996766 ∧ finishAt 16 15 16 = 203674223418130218964965275398420475856141 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 15 9 := V9
theorem CX : c9 = phase 32 15 9 := C9
def f10 := uncached 32 15 9 v9 c9
theorem FH : f10 = phase 32 15 10 := phaseNext 32 15 9 _ _ V9 C9
def g10 := fun k => broad 32 15 1 k (memo v9)
theorem GH : g10 = uniform 32 15 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 15 10 g10 f10
theorem FK : f11 = phase 32 15 11 := phaseNext 32 15 10 _ _ GH FH
def g11 := fun k => broad 32 15 0 k (memo g10)
theorem GK : g11 = uniform 32 15 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 15 0 g11 f11 = 3490278273415017295052471037275924738261748252 ∧ runWith 32 15 16 g11 f11 = 1359040941537554818235476707118589338151214946 := by decide +kernel
theorem result : finishAt 32 15 0 = 3490278273415017295052471037275924738261748252 ∧ finishAt 32 15 16 = 1359040941537554818235476707118589338151214946 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 15 9 := V9
theorem CX : c9 = phase 64 15 9 := C9
def f10 := uncached 64 15 9 v9 c9
theorem FH : f10 = phase 64 15 10 := phaseNext 64 15 9 _ _ V9 C9
def g10 := fun k => broad 64 15 1 k (memo v9)
theorem GH : g10 = uniform 64 15 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 15 10 g10 f10
theorem FK : f11 = phase 64 15 11 := phaseNext 64 15 10 _ _ GH FH
def g11 := fun k => broad 64 15 0 k (memo g10)
theorem GK : g11 = uniform 64 15 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 15 0 g11 f11 = 29561204086574807275064220363776752376724373154029 ∧ runWith 64 15 16 g11 f11 = 10725264279601272174716661929101103596000757767357 := by decide +kernel
theorem result : finishAt 64 15 0 = 29561204086574807275064220363776752376724373154029 ∧ finishAt 64 15 16 = 10725264279601272174716661929101103596000757767357 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check15

-- probe untimed40 1231

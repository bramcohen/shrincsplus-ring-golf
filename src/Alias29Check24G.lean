import Alias29Check24F
namespace Alias29.Integer.Alias29Check24
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 24 9 v9 c9
theorem A10 : a10 = phase 16 24 10 := phaseNext 16 24 9 _ _ V9 C9
def b10 := fun k => broad 16 24 1 k (memo v9)
theorem B10 : b10 = uniform 16 24 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 24 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 24 10 := cached _ _ _ q10 A10
def a11 := uncached 16 24 10 v10 c10
theorem A11 : a11 = phase 16 24 11 := phaseNext 16 24 10 _ _ V10 C10
def b11 := fun k => broad 16 24 0 k (memo v10)
theorem B11 : b11 = uniform 16 24 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 24 0 b11 a11 = 2241038274040312335893256088748966515494650782135997179 ∧ runWith 16 24 16 b11 a11 = 1492690735491505077874301397062424430978987635163340929 := by decide +kernel
theorem result : finishAt 16 24 0 = 2241038274040312335893256088748966515494650782135997179 ∧ finishAt 16 24 16 = 1492690735491505077874301397062424430978987635163340929 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 24 9 := V9
theorem CX : c9 = phase 32 24 9 := C9
def f10 := uncached 32 24 9 v9 c9
theorem FH : f10 = phase 32 24 10 := phaseNext 32 24 9 _ _ V9 C9
def g10 := fun k => broad 32 24 1 k (memo v9)
theorem GH : g10 = uniform 32 24 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 24 10 g10 f10
theorem FK : f11 = phase 32 24 11 := phaseNext 32 24 10 _ _ GH FH
def g11 := fun k => broad 32 24 0 k (memo g10)
theorem GK : g11 = uniform 32 24 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 24 0 g11 f11 = 7867739726009900388232335088547004215413328082856148184280087 ∧ runWith 32 24 16 g11 f11 = 4793066872118159137849943606921202328140651714911286648066375 := by decide +kernel
theorem result : finishAt 32 24 0 = 7867739726009900388232335088547004215413328082856148184280087 ∧ finishAt 32 24 16 = 4793066872118159137849943606921202328140651714911286648066375 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 24 9 := V9
theorem CX : c9 = phase 64 24 9 := C9
def f10 := uncached 64 24 9 v9 c9
theorem FH : f10 = phase 64 24 10 := phaseNext 64 24 9 _ _ V9 C9
def g10 := fun k => broad 64 24 1 k (memo v9)
theorem GH : g10 = uniform 64 24 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 24 10 g10 f10
theorem FK : f11 = phase 64 24 11 := phaseNext 64 24 10 _ _ GH FH
def g11 := fun k => broad 64 24 0 k (memo g10)
theorem GK : g11 = uniform 64 24 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 24 0 g11 f11 = 33866075301164455100330754393412823844774068796979317755935159443424 ∧ runWith 64 24 16 g11 f11 = 19752313098533454081180080712321169787786006316931175935286153165788 := by decide +kernel
theorem result : finishAt 64 24 0 = 33866075301164455100330754393412823844774068796979317755935159443424 ∧ finishAt 64 24 16 = 19752313098533454081180080712321169787786006316931175935286153165788 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check24

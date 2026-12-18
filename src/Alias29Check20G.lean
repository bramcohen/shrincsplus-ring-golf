import Alias29Check20F
namespace Alias29.Integer.Alias29Check20
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 20 9 v9 c9
theorem A10 : a10 = phase 16 20 10 := phaseNext 16 20 9 _ _ V9 C9
def b10 := fun k => broad 16 20 1 k (memo v9)
theorem B10 : b10 = uniform 16 20 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 20 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 20 10 := cached _ _ _ q10 A10
def a11 := uncached 16 20 10 v10 c10
theorem A11 : a11 = phase 16 20 11 := phaseNext 16 20 10 _ _ V10 C10
def b11 := fun k => broad 16 20 0 k (memo v10)
theorem B11 : b11 = uniform 16 20 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 20 0 b11 a11 = 5921060183103084349145837439894104647487249718082 ∧ runWith 16 20 16 b11 a11 = 3317441078450960247696327156565205689418402061832 := by decide +kernel
theorem result : finishAt 16 20 0 = 5921060183103084349145837439894104647487249718082 ∧ finishAt 16 20 16 = 3317441078450960247696327156565205689418402061832 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 20 9 := V9
theorem CX : c9 = phase 32 20 9 := C9
def f10 := uncached 32 20 9 v9 c9
theorem FH : f10 = phase 32 20 10 := phaseNext 32 20 9 _ _ V9 C9
def g10 := fun k => broad 32 20 1 k (memo v9)
theorem GH : g10 = uniform 32 20 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 20 10 g10 f10
theorem FK : f11 = phase 32 20 11 := phaseNext 32 20 10 _ _ GH FH
def g11 := fun k => broad 32 20 0 k (memo g10)
theorem GK : g11 = uniform 32 20 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 20 0 g11 f11 = 1358241165176147813231616338531371560035642574683433443 ∧ runWith 32 20 16 g11 f11 = 704707676192742922932427541839131294895484744174055124 := by decide +kernel
theorem result : finishAt 32 20 0 = 1358241165176147813231616338531371560035642574683433443 ∧ finishAt 32 20 16 = 704707676192742922932427541839131294895484744174055124 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 20 9 := V9
theorem CX : c9 = phase 64 20 9 := C9
def f10 := uncached 64 20 9 v9 c9
theorem FH : f10 = phase 64 20 10 := phaseNext 64 20 9 _ _ V9 C9
def g10 := fun k => broad 64 20 1 k (memo v9)
theorem GH : g10 = uniform 64 20 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 20 10 g10 f10
theorem FK : f11 = phase 64 20 11 := phaseNext 64 20 10 _ _ GH FH
def g11 := fun k => broad 64 20 0 k (memo g10)
theorem GK : g11 = uniform 64 20 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 20 0 g11 f11 = 365820890279896959971965385913979726035131633474062599646682 ∧ runWith 64 20 16 g11 f11 = 179962318444886307778415466889943024619665757592956970508435 := by decide +kernel
theorem result : finishAt 64 20 0 = 365820890279896959971965385913979726035131633474062599646682 ∧ finishAt 64 20 16 = 179962318444886307778415466889943024619665757592956970508435 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check20

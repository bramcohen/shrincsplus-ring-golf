import Alias29Check20F
namespace Alias29.Integer.Alias29Check20
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v10 := mkV 16 20 9 v9 data 19
theorem V10 : v10 = uniform 16 20 10 := cv 16 20 9 v9 data 19 V9
def c10 := mkC 16 20 9 v9 c9 data 20
theorem C10 : c10 = phase 16 20 10 := cc 16 20 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 20 0 k (memo v10)
theorem B11 : b11 = uniform 16 20 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 20 0 = 5921060183103084349145837439894104647487249718082 ∧
    finishAt 16 20 16 = 3317441078450960247696327156565205689418402061832 := finish2 16 20 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 20 9 := V9
theorem CX : c9 = phase 32 20 9 := C9
def f10 := uncached 32 20 9 v9 c9
theorem FH : f10 = phase 32 20 10 := phaseNext 32 20 9 _ _ V9 C9
def g10 := fun k => broad 32 20 1 k (memo v9)
theorem GH : g10 = uniform 32 20 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 20 0 k (memo g10)
theorem GK : g11 = uniform 32 20 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 20 0 = 1358241165176147813231616338531371560035642574683433443 ∧
    finishAt 32 20 16 = 704707676192742922932427541839131294895484744174055124 := finish2 32 20 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 20 9 := V9
theorem CX : c9 = phase 64 20 9 := C9
def f10 := uncached 64 20 9 v9 c9
theorem FH : f10 = phase 64 20 10 := phaseNext 64 20 9 _ _ V9 C9
def g10 := fun k => broad 64 20 1 k (memo v9)
theorem GH : g10 = uniform 64 20 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 20 0 k (memo g10)
theorem GK : g11 = uniform 64 20 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 20 0 = 365820890279896959971965385913979726035131633474062599646682 ∧
    finishAt 64 20 16 = 179962318444886307778415466889943024619665757592956970508435 := finish2 64 20 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check20

import Alias29Check21F
namespace Alias29.Integer.Alias29Check21
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 21 9 v9 c9
theorem A10 : a10 = phase 16 21 10 := phaseNext 16 21 9 _ _ V9 C9
def b10 := fun k => broad 16 21 1 k (memo v9)
theorem B10 : b10 = uniform 16 21 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 21 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 21 10 := cached _ _ _ q10 A10
def a11 := uncached 16 21 10 v10 c10
theorem A11 : a11 = phase 16 21 11 := phaseNext 16 21 10 _ _ V10 C10
def b11 := fun k => broad 16 21 0 k (memo v10)
theorem B11 : b11 = uniform 16 21 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 21 0 b11 a11 = 148564678898129856685419104641014434724229907136718 ∧ runWith 16 21 16 b11 a11 = 87084774465759769300061070976232368667802905183593 := by decide +kernel
theorem result : finishAt 16 21 0 = 148564678898129856685419104641014434724229907136718 ∧ finishAt 16 21 16 = 87084774465759769300061070976232368667802905183593 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 21 9 := V9
theorem CX : c9 = phase 32 21 9 := C9
def f10 := uncached 32 21 9 v9 c9
theorem FH : f10 = phase 32 21 10 := phaseNext 32 21 9 _ _ V9 C9
def g10 := fun k => broad 32 21 1 k (memo v9)
theorem GH : g10 = uniform 32 21 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 21 10 g10 f10
theorem FK : f11 = phase 32 21 11 := phaseNext 32 21 10 _ _ GH FH
def g11 := fun k => broad 32 21 0 k (memo g10)
theorem GK : g11 = uniform 32 21 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 21 0 g11 f11 = 67792477957691356840608684792380553600218321729222164951 ∧ runWith 32 21 16 g11 f11 = 36776375503805538775479735000958689314766222180779746778 := by decide +kernel
theorem result : finishAt 32 21 0 = 67792477957691356840608684792380553600218321729222164951 ∧ finishAt 32 21 16 = 36776375503805538775479735000958689314766222180779746778 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 21 9 := V9
theorem CX : c9 = phase 64 21 9 := C9
def f10 := uncached 64 21 9 v9 c9
theorem FH : f10 = phase 64 21 10 := phaseNext 64 21 9 _ _ V9 C9
def g10 := fun k => broad 64 21 1 k (memo v9)
theorem GH : g10 = uniform 64 21 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 21 10 g10 f10
theorem FK : f11 = phase 64 21 11 := phaseNext 64 21 10 _ _ GH FH
def g11 := fun k => broad 64 21 0 k (memo g10)
theorem GK : g11 = uniform 64 21 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 21 0 g11 f11 = 36501814438555615350077879316686574961408014742429299492102785 ∧ runWith 64 21 16 g11 f11 = 18826875500217029572504929258854014615475265790914213298470815 := by decide +kernel
theorem result : finishAt 64 21 0 = 36501814438555615350077879316686574961408014742429299492102785 ∧ finishAt 64 21 16 = 18826875500217029572504929258854014615475265790914213298470815 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check21

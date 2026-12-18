import Alias29Check10F
namespace Alias29.Integer.Alias29Check10
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a10 := uncached 16 10 9 v9 c9
theorem A10 : a10 = phase 16 10 10 := phaseNext 16 10 9 _ _ V9 C9
def b10 := fun k => broad 16 10 1 k (memo v9)
theorem B10 : b10 = uniform 16 10 10 := by unfold b10; rw [V9];rfl
def z10 := fetch data 19
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
def v10 := Tree.read b10 z10
theorem V10 : v10 = uniform 16 10 10 := cached _ _ _ w10 B10
def t10 := fetch data 20
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 10 10 := cached _ _ _ q10 A10
def a11 := uncached 16 10 10 v10 c10
theorem A11 : a11 = phase 16 10 11 := phaseNext 16 10 10 _ _ V10 C10
def b11 := fun k => broad 16 10 0 k (memo v10)
theorem B11 : b11 = uniform 16 10 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 10 0 b11 a11 = 21901943248662300451938968663181102 ∧ runWith 16 10 16 b11 a11 = 5927473554105495290119094152871727 := by decide +kernel
theorem result : finishAt 16 10 0 = 21901943248662300451938968663181102 ∧ finishAt 16 10 16 = 5927473554105495290119094152871727 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 10 9 := V9
theorem CX : c9 = phase 32 10 9 := C9
def f10 := uncached 32 10 9 v9 c9
theorem FH : f10 = phase 32 10 10 := phaseNext 32 10 9 _ _ V9 C9
def g10 := fun k => broad 32 10 1 k (memo v9)
theorem GH : g10 = uniform 32 10 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 32 10 10 g10 f10
theorem FK : f11 = phase 32 10 11 := phaseNext 32 10 10 _ _ GH FH
def g11 := fun k => broad 32 10 0 k (memo g10)
theorem GK : g11 = uniform 32 10 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 10 0 g11 f11 = 5111875020684946804519474809938787330 ∧ runWith 32 10 16 g11 f11 = 1240345214374323845952571831067457986 := by decide +kernel
theorem result : finishAt 32 10 0 = 5111875020684946804519474809938787330 ∧ finishAt 32 10 16 = 1240345214374323845952571831067457986 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 10 9 := V9
theorem CX : c9 = phase 64 10 9 := C9
def f10 := uncached 64 10 9 v9 c9
theorem FH : f10 = phase 64 10 10 := phaseNext 64 10 9 _ _ V9 C9
def g10 := fun k => broad 64 10 1 k (memo v9)
theorem GH : g10 = uniform 64 10 10 := by unfold g10; rw [VX];rfl
def f11 := uncached 64 10 10 g10 f10
theorem FK : f11 = phase 64 10 11 := phaseNext 64 10 10 _ _ GH FH
def g11 := fun k => broad 64 10 0 k (memo g10)
theorem GK : g11 = uniform 64 10 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 10 0 g11 f11 = 1377725598227947210600929998011928189055 ∧ runWith 64 10 16 g11 f11 = 303389267291366352499220575896802737828 := by decide +kernel
theorem result : finishAt 64 10 0 = 1377725598227947210600929998011928189055 ∧ finishAt 64 10 16 = 303389267291366352499220575896802737828 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Alias29Check10

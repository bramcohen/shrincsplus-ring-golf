import Uniform2754Host
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 600000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
open scoped Alias29.Integer.Recover.Suggest in
@[irreducible] def data : List Tree := eval% (Alias29.Integer.Recover.Suggest.eval 16 23 false)
def a0 := stopAt 23
theorem A0 : a0 = phase 16 23 0 := rfl
def b0 := fun k => uniform 16 23 0 k
theorem B0 : b0 = uniform 16 23 0 := rfl
def z0 := fetch data 0
theorem w0 : Tree.test b0 z0 = true := by decide +kernel
def v0 := Tree.read b0 z0
theorem V0 : v0 = uniform 16 23 0 := cached _ _ _ w0 B0
def a1 := uncached 16 23 0 v0 a0
theorem A1 : a1 = phase 16 23 1 := phaseNext 16 23 0 _ _ V0 A0
def b1 := fun k => broad 16 23 10 k (memo v0)
theorem B1 : b1 = uniform 16 23 1 := by unfold b1; rw [V0];rfl
end Alias29.Integer.Recover.Load23

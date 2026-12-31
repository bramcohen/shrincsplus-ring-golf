import Uniform2754Host
set_option debug.skipKernelTC false
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 600000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
noncomputable def data : List Tree := earlyTables 16 17
def a0 := stopAt 17
theorem A0 : a0 = phase 16 17 0 := rfl
def b0 := fun k => uniform 16 17 0 k
theorem B0 : b0 = uniform 16 17 0 := rfl
def z0 := fetch data 0
theorem w0 : Tree.test b0 z0 = true := by decide +kernel
def v0 := Tree.read b0 z0
theorem V0 : v0 = uniform 16 17 0 := cached _ _ _ w0 B0
def a1 := uncached 16 17 0 v0 a0
theorem A1 : a1 = phase 16 17 1 := phaseNext 16 17 0 _ _ V0 A0
def b1 := fun k => broad 16 17 10 k (memo v0)
theorem B1 : b1 = uniform 16 17 1 := by unfold b1; rw [V0];rfl
end Alias29.Integer.Recover.Load17

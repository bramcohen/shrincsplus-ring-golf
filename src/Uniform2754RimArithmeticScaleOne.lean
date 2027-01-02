import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleOnePool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open GuardPack Pool
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000
def oneWeights : Hist ℕ := eval% onePool
theorem oneWeights_eq : onePool = oneWeights := by decide +kernel
def oneGuardValues : List ℤ := eval% ((List.range 78).map fun c => eval oneWeights (fun a => (a:ℤ)^c) * 1020^(78-c-1))
theorem oneGuard_checked : ((List.range 78).all fun c =>
    decide (eval oneWeights (fun a => (a:ℤ)^c) * 1020^(78-c-1) = oneGuardValues[c]?.getD 0)) = true := by
  decide +kernel

theorem oneGuard_eq (c : ℕ) (hc : c ≤ 77) :
    guards (0,0) c 1 = oneGuardValues[c]?.getD 0 := by
  rw [onePool_eq,oneWeights_eq]
  exact of_decide_eq_true (List.all_eq_true.mp oneGuard_checked c (List.mem_range.mpr (by omega)))

#print axioms oneGuard_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

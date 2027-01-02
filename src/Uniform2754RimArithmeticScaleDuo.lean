import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleMixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open GuardPack Pool
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000
def twoWeights : Hist ℕ := eval% Mixed.onePool (0, 0) 2
def twoGuardValues : List ℤ := eval% (List.range 77).map (fun c => eval twoWeights (fun a => (a:ℤ)^c) * 1020^(78-c-2))
theorem twoGuard_checked : ((List.range 77).all fun c =>
    decide (eval twoWeights (fun a => (a:ℤ)^c) * 1020^(78-c-2) = twoGuardValues[c]?.getD 0)) = true := by
  decide +kernel
theorem twoWeights_eq : Mixed.onePool (0, 0) 2 = twoWeights := by decide +kernel
theorem twoGuard_eq (c : ℕ) (hc : c ≤ 76) :
    guards (0, 0) c 2 = twoGuardValues[c]?.getD 0 := by
  rw [Mixed.onePool_eq,twoWeights_eq]
  exact of_decide_eq_true (List.all_eq_true.mp twoGuard_checked c (List.mem_range.mpr (by omega)))

def sideWeights : Hist ℕ := eval% Mixed.onePool (0, 1) 1
def sideGuardValues : List ℤ := eval% (List.range 78).map (fun c => eval sideWeights (fun a => (a:ℤ)^c) * 1020^(78-c-1))
theorem sideGuard_checked : ((List.range 78).all fun c =>
    decide (eval sideWeights (fun a => (a:ℤ)^c) * 1020^(78-c-1) = sideGuardValues[c]?.getD 0)) = true := by
  decide +kernel
theorem leftWeights_eq : Mixed.onePool (0, 1) 1 = sideWeights := by decide +kernel
theorem leftGuard_eq (c : ℕ) (hc : c ≤ 77) :
    guards (0, 1) c 1 = sideGuardValues[c]?.getD 0 := by
  rw [Mixed.onePool_eq,leftWeights_eq]
  exact of_decide_eq_true (List.all_eq_true.mp sideGuard_checked c (List.mem_range.mpr (by omega)))

theorem rightWeights_eq : Mixed.onePool (1, 0) 1 = sideWeights := by decide +kernel
theorem rightGuard_eq (c : ℕ) (hc : c ≤ 77) :
    guards (1, 0) c 1 = sideGuardValues[c]?.getD 0 := by
  rw [Mixed.onePool_eq,rightWeights_eq]
  exact of_decide_eq_true (List.all_eq_true.mp sideGuard_checked c (List.mem_range.mpr (by omega)))

#print axioms twoGuard_checked
#print axioms twoWeights_eq
#print axioms twoGuard_eq
#print axioms sideGuard_checked
#print axioms leftWeights_eq
#print axioms leftGuard_eq
#print axioms rightWeights_eq
#print axioms rightGuard_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

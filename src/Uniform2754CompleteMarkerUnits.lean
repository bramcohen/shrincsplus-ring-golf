import Uniform2754CompleteMarkerExpr
import Uniform2754CompleteMarkerRaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

namespace MarkerExpr
open _root_.Uniform2754

theorem fact_eq (m : ℕ) : MarkerRaw.fact m = m.factorial := by
  induction m with
  | zero => rfl
  | succ m ih => rw [MarkerRaw.fact,ih,Nat.factorial_succ]

theorem normal_power (i : ℕ) (h : i ≤ 10) :
    (2:ℚ)^(10-i) / 1024 = 1/2^i := by
  rw [div_eq_div_iff (by norm_num) (by positivity),←pow_add,Nat.sub_add_cancel h]
  norm_num

theorem units_eq (v : Visit) (b : Bool) :
    (MarkerRaw.units v.date v.grade b : ℚ) / 1024 = v.fee 1 b := by
  unfold MarkerRaw.units Visit.fee Wide.Repair.tariff
  by_cases h : v.grade = 0
  · cases b
    · norm_num [h]
    simp only [if_true,Reentry.Partial.Flex.reused,Reentry.Partial.Flex.lag,
      Nat.cast_pow,Nat.cast_ofNat,h,pow_zero,one_mul]
    exact normal_power _ (by omega)
  cases b
  · simp [h]
  simp only [if_neg h,if_true,Wide.Repair.returned,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    one_mul]
  rw [mul_div_assoc,normal_power _ (by omega)]
  ring

theorem bottom_pos (m x : ℕ) : 0 < MarkerRaw.bottom m x := by
  simp only [MarkerRaw.bottom,fact_eq]
  positivity

def splitPair (v : Visit) (m x : ℕ) : Sizes :=
  [(decide v.now,x),(decide v.now,m-x)]

theorem fraction_eq (v : Visit) (m x : ℕ) (hx : x ≤ m) :
    (MarkerRaw.top v.date v.grade m x : ℚ) / MarkerRaw.bottom m x =
      pairCharge v (splitPair v m x) := by
  rw [splitPair,pair_charge,←units_eq,←units_eq,div_pow,div_pow,div_mul_div_comm,
    ←pow_add,show x + (m-x) = m by omega,div_div]
  simp only [MarkerRaw.top,MarkerRaw.bottom,fact_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def lateMarks (v : Visit) (m : ℕ) := if v.now then 0 else m

theorem offset_eq (v : Visit) (m x : ℕ) (hx : x ≤ m) (E : MarkerTest) :
    offsetTest E (splitPair v m x) = shiftCounts E m (lateMarks v m) x := by
  have e : x + (m-x) = m := by omega
  funext j l y
  by_cases h : v.now <;>
    simp [offsetTest,splitPair,sizeTotal,Colors.draws,returnTotal,shiftCounts,lateMarks,h,e]

#print axioms fraction_eq

end MarkerExpr

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

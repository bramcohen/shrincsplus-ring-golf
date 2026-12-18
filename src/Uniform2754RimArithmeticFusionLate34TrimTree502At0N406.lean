import Uniform2754RimArithmeticScaleAdaptivePrune
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticDefBatchFastBank
import Uniform2754RimArithmeticEndIntervalGrid34
import Uniform2754RimArithmeticFusionLate34TrimTree502At0N384
import Uniform2754RimArithmeticFusionLate34TrimTree502At384N22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree502At0N406
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
open Depot
def answer : Values := Cap.lookup 3 n Early34.grid (0, 2)
def support := TrimTree502At0N384.support ++ TrimTree502At384N22.support
def check (c : ℕ) := (List.range (33-c)).all fun h => decide (TrimTree502At0N384.answer c h + TrimTree502At384N22.answer c h = answer c h)
set_option profiler true in
theorem sum_ok : (List.range 33).all check = true := by decide +kernel
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer := by
  have e (c h : ℕ) (hh : c+h ≤ n) (hreq : (fun c h => c+h+Adaptive.loss (0,2) ≤ n) c h) : TrimTree502At0N384.answer c h + TrimTree502At384N22.answer c h = answer c h :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp sum_ok c (List.mem_range.mpr (by change c+h+2 ≤ 34 at hreq; omega))) h (List.mem_range.mpr (by change c+h+2 ≤ 34 at hreq; omega)))
  have x0 := TrimTree502At0N384.certified
  exact x0.join TrimTree502At384N22.certified e
theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 0).take 406) answer := by
  have e : (Adaptive.Support502.routes.drop 0).take 406 = support := rfl
  rw [e]
  exact certified
theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) Adaptive.Support502.routes answer := by
  have e : Adaptive.Support502.routes = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree502At0N406

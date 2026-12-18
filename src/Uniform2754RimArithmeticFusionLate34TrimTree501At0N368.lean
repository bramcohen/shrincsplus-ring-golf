import Uniform2754RimArithmeticScaleAdaptivePrune
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticDefBatchFastBank
import Uniform2754RimArithmeticEndIntervalGrid34
import Uniform2754RimArithmeticFusionLate34TrimTree501At0N48
import Uniform2754RimArithmeticFusionLate34TrimTree501At48N48
import Uniform2754RimArithmeticFusionLate34TrimTree501At96N48
import Uniform2754RimArithmeticFusionLate34TrimTree501At144N48
import Uniform2754RimArithmeticFusionLate34TrimTree501At192N48
import Uniform2754RimArithmeticFusionLate34TrimTree501At240N48
import Uniform2754RimArithmeticFusionLate34TrimTree501At288N48
import Uniform2754RimArithmeticFusionLate34TrimTree501At336N32
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree501At0N368
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
open Depot
def answer : Values := Cap.lookup 3 n Early34.grid (0, 1)
def support := TrimTree501At0N48.support ++ TrimTree501At48N48.support ++ TrimTree501At96N48.support ++ TrimTree501At144N48.support ++ TrimTree501At192N48.support ++ TrimTree501At240N48.support ++ TrimTree501At288N48.support ++ TrimTree501At336N32.support
def check (c : ℕ) := (List.range (34-c)).all fun h => decide (TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h + TrimTree501At144N48.answer c h + TrimTree501At192N48.answer c h + TrimTree501At240N48.answer c h + TrimTree501At288N48.answer c h + TrimTree501At336N32.answer c h = answer c h)
set_option profiler true in
theorem sum_ok : (List.range 34).all check = true := by decide +kernel
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) support answer := by
  have e (c h : ℕ) (hh : c+h ≤ n) (hreq : (fun c h => c+h+Adaptive.loss (0,1) ≤ n) c h) : TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h + TrimTree501At144N48.answer c h + TrimTree501At192N48.answer c h + TrimTree501At240N48.answer c h + TrimTree501At288N48.answer c h + TrimTree501At336N32.answer c h = answer c h :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp sum_ok c (List.mem_range.mpr (by change c+h+1 ≤ 34 at hreq; omega))) h (List.mem_range.mpr (by change c+h+1 ≤ 34 at hreq; omega)))
  have x0 := TrimTree501At0N48.certified
  have x1 := x0.join TrimTree501At48N48.certified (z:=fun c h => TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h) (fun _ _ _ _ => rfl)
  have x2 := x1.join TrimTree501At96N48.certified (z:=fun c h => TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h) (fun _ _ _ _ => rfl)
  have x3 := x2.join TrimTree501At144N48.certified (z:=fun c h => TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h + TrimTree501At144N48.answer c h) (fun _ _ _ _ => rfl)
  have x4 := x3.join TrimTree501At192N48.certified (z:=fun c h => TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h + TrimTree501At144N48.answer c h + TrimTree501At192N48.answer c h) (fun _ _ _ _ => rfl)
  have x5 := x4.join TrimTree501At240N48.certified (z:=fun c h => TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h + TrimTree501At144N48.answer c h + TrimTree501At192N48.answer c h + TrimTree501At240N48.answer c h) (fun _ _ _ _ => rfl)
  have x6 := x5.join TrimTree501At288N48.certified (z:=fun c h => TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h + TrimTree501At144N48.answer c h + TrimTree501At192N48.answer c h + TrimTree501At240N48.answer c h + TrimTree501At288N48.answer c h) (fun _ _ _ _ => rfl)
  exact x6.join TrimTree501At336N32.certified e
theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n)
    ((Adaptive.Support501.routes.drop 0).take 368) answer := by
  have e : (Adaptive.Support501.routes.drop 0).take 368 = support := rfl
  rw [e]
  exact certified
theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) Adaptive.Support501.routes answer := by
  have e : Adaptive.Support501.routes = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree501At0N368

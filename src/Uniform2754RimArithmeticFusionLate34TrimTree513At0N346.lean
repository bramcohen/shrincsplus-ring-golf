import Uniform2754RimArithmeticScaleAdaptivePrune
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticDefBatchFastBank
import Uniform2754RimArithmeticEndIntervalGrid34
import Uniform2754RimArithmeticFusionLate34TrimTree513At0N48
import Uniform2754RimArithmeticFusionLate34TrimTree513At48N48
import Uniform2754RimArithmeticFusionLate34TrimTree513At96N48
import Uniform2754RimArithmeticFusionLate34TrimTree513At144N48
import Uniform2754RimArithmeticFusionLate34TrimTree513At192N48
import Uniform2754RimArithmeticFusionLate34TrimTree513At240N48
import Uniform2754RimArithmeticFusionLate34TrimTree513At288N48
import Uniform2754RimArithmeticFusionLate34TrimTree513At336N10
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree513At0N346
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
open Depot
def answer : Values := Cap.lookup 3 n Early34.grid (1, 3)
def support := TrimTree513At0N48.support ++ TrimTree513At48N48.support ++ TrimTree513At96N48.support ++ TrimTree513At144N48.support ++ TrimTree513At192N48.support ++ TrimTree513At240N48.support ++ TrimTree513At288N48.support ++ TrimTree513At336N10.support
def check (c : ℕ) := (List.range (31-c)).all fun h => decide (TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h + TrimTree513At144N48.answer c h + TrimTree513At192N48.answer c h + TrimTree513At240N48.answer c h + TrimTree513At288N48.answer c h + TrimTree513At336N10.answer c h = answer c h)
set_option profiler true in
theorem sum_ok : (List.range 31).all check = true := by decide +kernel
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) support answer := by
  have e (c h : ℕ) (hh : c+h ≤ n) (hreq : (fun c h => c+h+Adaptive.loss (1,3) ≤ n) c h) : TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h + TrimTree513At144N48.answer c h + TrimTree513At192N48.answer c h + TrimTree513At240N48.answer c h + TrimTree513At288N48.answer c h + TrimTree513At336N10.answer c h = answer c h :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp sum_ok c (List.mem_range.mpr (by change c+h+4 ≤ 34 at hreq; omega))) h (List.mem_range.mpr (by change c+h+4 ≤ 34 at hreq; omega)))
  have x0 := TrimTree513At0N48.certified
  have x1 := x0.join TrimTree513At48N48.certified (z:=fun c h => TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h) (fun _ _ _ _ => rfl)
  have x2 := x1.join TrimTree513At96N48.certified (z:=fun c h => TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h) (fun _ _ _ _ => rfl)
  have x3 := x2.join TrimTree513At144N48.certified (z:=fun c h => TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h + TrimTree513At144N48.answer c h) (fun _ _ _ _ => rfl)
  have x4 := x3.join TrimTree513At192N48.certified (z:=fun c h => TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h + TrimTree513At144N48.answer c h + TrimTree513At192N48.answer c h) (fun _ _ _ _ => rfl)
  have x5 := x4.join TrimTree513At240N48.certified (z:=fun c h => TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h + TrimTree513At144N48.answer c h + TrimTree513At192N48.answer c h + TrimTree513At240N48.answer c h) (fun _ _ _ _ => rfl)
  have x6 := x5.join TrimTree513At288N48.certified (z:=fun c h => TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h + TrimTree513At144N48.answer c h + TrimTree513At192N48.answer c h + TrimTree513At240N48.answer c h + TrimTree513At288N48.answer c h) (fun _ _ _ _ => rfl)
  exact x6.join TrimTree513At336N10.certified e
theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n)
    ((Adaptive.Support513.routes.drop 0).take 346) answer := by
  have e : (Adaptive.Support513.routes.drop 0).take 346 = support := rfl
  rw [e]
  exact certified
theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) Adaptive.Support513.routes answer := by
  have e : Adaptive.Support513.routes = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree513At0N346

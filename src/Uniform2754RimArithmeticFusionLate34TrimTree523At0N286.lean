import Uniform2754RimArithmeticScaleAdaptivePrune
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticDefBatchFastBank
import Uniform2754RimArithmeticEndIntervalGrid34
import Uniform2754RimArithmeticFusionLate34TrimTree523At0N48
import Uniform2754RimArithmeticFusionLate34TrimTree523At48N48
import Uniform2754RimArithmeticFusionLate34TrimTree523At96N48
import Uniform2754RimArithmeticFusionLate34TrimTree523At144N48
import Uniform2754RimArithmeticFusionLate34TrimTree523At192N48
import Uniform2754RimArithmeticFusionLate34TrimTree523At240N46
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree523At0N286
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
open Depot
def answer : Values := Cap.lookup 3 n Early34.grid (2, 3)
def support := TrimTree523At0N48.support ++ TrimTree523At48N48.support ++ TrimTree523At96N48.support ++ TrimTree523At144N48.support ++ TrimTree523At192N48.support ++ TrimTree523At240N46.support
def check (c : ℕ) := (List.range (31-c)).all fun h => decide (TrimTree523At0N48.answer c h + TrimTree523At48N48.answer c h + TrimTree523At96N48.answer c h + TrimTree523At144N48.answer c h + TrimTree523At192N48.answer c h + TrimTree523At240N46.answer c h = answer c h)
set_option profiler true in
theorem sum_ok : (List.range 31).all check = true := by decide +kernel
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) support answer := by
  have e (c h : ℕ) (hh : c+h ≤ n) (hreq : (fun c h => c+h+Adaptive.loss (2,3) ≤ n) c h) : TrimTree523At0N48.answer c h + TrimTree523At48N48.answer c h + TrimTree523At96N48.answer c h + TrimTree523At144N48.answer c h + TrimTree523At192N48.answer c h + TrimTree523At240N46.answer c h = answer c h :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp sum_ok c (List.mem_range.mpr (by change c+h+4 ≤ 34 at hreq; omega))) h (List.mem_range.mpr (by change c+h+4 ≤ 34 at hreq; omega)))
  have x0 := TrimTree523At0N48.certified
  have x1 := x0.join TrimTree523At48N48.certified (z:=fun c h => TrimTree523At0N48.answer c h + TrimTree523At48N48.answer c h) (fun _ _ _ _ => rfl)
  have x2 := x1.join TrimTree523At96N48.certified (z:=fun c h => TrimTree523At0N48.answer c h + TrimTree523At48N48.answer c h + TrimTree523At96N48.answer c h) (fun _ _ _ _ => rfl)
  have x3 := x2.join TrimTree523At144N48.certified (z:=fun c h => TrimTree523At0N48.answer c h + TrimTree523At48N48.answer c h + TrimTree523At96N48.answer c h + TrimTree523At144N48.answer c h) (fun _ _ _ _ => rfl)
  have x4 := x3.join TrimTree523At192N48.certified (z:=fun c h => TrimTree523At0N48.answer c h + TrimTree523At48N48.answer c h + TrimTree523At96N48.answer c h + TrimTree523At144N48.answer c h + TrimTree523At192N48.answer c h) (fun _ _ _ _ => rfl)
  exact x4.join TrimTree523At240N46.certified e
theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n)
    ((Adaptive.Support523.routes.drop 0).take 286) answer := by
  have e : (Adaptive.Support523.routes.drop 0).take 286 = support := rfl
  rw [e]
  exact certified
theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) Adaptive.Support523.routes answer := by
  have e : Adaptive.Support523.routes = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Late34.TrimTree523At0N286

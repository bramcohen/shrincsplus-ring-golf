import HeavyFinalEval2752

/-!
# Single-cell end-to-end timing pilot for `Heavy.finalDate`

Cell `(k = 2, n = 45, j = 43)` (`cut = 142`, `dateCap 2 45 43 = 35`).
Proves the exact pointwise inequality `W 2 45 * prob 45 (deepAt 43 2 45) ≤ dateCap 2 45 43`
using `RouteDigits.Eval.evalCell_bound` and `Packed.valid_bare`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.RouteDigits.Eval
open LargePort Packed

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

private def wQ_2_45 : ℚ :=
  1414983394466121110666510503423961716817427418882102837919358842295354187488555908203125 /
  7171941351930598431904889162572785035589496266647096262656

private theorem wQ_2_45_eq : W 2 45 = wQ_2_45 := by
  decide +kernel

private theorem check_2_45_43 :
    decide (evalCell bare 2 45 ⟨43, by decide⟩ 142 wQ_2_45 ≤ dateCap 2 45 43) = true := by
  decide +kernel

theorem cell_2_45_43 :
    W 2 45 * prob 45 (deepAt 43 2 45) ≤ dateCap 2 45 43 :=
  evalCell_bound (p := ⟨43, by decide⟩) bare valid_bare (by decide) (by decide) (by decide)
    142 wQ_2_45_eq check_2_45_43

#print axioms cell_2_45_43
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.RouteDigits.Eval

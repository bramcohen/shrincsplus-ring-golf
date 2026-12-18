import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticScaleAdaptiveSupport900
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

def earlyRoutes := Support900.routes
theorem earlyRoutes_ok : Covers [9,8,7,6] (0,0) earlyRoutes := Support900.routes_ok

set_option profiler true in
theorem early_charged : earlyRoutes.all (fun z => charged z.2) = true := by
  decide +kernel

theorem early_transfer (n : ℕ) (hn : n ≤ 78) (L : Moments)
    (e : needs n (Cap.later n) L) (c h : ℕ) (hc : c+h ≤ n) :
    transfer c h = (run n 179 earlyRoutes L c h : ℚ) / Cap.denominator n h :=
  transfer_radius n hn earlyRoutes earlyRoutes_ok early_charged L e c h hc

#print axioms early_transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive

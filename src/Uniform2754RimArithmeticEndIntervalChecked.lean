import Uniform2754RimArithmeticEndIntervalRadius
import Uniform2754RimArithmeticScaleAdaptiveAll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

theorem coveredRoutes : AllCovers Adaptive.lateRoutes Adaptive.earlyRoutes :=
  ⟨⟨Adaptive.Support500.routes_ok, Adaptive.Support501.routes_ok, Adaptive.Support502.routes_ok,
    Adaptive.Support503.routes_ok, Adaptive.Support511.routes_ok, Adaptive.Support512.routes_ok,
    Adaptive.Support513.routes_ok, Adaptive.Support523.routes_ok⟩, Adaptive.earlyRoutes_ok⟩

abbrev LateChains (n w : ℕ) (L : Cap.Grid) :=
  Eight (fun v => Chain n w 56 (trim n) (fun c h => c+h+Adaptive.loss v ≤ n)
    (Adaptive.lateRoutes v) (Cap.lookup 3 n L v))

abbrev EarlyChain (n w : ℕ) (L : Cap.Grid) (out : Values) :=
  Chain n w 179 (Cap.lookup 3 n L) (fun c _ => c < 6) Adaptive.earlyRoutes out

theorem checked28 (early : EarlyChain 28 1280 Early28.grid out28)
    (late : LateChains 28 864 Early28.grid) (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  aggregateRadius28 coveredRoutes ⟨late,early⟩ c h hc hh

theorem checked34 (early : EarlyChain 34 1568 Early34.grid out34)
    (late : LateChains 34 1024 Early34.grid) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  aggregateRadius34 coveredRoutes ⟨late,early⟩

#print axioms checked28
#print axioms checked34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion

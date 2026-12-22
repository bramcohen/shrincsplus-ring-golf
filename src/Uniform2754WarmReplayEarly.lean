import Uniform2754WarmReplayMass
import Uniform2754WarmReplayBridge
import Uniform2754RimArithmeticScaleAdaptiveEarly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open Adaptive
set_option maxHeartbeats 14000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096

theorem earlyValid : validRoutes earlyRoutes = true := by decide +kernel
theorem earlyCost : cost earlyRoutes = 844032 := by decide +kernel

theorem earlyReplay
    (middle : needs 28 (Cap.later 28) WarmGrid.midpoint)
    (checks : ∀ c h, c < 6 → c+h ≤ 28 →
      compareDigit (2^2048) (28+29*h)
        (packedSum (2^2048) 179 WarmGrid.midpoint earlyRoutes c % (2^2048)^(29*(29-c)))
        (total h * WarmGrid.target c h) (2^2047) = true)
    (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  apply replay (by decide +kernel : (1:ℤ) ≤ 2^2048) earlyRoutes earlyRoutes_ok early_charged
    middle _ checks c h hc hh
  intro i _
  exact noCarry earlyRoutes earlyValid (by rw [earlyCost]; decide) i

#print axioms earlyReplay
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract

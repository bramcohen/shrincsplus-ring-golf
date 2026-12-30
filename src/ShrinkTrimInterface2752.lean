import Uniform2754RimArithmeticEndIntervalChecked
import Uniform2754RimArithmeticFusionLate34TrimTree500At0N184Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At0N368Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree502At0N406Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At0N426Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree511At0N184Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At0N330Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At0N346Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree523At0N286Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimTree900At0N184Closed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096

theorem completed34_of_direct
    (h500 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (0, 0) ≤ 34 →
      ClosedLate34.TrimTree500At0N184.answer c h = Cap.lookup 3 34 Early34.grid (0, 0) c h)
    (h501 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (0, 1) ≤ 34 →
      ClosedLate34.TrimTree501At0N368.answer c h = Cap.lookup 3 34 Early34.grid (0, 1) c h)
    (h502 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (0, 2) ≤ 34 →
      ClosedLate34.TrimTree502At0N406.answer c h = Cap.lookup 3 34 Early34.grid (0, 2) c h)
    (h503 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (0, 3) ≤ 34 →
      ClosedLate34.TrimTree503At0N426.answer c h = Cap.lookup 3 34 Early34.grid (0, 3) c h)
    (h511 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (1, 1) ≤ 34 →
      ClosedLate34.TrimTree511At0N184.answer c h = Cap.lookup 3 34 Early34.grid (1, 1) c h)
    (h512 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (1, 2) ≤ 34 →
      ClosedLate34.TrimTree512At0N330.answer c h = Cap.lookup 3 34 Early34.grid (1, 2) c h)
    (h513 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (1, 3) ≤ 34 →
      ClosedLate34.TrimTree513At0N346.answer c h = Cap.lookup 3 34 Early34.grid (1, 3) c h)
    (h523 : ∀ c h, c+h ≤ 34 → c+h+Adaptive.loss (2, 3) ≤ 34 →
      ClosedLate34.TrimTree523At0N286.answer c h = Cap.lookup 3 34 Early34.grid (2, 3) c h)
    (h900 : ∀ c h, c+h ≤ 34 → c < 6 →
      ClosedEarly34.TrimTree900At0N184.answer c h = out34 c h) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  checked34 (ClosedEarly34.TrimTree900At0N184.transfer out34 h900)
    ⟨ClosedLate34.TrimTree500At0N184.transfer (Cap.lookup 3 34 Early34.grid (0, 0)) h500,
     ClosedLate34.TrimTree501At0N368.transfer (Cap.lookup 3 34 Early34.grid (0, 1)) h501,
     ClosedLate34.TrimTree502At0N406.transfer (Cap.lookup 3 34 Early34.grid (0, 2)) h502,
     ClosedLate34.TrimTree503At0N426.transfer (Cap.lookup 3 34 Early34.grid (0, 3)) h503,
     ClosedLate34.TrimTree511At0N184.transfer (Cap.lookup 3 34 Early34.grid (1, 1)) h511,
     ClosedLate34.TrimTree512At0N330.transfer (Cap.lookup 3 34 Early34.grid (1, 2)) h512,
     ClosedLate34.TrimTree513At0N346.transfer (Cap.lookup 3 34 Early34.grid (1, 3)) h513,
     ClosedLate34.TrimTree523At0N286.transfer (Cap.lookup 3 34 Early34.grid (2, 3)) h523⟩

#print axioms completed34_of_direct
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion

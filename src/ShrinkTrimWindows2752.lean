import ShrinkTrimRestricted2752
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

theorem numerator_of_windows
    (p500 : Direct.panel ClosedLate34.TrimTree500At0N184.answer
      (Cap.lookup 3 34 Early34.grid (0, 0)) (28-Adaptive.loss (0, 0)) (List.range 29) = true)
    (p501 : Direct.panel ClosedLate34.TrimTree501At0N368.answer
      (Cap.lookup 3 34 Early34.grid (0, 1)) (28-Adaptive.loss (0, 1)) (List.range 29) = true)
    (p502 : Direct.panel ClosedLate34.TrimTree502At0N406.answer
      (Cap.lookup 3 34 Early34.grid (0, 2)) (28-Adaptive.loss (0, 2)) (List.range 29) = true)
    (p503 : Direct.panel ClosedLate34.TrimTree503At0N426.answer
      (Cap.lookup 3 34 Early34.grid (0, 3)) (28-Adaptive.loss (0, 3)) (List.range 29) = true)
    (p511 : Direct.panel ClosedLate34.TrimTree511At0N184.answer
      (Cap.lookup 3 34 Early34.grid (1, 1)) (28-Adaptive.loss (1, 1)) (List.range 29) = true)
    (p512 : Direct.panel ClosedLate34.TrimTree512At0N330.answer
      (Cap.lookup 3 34 Early34.grid (1, 2)) (28-Adaptive.loss (1, 2)) (List.range 29) = true)
    (p513 : Direct.panel ClosedLate34.TrimTree513At0N346.answer
      (Cap.lookup 3 34 Early34.grid (1, 3)) (28-Adaptive.loss (1, 3)) (List.range 29) = true)
    (p523 : Direct.panel ClosedLate34.TrimTree523At0N286.answer
      (Cap.lookup 3 34 Early34.grid (2, 3)) (28-Adaptive.loss (2, 3)) (List.range 29) = true)
    (p900 : Direct.selected ClosedEarly34.TrimTree900At0N184.answer (List.range 6) = true) :
    ∀ c h, c < 6 → c+h ≤ 28 → numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  Direct.numerator_window
    ⟨Direct.late_restrict (0, 0) ClosedLate34.TrimTree500At0N184.ready p500,
     Direct.late_restrict (0, 1) ClosedLate34.TrimTree501At0N368.ready p501,
     Direct.late_restrict (0, 2) ClosedLate34.TrimTree502At0N406.ready p502,
     Direct.late_restrict (0, 3) ClosedLate34.TrimTree503At0N426.ready p503,
     Direct.late_restrict (1, 1) ClosedLate34.TrimTree511At0N184.ready p511,
     Direct.late_restrict (1, 2) ClosedLate34.TrimTree512At0N330.ready p512,
     Direct.late_restrict (1, 3) ClosedLate34.TrimTree513At0N346.ready p513,
     Direct.late_restrict (2, 3) ClosedLate34.TrimTree523At0N286.ready p523⟩
    (Direct.early_restrict ClosedEarly34.TrimTree900At0N184.ready p900)

#print axioms numerator_of_windows
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion

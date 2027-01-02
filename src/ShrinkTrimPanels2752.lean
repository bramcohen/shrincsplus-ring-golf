import ShrinkTrimInterface2752
import ShrinkTrimPanel2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096

theorem completed34_of_panels
    (p500 : Direct.panel ClosedLate34.TrimTree500At0N184.answer
      (Cap.lookup 3 34 Early34.grid (0, 0)) (34-Adaptive.loss (0, 0)) (List.range 35) = true)
    (p501 : Direct.panel ClosedLate34.TrimTree501At0N368.answer
      (Cap.lookup 3 34 Early34.grid (0, 1)) (34-Adaptive.loss (0, 1)) (List.range 35) = true)
    (p502 : Direct.panel ClosedLate34.TrimTree502At0N406.answer
      (Cap.lookup 3 34 Early34.grid (0, 2)) (34-Adaptive.loss (0, 2)) (List.range 35) = true)
    (p503 : Direct.panel ClosedLate34.TrimTree503At0N426.answer
      (Cap.lookup 3 34 Early34.grid (0, 3)) (34-Adaptive.loss (0, 3)) (List.range 35) = true)
    (p511 : Direct.panel ClosedLate34.TrimTree511At0N184.answer
      (Cap.lookup 3 34 Early34.grid (1, 1)) (34-Adaptive.loss (1, 1)) (List.range 35) = true)
    (p512 : Direct.panel ClosedLate34.TrimTree512At0N330.answer
      (Cap.lookup 3 34 Early34.grid (1, 2)) (34-Adaptive.loss (1, 2)) (List.range 35) = true)
    (p513 : Direct.panel ClosedLate34.TrimTree513At0N346.answer
      (Cap.lookup 3 34 Early34.grid (1, 3)) (34-Adaptive.loss (1, 3)) (List.range 35) = true)
    (p523 : Direct.panel ClosedLate34.TrimTree523At0N286.answer
      (Cap.lookup 3 34 Early34.grid (2, 3)) (34-Adaptive.loss (2, 3)) (List.range 35) = true)
    (p900 : Direct.panel ClosedEarly34.TrimTree900At0N184.answer out34 34 (List.range 6) = true) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  completed34_of_direct
    (Direct.late (d := Adaptive.loss (0, 0)) p500)
    (Direct.late (d := Adaptive.loss (0, 1)) p501)
    (Direct.late (d := Adaptive.loss (0, 2)) p502)
    (Direct.late (d := Adaptive.loss (0, 3)) p503)
    (Direct.late (d := Adaptive.loss (1, 1)) p511)
    (Direct.late (d := Adaptive.loss (1, 2)) p512)
    (Direct.late (d := Adaptive.loss (1, 3)) p513)
    (Direct.late (d := Adaptive.loss (2, 3)) p523)
    (Direct.early p900)

#print axioms completed34_of_panels
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion

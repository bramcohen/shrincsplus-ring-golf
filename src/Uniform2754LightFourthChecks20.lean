import Uniform2754LightTripleChecks20
import Uniform2754LightThirdTest20

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Tests zero to three at width sixteen and load twenty for any cubes matching `first16` and `middle16` below layer ten:
tests zero to two from `tripleChecks20`, test three from `thirdTest20` through `test_layers`. -/
theorem fourthChecks20 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 3) :
    Setup.test ⟨16,20,firstPair20.1,firstPair20.2,A,B⟩ n = true := by
  by_cases h : n ≤ 2
  · exact tripleChecks20 a b n h
  · have e : n = 3 := by omega
    subst e
    rw [← test_layers a b]
    exact thirdTest20

#print axioms fourthChecks20
end WarmCore.Intake.Light.Stream

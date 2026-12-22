import Uniform2754LightTrioTests21
import Uniform2754LightTestLayers
import Uniform2754LightSecondCube21

/-! UNTESTED. Tests zero, one and two at width sixteen and load twenty-one, as `TripleChecks20`: tests zero and one are `trio21W16`, test two
is the second cube guard `secondCube21` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks21 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨16,21,firstPair21.1,firstPair21.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (trio21W16 a b).1
  | 1 => exact (trio21W16 a b).2
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup21 1
      (square_of_cube smallSetup21 2 (by decide) secondCube21)
  | _+3 => omega

#print axioms tripleChecks21
end WarmCore.Intake.Light.Stream

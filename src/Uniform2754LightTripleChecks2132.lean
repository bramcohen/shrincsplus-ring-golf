import Uniform2754LightTrioTests21
import Uniform2754LightTestLayers
import Uniform2754LightDotCube2132

/-! UNTESTED. Tests zero, one and two at width thirty-two and load twenty-one, as `TripleChecks21`: tests zero and one are `trio21W32`, test two
is the second cube guard `secondCube21W32` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks21W32 {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨32,21,firstPair21W32.1,firstPair21W32.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (trio21W32 a b).1
  | 1 => exact (trio21W32 a b).2
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup21W32 1
      (square_of_cube smallSetup21W32 2 (by decide) secondCube21W32)
  | _+3 => omega

#print axioms tripleChecks21W32
end WarmCore.Intake.Light.Stream

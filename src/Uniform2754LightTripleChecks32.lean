import Uniform2754LightTrioTests20
import Uniform2754LightTestLayers
import Uniform2754LightSecondCube32

/-! UNTESTED. Tests zero, one and two at width thirty-two and load twenty, as `TripleChecks20`: tests zero and one are `trio32`, test two
is the second cube guard `secondCube32` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks32 {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨32,20,firstPair32.1,firstPair32.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (trio32 a b).1
  | 1 => exact (trio32 a b).2
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup32 1
      (square_of_cube smallSetup32 2 (by decide) secondCube32)
  | _+3 => omega

#print axioms tripleChecks32
end WarmCore.Intake.Light.Stream

import Uniform2754LightTrioTests20
import Uniform2754LightTestLayers
import Uniform2754LightSecondCube64

/-! UNTESTED. Tests zero, one and two at width sixty-four and load twenty, as `TripleChecks20`: tests zero and one are `trio64`, test two
is the second cube guard `secondCube64` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks64 {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨64,20,firstPair64.1,firstPair64.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (trio64 a b).1
  | 1 => exact (trio64 a b).2
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup64 1
      (square_of_cube smallSetup64 2 (by decide) secondCube64)
  | _+3 => omega

#print axioms tripleChecks64
end WarmCore.Intake.Light.Stream

import Uniform2754LightTestLayers
import Uniform2754LightZeroRun24
import Uniform2754LightDotCube24

/-! UNTESTED. Tests zero, one and two at width sixteen and load twenty-four, as `TripleChecks21`: tests zero and one come from the root
check `rootClosed_smallSetup24` and the first successor `smallSetup24_one` through `test_layers`, test two is the second cube guard
`secondCube24` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks24 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨16,24,firstPair24.1,firstPair24.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup24)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup24_one
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup24 1
      (square_of_cube smallSetup24 2 (by decide) secondCube24)
  | _+3 => omega

#print axioms tripleChecks24
end WarmCore.Intake.Light.Stream

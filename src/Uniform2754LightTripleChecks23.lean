import Uniform2754LightTestLayers
import Uniform2754LightZeroRun23
import Uniform2754LightDotCube23

/-! UNTESTED. Tests zero, one and two at width sixteen and load twenty-three, as `TripleChecks21`: tests zero and one come from the root
check `rootClosed_smallSetup23` and the first successor `smallSetup23_one` through `test_layers`, test two is the second cube guard
`secondCube23` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks23 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨16,23,firstPair23.1,firstPair23.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup23)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup23_one
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup23 1
      (square_of_cube smallSetup23 2 (by decide) secondCube23)
  | _+3 => omega

#print axioms tripleChecks23
end WarmCore.Intake.Light.Stream

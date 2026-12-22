import Uniform2754LightTestLayers
import Uniform2754LightZeroRun22
import Uniform2754LightDotCube22

/-! UNTESTED. Tests zero, one and two at width sixteen and load twenty-two, as `TripleChecks21`: tests zero and one come from the root
check `rootClosed_small22` and the first successor `smallSetup22_one` through `test_layers`, test two is the second cube guard
`secondCube22` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks22 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨16,22,firstPair22.1,firstPair22.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_small22)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup22_one
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup22 1
      (square_of_cube smallSetup22 2 (by decide) secondCube22)
  | _+3 => omega

#print axioms tripleChecks22
end WarmCore.Intake.Light.Stream

import Uniform2754LightTestLayers
import Uniform2754LightDotRun2864
import Uniform2754LightDotCube2864

/-! UNTESTED. Tests zero, one and two at width sixty-four and load twenty-eight, as `TripleChecks28`: tests zero and one come from the root
check `rootClosed_smallSetup28W64` and the first successor `smallSetup28W64_one_dot` through `test_layers`, test two is the second cube guard
`secondCube28W64` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks28W64 {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨64,28,firstPair28W64.1,firstPair28W64.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup28W64)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup28W64_one_dot
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup28W64 1
      (square_of_cube smallSetup28W64 2 (by decide) secondCube28W64)
  | _+3 => omega

#print axioms tripleChecks28W64
end WarmCore.Intake.Light.Stream

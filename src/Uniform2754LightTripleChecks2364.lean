import Uniform2754LightTestLayers
import Uniform2754LightDotRun2364
import Uniform2754LightDotCube2364

/-! UNTESTED. Tests zero, one and two at width sixty-four and load twenty-three, as `TripleChecks23`: tests zero and one come from the root
check `rootClosed_smallSetup23W64` and the first successor `smallSetup23W64_one_dot` through `test_layers`, test two is the second cube guard
`secondCube23W64` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks23W64 {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨64,23,firstPair23W64.1,firstPair23W64.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup23W64)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup23W64_one_dot
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup23W64 1
      (square_of_cube smallSetup23W64 2 (by decide) secondCube23W64)
  | _+3 => omega

#print axioms tripleChecks23W64
end WarmCore.Intake.Light.Stream

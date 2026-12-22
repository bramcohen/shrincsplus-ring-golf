import Uniform2754LightTestLayers
import Uniform2754LightDotRun2664
import Uniform2754LightDotCube2664

/-! UNTESTED. Tests zero, one and two at width sixty-four and load twenty-six, as `TripleChecks26`: tests zero and one come from the root
check `rootClosed_smallSetup26W64` and the first successor `smallSetup26W64_one_dot` through `test_layers`, test two is the second cube guard
`secondCube26W64` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks26W64 {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨64,26,firstPair26W64.1,firstPair26W64.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup26W64)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup26W64_one_dot
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup26W64 1
      (square_of_cube smallSetup26W64 2 (by decide) secondCube26W64)
  | _+3 => omega

#print axioms tripleChecks26W64
end WarmCore.Intake.Light.Stream

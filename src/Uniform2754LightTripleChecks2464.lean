import Uniform2754LightTestLayers
import Uniform2754LightDotRun2464
import Uniform2754LightDotCube2464

/-! UNTESTED. Tests zero, one and two at width sixty-four and load twenty-four, as `TripleChecks24`: tests zero and one come from the root
check `rootClosed_smallSetup24W64` and the first successor `smallSetup24W64_one_dot` through `test_layers`, test two is the second cube guard
`secondCube24W64` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks24W64 {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨64,24,firstPair24W64.1,firstPair24W64.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup24W64)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup24W64_one_dot
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup24W64 1
      (square_of_cube smallSetup24W64 2 (by decide) secondCube24W64)
  | _+3 => omega

#print axioms tripleChecks24W64
end WarmCore.Intake.Light.Stream

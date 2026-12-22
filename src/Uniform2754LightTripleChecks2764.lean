import Uniform2754LightTestLayers
import Uniform2754LightDotRun2764
import Uniform2754LightDotCube2764

/-! UNTESTED. Tests zero, one and two at width sixty-four and load twenty-seven, as `TripleChecks27`: tests zero and one come from the root
check `rootClosed_smallSetup27W64` and the first successor `smallSetup27W64_one_dot` through `test_layers`, test two is the second cube guard
`secondCube27W64` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks27W64 {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨64,27,firstPair27W64.1,firstPair27W64.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup27W64)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup27W64_one_dot
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup27W64 1
      (square_of_cube smallSetup27W64 2 (by decide) secondCube27W64)
  | _+3 => omega

#print axioms tripleChecks27W64
end WarmCore.Intake.Light.Stream

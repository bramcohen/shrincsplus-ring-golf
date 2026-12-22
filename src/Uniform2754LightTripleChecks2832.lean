import Uniform2754LightTestLayers
import Uniform2754LightDotRun2832
import Uniform2754LightDotCube2832

/-! UNTESTED. Tests zero, one and two at width thirty-two and load twenty-eight, as `TripleChecks28`: tests zero and one come from the root
check `rootClosed_smallSetup28W32` and the first successor `smallSetup28W32_one_dot` through `test_layers`, test two is the second cube guard
`secondCube28W32` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks28W32 {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨32,28,firstPair28W32.1,firstPair28W32.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup28W32)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup28W32_one_dot
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup28W32 1
      (square_of_cube smallSetup28W32 2 (by decide) secondCube28W32)
  | _+3 => omega

#print axioms tripleChecks28W32
end WarmCore.Intake.Light.Stream

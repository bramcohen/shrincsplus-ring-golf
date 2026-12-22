import Uniform2754LightTestLayers
import Uniform2754LightZeroRun26
import Uniform2754LightDotCube26

/-! UNTESTED. Tests zero, one and two at width sixteen and load twenty-six, as `TripleChecks21`: tests zero and one come from the root
check `rootClosed_smallSetup26` and the first successor `smallSetup26_one` through `test_layers`, test two is the second cube guard
`secondCube26` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks26 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨16,26,firstPair26.1,firstPair26.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup26)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup26_one
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup26 1
      (square_of_cube smallSetup26 2 (by decide) secondCube26)
  | _+3 => omega

#print axioms tripleChecks26
end WarmCore.Intake.Light.Stream

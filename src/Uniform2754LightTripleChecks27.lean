import Uniform2754LightTestLayers
import Uniform2754LightZeroRun27
import Uniform2754LightDotCube27

/-! UNTESTED. Tests zero, one and two at width sixteen and load twenty-seven, as `TripleChecks21`: tests zero and one come from the root
check `rootClosed_smallSetup27` and the first successor `smallSetup27_one` through `test_layers`, test two is the second cube guard
`secondCube27` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks27 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨16,27,firstPair27.1,firstPair27.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup27)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup27_one
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup27 1
      (square_of_cube smallSetup27 2 (by decide) secondCube27)
  | _+3 => omega

#print axioms tripleChecks27
end WarmCore.Intake.Light.Stream

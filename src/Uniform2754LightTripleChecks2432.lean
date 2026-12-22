import Uniform2754LightTestLayers
import Uniform2754LightDotRun2432
import Uniform2754LightDotCube2432

/-! UNTESTED. Tests zero, one and two at width thirty-two and load twenty-four, as `TripleChecks24`: tests zero and one come from the root
check `rootClosed_smallSetup24W32` and the first successor `smallSetup24W32_one_dot` through `test_layers`, test two is the second cube guard
`secondCube24W32` through `square_of_cube`, `squareGuard_next` and `test_layers`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem tripleChecks24W32 {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨32,24,firstPair24W32.1,firstPair24W32.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_smallSetup24W32)
  | 1 => exact (test_layers a b 1).symm.trans smallSetup24W32_one_dot
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup24W32 1
      (square_of_cube smallSetup24W32 2 (by decide) secondCube24W32)
  | _+3 => omega

#print axioms tripleChecks24W32
end WarmCore.Intake.Light.Stream

import Uniform2754LightPairChecks20
import Uniform2754LightTestLayers
import Uniform2754LightSecondCube20

namespace WarmCore.Intake.Light.Stream

theorem tripleChecks20 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    Setup.test ⟨16,20,firstPair20.1,firstPair20.2,A,B⟩ n = true := by
  match n with
  | 0 => exact (pairChecks20 a b).1
  | 1 => exact (pairChecks20 a b).2
  | 2 =>
    rw [← test_layers a b]
    exact squareGuard_next smallSetup20 1
      (square_of_cube smallSetup20 2 (by decide) secondCube20)
  | _+3 => omega

#print axioms tripleChecks20
end WarmCore.Intake.Light.Stream

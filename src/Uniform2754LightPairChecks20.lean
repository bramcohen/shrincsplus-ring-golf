import Uniform2754LightSquareHigh20
import Uniform2754LightRootSmall20

namespace WarmCore.Intake.Light.Stream

theorem pairChecks20 {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l)
    (b : ∀ l, l < 10 → middle16 l = B l) :
    let s : Setup := ⟨16,20,firstPair20.1,firstPair20.2,A,B⟩
    s.test 0 = true ∧ s.test 1 = true := by
  exact ⟨rootClosed_layers_test (B := middle16) a rootClosed_small20,
    squareGuard_next _ 0 (square16_transfer a b slots20)⟩

#print axioms pairChecks20
end WarmCore.Intake.Light.Stream

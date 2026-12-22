import Uniform2754LightTestLayers
import Uniform2754LightRootSmall20
import Uniform2754LightRootSmall32
import Uniform2754LightRootSmall64
import Uniform2754LightSquareHigh20
import Uniform2754LightSquareHigh32
import Uniform2754LightSquareHigh64

/-! UNTESTED. Tests zero and one at load twenty for the three widths. For each width, any setup with the width's cuts whose
cubes agree with `first16`/`first32`/`first64` and `middle16` on layers below ten passes `test 0` (the root check) and
`test 1` (the first successor), by `test_layers` from the concrete ten-layer setups. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem trio16 {A B : Cube} (a : ∀ l, l < 10 → first16 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨16,20,firstPair20.1,firstPair20.2,A,B⟩ : Setup).test 0 = true ∧
      (⟨16,20,firstPair20.1,firstPair20.2,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_small20),
    (test_layers a b 1).symm.trans smallSetup20_one⟩

theorem trio32 {A B : Cube} (a : ∀ l, l < 10 → first32 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨32,20,firstPair32.1,firstPair32.2,A,B⟩ : Setup).test 0 = true ∧
      (⟨32,20,firstPair32.1,firstPair32.2,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_small32),
    (test_layers a b 1).symm.trans smallSetup32_one⟩

theorem trio64 {A B : Cube} (a : ∀ l, l < 10 → first64 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨64,20,firstPair64.1,firstPair64.2,A,B⟩ : Setup).test 0 = true ∧
      (⟨64,20,firstPair64.1,firstPair64.2,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_small64),
    (test_layers a b 1).symm.trans smallSetup64_one⟩

#print axioms trio16
#print axioms trio32
#print axioms trio64
end WarmCore.Intake.Light.Stream

import Uniform2754LightTestLayers
import Uniform2754LightSquareHigh21
import Uniform2754LightSquareHigh2132
import Uniform2754LightSquareHigh2164

/-! UNTESTED. Tests zero and one at load twenty-one for the three widths, as `TrioTests20`. For each width, any setup with
the width's cuts whose cubes agree with `first16`/`first32`/`first64` and `middle16` on layers below ten passes `test 0` (the
root check) and `test 1` (the first successor), by `test_layers` from the concrete ten-layer setups. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem trio21W16 {A B : Cube} (a : ∀ l, l < 10 → first16 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨16,21,firstPair21.1,firstPair21.2,A,B⟩ : Setup).test 0 = true ∧
      (⟨16,21,firstPair21.1,firstPair21.2,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_small21),
    (test_layers a b 1).symm.trans smallSetup21_one⟩

theorem trio21W32 {A B : Cube} (a : ∀ l, l < 10 → first32 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨32,21,firstPair21W32.1,firstPair21W32.2,A,B⟩ : Setup).test 0 = true ∧
      (⟨32,21,firstPair21W32.1,firstPair21W32.2,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_small21W32),
    (test_layers a b 1).symm.trans smallSetup21W32_one⟩

theorem trio21W64 {A B : Cube} (a : ∀ l, l < 10 → first64 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨64,21,firstPair21W64.1,firstPair21W64.2,A,B⟩ : Setup).test 0 = true ∧
      (⟨64,21,firstPair21W64.1,firstPair21W64.2,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ rootClosed_small21W64),
    (test_layers a b 1).symm.trans smallSetup21W64_one⟩

#print axioms trio21W16
#print axioms trio21W32
#print axioms trio21W64
end WarmCore.Intake.Light.Stream

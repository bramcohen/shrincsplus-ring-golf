import Uniform2754LightRange3264
import Uniform2754ChainWarmProofTraceCube16B7
import Uniform2754ChainWarmProofTraceCube32B1
import Uniform2754ChainWarmProofTraceCube64B1

/-! UNTESTED. The public width thirty-two and sixty-four first cubes agree with the ten layer cubes below layer ten
(`public32_first`, `public64_first`, each by `rfl` on the ten cases), so `public32_range` and `public64_range` give the first two
tests for loads twenty and twenty-one with the public cubes `Cube32B1.data`, `Cube64B1.data` and `Cube16B7.data` (the shared
middle, `public16_middle`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem public16_middle_ten (l : Nat) (h : l < 10) : WarmCore.Cube16B7.data l = middle16 l := by
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem public32_first (l : Nat) (h : l < 10) : WarmCore.Cube32B1.data l = first32 l := by
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem public64_first (l : Nat) (h : l < 10) : WarmCore.Cube64B1.data l = first64 l := by
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem public32_range (t : Nat) (h20 : 20 ≤ t) (h21 : t ≤ 21) :
    (⟨32,t,(pair32 t).1,(pair32 t).2,WarmCore.Cube32B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 0 = true ∧
      (⟨32,t,(pair32 t).1,(pair32 t).2,WarmCore.Cube32B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 1 = true :=
  range32 t h20 h21 (fun l h => (public32_first l h).symm) (fun l h => (public16_middle_ten l h).symm)

theorem public64_range (t : Nat) (h20 : 20 ≤ t) (h21 : t ≤ 21) :
    (⟨64,t,(pair64 t).1,(pair64 t).2,WarmCore.Cube64B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 0 = true ∧
      (⟨64,t,(pair64 t).1,(pair64 t).2,WarmCore.Cube64B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 1 = true :=
  range64 t h20 h21 (fun l h => (public64_first l h).symm) (fun l h => (public16_middle_ten l h).symm)

#print axioms public32_range
#print axioms public64_range
end WarmCore.Intake.Light.Stream

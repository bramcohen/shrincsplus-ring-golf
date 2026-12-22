import Uniform2754LightRange16
import Uniform2754ChainWarmProofTraceCube16B1
import Uniform2754ChainWarmProofTraceCube16B7

/-! UNTESTED. The public width sixteen cubes agree with the ten layer cubes. `WarmCore.Cube16B1.data` and
`WarmCore.Cube16B7.data` are chains of `put` over the slices, and below layer ten every `put` index is different from the layer, so
`public16_first` and `public16_middle` identify them with `first16` and `middle16`. `public16_range` is `range16` for the public
cubes: for `20 <= t <= 28` the setup with the public cuts `pair16 t` and these cubes passes tests zero and one. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem public16_first (l : Nat) (h : l < 10) : WarmCore.Cube16B1.data l = first16 l := by
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem public16_middle (l : Nat) (h : l < 10) : WarmCore.Cube16B7.data l = middle16 l := by
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem public16_range (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) :
    (⟨16,t,(pair16 t).1,(pair16 t).2,WarmCore.Cube16B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 0 = true ∧
      (⟨16,t,(pair16 t).1,(pair16 t).2,WarmCore.Cube16B1.data,WarmCore.Cube16B7.data⟩ : Setup).test 1 = true :=
  range16 t h20 h28 (fun l h => (public16_first l h).symm) (fun l h => (public16_middle l h).symm)

#print axioms public16_first
#print axioms public16_range
end WarmCore.Intake.Light.Stream

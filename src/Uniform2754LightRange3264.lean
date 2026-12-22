import Uniform2754LightTrioTests20
import Uniform2754LightTrioTests21

/-! UNTESTED. The width thirty-two and sixty-four first two tests for loads twenty and twenty-one as range theorems with public
pair tables, as `Range16`: `pair32 t` and `pair64 t` give the cut pairs, and any setup with these cuts whose cubes agree with
`first32`/`first64` and `middle16` below layer ten passes test zero and test one. The proofs are `trio32`, `trio64`,
`trio21W32` and `trio21W64`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def pair32 : Nat → Nat × Nat
  | 20 => firstPair32
  | 21 => firstPair21W32
  | _ => (0, 0)

def pair64 : Nat → Nat × Nat
  | 20 => firstPair64
  | 21 => firstPair21W64
  | _ => (0, 0)

theorem range32 (t : Nat) (h20 : 20 ≤ t) (h21 : t ≤ 21) {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨32,t,(pair32 t).1,(pair32 t).2,A,B⟩ : Setup).test 0 = true ∧
      (⟨32,t,(pair32 t).1,(pair32 t).2,A,B⟩ : Setup).test 1 = true := by
  have h : t = 20 ∨ t = 21 := by omega
  rcases h with rfl | rfl
  · exact trio32 a b
  · exact trio21W32 a b

theorem range64 (t : Nat) (h20 : 20 ≤ t) (h21 : t ≤ 21) {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨64,t,(pair64 t).1,(pair64 t).2,A,B⟩ : Setup).test 0 = true ∧
      (⟨64,t,(pair64 t).1,(pair64 t).2,A,B⟩ : Setup).test 1 = true := by
  have h : t = 20 ∨ t = 21 := by omega
  rcases h with rfl | rfl
  · exact trio64 a b
  · exact trio21W64 a b

#print axioms range32
#print axioms range64
end WarmCore.Intake.Light.Stream

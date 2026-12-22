import Uniform2754LightTrioTests20
import Uniform2754LightTrioTests21
import Uniform2754LightZeroRun22
import Uniform2754LightZeroRun23
import Uniform2754LightZeroRun24
import Uniform2754LightZeroRun25
import Uniform2754LightZeroRun26
import Uniform2754LightZeroRun27
import Uniform2754LightZeroRun28

/-! UNTESTED. One range theorem for width sixteen: for every load `20 <= t <= 28`, any setup with the public cut pair
`pair16 t` whose cubes agree with `first16` and `middle16` below layer ten passes test zero (the root check) and test one (the
first successor). `pair16` is the public pair table, one case per load; the proof is `trio16` and `trio21W16` for loads twenty and
twenty-one and `layers_pair` with the concrete root and successor checks for the rest. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def pair16 : Nat → Nat × Nat
  | 20 => firstPair20
  | 21 => firstPair21
  | 22 => firstPair22
  | 23 => firstPair23
  | 24 => firstPair24
  | 25 => firstPair25
  | 26 => firstPair26
  | 27 => firstPair27
  | 28 => firstPair28
  | _ => (0, 0)

theorem layers_pair {u q e t : Nat} {A B X Y : Cube} (a : ∀ l, l < 10 → X l = A l) (b : ∀ l, l < 10 → Y l = B l)
    (hr : rootClosed ⟨u,q,e,t,X,Y⟩ = true) (h1 : (⟨u,q,e,t,X,Y⟩ : Setup).test 1 = true) :
    (⟨u,q,e,t,A,B⟩ : Setup).test 0 = true ∧ (⟨u,q,e,t,A,B⟩ : Setup).test 1 = true :=
  ⟨(test_layers a b 0).symm.trans (rootClosed_test _ hr), (test_layers a b 1).symm.trans h1⟩

theorem range16 (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) :
    (⟨16,t,(pair16 t).1,(pair16 t).2,A,B⟩ : Setup).test 0 = true ∧
      (⟨16,t,(pair16 t).1,(pair16 t).2,A,B⟩ : Setup).test 1 = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trio16 a b
  · exact trio21W16 a b
  · exact layers_pair a b rootClosed_small22 smallSetup22_one
  · exact layers_pair a b rootClosed_smallSetup23 smallSetup23_one
  · exact layers_pair a b rootClosed_smallSetup24 smallSetup24_one
  · exact layers_pair a b rootClosed_smallSetup25 smallSetup25_one
  · exact layers_pair a b rootClosed_smallSetup26 smallSetup26_one
  · exact layers_pair a b rootClosed_smallSetup27 smallSetup27_one
  · exact layers_pair a b rootClosed_smallSetup28 smallSetup28_one

#print axioms range16
end WarmCore.Intake.Light.Stream

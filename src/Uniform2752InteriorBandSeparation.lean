import Uniform2752InteriorBandDirectSet

/-! Compare intervals modulo one period using the forward distance
between their left endpoints. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def apart (n : ℕ) (x y : Arc) : Prop :=
  let d := (left n y - left n x) % 2049
  right n x - left n x ≤ d ∧ d + (right n y - left n y) ≤ 2049

instance (n : ℕ) (x y : Arc) : Decidable (apart n x y) := by unfold apart; dsimp; infer_instance

theorem conflict {x y : Arc} {r : ℤ} {n : ℕ} (a : Hit n r x) (b : Hit n r y)
    (sep : apart n x y) : False := by
  obtain ⟨_,u,l,h,e⟩ := a
  obtain ⟨_,v,l',h',e'⟩ := b
  unfold same at e e'
  unfold apart at sep
  dsimp only at sep
  have diff : (v-u)%2049 = 0 := by omega
  have p := Int.emod_add_mul_ediv (left n y - left n x) 2049
  have p' := Int.emod_add_mul_ediv (v-u) 2049
  have : 0 < (v-u)/2049 - (left n y - left n x)/2049 := by omega
  omega

theorem ten_far : ∀ x ∈ donors, ¬far x → 0 ≤ left 10 x ∧ right 10 x ≤ 1536 := by
  decide +kernel

theorem twelve_sep : ∀ x ∈ donors, ∀ y ∈ donors, mid x → 2 ≤ y.1.val →
    (far y ∨ near y) → apart 12 x y := by decide +kernel

theorem twelve_mid : ∀ x ∈ donors, ∀ y ∈ donors, mid x → mid y →
    x.1.val = 2 → y.1.val = 2 → x ≠ y → apart 12 x y := by decide +kernel

theorem twelve_one : ∀ x ∈ donors, ∀ y ∈ donors, mid x → x.1.val = 1 →
    (far y ∨ near y) → 1 ≤ y.1.val → apart 12 x y := by decide +kernel

theorem thirteen_pair : ∀ x ∈ donors, ∀ y ∈ donors, mid x → mid y →
    2 ≤ x.1.val → 2 ≤ y.1.val → x ≠ y → apart 13 x y ∨
      (x = (2,1) ∧ y = (2,3)) ∨ (x = (2,3) ∧ y = (2,1)) := by decide +kernel

theorem thirteen_rest : ∀ x ∈ donors, 2 ≤ x.1.val → x ≠ (2,1) → x ≠ (2,3) →
    apart 13 (2,1) x ∨ apart 13 (2,3) x := by decide +kernel

#print axioms conflict
#print axioms thirteen_rest
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct

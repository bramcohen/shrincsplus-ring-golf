import Mathlib

/-! A fresh off-center owner is uniform on a consecutive interval
with one owner interval removed. Each complete block of 2049
positions in the removed interval costs one copy of the residue. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset
set_option autoImplicit false

def fiber (a n z : ℕ) := (Ico a (a+n)).filter (fun x => x % 2049 = z)

theorem full_upper (n z : ℕ) : (fiber 0 n z).card ≤ (n+2048)/2049 := by
  refine card_le_card_of_injOn (fun x => x/2049) (t := range ((n+2048)/2049)) ?_ ?_ |>.trans
    (card_range _).le
  · intro x hx
    obtain ⟨h,_⟩ := mem_filter.mp hx
    have := (mem_Ico.mp h).2
    exact mem_range.mpr (by dsimp; omega)
  intro x hx y hy eq
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  dsimp at eq
  omega

theorem removed_lower (a n z : ℕ) (hz : z < 2049) : n/2049 ≤ (fiber a n z).card := by
  let f := fun i => a + ((z+2049-a%2049)%2049) + 2049*i
  refine (card_range _).ge.trans (card_le_card_of_injOn f ?_ ?_)
  · intro i hi
    have lt := mem_range.mp hi
    change f i ∈ fiber a n z
    apply mem_filter.mpr
    unfold f
    exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  intro i _ j _ eq
  unfold f at eq
  omega

def hits (u n : ℕ) := (u*n+2048)/2049 - n/2049

theorem off_center {u w z : ℕ} (hw : w < u) (hz : z < 2049) (n : ℕ) :
    (fiber 0 (u*n) z \ fiber (w*n) n z).card ≤ hits u n := by
  have h := Nat.mul_le_mul_right n hw
  rw [Nat.succ_mul] at h
  have sub : fiber (w*n) n z ⊆ fiber 0 (u*n) z := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have := (mem_Ico.mp a).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,b⟩
  rw [card_sdiff_of_subset sub]
  have p := full_upper (u*n) z
  have q := removed_lower (w*n) n z hz
  unfold hits
  omega

#print axioms off_center
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh

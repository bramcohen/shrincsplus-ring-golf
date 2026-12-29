import Uniform2752InteriorBandFreshCount

/-! Project owner and suffix pairs into their unreduced position.
The projection is injective and misses the entire center interval. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset
set_option autoImplicit false

def ownerPairs (u w n z : ℕ) :=
  (((range u).erase w) ×ˢ range n).filter fun a => (a.1*n+a.2)%2049 = z

theorem block_lt {i j n x : ℕ} (h : i < j) (hx : x < n) :
    i*n+x < j*n := by
  have le := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at le
  omega

theorem owner_count {u w z : ℕ} (hw : w < u) (hz : z < 2049) (n : ℕ) :
    (ownerPairs u w n z).card ≤ hits u n := by
  refine le_trans ?_ (off_center hw hz n)
  refine card_le_card_of_injOn (fun a => a.1*n+a.2) ?_ ?_
  · rintro ⟨i,x⟩ h
    obtain ⟨pair,eq⟩ := mem_filter.mp h
    obtain ⟨hi,hx⟩ := mem_product.mp pair
    obtain ⟨ne,lt⟩ := mem_erase.mp hi
    have xl := mem_range.mp hx
    have top := block_lt (mem_range.mp lt) xl
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by simpa using top⟩,eq⟩,?_⟩
    intro bad
    obtain ⟨lo,high⟩ := mem_Ico.mp (mem_filter.mp bad).1
    dsimp at lo high
    rcases lt_or_gt_of_ne ne with a|a
    · exact (block_lt a xl).not_ge lo
    have bottom := Nat.mul_le_mul_right n a
    rw [Nat.succ_mul] at bottom
    exact high.not_ge (bottom.trans (Nat.le_add_right _ _))
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
  have hx : x < n := mem_range.mp (mem_product.mp (mem_filter.mp hi).1).2
  have hy : y < n := mem_range.mp (mem_product.mp (mem_filter.mp hj).1).2
  dsimp at eq
  rcases lt_trichotomy i j with h|rfl|h
  · have := block_lt h hx
    omega
  · exact Prod.ext rfl (Nat.add_left_cancel eq)
  have := block_lt h hy
  omega

#print axioms owner_count
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh

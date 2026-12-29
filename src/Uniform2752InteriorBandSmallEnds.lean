import Uniform2752InteriorBandSmallCells

/-! Discard the two endpoint families. Each family lies in four
cells at the boundary and costs nothing if that boundary is covered. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def eta (G : Finset ℤ) := (if 0 ∈ G then 1 else 0) + (if 511 ∈ G then 1 else 0 : ℕ)

def ends (G : Finset ℤ) :=
  (if 0 ∈ G then Ico (0:ℤ) 4 else ∅) ∪ (if 511 ∈ G then Ico (508:ℤ) 512 else ∅)

theorem ends_card (G : Finset ℤ) : (ends G).card ≤ 4 * eta G := by
  unfold ends eta
  apply le_trans (card_union_le _ _)
  split_ifs <;> norm_num [Int.card_Ico]
  decide

def Aligned (G : Finset ℤ) : Prop :=
  ∀ z ∈ G, 0 ≤ z ∧ z < 512 ∧ (z < 4 → 0 ∈ G) ∧ (508 ≤ z → 511 ∈ G)

theorem assign {G : Finset ℤ} (h : Aligned G) {z : ℤ} (hz : z ∈ G)
    {x : Marker} (hx : x.2.val ≤ 2^(6+x.1.val)) (seg : z ∈ segment x) :
    z ∈ ends G ∨ z ∈ part G x := by
  by_cases good : inside x
  · exact Or.inr (by simp [part,good,hz,seg])
  left
  obtain ⟨lo,hi,fl,fr⟩ := h z hz
  have e : z < 4 ∨ 508 ≤ z := by
    rcases x with ⟨i,j⟩
    have a := mem_Ico.mp seg
    fin_cases i <;> norm_num [inside,radius] at a hx good <;> omega
  rcases e with l | r
  · exact mem_union_left _ (by rw [if_pos (fl l)];exact mem_Ico.mpr ⟨lo,l⟩)
  exact mem_union_right _ (by rw [if_pos (fr r)];exact mem_Ico.mpr ⟨r,hi⟩)

theorem lower {G B : Finset ℤ} (h : Aligned G) (O : Finset Marker) (sub : B ⊆ G)
    (hit : ∀ z ∈ B, ∃ x ∈ O, x.2.val ≤ 2^(6+x.1.val) ∧ z ∈ segment x) :
    ((B.card - 4 * eta G : ℕ) : ℚ) ≤ ∑ x ∈ O, weight G x := by
  have cover : B ⊆ ends G ∪ O.biUnion (part G) := by
    intro z hz
    obtain ⟨x,mem,hx,seg⟩ := hit z hz
    exact mem_union.mpr ((assign h (sub hz) hx seg).imp_right
      (fun e => mem_biUnion.mpr ⟨x,mem,e⟩))
  have n := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (ends_card G) card_biUnion_le))
  unfold weight
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (by omega)

#print axioms lower
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small

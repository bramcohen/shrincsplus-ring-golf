import Uniform2752MaskRows

/-! ReaderShortListsLog2752 §1. Split off an exact range using a partial
inverse. The left summand retains every cell the decoder rejects. -/
namespace Uniform2752.Reuse.Mask.LogRows
noncomputable section
set_option autoImplicit false

structure Decode (J : Type) where
  emb : Fin (2^256) → J
  idx : J → Option (Fin (2^256))
  exact_iff : ∀ j i, idx j = some i ↔ emb i = j

namespace Decode
variable {J : Type} (d : Decode J)

def cells : J ≃ {j // d.idx j = none} ⊕ Fin (2^256) where
  toFun j := if h : d.idx j = none then .inl ⟨j,h⟩ else .inr ((d.idx j).getD 0)
  invFun := Sum.elim Subtype.val d.emb
  left_inv j := by
    dsimp only
    split
    · rfl
    · rename_i h
      cases hi : d.idx j with
      | none => exact (h hi).elim
      | some i => exact (d.exact_iff j i).mp hi
  right_inv x := by
    cases x with
    | inl j =>
      dsimp only [Sum.elim_inl]
      rw [dif_pos j.property]
    | inr i =>
      dsimp only [Sum.elim_inr]
      have h := (d.exact_iff (d.emb i) i).mpr rfl
      rw [dif_neg (by simp [h]), h]
      rfl

def split [Fintype J] [DecidableEq J] : DrawSplit J where
  N := {j // d.idx j = none}
  cells := d.cells

theorem on_draw (i : Fin (2^256)) : d.cells (d.emb i) = .inr i :=
  d.cells.apply_symm_apply (.inr i)

end Decode
end
end Uniform2752.Reuse.Mask.LogRows

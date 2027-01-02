import SignTopTokens
import Uniform2752DigestCensus

/-! Equality of the digest selection test on observed kept places.
See docs/reduction/ReaderKeptPrefix2752.md. -/
namespace Uniform2752.Digest.KeptTokens
open Alias29.Images.FieldTree (Node)
open Alias29.U2752 (Top)
open Alias29.U2752.Signer (TopTokens)
open scoped Classical
noncomputable section
set_option autoImplicit false

def picked (pair : Node × Node) (w : BitVec 256) (p : Place) : Prop :=
  pick (TopTokens.mark pair) w = some p

theorem picked_other_iff_token {l : Node × Node} (r : Node × Node)
    {w : BitVec 256} {p : Place} (hit : picked l w p) :
    picked r w p ↔ Top.markFor l p.2.2.2.val = Top.markFor r p.2.2.2.val := by
  by_cases h : good w
  · simp only [picked,pick,dif_pos h] at hit ⊢
    generalize layout (⟨w,h⟩ : _root_.Uniform2752.Digest.Accepted) = v at hit ⊢
    rcases v with ⟨packet,t⟩
    change (if t = TopTokens.mark l packet then some packet.1 else none) = some p at hit
    split at hit
    · rename_i eq
      have place := Option.some.inj hit
      subst p
      change (if t = TopTokens.mark r packet then some packet.1 else none) =
        some packet.1 ↔ _
      rw [eq]
      by_cases same : TopTokens.mark l packet = TopTokens.mark r packet
      · rw [if_pos same]
        exact ⟨fun _ => congrArg Fin.val same,fun _ => rfl⟩
      · rw [if_neg same]
        exact ⟨fun e => (by cases e),fun e => (same (Fin.ext e)).elim⟩
    · cases hit
  · simp [picked,pick,h] at hit

theorem picked_same_place {l r : Node × Node} {w : BitVec 256} {p q : Place}
    (left : picked l w p) (right : picked r w q) : p = q := by
  by_cases h : good w
  · simp only [picked,pick,dif_pos h] at left right
    generalize layout (⟨w,h⟩ : _root_.Uniform2752.Digest.Accepted) = v at left right
    rcases v with ⟨packet,t⟩
    split at left
    · split at right
      · exact (Option.some.inj left).symm.trans (Option.some.inj right)
      · cases right
    · cases left
  · simp [picked,pick,h] at left

theorem kept_agree_iff_tokens (l r : Node × Node) (w : BitVec 256) (K : Place → Prop) :
    ((∃ p, picked l w p ∧ K p) ↔ (∃ p, picked r w p ∧ K p)) ↔
      ∀ p, K p → (picked l w p ∨ picked r w p) →
        Top.markFor l p.2.2.2.val = Top.markFor r p.2.2.2.val := by
  constructor
  · rintro same p mem (left | right)
    · obtain ⟨q,right,_⟩ := same.mp ⟨p,left,mem⟩
      have eq := picked_same_place right left
      exact (picked_other_iff_token r left).mp (eq ▸ right)
    · obtain ⟨q,left,_⟩ := same.mpr ⟨p,right,mem⟩
      have eq := picked_same_place left right
      exact ((picked_other_iff_token l right).mp (eq ▸ left)).symm
  · intro tokens
    constructor
    · rintro ⟨p,hit,mem⟩
      exact ⟨p,(picked_other_iff_token r hit).mpr (tokens p mem (.inl hit)),mem⟩
    · rintro ⟨p,hit,mem⟩
      exact ⟨p,(picked_other_iff_token l hit).mpr (tokens p mem (.inr hit)).symm,mem⟩

theorem exists_picked (pair : Node × Node) (p : Place) :
    ∃ w, picked pair w p := by
  have pos : 0 < Alias29.rawMass p := by
    unfold Alias29.rawMass Alias29.multiplicity
    split_ifs <;> decide
  let packet : Packet := ⟨p,0,⟨0,pos⟩,(0,0),0,0⟩
  let word := layout.symm (packet,TopTokens.mark pair packet)
  refine ⟨word.val,?_⟩
  rw [picked,pick,dif_pos word.property]
  change (if (layout word).2 = TopTokens.mark pair (layout word).1 then
    some (layout word).1.1 else none) = some p
  have eq : layout word = (packet,TopTokens.mark pair packet) := layout.apply_symm_apply _
  rw [eq,if_pos rfl]

set_option maxRecDepth 4000 in
theorem all_ones_invalid : ¬ good (BitVec.ofNat 256 (2^256-1)) := by
  decide

#print axioms exists_picked
#print axioms all_ones_invalid
#print axioms picked_other_iff_token
#print axioms picked_same_place
#print axioms kept_agree_iff_tokens

end
end Uniform2752.Digest.KeptTokens

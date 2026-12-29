import Uniform2752InteriorBandDelRest
import Uniform2752InteriorBandChainTags

/-! Physical short completions occur in the deduplicated menus. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
    rw [dedup]
    split
    · rename_i h
      have hy := List.contains_iff_mem.mp h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun a => a.elim (fun e => e.symm ▸ hy) id⟩
    simp only [List.mem_cons,ih]

theorem menu_entry {k : BinKey} {x : Uniform2752InteriorBandSieveShortRef.Profile}
    (h : (k,x) ∈ entries) (caps : List ℕ) :
    k ∈ binKeys ∧ (x.1,x.2.1,mandatory caps x.2.2.2 x.2.2.1) ∈ menuOf caps k := by
  rw [binKeys,mem_dedup,menuOf,mem_dedup]
  refine ⟨List.mem_map.mpr ⟨_,h,rfl⟩,List.mem_map.mpr ⟨x,?_,rfl⟩⟩
  rw [profilesOf,mem_dedup]
  exact List.mem_map.mpr ⟨(k,x),List.mem_filter.mpr ⟨h,beq_self_eq_true _⟩,rfl⟩

def shortKey (S E : Finset Arc) : BinKey :=
  (rest S E,sortNat (ages S E),mult (ages S E),colOf (encoded S),feeOf (encoded S))

theorem short_entry {S : Finset Arc} (h : Large.Profile.Valid S)
    (small : S.card ≤ 5) (gap : (missing S).card ≤ 36)
    (keep : S.card = 3 → (missing S).card ≠ 0) (E : Finset Arc) :
    (shortKey S E, Uniform2752InteriorBandSieveShortRef.profile (encoded S)) ∈ entries := by
  refine List.mem_flatMap.mpr ⟨encoded S,List.mem_filter.mpr ⟨short_mem h small gap,?_⟩,
    List.mem_map.mpr ⟨_,deleted S E,rfl⟩⟩
  have len : (encoded S).length = S.card := by rw [encoded,List.length_map,length_ordered]
  simp [len,gap_eq h]
  exact or_iff_not_imp_left.mpr fun e empty => keep (not_not.mp e) (card_eq_zero.mpr empty)

#print axioms short_entry
#print axioms menu_entry
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

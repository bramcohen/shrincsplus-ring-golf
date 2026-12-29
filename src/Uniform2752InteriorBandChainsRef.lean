import Uniform2752InteriorBandMinRef
import Uniform2752InteriorBandSieveShortRef

/-! Each physical short set has a canonical entry in the
depth-five arc traversal, with exactly the same uncovered gap. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveRef (NA width)
open Uniform2752InteriorBandSieveShortRef (chains gapFrom gapOf MAXM MAXG shortSets)
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem chain_mem (d l p : ℕ) (z : Bool) (bound : l ≤ NA) (xs : List Arc)
    (walk : Walk (state l p z) xs) (small : xs.length ≤ d) :
    xs.map index ∈ chains d l p z := by
  induction d generalizing l p z xs with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
    simp [e,chains]
  | succ d ih =>
    rw [chains]
    cases xs with
    | nil => exact List.mem_cons_self ..
    | cons x xs =>
      rw [Walk] at walk
      obtain ⟨a,b⟩ := walk
      have hx := a.1
      rw [next hx] at b
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (lt hx),?_⟩)
      rw [if_pos (accepted bound a)]
      exact List.mem_map.mpr ⟨xs.map index,ih _ _ _ (lt hx) xs b (by simpa using small),rfl⟩

def encoded (S : Finset Arc) := (ordered S).map index

theorem gap_read (xs : List Arc) (valid : ∀ x ∈ xs, x ∈ arcs) (r k : ℕ) :
    gapFrom r (xs.map index) = (Profile.readKey r k xs).g := by
  induction xs generalizing r k with
  | nil => rfl
  | cons x xs ih =>
    have hx := valid x (by simp)
    rw [List.map_cons,gapFrom,Profile.readKey,Profile.push]
    simp only [Uniform2752InteriorBandSieveRef.lo,Uniform2752InteriorBandSieveRef.hi,
      at_index hx,record]
    rw [ih (fun y hy => valid y (by simp [hy])) _ x.1.val,add_comm]

theorem gap_eq {S : Finset Arc} (h : Profile.Valid S) : gapOf (encoded S) = (missing S).card := by
  have e := h.1.enumerated h.2.1 h.2.2
  rw [gapOf,encoded,gap_read _ e.valid 0 0,Profile.decode h]
  rfl

theorem short_mem {S : Finset Arc} (h : Profile.Valid S)
    (small : S.card ≤ 5) (gap : (missing S).card ≤ 36) : encoded S ∈ shortSets := by
  have walk := (mem_paths.mp (ordered_path h.1 h.2.1 h.2.2)).1
  refine List.mem_filter.mpr ⟨chain_mem MAXM 0 0 false (Nat.zero_le _) _ walk ?_,?_⟩
  · rwa [length_ordered]
  rw [gap_eq h]
  exact decide_eq_true gap

#print axioms short_mem
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

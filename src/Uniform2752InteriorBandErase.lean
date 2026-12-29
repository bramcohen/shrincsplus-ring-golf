import Uniform2752InteriorBandRemnant

/-! The remnant preserves every endpoint and every early site.
Recorded positions and the remnant recover the full choice. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false


def interior (x : Arc) : Prop :=
  3 ≤ x.1.val ∧ 0 < x.2.val ∧ x.2.val < 2^x.1.val

noncomputable def retained (S : Finset Arc) := S.filter fun x => ¬ interior x

variable {S E : Finset Arc}

theorem preserve (S : Finset Arc) (inside : ∀ x ∈ E, interior x) :
    retained (S \ E) = retained S := by
  ext x
  simp only [retained,mem_filter,mem_sdiff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun e => h.2 (inside x e)⟩,h.2⟩⟩

theorem remnant (h : Minimal S) (valid : S ⊆ arcs) (zero : SingleZero S)
    (sub : E ⊆ S) (inside : ∀ x ∈ E, interior x) :
    Enumerated (ordered (S \ E)) ∧ retained (S \ E) = retained S ∧
    (S \ E).card + E.card = S.card ∧ E.card ≤ (missing (S \ E)).card ∧
    (missing (S \ E)).card - (∑ x ∈ E, width x) ≤ (missing S).card := by
  have le : S \ E ⊆ S := sdiff_subset
  exact ⟨(h.subset le).enumerated (le.trans valid) (fun x hx y hy => zero x (le hx) y (le hy)),
    preserve S inside,card_sdiff_add_card_eq_card sub,h.exposed sub,
    Nat.sub_le_iff_le_add.mpr (lost S E)⟩

theorem recover {α : Type} [Fintype α] {f : α → Arc} (sub : ∀ i, f i ∈ S) :
    (ordered (S \ univ.image f)).toFinset ∪ univ.image f = S := by
  rw [ordered_set,sdiff_union_of_subset]
  exact image_subset_iff.mpr fun i _ => sub i

theorem depth_nine (S : Finset Arc) :
    ((Ico (0 : ℤ) 512).filter fun z => z.toNat / 4 ∉ covered S).card = (missing S).card * 4 := by
  refine Eq.trans ?_ (show (missing S ×ˢ range 4).card = (missing S).card * 4 by simp)
  apply card_bij (fun z _ => (z.toNat / 4,z.toNat % 4))
  · intro z hz
    obtain ⟨hz,miss⟩ := mem_filter.mp hz
    obtain ⟨lo,hi⟩ := mem_Ico.mp hz
    exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),miss⟩,mem_range.mpr (by omega)⟩
  · intro x hx y hy eq
    have ax := mem_Ico.mp (mem_filter.mp hx).1
    have ay := mem_Ico.mp (mem_filter.mp hy).1
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    omega
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hi,miss⟩ := mem_sdiff.mp hi
    have bi : i < 128 := mem_range.mp hi
    have bj : j < 4 := mem_range.mp hj
    have e : (4*(i : ℤ) + j).toNat / 4 = i := by omega
    exact ⟨4*i+j,mem_filter.mpr ⟨mem_Ico.mpr (by omega),by rw [e]; exact miss⟩,
      Prod.ext e (by dsimp; omega)⟩

#print axioms remnant
#print axioms recover
#print axioms depth_nine
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large

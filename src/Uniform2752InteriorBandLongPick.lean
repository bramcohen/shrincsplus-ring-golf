import Uniform2752InteriorBandLongRow
import Uniform2752InteriorBandAgeMass

/-! Every labelled deletion has a unique physical size and
endpoint count recoverable from its remnant. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile Direct
open Uniform2752InteriorBandSieveBinsRef (keyIn eta maxGap)
open scoped Classical
noncomputable section
set_option autoImplicit false

def endsOf (S : Finset Arc) := eta (tag far S) (tag near S)

structure Remains (i : ℕ) (S R : Finset Arc) : Prop where
  valid : Valid R
  size : R.card + i = S.card
  enough : i ≤ (missing R).card
  edge : endsOf R = endsOf S
  column : col R = col S
  fee : Family.premium R = Family.premium S

theorem remains {i : ℕ} {R : Finset Arc} {p : Pick i} (h : Deletes R p)
    (v : Valid p.1) : Remains i p.1 R := by
  let E := univ.image p.2
  have sub : E ⊆ p.1 := image_subset_iff.mpr fun j _ => h.sub j
  have inside : ∀ x ∈ E, interior x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact h.inside j
  have card : E.card = i := by unfold E; rw [card_image_of_injOn h.inj.injOn,card_univ,Fintype.card_fin]
  have le : R ⊆ p.1 := by rw [← h.rest]; exact sdiff_subset
  have retain : retained R = retained p.1 := by rw [← h.rest]; exact preserve p.1 inside
  refine ⟨⟨v.1.subset le,le.trans v.2.1,fun x hx y hy => v.2.2 x (le hx) y (le hy)⟩,
    ?_,?_,?_,?_,?_⟩
  · rw [← h.rest]
    simpa only [card] using card_sdiff_add_card_eq_card sub
  · rw [← h.rest]
    simpa only [card] using v.1.exposed sub
  · rw [endsOf,endsOf,← kept far (Or.inl rfl) R,← kept near (Or.inr rfl) R,retain,
      kept far (Or.inl rfl),kept near (Or.inr rfl)]
  · rw [← col_kept R,retain,col_kept]
  rw [← h.rest]
  exact Family.premium_preserved _ _ inside

#print axioms remains
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
